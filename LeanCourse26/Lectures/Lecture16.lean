module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.MeanValue


open BigOperators Function Set Real Topology Filter
open Interval ENNReal
noncomputable section

#click_suggestions




/- # Last time

Last time we discussed topology:
* `TopologicalSpace X` states that `X` is a topological space.
* We talk about continuity via open sets or using `Filter.Tendsto`
* `X ≃ₜ Y` is the type of homeomorphisms between `X` and `Y`
* We can define separatedness (e.g. T₂) and compactness either using
  the regular definition or using filters.
* the `fun_prop` tactic is useful to prove that explicit functions
  are continuous
* `MetricSpace X` states that `X` is a metric space.
-/

/- # Today: differential calculus and differentiation -/




/- ## Differential Calculus -/

/-
We write `deriv` to compute the derivative of a function.
`simp` can compute the derivatives of standard functions.
-/

example (x : ℝ) : deriv sin x = cos x := by simp


example (x : ℂ) :
    deriv (fun y ↦ Complex.sin (y + 3)) x = Complex.cos (x + 3) := by
  simp





/-
We can specify that a function is differentiable,
without specifying its derivative.

This predicate works for functions into (topological) vector spaces.
We have to explicitly specify the field of scalars we use.
-/

example (x : ℝ) : DifferentiableAt ℝ sin x :=
  differentiableAt_sin

example {f : ℂ → ℂ} {x : ℂ} (h : DifferentiableAt ℂ f x) :
    DifferentiableAt ℝ f x :=
  h.real_of_complex






/-
Not every function has a derivative.
We use *junk values* also in such cases:
the derivative of a non-differentiable function is defined to be `0`.
-/

variable (f : ℝ → ℝ) (x : ℝ) in
#check (deriv_zero_of_not_differentiableAt :
  ¬ DifferentiableAt ℝ f x → deriv f x = 0)





/-
So proving that `deriv f x = y` doesn't
necessarily mean that `f` is differentiable (when `y` is `0`).
Often it is nicer to use the predicate `HasDerivAt f y x`,
which states that `f` is differentiable and `f'(x) = y`.
-/

example (x : ℝ) : HasDerivAt sin (cos x) x :=
  hasDerivAt_sin x



/-
So there are three closely related notions for differentiation:
* `HasDerivAt f f' x`: `f` has derivative `f'`
* `DifferentiableAt 𝕜 f x`: `f` is differentiable
* `deriv f x`: `f`'s derivative (if it exists)

Mathlib contains lemmas stating how common operations interact with all
these three predicates.
-/

#check HasDerivAt.add
#check deriv_add
#check DifferentiableAt.add


example (x : ℝ) :
    HasDerivAt (fun z ↦ cos z + sin z) (cos x - sin x) x := by
  -- simp_rw [add_comm (cos _) (sin _)]
  rw [sub_eq_neg_add]
  apply HasDerivAt.add
  · exact hasDerivAt_cos x
  · exact hasDerivAt_sin x


/- There are also variations about *where* a function is differentiable. -/

/- A function is differentiable everywhere. -/
#check Differentiable

/- A function is differentiable on a subset. -/
#check DifferentiableOn

/- A function is differentiable at a point, considered only within the subset -/
#check DifferentiableWithinAt

example : DifferentiableWithinAt ℝ (fun x : ℝ ↦ |x|) (Ici 0) 0 := sorry

/- We can also consider the derivative only within a subset. -/
#check HasDerivWithinAt
#check derivWithin

example : HasDerivWithinAt (fun x : ℝ ↦ |x|) 1 (Ici 0) 0 := sorry





/-
Recall Lean's notation for intervals:
`Icc a b = [a, b]` is a closed interval

The **intermediate value theorem** states that if `f : ℝ → ℝ` is continuous and
`f a ≤ y ≤ f b`, then there is an `x ∈ [a, b]` with `f(x) = y`.
-/

example {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) :
    Icc (f a) (f b) ⊆ f '' Icc a b :=
  intermediate_value_Icc hab hf

/-
Notice that `f` is defined on all the real numbers,
but only assumed to be continuous on `[a, b]`.
This is more convenient than to define `f` only on `[a, b]`.
-/



/-
The deeper mathematical reason is that intervals are precisely the
connected sets and that continuous functions preserve connectedness.

Let's put this together ourselves.
-/
#check IsConnected

#check isConnected_Icc
#check IsPreconnected.mem_intervals

#check IsConnected.image

#check IsConnected.Icc_subset

example {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) :
    Icc (f a) (f b) ⊆ f '' Icc a b := by
  have : IsConnected (Icc a b) := isConnected_Icc hab
  have : IsConnected (f '' Icc a b) := this.image f hf
  apply this.Icc_subset
  · apply mem_image_of_mem
    exact left_mem_Icc.mpr hab
  · apply mem_image_of_mem
    exact right_mem_Icc.mpr hab










/-
The mean value theorem states that if `f` is continuous on `[a, b]`
and differentiable on `(a, b)` then there is a `c ∈ (a, b)`
where `f'(c)` is the average slope of `f` on `[a, b]`.
-/
example (f : ℝ → ℝ) {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b))
    (hf' : DifferentiableOn ℝ f (Ioo a b)) :
    ∃ c ∈ Ioo a b, deriv f c = (f b - f a) / (b - a) :=
  exists_deriv_eq_slope f hab hf hf'


/-
Rolle's theorem is the special case where `f a = f b`.

Why is there no differentiability requirement on `f` here?
-/
example {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hfc : ContinuousOn f (Icc a b)) (hfI : f a = f b) :
    ∃ c ∈ Ioo a b, deriv f c = 0 :=
  exists_deriv_eq_zero hab hfc hfI

/- We can use `iteratedDeriv` to talk about the `n`-th derivative of a function. More on that later. -/
#check iteratedDeriv


/- We can more generally talk about the derivative of functions between
normed spaces (or even more generally, topological vector spaces).

A *normed group* is an abelian group with a norm
satisfying the following rules.
-/

section NormedGroup

variable {E : Type*} [NormedAddCommGroup E]

#check (fun x ↦ ‖x‖ : E → ℝ)

example (x : E) : 0 ≤ ‖x‖ :=
  norm_nonneg x

example {x : E} : ‖x‖ = 0 ↔ x = 0 :=
  norm_eq_zero

example (x y : E) : ‖x + y‖ ≤ ‖x‖ + ‖y‖ :=
  norm_add_le x y

/- This turns `E` into a metric space. -/
example (x y : E) : dist x y = ‖x - y‖ :=
  dist_eq_norm x y


/- A *normed space* is a normed group that is a vector space
satisfying the following condition. -/

variable [NormedSpace ℝ E]

example (a : ℝ) (x : E) : ‖a • x‖ = |a| * ‖x‖ :=
  norm_smul a x


/- A complete normed space is known as a *Banach space*.
(Recall: complete means that every Cauchy sequence converges)
Every finite-dimensional vector space is complete. -/

example [FiniteDimensional ℝ E] : CompleteSpace E := by infer_instance

/- In the above examples, we could also replace `ℝ` by `ℂ`
or another *normed field*. -/
#check NormedField


end NormedGroup




/-
We can also take the derivative of functions that take values in a
normed vector space.
-/

/- Proving differentiability is easy using `fun_prop`. -/
example {x : ℝ} :
    DifferentiableAt ℝ
      (fun x ↦ ((cos x) ^ 2, (sin x) ^ 2)) x := by
  fun_prop

#check HasDerivAt.pow
/- Currently, derivatives still have to be computed by hand. -/
example (x : ℝ) : deriv (fun x ↦ ((cos x) ^ 2, (sin x) ^ 2)) x =
    (- 2 * cos x * sin x, 2 * sin x * cos x) := by
  apply HasDerivAt.deriv
  apply HasDerivAt.prodMk
  · apply HasDerivAt.congr_deriv
    apply HasDerivAt.pow
    apply hasDerivAt_cos
    ring
  · convert HasDerivAt.pow ?_ ?_
    · simp
    exact hasDerivAt_sin x



/-
If the **domain** is a normed space we can define the
total derivative, which will be a continuous linear map.
-/

/-
Morphisms between normed spaces are continuous linear maps `E →L[𝕜] F`.
-/
section NormedSpace

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]


example : E →L[𝕜] E := ContinuousLinearMap.id 𝕜 E

example (f : E →L[𝕜] F) : E → F := f

example (f : E →L[𝕜] F) : Continuous f := f.cont

example (f : E →L[𝕜] F) : E →ₗ[𝕜] F := f

example (f : E →L[𝕜] F) (g : F →L[𝕜] G) : E →L[𝕜] G := g.comp f

/-
Isomorphisms between normed spaces are
continuous linear equivalences `E ≃L[𝕜] F`
-/
example : E ≃L[𝕜] E := ContinuousLinearEquiv.refl 𝕜 E

/-
We can invert and compose continuous linear equivalences:
these operations are called `symm` and `trans`,
like for linear equivalences.
-/
example (f : E ≃L[𝕜] F) : F ≃L[𝕜] E := f.symm

example (f : E ≃L[𝕜] F) (g : F ≃L[𝕜] G) : E ≃L[𝕜] G := f.trans g



/- Continuous linear maps have an operator norm. -/

example (f : E →L[𝕜] F) (x : E) : ‖f x‖ ≤ ‖f‖ * ‖x‖ :=
  f.le_opNorm x

example (f : E →L[𝕜] F) {M : ℝ} (hMp : 0 ≤ M)
    (hM : ∀ x, ‖f x‖ ≤ M * ‖x‖) : ‖f‖ ≤ M :=
  f.opNorm_le_bound hMp hM


/-
We define the *Fréchet derivative* of any function between
normed spaces. At every point, this gives a continuous linear map.

(In Mathlib this is also defined for topological vector spaces.)
-/

example (f : E → F) (f' : E →L[𝕜] F) (x₀ : E) :
    HasFDerivAt f f' x₀ ↔
    Tendsto (fun x ↦ ‖f x - f x₀ - f' (x - x₀)‖ / ‖x - x₀‖) (𝓝 x₀) (𝓝 0) := by
  rw [hasFDerivAt_iff_tendsto]
  simp_rw [inv_mul_eq_div]


example (f : E → F) (f' : E →L[𝕜] F) (x₀ : E) (hff' : HasFDerivAt f f' x₀) :
    fderiv 𝕜 f x₀ = f' :=
  hff'.fderiv

/-
Like for the derivative, we also have a Fréchet derivative within a set.
-/
variable (f : E → F) (f' : E →L[𝕜] F) (s : Set E) (x₀ : E) in
#check fderivWithin 𝕜 f s x₀

#check HasFDerivWithinAt.fderivWithin


/-
Careful: in higher dimensions, a function can have several derivatives within a set,
if that set doesn't span the vector space.
However, on "nice" sets (e.g. open sets), derivatives are unique
-/
#check UniqueDiffOn

example {s : Set E} (hs : IsOpen s) : UniqueDiffOn 𝕜 s :=
  hs.uniqueDiffOn

#check uniqueDiffOn_convex







/-
We write `ContDiff 𝕜 n f` to say that `f` is `C^n`,
i.e. it is `n`-times continuously differentiable.
Here `n` lives in `WithTop ℕ∞`:
`ℕ∞` is `ℕ` with an extra top element `∞` added ("∞"),
and `WithTop ℕ∞` adds another element `⊤` ("ω").
-/
variable {f g : E → F} {m : ℕ∞} {r : 𝕜}

open scoped ContDiff -- for the notation "∞"

#check ContDiff 𝕜 42 f -- f is 42 times continuously differentiable
#check ContDiff 𝕜 ∞ f -- f is smooth
#check ContDiff 𝕜 ω f -- f is analytic


example : ContDiff 𝕜 0 f ↔ Continuous f := contDiff_zero


example {n : ℕ} :
    ContDiff 𝕜 (n + 1) f ↔
    Differentiable 𝕜 f ∧ ContDiff 𝕜 n (fderiv 𝕜 f) := by
  simp [contDiff_succ_iff_fderiv]


example : ContDiff 𝕜 ∞ f ↔ ∀ n : ℕ, ContDiff 𝕜 n f :=
  contDiff_infty

/-
The element `ω` denotes analytic functions:
those which have a Taylor series which converges to the function
-/
#check AnalyticAt

example [CompleteSpace F] :
    ContDiff 𝕜 ω f ↔ ∀ x, AnalyticAt 𝕜 f x := by
  rw [contDiff_iff_contDiffAt]
  apply forall_congr'
  intro x
  constructor
  · exact fun a ↦ ContDiffAt.analyticAt a
  · exact fun a ↦ AnalyticAt.contDiffAt a


/-
`fun_prop` can also prove that some functions are `C^n`,
and knows about the relation between differentiability
and `C^n` functions
-/
variable {f g : E → F} {n : ℕ∞} {r : 𝕜} in
example (hf : ContDiff 𝕜 n f) (hg : ContDiff 𝕜 n g) :
    ContDiff 𝕜 n (fun x ↦ (f x, r • f x + g x)) := by
  fun_prop


/-
We can also take higher derivatives:
these are denoted `iteratedFDeriv`
-/
#check iteratedFDeriv

/- They are continuous *multilinear* maps. -/
#check ContinuousMultilinearMap

variable {n : ℕ} {x₀ : E} (v : Fin n → E)
#check iteratedFDeriv 𝕜 0 f x₀
#check iteratedFDeriv 𝕜 n f x₀ v


/- The `0`-th iterated fderiv is the function itself. -/
#check iteratedFDeriv_zero_apply

/-
The first iterated fderiv is the function itself.
Strictly speaking, their types are slightly different.
-/
example (m : Fin 1 → E) :
    iteratedFDeriv 𝕜 1 f x₀ m = (fderiv 𝕜 f x₀) (m 0) :=
  iteratedFDeriv_one_apply m

/- The `k+1`-th iterated fderiv is the fderiv of the `k`-th one. -/
#check iteratedFDeriv_succ_apply_left

end NormedSpace
