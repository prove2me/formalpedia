-- Prove2me | solution 1 for HOTrap.lemma_A_7
-- status  : ACCEPTED   (prove)
-- author  : @Huanjian Zhou
-- created : 2026-12-08T09:16:52.457973+00:00
-- url     : https://prove2.me/submissions/be005008-775f-4293-9e89-14c5f6db09ed

import Mathlib
import Definitions.hex_24.hex_b8.Def_HOTrap_CkNear
import Definitions.hex_40.hex_db.Def_HOTrap_PolyLE
import Definitions.hex_c7.hex_34.Def_HOTrap_lineIntegralModel
import Theorems.hex_a6.hex_8f.Thm_HOTrap_proposition_A_5

/-!
# Lemma A.7 (scalar reconstruction from vector fields)

Zhou–Sugiyama–Suzuki, *Finding Stationary Points under Higher-Order Smoothness: Trapping Algorithms
and First-Order Lower Bounds*, arXiv:2610.02791, Lemma A.7.

For `P(y) = ∫₀¹ ⟨W(x + t (y − x)), y − x⟩ dt`:

* `P ∈ Π^d_p`: for every `t` the integrand is a polynomial of degree at most `p` in `y`, so it is
  reproduced by interpolation at a unisolvent node set (Proposition A.5 supplies one), and the
  reproduction formula passes to the integral.
* the derivative of `P` is obtained by differentiation under the integral sign;
* the value bound is the fundamental theorem of calculus along the segment `[x, y]`;
* the gradient bound combines the derivative formula with the radial identity for `∇f` and the
  symmetry of the Hessian.
-/

namespace HOTrap.RadialModel

open Set Filter Topology

variable {d : ℕ}

/-! ### Polynomial functions -/

/-- Polynomial functions on `ℝ^d` are smooth. -/
theorem contDiff_polyEval (n : WithTop ℕ∞) (P : MvPolynomial (Fin d) ℝ) :
    ContDiff ℝ n (polyEval d P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have h : polyEval d (MvPolynomial.C a) = fun _ => a := by
      funext y
      simp [polyEval]
    rw [h]
    exact contDiff_const
  | add p q hp hq =>
    rw [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    have h : polyEval d (p * MvPolynomial.X i) =
        fun y => polyEval d p y * (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) y := by
      funext y
      simp [polyEval]
    rw [h]
    exact hp.mul (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).contDiff

theorem contDiff_of_mem_polyLE (n : WithTop ℕ∞) {q : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : φ ∈ PolyLE d q) : ContDiff ℝ n φ := by
  obtain ⟨P, -, rfl⟩ := Submodule.mem_map.mp hφ
  exact contDiff_polyEval n P

/-- A vector field with polynomial components is smooth. -/
theorem contDiff_field (n : WithTop ℕ∞) {q : ℕ}
    {W : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hW : ∀ i, (fun y => W y i) ∈ PolyLE d q) : ContDiff ℝ n W :=
  contDiff_euclidean.mpr fun i => contDiff_of_mem_polyLE n (hW i)

/-- Substituting polynomials of degree at most one does not raise the total degree. -/
theorem totalDegree_bind₁_le (f : Fin d → MvPolynomial (Fin d) ℝ)
    (hf : ∀ k, (f k).totalDegree ≤ 1) (Q : MvPolynomial (Fin d) ℝ) :
    (MvPolynomial.bind₁ f Q).totalDegree ≤ Q.totalDegree := by
  have h : MvPolynomial.bind₁ f Q =
      ∑ m ∈ Q.support, MvPolynomial.C (Q.coeff m) * ∏ i, f i ^ m i := by
    show MvPolynomial.aeval f Q = _
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', MvPolynomial.algebraMap_eq]
  rw [h]
  refine MvPolynomial.totalDegree_finsetSum_le fun m hm => ?_
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  calc ∑ i, (f i ^ m i).totalDegree ≤ ∑ i, m i :=
        Finset.sum_le_sum fun i _ =>
          (MvPolynomial.totalDegree_pow _ _).trans
            ((Nat.mul_le_mul_left _ (hf i)).trans (Nat.mul_one _).le)
    _ ≤ Q.totalDegree := by
        have h1 := MvPolynomial.le_totalDegree hm
        rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h1

/-- `Π^d_q` is invariant under the contraction `y ↦ x + t (y − x)`. -/
theorem comp_affine_mem {q : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : φ ∈ PolyLE d q)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    (fun y : EuclideanSpace ℝ (Fin d) => φ (x + t • (y - x))) ∈ PolyLE d q := by
  obtain ⟨Q, hQ, rfl⟩ := Submodule.mem_map.mp hφ
  rw [MvPolynomial.mem_restrictTotalDegree] at hQ
  refine Submodule.mem_map.mpr ⟨MvPolynomial.bind₁ (fun k => MvPolynomial.C (x k) +
    MvPolynomial.C t * (MvPolynomial.X k - MvPolynomial.C (x k))) Q, ?_, ?_⟩
  · rw [MvPolynomial.mem_restrictTotalDegree]
    refine (totalDegree_bind₁_le _ (fun k => ?_) Q).trans hQ
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · rw [MvPolynomial.totalDegree_C]
      exact Nat.zero_le 1
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      exact (MvPolynomial.totalDegree_sub_C_le _ _).trans (MvPolynomial.totalDegree_X _).le
  · funext y
    have h : MvPolynomial.eval (fun i => y i) (MvPolynomial.bind₁ (fun k => MvPolynomial.C (x k) +
        MvPolynomial.C t * (MvPolynomial.X k - MvPolynomial.C (x k))) Q) =
        MvPolynomial.eval (fun i => MvPolynomial.eval (fun i => y i) (MvPolynomial.C (x i) +
          MvPolynomial.C t * (MvPolynomial.X i - MvPolynomial.C (x i)))) Q :=
      MvPolynomial.eval₂Hom_bind₁ (RingHom.id ℝ) _ _ _
    show MvPolynomial.eval (fun i => y i) _ = MvPolynomial.eval (fun i => (x + t • (y - x)) i) Q
    rw [h]
    have h2 : (fun i => MvPolynomial.eval (fun i => y i) (MvPolynomial.C (x i) +
        MvPolynomial.C t * (MvPolynomial.X i - MvPolynomial.C (x i)))) =
        fun i => (x + t • (y - x)) i := by
      funext i
      simp
    rw [h2]

/-- Multiplication by a coordinate of `y − x` raises the degree by at most one. -/
theorem mul_coord_mem {q : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : φ ∈ PolyLE d q)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (fun y : EuclideanSpace ℝ (Fin d) => φ y * (y i - x i)) ∈ PolyLE d (q + 1) := by
  obtain ⟨Q, hQ, rfl⟩ := Submodule.mem_map.mp hφ
  rw [MvPolynomial.mem_restrictTotalDegree] at hQ
  refine Submodule.mem_map.mpr ⟨Q * (MvPolynomial.X i - MvPolynomial.C (x i)), ?_, ?_⟩
  · rw [MvPolynomial.mem_restrictTotalDegree]
    refine (MvPolynomial.totalDegree_mul _ _).trans (add_le_add hQ ?_)
    exact (MvPolynomial.totalDegree_sub_C_le _ _).trans (MvPolynomial.totalDegree_X _).le
  · funext y
    simp [polyEval]

theorem inner_eq_sum (a b : EuclideanSpace ℝ (Fin d)) : inner ℝ a b = ∑ i, a i * b i := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [mul_comm]

/-- For each `t`, the integrand of the line-integral model is a polynomial of degree at most `p`
in the endpoint. -/
theorem integrand_mem {p : ℕ} (hp : 1 ≤ p)
    (W : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hW : ∀ i, (fun y => W y i) ∈ PolyLE d (p - 1)) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    (fun y : EuclideanSpace ℝ (Fin d) => inner ℝ (W (x + t • (y - x))) (y - x)) ∈ PolyLE d p := by
  have h : (fun y : EuclideanSpace ℝ (Fin d) => inner ℝ (W (x + t • (y - x))) (y - x)) =
      ∑ i, fun y : EuclideanSpace ℝ (Fin d) => W (x + t • (y - x)) i * (y i - x i) := by
    funext y
    rw [Finset.sum_apply, inner_eq_sum]
    rfl
  rw [h]
  refine Submodule.sum_mem _ fun i _ => ?_
  have h1 := mul_coord_mem (comp_affine_mem (hW i) x t) x i
  rwa [Nat.sub_add_cancel hp] at h1

/-! ### Reproduction and the membership `P ∈ Π^d_p` -/

/-- Interpolation reproduces every element of `Q`: `φ = ∑ᵢ φ(zᵢ) ℓᵢ`. -/
lemma reproduce {ι : Type*} [Fintype ι] {Q : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)}
    {z : ι → EuclideanSpace ℝ (Fin d)} (huni : IsUnisolvent Q z)
    {ℓ : ι → EuclideanSpace ℝ (Fin d) → ℝ} (hℓ : IsLagrangeBasis Q z ℓ)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : φ ∈ Q) (y : EuclideanSpace ℝ (Fin d)) :
    φ y = ∑ i, φ (z i) * ℓ i y := by
  classical
  obtain ⟨hmem, hone, hzero⟩ := hℓ
  have hsum : (∑ i, φ (z i) • ℓ i) ∈ Q :=
    Q.sum_mem fun i _ => Q.smul_mem _ (hmem i)
  have hval : ∀ w, (∑ i, φ (z i) • ℓ i) w = ∑ i, φ (z i) * ℓ i w := by
    intro w
    simp [Finset.sum_apply]
  have heq : (⟨φ, hφ⟩ : Q) = ⟨∑ i, φ (z i) • ℓ i, hsum⟩ := by
    apply huni.1
    funext k
    show φ (z k) = (∑ i, φ (z i) • ℓ i) (z k)
    rw [hval, Finset.sum_eq_single k]
    · rw [hone k, mul_one]
    · intro i _ hik
      rw [hzero i k hik, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ k) h
  have h2 : φ = ∑ i, φ (z i) • ℓ i := congrArg Subtype.val heq
  calc φ y = (∑ i, φ (z i) • ℓ i) y := by rw [← h2]
    _ = ∑ i, φ (z i) * ℓ i y := hval y

/-- **`P ∈ Π^d_p`.** The integrand lies in `Π^d_p` for every `t`, so it is reproduced by
interpolation at a unisolvent node set, and the integral inherits the reproduction formula. -/
theorem lineIntegralModel_mem {p : ℕ} (hp : 1 ≤ p) {S : Set (EuclideanSpace ℝ (Fin d))}
    (hSc : IsCompact S) (hSv : Convex ℝ S) (hSi : (interior S).Nonempty)
    (W : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hW : ∀ i, (fun y => W y i) ∈ PolyLE d (p - 1)) (x : EuclideanSpace ℝ (Fin d)) :
    lineIntegralModel W x ∈ PolyLE d p := by
  have hWc : Continuous W := (contDiff_field 0 hW).continuous
  obtain ⟨c₀, hc₀⟩ := hSi
  have hne : S.Nonempty := ⟨c₀, interior_subset hc₀⟩
  obtain ⟨ρ₀, hρ₀⟩ : ∃ ρ₀, IsGreatest ((fun y => ‖y - c₀‖) '' S) ρ₀ :=
    (hSc.image (by fun_prop)).exists_isGreatest (hne.image _)
  obtain ⟨X, ℓ, -, -, huni, hℓ, -⟩ :=
    (HOTrap.proposition_A_5.{0} hp 1 one_pos le_rfl S hSc hSv c₀ hc₀ ρ₀ hρ₀).1
  have hrep : lineIntegralModel W x = ∑ z : X, lineIntegralModel W x z • ℓ z := by
    funext y
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul]
    unfold lineIntegralModel
    have h1 : ∀ t : ℝ, inner ℝ (W (x + t • (y - x))) (y - x) =
        ∑ z : X, inner ℝ (W (x + t • ((z : EuclideanSpace ℝ (Fin d)) - x)))
          ((z : EuclideanSpace ℝ (Fin d)) - x) * ℓ z y := by
      intro t
      exact reproduce huni hℓ (integrand_mem hp W hW x t) y
    rw [intervalIntegral.integral_congr (fun t _ => h1 t), intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun z _ => ?_
      rw [intervalIntegral.integral_mul_const]
    · intro z _
      exact Continuous.intervalIntegrable (by fun_prop) _ _
  rw [hrep]
  exact Submodule.sum_mem _ fun z _ => Submodule.smul_mem _ _ (hℓ.1 z)

end HOTrap.RadialModel

namespace HOTrap.RadialModel

open Set Filter Topology MeasureTheory
open scoped Interval

variable {d : ℕ}

/-! ### Derivative of the line-integral model -/

/-- Pairing with the gradient is the derivative. -/
theorem inner_gradient (g : EuclideanSpace ℝ (Fin d) → ℝ) (y h : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (gradient g y) h = fderiv ℝ g y h := by
  unfold gradient
  exact InnerProductSpace.toDual_symm_apply

theorem hasDerivAt_shift (y h : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    HasDerivAt (fun s : ℝ => y + s • h) h s := by
  simpa using ((hasDerivAt_id s).smul_const h).const_add y

theorem hasDerivAt_line (x y h : EuclideanSpace ℝ (Fin d)) (t s : ℝ) :
    HasDerivAt (fun s : ℝ => x + t • (y + s • h - x)) (t • h) s :=
  (((hasDerivAt_shift y h s).sub_const x).const_smul t).const_add x

theorem hasDerivAt_integrand {W : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hW : Differentiable ℝ W) (x y h : EuclideanSpace ℝ (Fin d)) (t s : ℝ) :
    HasDerivAt (fun s : ℝ => inner ℝ (W (x + t • (y + s • h - x))) (y + s • h - x))
      (inner ℝ (W (x + t • (y + s • h - x))) h +
        inner ℝ (fderiv ℝ W (x + t • (y + s • h - x)) (t • h)) (y + s • h - x)) s := by
  have h1 : HasDerivAt (fun s : ℝ => W (x + t • (y + s • h - x)))
      (fderiv ℝ W (x + t • (y + s • h - x)) (t • h)) s :=
    (hW _).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_line x y h t s)
  have h2 : HasDerivAt (fun s : ℝ => y + s • h - x) h s :=
    (hasDerivAt_shift y h s).sub_const x
  exact h1.inner ℝ h2

/-- **Differentiation under the integral sign** along the line `s ↦ y + s h`. -/
theorem hasDerivAt_model {W : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hW : ContDiff ℝ 1 W) (x y h : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun s : ℝ => lineIntegralModel W x (y + s • h))
      (∫ t in (0 : ℝ)..1, (inner ℝ (W (x + t • (y - x))) h +
        t * inner ℝ (fderiv ℝ W (x + t • (y - x)) h) (y - x))) 0 := by
  have hWd : Differentiable ℝ W := hW.differentiable one_ne_zero
  have hWc : Continuous W := hW.continuous
  have hDWc : Continuous (fderiv ℝ W) := hW.continuous_fderiv one_ne_zero
  have hcont : Continuous fun q : ℝ × ℝ =>
      inner ℝ (W (x + q.2 • (y + q.1 • h - x))) h +
        inner ℝ (fderiv ℝ W (x + q.2 • (y + q.1 • h - x)) (q.2 • h)) (y + q.1 • h - x) := by
    fun_prop
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)).exists_bound_of_continuousOn hcont.continuousOn
  have hmeasF : ∀ᶠ s in 𝓝 (0 : ℝ), AEStronglyMeasurable
      (fun t : ℝ => inner ℝ (W (x + t • (y + s • h - x))) (y + s • h - x))
      (volume.restrict (Ι (0 : ℝ) 1)) :=
    Eventually.of_forall fun s => Continuous.aestronglyMeasurable (by fun_prop)
  have hintF : IntervalIntegrable
      (fun t : ℝ => inner ℝ (W (x + t • (y + (0 : ℝ) • h - x))) (y + (0 : ℝ) • h - x))
      volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hmeasF' : AEStronglyMeasurable
      (fun t : ℝ => inner ℝ (W (x + t • (y + (0 : ℝ) • h - x))) h +
        inner ℝ (fderiv ℝ W (x + t • (y + (0 : ℝ) • h - x)) (t • h)) (y + (0 : ℝ) • h - x))
      (volume.restrict (Ι (0 : ℝ) 1)) :=
    Continuous.aestronglyMeasurable (by fun_prop)
  have hbound : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Ι (0 : ℝ) 1 → ∀ s ∈ Icc (-1 : ℝ) 1,
      ‖inner ℝ (W (x + t • (y + s • h - x))) h +
        inner ℝ (fderiv ℝ W (x + t • (y + s • h - x)) (t • h)) (y + s • h - x)‖ ≤ C := by
    refine Eventually.of_forall fun t ht s hs => ?_
    rw [uIoc_of_le zero_le_one] at ht
    exact hC (s, t) ⟨hs, Ioc_subset_Icc_self ht⟩
  have hdiff : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Ι (0 : ℝ) 1 → ∀ s ∈ Icc (-1 : ℝ) 1,
      HasDerivAt (fun s : ℝ => inner ℝ (W (x + t • (y + s • h - x))) (y + s • h - x))
        (inner ℝ (W (x + t • (y + s • h - x))) h +
          inner ℝ (fderiv ℝ W (x + t • (y + s • h - x)) (t • h)) (y + s • h - x)) s :=
    Eventually.of_forall fun t _ s _ => hasDerivAt_integrand hWd x y h t s
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (𝕜 := ℝ) (μ := volume) (a := 0) (b := 1)
    (F := fun s t => inner ℝ (W (x + t • (y + s • h - x))) (y + s • h - x))
    (F' := fun s t => inner ℝ (W (x + t • (y + s • h - x))) h +
        inner ℝ (fderiv ℝ W (x + t • (y + s • h - x)) (t • h)) (y + s • h - x))
    (x₀ := 0) (s := Icc (-1) 1) (bound := fun _ => C)
    (Icc_mem_nhds (by norm_num) (by norm_num)) hmeasF hintF hmeasF' hbound
    intervalIntegrable_const hdiff
  refine HasDerivAt.congr_deriv key.2 ?_
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [zero_smul, add_zero, map_smul, real_inner_smul_left]

/-- The derivative of the model, in pairing form. -/
theorem fderiv_model {W : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hW : ContDiff ℝ 1 W) (x : EuclideanSpace ℝ (Fin d))
    (hP : Differentiable ℝ (lineIntegralModel W x)) (y h : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (lineIntegralModel W x) y h =
      ∫ t in (0 : ℝ)..1, (inner ℝ (W (x + t • (y - x))) h +
        t * inner ℝ (fderiv ℝ W (x + t • (y - x)) h) (y - x)) := by
  have h1 : ∀ s : ℝ, HasDerivAt (fun s : ℝ => lineIntegralModel W x (y + s • h))
      (fderiv ℝ (lineIntegralModel W x) (y + s • h) h) s := fun s =>
    HasFDerivAt.comp_hasDerivAt (l := lineIntegralModel W x) s (hP (y + s • h)).hasFDerivAt
      (hasDerivAt_shift y h s)
  have h2 := h1 0
  rw [zero_smul, add_zero] at h2
  exact h2.unique (hasDerivAt_model hW x y h)

/-- `∇P(x) = W(x)`. -/
theorem gradient_model_self {W : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hW : ContDiff ℝ 1 W) (x : EuclideanSpace ℝ (Fin d))
    (hP : Differentiable ℝ (lineIntegralModel W x)) :
    gradient (lineIntegralModel W x) x = W x := by
  refine ext_inner_right ℝ fun h => ?_
  rw [inner_gradient, fderiv_model hW x hP x h]
  have h1 : ∀ t : ℝ, inner ℝ (W (x + t • (x - x))) h +
      t * inner ℝ (fderiv ℝ W (x + t • (x - x)) h) (x - x) = inner ℝ (W x) h := by
    intro t
    simp
  rw [intervalIntegral.integral_congr (fun t _ => h1 t), intervalIntegral.integral_const]
  simp

/-! ### The value bound -/

/-- `|P(y) − f(y) + f(x)| ≤ η₀ ‖y − x‖`, by the fundamental theorem of calculus on the segment. -/
theorem value_bound {S : Set (EuclideanSpace ℝ (Fin d))} (hSv : Convex ℝ S)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ S) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : CkNear S 1 f) {W : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hWc : Continuous W) {η₀ : ℝ} (hη : ∀ y ∈ S, ‖W y - gradient f y‖ ≤ η₀)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ S) :
    |lineIntegralModel W x y - f y + f x| ≤ η₀ * ‖y - x‖ := by
  obtain ⟨U, hUo, hSU, hfU⟩ := hf
  have hfU' : ContDiffOn ℝ 1 f U := by exact_mod_cast hfU
  have hmaps : MapsTo (fun t : ℝ => x + t • (y - x)) (Icc 0 1) U := fun t ht =>
    hSU (hSv.add_smul_sub_mem hx hy ht)
  have hcont : ContinuousOn (fun t : ℝ => fderiv ℝ f (x + t • (y - x)) (y - x)) (Icc 0 1) := by
    have h1 : ContinuousOn (fderiv ℝ f) U := hfU'.continuousOn_fderiv_of_isOpen hUo le_rfl
    have h2 : ContinuousOn (fun t : ℝ => fderiv ℝ f (x + t • (y - x))) (Icc 0 1) :=
      h1.comp (by fun_prop) hmaps
    exact h2.clm_apply continuousOn_const
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => f (x + s • (y - x)))
      (fderiv ℝ f (x + t • (y - x)) (y - x)) t := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have hdiff : DifferentiableAt ℝ f (x + t • (y - x)) :=
      (hfU'.differentiableOn one_ne_zero).differentiableAt (hUo.mem_nhds (hmaps ht))
    exact hdiff.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_shift x (y - x) t)
  have hint : IntervalIntegrable (fun t : ℝ => fderiv ℝ f (x + t • (y - x)) (y - x))
      volume 0 1 :=
    ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le zero_le_one])
  have hftc : ∫ t in (0 : ℝ)..1, fderiv ℝ f (x + t • (y - x)) (y - x) = f y - f x := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp
  have hWint : IntervalIntegrable (fun t : ℝ => inner ℝ (W (x + t • (y - x))) (y - x))
      volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have heq : lineIntegralModel W x y - f y + f x =
      ∫ t in (0 : ℝ)..1, (inner ℝ (W (x + t • (y - x))) (y - x) -
        fderiv ℝ f (x + t • (y - x)) (y - x)) := by
    rw [intervalIntegral.integral_sub hWint hint, hftc]
    unfold lineIntegralModel
    ring
  rw [heq]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
    (C := η₀ * ‖y - x‖)
    (f := fun t : ℝ => inner ℝ (W (x + t • (y - x))) (y - x) -
      fderiv ℝ f (x + t • (y - x)) (y - x))
    (by
      intro t ht
      rw [uIoc_of_le zero_le_one] at ht
      have hz : x + t • (y - x) ∈ S := hSv.add_smul_sub_mem hx hy ⟨ht.1.le, ht.2⟩
      rw [← inner_gradient, ← inner_sub_left, Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hη _ hz) (norm_nonneg _)))
  simpa using hb

/-! ### The radial identity for `∇f` and the symmetry of the Hessian -/

/-- `⟨∇f(y), h⟩ = ∫₀¹ (⟨∇f(x+tv), h⟩ + t D²f(x+tv)[v,h]) dt`, the fundamental theorem of calculus
for `t ↦ t ⟨∇f(x+tv), h⟩`. -/
theorem fderiv_radial {S : Set (EuclideanSpace ℝ (Fin d))} (hSv : Convex ℝ S)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ S) (hy : y ∈ S)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {U : Set (EuclideanSpace ℝ (Fin d))} (hUo : IsOpen U)
    (hSU : S ⊆ U) (hfU : ContDiffOn ℝ 2 f U) (h : EuclideanSpace ℝ (Fin d)) :
    IntervalIntegrable (fun t : ℝ => fderiv ℝ f (x + t • (y - x)) h +
        t * fderiv ℝ (fderiv ℝ f) (x + t • (y - x)) (y - x) h) volume 0 1 ∧
    ∫ t in (0 : ℝ)..1, (fderiv ℝ f (x + t • (y - x)) h +
        t * fderiv ℝ (fderiv ℝ f) (x + t • (y - x)) (y - x) h) = fderiv ℝ f y h := by
  have hmaps : MapsTo (fun t : ℝ => x + t • (y - x)) (Icc 0 1) U := fun t ht =>
    hSU (hSv.add_smul_sub_mem hx hy ht)
  have hD1 : ContDiffOn ℝ 1 (fderiv ℝ f) U := hfU.fderiv_of_isOpen hUo (by norm_num)
  have hc1 : ContinuousOn (fderiv ℝ f) U := hD1.continuousOn
  have hc2 : ContinuousOn (fderiv ℝ (fderiv ℝ f)) U :=
    hD1.continuousOn_fderiv_of_isOpen hUo le_rfl
  have hcont : ContinuousOn (fun t : ℝ => fderiv ℝ f (x + t • (y - x)) h +
        t * fderiv ℝ (fderiv ℝ f) (x + t • (y - x)) (y - x) h) (Icc 0 1) := by
    have h1 : ContinuousOn (fun t : ℝ => fderiv ℝ f (x + t • (y - x))) (Icc 0 1) :=
      hc1.comp (by fun_prop) hmaps
    have h2 : ContinuousOn (fun t : ℝ => fderiv ℝ (fderiv ℝ f) (x + t • (y - x))) (Icc 0 1) :=
      hc2.comp (by fun_prop) hmaps
    exact (h1.clm_apply continuousOn_const).add
      (continuousOn_id.mul ((h2.clm_apply continuousOn_const).clm_apply continuousOn_const))
  have hint : IntervalIntegrable (fun t : ℝ => fderiv ℝ f (x + t • (y - x)) h +
        t * fderiv ℝ (fderiv ℝ f) (x + t • (y - x)) (y - x) h) volume 0 1 :=
    ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le zero_le_one])
  refine ⟨hint, ?_⟩
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => s * fderiv ℝ f (x + s • (y - x)) h)
        (fderiv ℝ f (x + t • (y - x)) h +
          t * fderiv ℝ (fderiv ℝ f) (x + t • (y - x)) (y - x) h) t := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have hdiff : DifferentiableAt ℝ (fderiv ℝ f) (x + t • (y - x)) :=
      (hD1.differentiableOn one_ne_zero).differentiableAt (hUo.mem_nhds (hmaps ht))
    have h1 : HasDerivAt (fun s : ℝ => fderiv ℝ f (x + s • (y - x)))
        (fderiv ℝ (fderiv ℝ f) (x + t • (y - x)) (y - x)) t :=
      hdiff.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_shift x (y - x) t)
    have h2 : HasDerivAt (fun s : ℝ => fderiv ℝ f (x + s • (y - x)) h)
        (fderiv ℝ (fderiv ℝ f) (x + t • (y - x)) (y - x) h) t := by
      simpa using h1.clm_apply (hasDerivAt_const t h)
    have h3 : HasDerivAt (fun s : ℝ => s * fderiv ℝ f (x + s • (y - x)) h)
        (1 * fderiv ℝ f (x + t • (y - x)) h +
          t * fderiv ℝ (fderiv ℝ f) (x + t • (y - x)) (y - x) h) t :=
      (hasDerivAt_id' t).mul h2
    rwa [one_mul] at h3
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp

/-- The Riesz map `(ℝ^d)* → ℝ^d` as a real-linear continuous map. -/
noncomputable def riesz (d : ℕ) :
    (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearMap.mkContinuous
    { toFun := fun φ => (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm φ
      map_add' := fun a b => map_add _ a b
      map_smul' := fun c a => by simp }
    1 (fun φ => by simp)

theorem inner_riesz (φ : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (riesz d φ) v = φ v :=
  InnerProductSpace.toDual_symm_apply

theorem gradient_eq_riesz (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    gradient f = fun w => riesz d (fderiv ℝ f w) :=
  rfl

/-- `⟨D(∇f)(z)[h], v⟩ = D²f(z)[v, h]`: the derivative of the gradient is the Hessian, which is
symmetric. -/
theorem inner_fderiv_gradient {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hUo : IsOpen U) (hfU : ContDiffOn ℝ 2 f U)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ U) (h v : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (fderiv ℝ (gradient f) z h) v = fderiv ℝ (fderiv ℝ f) z v h := by
  have hD1 : ContDiffOn ℝ 1 (fderiv ℝ f) U := hfU.fderiv_of_isOpen hUo (by norm_num)
  have hdiff : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hD1.differentiableOn one_ne_zero).differentiableAt (hUo.mem_nhds hz)
  have hfd : HasFDerivAt (gradient f) ((riesz d).comp (fderiv ℝ (fderiv ℝ f) z)) z := by
    rw [gradient_eq_riesz]
    exact (riesz d).hasFDerivAt.comp z hdiff.hasFDerivAt
  have hsymm : fderiv ℝ (fderiv ℝ f) z h v = fderiv ℝ (fderiv ℝ f) z v h := by
    have hc : ContDiffAt ℝ 2 f z := hfU.contDiffAt (hUo.mem_nhds hz)
    exact (hc.isSymmSndFDerivAt (by simp)) h v
  rw [hfd.fderiv, ← hsymm]
  exact inner_riesz _ _

/-! ### The gradient bound -/

theorem integral_affine (a b : ℝ) : ∫ t in (0 : ℝ)..1, (a + t * b) = a + b / 2 := by
  rw [intervalIntegral.integral_add intervalIntegrable_const
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const,
    intervalIntegral.integral_mul_const, integral_id]
  simp
  ring

/-- `|⟨∇P(y) − ∇f(y), h⟩| ≤ (η₀ + ½ ‖y − x‖ η₁) ‖h‖`. -/
theorem pairing_bound {S : Set (EuclideanSpace ℝ (Fin d))} (hSv : Convex ℝ S)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ S) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hUo : IsOpen U) (hSU : S ⊆ U)
    (hfU : ContDiffOn ℝ 2 f U) {W : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hW : ContDiff ℝ 1 W) (hP : Differentiable ℝ (lineIntegralModel W x)) {η₀ η₁ : ℝ}
    (hη₀ : ∀ y ∈ S, ‖W y - gradient f y‖ ≤ η₀)
    (hη₁ : ∀ y ∈ S, ‖fderiv ℝ W y - fderiv ℝ (gradient f) y‖ ≤ η₁)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ S) (h : EuclideanSpace ℝ (Fin d)) :
    |inner ℝ (gradient (lineIntegralModel W x) y - gradient f y) h| ≤
      (η₀ + 1 / 2 * ‖y - x‖ * η₁) * ‖h‖ := by
  have hWc : Continuous W := hW.continuous
  have hDWc : Continuous (fderiv ℝ W) := hW.continuous_fderiv one_ne_zero
  obtain ⟨hBint, hB⟩ := fderiv_radial hSv hx hy hUo hSU hfU h
  have hAint : IntervalIntegrable (fun t : ℝ => inner ℝ (W (x + t • (y - x))) h +
        t * inner ℝ (fderiv ℝ W (x + t • (y - x)) h) (y - x)) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have heq : inner ℝ (gradient (lineIntegralModel W x) y - gradient f y) h =
      ∫ t in (0 : ℝ)..1, ((inner ℝ (W (x + t • (y - x))) h +
        t * inner ℝ (fderiv ℝ W (x + t • (y - x)) h) (y - x)) -
        (fderiv ℝ f (x + t • (y - x)) h +
          t * fderiv ℝ (fderiv ℝ f) (x + t • (y - x)) (y - x) h)) := by
    rw [intervalIntegral.integral_sub hAint hBint, hB, inner_sub_left, inner_gradient,
      inner_gradient, fderiv_model hW x hP y h]
  rw [heq]
  have hbound : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Ioc (0 : ℝ) 1 →
      ‖(inner ℝ (W (x + t • (y - x))) h +
        t * inner ℝ (fderiv ℝ W (x + t • (y - x)) h) (y - x)) -
        (fderiv ℝ f (x + t • (y - x)) h +
          t * fderiv ℝ (fderiv ℝ f) (x + t • (y - x)) (y - x) h)‖ ≤
        η₀ * ‖h‖ + t * (η₁ * ‖h‖ * ‖y - x‖) := by
    refine Eventually.of_forall fun t ht => ?_
    have hz : x + t • (y - x) ∈ S := hSv.add_smul_sub_mem hx hy ⟨ht.1.le, ht.2⟩
    have e1 : fderiv ℝ f (x + t • (y - x)) h = inner ℝ (gradient f (x + t • (y - x))) h :=
      (inner_gradient _ _ _).symm
    have e2 : fderiv ℝ (fderiv ℝ f) (x + t • (y - x)) (y - x) h =
        inner ℝ (fderiv ℝ (gradient f) (x + t • (y - x)) h) (y - x) :=
      (inner_fderiv_gradient hUo hfU (hSU hz) h (y - x)).symm
    have e3 : (inner ℝ (W (x + t • (y - x))) h +
        t * inner ℝ (fderiv ℝ W (x + t • (y - x)) h) (y - x)) -
        (fderiv ℝ f (x + t • (y - x)) h +
          t * fderiv ℝ (fderiv ℝ f) (x + t • (y - x)) (y - x) h) =
        inner ℝ (W (x + t • (y - x)) - gradient f (x + t • (y - x))) h +
        t * inner ℝ ((fderiv ℝ W (x + t • (y - x)) -
          fderiv ℝ (gradient f) (x + t • (y - x))) h) (y - x) := by
      rw [e1, e2, inner_sub_left, _root_.sub_apply, inner_sub_left]
      ring
    rw [e3, Real.norm_eq_abs]
    have b1 : |inner ℝ (W (x + t • (y - x)) - gradient f (x + t • (y - x))) h| ≤ η₀ * ‖h‖ :=
      (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hη₀ _ hz) (norm_nonneg _))
    have b2 : |inner ℝ ((fderiv ℝ W (x + t • (y - x)) -
          fderiv ℝ (gradient f) (x + t • (y - x))) h) (y - x)| ≤ η₁ * ‖h‖ * ‖y - x‖ := by
      refine (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hη₁ _ hz) (norm_nonneg _))
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos ht.1]
    exact add_le_add b1 (mul_le_mul_of_nonneg_left b2 ht.1.le)
  have hle := intervalIntegral.norm_integral_le_of_norm_le zero_le_one hbound
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [integral_affine, Real.norm_eq_abs] at hle
  refine hle.trans (le_of_eq ?_)
  ring

end HOTrap.RadialModel

open HOTrap HOTrap.RadialModel

theorem solution {d p : ℕ} (hp : 1 ≤ p) (S : Set (EuclideanSpace ℝ (Fin d))) (hSc : IsCompact S) (hSv : Convex ℝ S)
    (hSi : (interior S).Nonempty) (x : EuclideanSpace ℝ (Fin d)) (hx : x ∈ S) (ρx : ℝ)
    (hρ : IsGreatest ((fun y => ‖y - x‖) '' S) ρx) (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : CkNear S 1 f)
    (W : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (hW : ∀ i, (fun y => W y i) ∈ PolyLE d (p - 1)) :
    lineIntegralModel W x ∈ PolyLE d p ∧ lineIntegralModel W x x = 0 ∧
    gradient (lineIntegralModel W x) x = W x ∧
    ∀ η₀ : ℝ, (∀ y ∈ S, ‖W y - gradient f y‖ ≤ η₀) →
      (∀ y ∈ S, |lineIntegralModel W x y - f y + f x| ≤ ρx * η₀) ∧
      (CkNear S 2 f → ∀ η₁ : ℝ,
        (∀ y ∈ S, ‖fderiv ℝ W y - fderiv ℝ (gradient f) y‖ ≤ η₁) →
        ∀ y ∈ S, ‖gradient (lineIntegralModel W x) y - gradient f y‖ ≤ η₀ + 1 / 2 * ρx * η₁) := by
  -- (1) `P ∈ Π^d_p`, hence `P` is differentiable
  have hmem : lineIntegralModel W x ∈ PolyLE d p := lineIntegralModel_mem hp hSc hSv hSi W hW x
  have hP : Differentiable ℝ (lineIntegralModel W x) :=
    (contDiff_of_mem_polyLE 1 hmem).differentiable one_ne_zero
  have hW1 : ContDiff ℝ 1 W := contDiff_field 1 hW
  have hρle : ∀ y ∈ S, ‖y - x‖ ≤ ρx := fun y hy => hρ.2 ⟨y, hy, rfl⟩
  refine ⟨hmem, ?_, gradient_model_self hW1 x hP, ?_⟩
  · -- (2) `P(x) = 0`
    simp [lineIntegralModel]
  · intro η₀ hη₀
    have hη₀0 : 0 ≤ η₀ := (norm_nonneg _).trans (hη₀ x hx)
    refine ⟨fun y hy => ?_, ?_⟩
    · -- (4) the value bound
      calc |lineIntegralModel W x y - f y + f x| ≤ η₀ * ‖y - x‖ :=
            value_bound hSv hx hf hW1.continuous hη₀ hy
        _ ≤ ρx * η₀ := by
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_right (hρle y hy) hη₀0
    · -- (5) the gradient bound
      intro hf2 η₁ hη₁ y hy
      obtain ⟨U, hUo, hSU, hfU⟩ := hf2
      have hfU' : ContDiffOn ℝ 2 f U := by exact_mod_cast hfU
      have hη₁0 : 0 ≤ η₁ := (norm_nonneg _).trans (hη₁ x hx)
      have hpair := pairing_bound hSv hx hUo hSU hfU' hW1 hP hη₀ hη₁ hy
        (gradient (lineIntegralModel W x) y - gradient f y)
      rw [real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _)] at hpair
      have hK : η₀ + 1 / 2 * ‖y - x‖ * η₁ ≤ η₀ + 1 / 2 * ρx * η₁ := by
        have := mul_le_mul_of_nonneg_right (hρle y hy) hη₁0
        linarith
      have hK0 : 0 ≤ η₀ + 1 / 2 * ‖y - x‖ * η₁ :=
        add_nonneg hη₀0 (mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg _)) hη₁0)
      refine le_trans ?_ hK
      by_contra hlt
      push Not at hlt
      have hpos : 0 < ‖gradient (lineIntegralModel W x) y - gradient f y‖ := lt_of_le_of_lt hK0 hlt
      nlinarith [mul_lt_mul_of_pos_right hlt hpos]
