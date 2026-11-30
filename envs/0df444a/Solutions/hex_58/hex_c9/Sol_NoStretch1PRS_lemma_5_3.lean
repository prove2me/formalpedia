-- Prove2me | solution 1 for NoStretch1PRS.lemma_5_3
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T08:30:23.172143+00:00
-- url     : https://prove2.me/submissions/508a13ba-7ee5-4744-b2e9-3a1d7e1e5f36

import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

set_option autoImplicit false
namespace NoStretch1PRS

open MeasureTheory

/-- **Lemma 5.3 (moments of a chi-squared variable).**
B. Chen, A. Coladangelo, Y.-T. Lin, N. Skoumios, J. Tysdal, Y. Wang, *No linear stretching of
single-copy quantum pseudorandomness*, arXiv:2606.24736 (held version, sha256 2670cb2f…), Lemma 5.3, p.31 (cited from [JKB94]).

Let `n, r ≥ 1`, `X_1, …, X_n` independent standard normal variables and `Y = ∑_i X_i²`. Then
`E[Y^r] = n(n + 2)⋯(n + 2r − 2)`. -/
theorem _root_.solution (n r : ℕ) (hn : 1 ≤ n) (hr : 1 ≤ r) :
    ∫ x, (∑ i, x i ^ 2) ^ r ∂(Measure.pi fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1) =
      ∏ j ∈ Finset.range r, ((n : ℝ) + 2 * j)  := by
  classical
  set γ := ProbabilityTheory.gaussianReal 0 1 with hγ
  set μ := Measure.pi (fun _ : Fin n => γ) with hμ
  set X : (Fin n → ℝ) → ℝ := fun x => ∑ i, x i ^ 2 with hX
  change ∫ x, X x ^ r ∂μ = _
  have dens : ∀ t y : ℝ, ProbabilityTheory.gaussianPDFReal 0 1 y * Real.exp (t * y^2)
      = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1/2 - t) * y^2) := by
    intro t y
    simp only [ProbabilityTheory.gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    rw [mul_assoc, ← Real.exp_add]
    congr 2; ring
  have one : ∀ t : ℝ, t < 1/2 → ∫ y, Real.exp (t * y^2) ∂γ = (Real.sqrt (1 - 2*t))⁻¹ := by
    intro t ht
    rw [hγ, ProbabilityTheory.integral_gaussianReal_eq_integral_smul one_ne_zero]
    simp only [smul_eq_mul, dens]
    rw [MeasureTheory.integral_const_mul, integral_gaussian]
    have h1 : 0 < 1 - 2*t := by linarith
    have e : Real.pi / (1/2 - t) = (2 * Real.pi) / (1 - 2*t) := by
      have : (1/2 - t) ≠ 0 := by linarith
      field_simp
    rw [e, Real.sqrt_div (by positivity)]
    have : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
    field_simp
  have prodform : ∀ t : ℝ, (fun x : Fin n → ℝ => Real.exp (t * X x)) = fun x => ∏ i, Real.exp (t * x i ^ 2) := by
    intro t; funext x
    rw [← Real.exp_sum, ← Finset.mul_sum]
  have mg : ∀ t : ℝ, t < 1/2 → ProbabilityTheory.mgf X μ t = (Real.sqrt (1 - 2*t))⁻¹ ^ n := by
    intro t ht
    show ∫ x, Real.exp (t * X x) ∂μ = _
    rw [prodform, hμ, MeasureTheory.integral_fin_nat_prod_eq_prod (𝕜 := ℝ) (fun _ y => Real.exp (t * y^2)),
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, one t ht]
  have integ : ∀ t : ℝ, t < 1/2 → Integrable (fun x => Real.exp (t * X x)) μ := by
    intro t ht
    refine Integrable.of_integral_ne_zero ?_
    have h := mg t ht
    unfold ProbabilityTheory.mgf at h
    rw [h]
    exact pow_ne_zero _ (inv_ne_zero (Real.sqrt_pos.2 (by linarith)).ne')
  have int0 : (0:ℝ) ∈ interior (ProbabilityTheory.integrableExpSet X μ) := by
    refine mem_interior.2 ⟨Set.Iio (1/2), fun t ht => integ t ht, isOpen_Iio, by norm_num⟩
  have mom := ProbabilityTheory.iteratedDeriv_mgf_zero int0 r
  have goal : iteratedDeriv r (ProbabilityTheory.mgf X μ) 0 = ∏ j ∈ Finset.range r, ((n : ℝ) + 2 * j) := by
    set f : ℕ → ℝ → ℝ := fun k t => (∏ j ∈ Finset.range k, ((n : ℝ) + 2 * j)) * (1 - 2*t) ^ (-(n:ℝ)/2 - k) with hf
    have ev : ∀ k, ∀ t ∈ Set.Iio (1/2 : ℝ), iteratedDeriv k (ProbabilityTheory.mgf X μ) t = f k t := by
      intro k
      induction k with
      | zero =>
        intro t ht
        have h1 : 0 < 1 - 2*t := by have : t < 1/2 := ht; linarith
        rw [iteratedDeriv_zero, mg t ht]
        simp only [hf, Finset.range_zero, Finset.prod_empty, one_mul, Nat.cast_zero, sub_zero]
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg h1.le, ← Real.rpow_natCast, ← Real.rpow_mul h1.le]
        congr 1; ring
      | succ k ih =>
        intro t ht
        have h1 : 0 < 1 - 2*t := by have : t < 1/2 := ht; linarith
        rw [iteratedDeriv_succ]
        have eq : iteratedDeriv k (ProbabilityTheory.mgf X μ) =ᶠ[nhds t] f k :=
          Filter.eventuallyEq_of_mem (isOpen_Iio.mem_nhds ht) ih
        rw [eq.deriv_eq]
        have inner : HasDerivAt (fun s : ℝ => 1 - 2*s) (-2) t := by
          simpa using ((hasDerivAt_id t).const_mul (2:ℝ)).const_sub 1
        have d := (inner.rpow_const (p := -(n:ℝ)/2 - k) (Or.inl h1.ne')).const_mul (∏ j ∈ Finset.range k, ((n : ℝ) + 2 * j))
        rw [d.deriv]
        simp only [hf, Finset.prod_range_succ]
        have e : -(n:ℝ)/2 - ((k+1 : ℕ) : ℝ) = -(n:ℝ)/2 - k - 1 := by push_cast; ring
        rw [e]; ring
    rw [ev r 0 (by norm_num)]
    simp [hf]
  rw [← goal, mom]
  rfl


end NoStretch1PRS

