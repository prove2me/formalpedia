-- Prove2me | solution 1 for FiniteEnergyPlane.exists_pos_mul_norm_sq_le_det_mul_inner_add_inner
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-04T23:49:41.830614+00:00
-- url     : https://prove2.me/submissions/89650578-0d41-468c-bb80-0d98932d49b2

import Mathlib



namespace FiniteEnergyPlane

theorem lrc_apply_eq (A : ℂ →L[ℝ] ℂ) (w : ℂ) : A w = w.re • A 1 + w.im • A Complex.I := by
  have hw : w = w.re • (1 : ℂ) + w.im • Complex.I := by apply Complex.ext <;> simp
  conv_lhs => rw [hw]
  rw [map_add, map_smul, map_smul]

theorem lrc_det_eq (A : ℂ →L[ℝ] ℂ) : LinearMap.det (A : ℂ →ₗ[ℝ] ℂ) =
    (A 1).re * (A Complex.I).im - (A Complex.I).re * (A 1).im := by
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI_repr, Complex.coe_basisOneI]

theorem lrc_trace_eq (A : ℂ →L[ℝ] ℂ) : LinearMap.trace ℝ ℂ (A : ℂ →ₗ[ℝ] ℂ) =
    (A 1).re + (A Complex.I).im := by
  rw [LinearMap.trace_eq_matrix_trace ℝ Complex.basisOneI, Matrix.trace_fin_two]
  simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI_repr, Complex.coe_basisOneI]

theorem exists_pos_mul_norm_sq_le_det_mul_inner_add_inner_aux (A : ℂ →L[ℝ] ℂ)
    (htr : 0 < LinearMap.trace ℝ ℂ (A : ℂ →ₗ[ℝ] ℂ)) (hdet : 0 < LinearMap.det (A : ℂ →ₗ[ℝ] ℂ)) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ w : ℂ, κ * ‖w‖ ^ 2 ≤
      LinearMap.det (A : ℂ →ₗ[ℝ] ℂ) * inner ℝ w (A w) + inner ℝ (A w) (A (A w)) := by
  have lrc_lyap_real : ∀ p q r s x y : ℝ, 0 < p + s →
      (p + s) * (p * s - q * r) ^ 2 / (p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 + 1) * (x ^ 2 + y ^ 2) ≤
        (p * s - q * r) * (x * (p * x + q * y) + y * (r * x + s * y)) +
          ((p * x + q * y) * (p * (p * x + q * y) + q * (r * x + s * y)) +
            (r * x + s * y) * (r * (p * x + q * y) + s * (r * x + s * y))) := by
    intro p q r s x y hT
    set u := p * x + q * y with hu
    set v := r * x + s * y with hv
    have hF : 0 < p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 + 1 := by positivity
    have hE : (p * s - q * r) * (x * u + y * v) + (u * (p * u + q * v) + v * (r * u + s * v)) =
        (p + s) * (u ^ 2 + v ^ 2) := by rw [hu, hv]; ring
    have hcs : (p * s - q * r) ^ 2 * (x ^ 2 + y ^ 2) ≤
        (p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2) * (u ^ 2 + v ^ 2) := by
      have h : (p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2) * (u ^ 2 + v ^ 2) -
          (p * s - q * r) ^ 2 * (x ^ 2 + y ^ 2) = (s * v + q * u) ^ 2 + (p * u + r * v) ^ 2 := by
        rw [hu, hv]; ring
      nlinarith [sq_nonneg (s * v + q * u), sq_nonneg (p * u + r * v)]
    rw [hE, div_mul_eq_mul_div, div_le_iff₀ hF]
    have huv : 0 ≤ u ^ 2 + v ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hcs hT.le, mul_nonneg hT.le huv]
  rw [lrc_trace_eq] at htr
  rw [lrc_det_eq] at hdet ⊢
  set p := (A 1).re
  set r := (A 1).im
  set q := (A Complex.I).re
  set s := (A Complex.I).im
  refine ⟨(p + s) * (p * s - q * r) ^ 2 / (p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 + 1), by positivity,
    fun w => ?_⟩
  have hAw : A w = ((p * w.re + q * w.im : ℝ) : ℂ) + ((r * w.re + s * w.im : ℝ) : ℂ) * Complex.I := by
    rw [lrc_apply_eq]; apply Complex.ext <;> simp [p, q, r, s] <;> ring
  have hAAw : A (A w) = ((p * (p * w.re + q * w.im) + q * (r * w.re + s * w.im) : ℝ) : ℂ) +
      ((r * (p * w.re + q * w.im) + s * (r * w.re + s * w.im) : ℝ) : ℂ) * Complex.I := by
    rw [lrc_apply_eq A (A w), hAw]; apply Complex.ext <;> simp [p, q, r, s] <;> ring
  have hn : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  rw [hn, hAAw, hAw]
  simp only [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
    Complex.I_im]
  have := lrc_lyap_real p q r s w.re w.im htr
  nlinarith [this]

end FiniteEnergyPlane

open FiniteEnergyPlane

theorem solution (A : ℂ →L[ℝ] ℂ)
    (htr : 0 < LinearMap.trace ℝ ℂ (A : ℂ →ₗ[ℝ] ℂ)) (hdet : 0 < LinearMap.det (A : ℂ →ₗ[ℝ] ℂ)) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ w : ℂ, κ * ‖w‖ ^ 2 ≤
      LinearMap.det (A : ℂ →ₗ[ℝ] ℂ) * inner ℝ w (A w) + inner ℝ (A w) (A (A w)) :=
  exists_pos_mul_norm_sq_le_det_mul_inner_add_inner_aux A htr hdet
