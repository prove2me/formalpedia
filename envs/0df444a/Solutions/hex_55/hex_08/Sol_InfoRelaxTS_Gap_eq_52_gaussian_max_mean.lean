-- Prove2me | solution 1 for InfoRelaxTS.Gap.eq_52_gaussian_max_mean
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T16:02:53.20883+00:00
-- url     : https://prove2.me/submissions/28ccc38e-3a43-4585-8366-5da4ca0c8a32

import Mathlib

open MeasureTheory ProbabilityTheory Real Set Filter Topology
namespace InfoRelaxTS.Gap

/-- The standard normal density in the form `K * exp (-(1/2) z^2)`. -/
lemma phi_eq : gaussianPDFReal 0 1 = fun z => (√(2 * π))⁻¹ * exp (-(1/2) * z ^ 2) := by
  funext z
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  congr 2; ring

/-- `∫_{-∞}^c z φ(z) dz = -φ(c)`. -/
lemma integral_Iic_mul_phi (c : ℝ) :
    ∫ z in Iic c, z * gaussianPDFReal 0 1 z = -gaussianPDFReal 0 1 c := by
  rw [phi_eq]
  set K := (√(2 * π))⁻¹
  have hint : Integrable (fun z : ℝ => z * (K * exp (-(1/2) * z ^ 2))) := by
    have := (integrable_mul_exp_neg_mul_sq (b := 1/2) (by norm_num)).const_mul K
    refine this.congr (ae_of_all _ fun z => ?_)
    simp only; ring
  have hderiv : ∀ z : ℝ, HasDerivAt (fun z => -(K * exp (-(1/2) * z ^ 2)))
      (z * (K * exp (-(1/2) * z ^ 2))) z := by
    intro z
    have h := (((hasDerivAt_pow 2 z).const_mul (-(1/2) : ℝ)).exp.const_mul K).neg
    refine h.congr_deriv ?_
    push_cast; ring
  have htend : Tendsto (fun z : ℝ => -(K * exp (-(1/2) * z ^ 2))) atBot (𝓝 0) := by
    have h1 : Tendsto (fun z : ℝ => z ^ 2) atBot atTop := by
      have := (tendsto_pow_atTop (α := ℝ) (two_ne_zero)).comp (tendsto_neg_atBot_atTop (G := ℝ))
      refine this.congr fun z => ?_
      simp
    have h2 : Tendsto (fun z : ℝ => -(1/2) * z ^ 2) atBot atBot :=
      h1.const_mul_atTop_of_neg (by norm_num)
    have h3 := (tendsto_exp_atBot.comp h2).const_mul K
    simpa using h3.neg
  have := integral_Iic_of_hasDerivAt_of_tendsto (f := fun z => -(K * exp (-(1/2) * z ^ 2)))
    (f' := fun z => z * (K * exp (-(1/2) * z ^ 2))) (a := c) (m := 0)
    (hderiv c).continuousAt.continuousWithinAt (fun z _ => hderiv z) hint.integrableOn htend
  rw [this]; ring

/-- `E[(c - Z)^+] = c Φ(c) + φ(c)` for `Z ∼ N(0,1)`. -/
lemma std_normal_pos_part (c : ℝ) :
    ∫ z, max (c - z) 0 ∂gaussianReal 0 1 =
      c * cdf (gaussianReal 0 1) c + gaussianPDFReal 0 1 c := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [smul_eq_mul]
  have hind : (fun z => gaussianPDFReal 0 1 z * max (c - z) 0) =
      (Iic c).indicator (fun z => c * gaussianPDFReal 0 1 z - z * gaussianPDFReal 0 1 z) := by
    funext z
    by_cases hz : z ≤ c
    · rw [indicator_of_mem (by simpa using hz), max_eq_left (by linarith)]; ring
    · rw [indicator_of_notMem (by simpa using hz), max_eq_right (by linarith), mul_zero]
  rw [hind, integral_indicator measurableSet_Iic]
  have hphi : Integrable (gaussianPDFReal 0 1) := integrable_gaussianPDFReal 0 1
  have hzphi : Integrable (fun z => z * gaussianPDFReal 0 1 z) := by
    rw [phi_eq]
    have := (integrable_mul_exp_neg_mul_sq (b := 1/2) (by norm_num)).const_mul (√(2 * π))⁻¹
    refine this.congr (ae_of_all _ fun z => ?_)
    simp only; ring
  rw [integral_sub ((hphi.const_mul c).integrableOn) hzphi.integrableOn, integral_const_mul,
    integral_Iic_mul_phi]
  have hcdf : cdf (gaussianReal 0 1) c = ∫ z in Iic c, gaussianPDFReal 0 1 z := by
    rw [cdf_eq_real, measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero,
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Iic
        fun z _ => gaussianPDFReal_nonneg 0 1 z)]
  rw [hcdf]; ring

end InfoRelaxTS.Gap

open MeasureTheory ProbabilityTheory Real Set Filter Topology InfoRelaxTS.Gap

/-- Paper eq. (52): for `µ ∼ N(m, ν²)` with `ν > 0`,
`E[max(µ, λ)] = m + (λ - m) Φ((λ-m)/ν) + ν φ((λ-m)/ν)`. -/
theorem solution (m lam ν : ℝ) (hν : 0 < ν) :
    ∫ x, max x lam ∂gaussianReal m (ν ^ 2).toNNReal =
      m + (lam - m) * cdf (gaussianReal 0 1) ((lam - m) / ν)
        + ν * gaussianPDFReal 0 1 ((lam - m) / ν) := by
  have hmap : gaussianReal m (ν ^ 2).toNNReal =
      (gaussianReal 0 1).map (fun z => m + ν * z) := by
    have e : (fun z : ℝ => m + ν * z) = (m + ·) ∘ (ν * ·) := rfl
    rw [e, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
      gaussianReal_map_const_add]
    congr 1
    · ring
    · ext; simp [sq_nonneg]
  rw [hmap, integral_map (by fun_prop) (by fun_prop)]
  set c := (lam - m) / ν
  have hpt : ∀ z : ℝ, max (m + ν * z) lam = (m + ν * z) + ν * max (c - z) 0 := by
    intro z
    have hc : lam = m + ν * c := by simp only [c]; field_simp; ring
    rw [hc, mul_max_of_nonneg _ _ hν.le, mul_zero]
    rcases le_total z c with h | h
    · rw [max_eq_right (by nlinarith), max_eq_left (by nlinarith)]; ring
    · rw [max_eq_left (by nlinarith), max_eq_right (by nlinarith)]; ring
  simp_rw [hpt]
  have hid : Integrable (fun z : ℝ => z) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  have hlin : Integrable (fun z : ℝ => m + ν * z) (gaussianReal 0 1) :=
    (integrable_const m).add (hid.const_mul ν)
  have hpos : Integrable (fun z : ℝ => ν * max (c - z) 0) (gaussianReal 0 1) :=
    (((integrable_const c).sub hid).pos_part).const_mul ν
  rw [integral_add hlin hpos, integral_add (integrable_const m) (hid.const_mul ν),
    integral_const_mul, integral_const_mul, integral_const, std_normal_pos_part]
  have := integral_id_gaussianReal (μ := (0 : ℝ)) (v := 1)
  rw [this]
  simp only [probReal_univ, smul_eq_mul, one_mul, mul_zero, add_zero, c]
  field_simp
  ring

