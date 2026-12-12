-- Prove2me | solution 1 for ExPostPrivacy.renyi_gaussian_shift
-- status  : ACCEPTED   (prove)
-- author  : @madhavs
-- created : 2026-12-12T05:09:26.197198+00:00
-- url     : https://prove2.me/submissions/73029cd6-61f1-45ba-a723-ca0b8592225f

import Definitions.hex_b8.hex_21.Def_ExPostPrivacy_Accounting

open MeasureTheory ProbabilityTheory ZCDPtoGDP.Sharp
open scoped ProbabilityTheory ENNReal NNReal

private theorem split_powers {p q r : ℝ≥0∞} (hr : r ≠ ⊤)
    {a : ℝ} (ha : 0 < a) :
    (p * r)^a * (q * r)^(1-a) = r * (p^a * q^(1-a)) := by
  by_cases hz : r = 0
  · simp [hz,ENNReal.zero_rpow_of_pos ha]
  rw [ENNReal.mul_rpow_of_nonneg _ _ ha.le, ENNReal.mul_rpow_eq_ite,if_neg (by simp [hz,hr]),
    mul_mul_mul_comm, ← ENNReal.rpow_add _ _ hz hr, show a+(1-a) = 1 by ring,
    ENNReal.rpow_one,mul_comm]

private theorem change_base {Ω : Type} [MeasurableSpace Ω] {P Q μ : Measure Ω}
    [IsFiniteMeasure P] [IsFiniteMeasure Q] [SigmaFinite μ]
    (hP : P ≪ μ) (hQ : Q ≪ μ) {a : ℝ} (ha : 0 < a) :
    (∫⁻ z, (P.rnDeriv (P+Q) z)^a * (Q.rnDeriv (P+Q) z)^(1-a) ∂(P+Q)) =
    (∫⁻ z, (P.rnDeriv μ z)^a * (Q.rnDeriv μ z)^(1-a) ∂μ) := by
  have hp : P ≪ P + Q := Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)
  have hq : Q ≪ P + Q := Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)
  have hd : Measurable (fun z => (P.rnDeriv (P+Q) z)^a * (Q.rnDeriv (P+Q) z)^(1-a)) :=
    ((Measure.measurable_rnDeriv P (P+Q)).pow_const a).mul
    ((Measure.measurable_rnDeriv Q (P+Q)).pow_const (1-a))
  rw [← lintegral_rnDeriv_mul (hP.add_left hQ) hd.aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [Measure.rnDeriv_mul_rnDeriv (κ := μ) hp,Measure.rnDeriv_mul_rnDeriv (κ := μ) hq,
    Measure.rnDeriv_ne_top (P+Q) μ] with z hz hz' hr
  simp only [Pi.mul_apply] at hz hz'
  rw [← hz,← hz']
  exact (split_powers hr ha).symm

private theorem pdf_product (x y z : ℝ) {v : ℝ≥0} (hv : 0 < v) {a : ℝ} (ha : 0 < a) :
    gaussianPDF x v z ^ a * gaussianPDF y v z ^ (1-a) =
      ENNReal.ofReal (Real.exp ((a-1)*(a*(x-y)^2/(2*v)))) *
        gaussianPDF (a*x + (1-a)*y) v z := by
  let c := (Real.sqrt (2 * Real.pi * v))⁻¹
  let e := fun m : ℝ => -(z-m)^2 / (2*v)
  have hc : 0 < c := by unfold c; positivity
  have he (m : ℝ) : gaussianPDF m v z =
      ENNReal.ofReal (Real.exp (e m)) * ENNReal.ofReal c := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]
    rfl
  have heq : e x * a + e y * (1-a) =
      (a-1)*(a*(x-y)^2/(2*v)) + e (a*x+(1-a)*y) := by
    unfold e
    ring
  rw [he,he,he,split_powers ENNReal.ofReal_ne_top ha,ENNReal.ofReal_rpow_of_pos (Real.exp_pos _),
    ENNReal.ofReal_rpow_of_pos (Real.exp_pos _),← Real.exp_mul,← Real.exp_mul,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, heq,Real.exp_add,
    ENNReal.ofReal_mul (Real.exp_pos _).le]
  ac_rfl

theorem solution (a x y v : ℝ) (ha : 1 < a) (hv : 0 < v) :
    renyiDiv a (gaussianReal x v.toNNReal) (gaussianReal y v.toNNReal) =
      ((a * (x-y)^2 / (2*v) : ℝ) : EReal) := by
  have hv' := Real.toNNReal_pos.mpr hv
  have ha' := zero_lt_one.trans ha
  have h : (∫⁻ z, (gaussianReal x v.toNNReal).rnDeriv volume z ^ a *
        (gaussianReal y v.toNNReal).rnDeriv volume z ^ (1-a)) =
      ENNReal.ofReal (Real.exp ((a-1)*(a*(x-y)^2/(2*v)))) := by
    have he : (fun z => (gaussianReal x v.toNNReal).rnDeriv volume z ^ a *
          (gaussianReal y v.toNNReal).rnDeriv volume z ^ (1-a)) =ᵐ[volume]
        (fun z => ENNReal.ofReal (Real.exp ((a-1)*(a*(x-y)^2/(2*v)))) *
          gaussianPDF (a*x+(1-a)*y) v.toNNReal z) := by
      filter_upwards [rnDeriv_gaussianReal x v.toNNReal,rnDeriv_gaussianReal y v.toNNReal]
        with z hx hy
      rw [hx,hy,pdf_product x y z hv' ha',Real.coe_toNNReal _ hv.le]
    rw [lintegral_congr_ae he,lintegral_const_mul _ (measurable_gaussianPDF _ _),
      lintegral_gaussianPDF_eq_one _ hv'.ne',mul_one]
  rw [renyiDiv,change_base (gaussianReal_absolutelyContinuous _ hv'.ne')
    (gaussianReal_absolutelyContinuous _ hv'.ne') ha', h,
    ENNReal.log_ofReal_of_pos (Real.exp_pos _),Real.log_exp,← EReal.coe_mul,
    inv_mul_cancel_left₀ (sub_pos.mpr ha).ne']
