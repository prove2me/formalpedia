-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.gaussianScaleHasRightSecantAllDiscountsV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T10:52:06.019346+00:00
-- url     : https://prove2.me/submissions/650c225c-7461-48c3-91d9-97db72494165

import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Theorems.hex_c1.hex_b8.Thm_AvramDividend_Classical_chat04_scale_zero_origin_of_unbounded_variation
import Theorems.hex_7b.hex_9f.Thm_AvramDividend_Classical_unbounded_scale_zero_origin_zero_discount
import Theorems.hex_f8.hex_d6.Thm_AvramDividend_Classical_unbounded_scale_discount_secant_convolution
import Theorems.hex_b3.hex_b0.Thm_AvramDividend_Classical_avram_wave4_01_unbounded_variation_C1_without_standing
import Theorems.hex_62.hex_49.Thm_AvramDividend_Classical_scaleFunction_derivRightLimit_at_zero_eq_two_over_sigma
import Theorems.hex_7b.hex_88.Thm_Kyprianou_Ch08_StageB_extendedRightSecantOfDerivativeLimitV1
import Theorems.hex_12.hex_28.Thm_Kyprianou_Ch08_StageB_zeroDiscountRightSecantFromVolterraV1

open MeasureTheory Filter Set Topology AvramDividend.Classical
open scoped NNReal ENNReal

/-- The Gaussian scale slope in secant form, without the Avram Standing hypothesis. -/
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ}
    (A : SpectrallyNegativeLevy P F) (hσ : 0 < A.σ)
    (W : ℝ → ℝ → ℝ)
    (hW : ∀ q : ℝ, 0 ≤ q → IsScaleFunction A q (W q))
    (q : ℝ) (hq : 0 ≤ q) :
    Tendsto (fun x : ℝ => (((W q x - W q 0) / x : ℝ) : EReal))
      (𝓝[>] (0 : ℝ)) (𝓝 (((2 / A.σ ^ 2 : ℝ) : EReal))) := by
  have hnbv : ¬ A.BoundedVariation := fun h => hσ.ne' h.1
  have hp (r : ℝ) (hr : 0 < r) :
      Tendsto (fun x : ℝ => (((W r x - W r 0) / x : ℝ) : EReal))
        (𝓝[>] (0 : ℝ)) (𝓝 (((2 / A.σ ^ 2 : ℝ) : EReal))) := by
    have hw := hW r hr.le
    have hd := (avram_wave4_01_unbounded_variation_C1_without_standing A r hr
      (W r) hw hnbv).differentiableOn_one
    have h0 := chat04_scale_zero_origin_of_unbounded_variation A hnbv r hr (W r) hw
    have hl := scaleFunction_derivRightLimit_at_zero_eq_two_over_sigma A r hr
      (W r) hw hσ h0 (fun x hx => (hd.differentiableAt (Ioi_mem_nhds hx)).hasDerivAt)
    exact Kyprianou.Ch08.StageB.extendedRightSecantOfDerivativeLimitV1
      (W r) _ hw.2.2.1 hd ((continuous_coe_real_ereal.tendsto _).comp hl)
  rcases hq.eq_or_lt with hq | hq
  · subst q
    have hf := hW 0 le_rfl
    have hg := hW 1 zero_le_one
    have hf0 := unbounded_scale_zero_origin_zero_discount A (W 0) hf hnbv
    have hg0 := chat04_scale_zero_origin_of_unbounded_variation A hnbv 1 zero_lt_one (W 1) hg
    have hv (x : ℝ) (hx : 0 < x) :
        W 1 x = W 0 x + 1 * ∫ s in Ioc 0 x, W 0 s * W 1 (x - s) := by
      have h := unbounded_scale_discount_secant_convolution A hnbv 0 1 le_rfl
        zero_le_one zero_lt_one (W 0) (W 1) hf hg x hx
      simp only [sub_zero, div_one] at h
      simpa only [one_mul, add_comm] using (sub_eq_iff_eq_add.mp h)
    have h := Kyprianou.Ch08.StageB.zeroDiscountRightSecantFromVolterraV1
      (W 0) (W 1) 1 _ hf.2.2.1 hg.2.2.1 hf.2.2.2.1 hg.2.2.2.1
      (hf.2.1 0 le_rfl) (hg.2.1 0 le_rfl) (hg0.trans hf0.symm) hv (hp 1 zero_lt_one)
    simpa [hf0, hg0] using h
  · exact hp q hq
