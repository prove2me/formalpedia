-- Prove2me | solution 21 for AvramDividend.Classical.barrier_cstar_optimal
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:00:19.243495+00:00
-- url     : https://prove2.me/submissions/947a8870-0da9-4105-b0cd-0833a0a378b8

import Mathlib.Probability.Process.Filtration
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_7b.hex_b4.Thm_AvramDividend_Classical_cstar_lt_top
import Theorems.hex_cb.hex_5d.Thm_AvramDividend_Classical_admissible_cap_dividendValue_le_bounded_variation
import Theorems.hex_21.hex_52.Thm_AvramDividend_Classical_verification_C2_halfline
import Theorems.hex_48.hex_66.Thm_AvramDividend_Classical_avram_sweep16_ubv_vcstar_zero_reserve
import Theorems.hex_ff.hex_dd.Thm_AvramDividend_Classical_vcstar_unrestricted_verification_regularity
import Theorems.hex_d4.hex_2f.Thm_AvramDividend_Classical_vcstar_deriv_ge_one
import Theorems.hex_3e.hex_bf.Thm_AvramDividend_Classical_avram_sweep16_original_strategywise_cap_budget_to_both_values
import Theorems.hex_eb.hex_75.Thm_AvramDividend_Classical_avram_sweep16_root_optimality_of_original_verification_pair
import Theorems.hex_64.hex_7c.Thm_AvramDividend_Classical_avram_sweep16_zero_cstar_original_capped_optimality
import Theorems.hex_a6.hex_97.Thm_AvramDividend_Classical_vcstar_local_verification_regular_of_positive_cstar
import Theorems.hex_a8.hex_db.Thm_AvramDividend_Classical_avram_sweep17_vcstar_positive_cap_interior_HJB
import Theorems.hex_42.hex_72.Thm_AvramDividend_Classical_avram_sweep16_finite_cstar_local_cap_upper_yields_global_upper
import Theorems.hex_df.hex_b7.Thm_AvramDividend_Classical_avram_sweep19_vcstar_top_original_verification_hypotheses

open MeasureTheory Set AvramDividend.Classical
open scoped NNReal ENNReal
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (h_smooth : 0 < X.σ ∨ X.BoundedVariation ∨ ContDiffOn ℝ 2 (vcstar W) (Ioi 0)) :
    cstar W < ⊤ ∧
      (∀ x : ℝ, 0 ≤ x → IsAdmissibleLe X x (cstar W) (barrierStrategy X x (cstar W).toReal) ∧
        dividendValue X q x (barrierStrategy X x (cstar W).toReal) = ENNReal.ofReal (vcstar W x) ∧
        valueFunctionLe X q (cstar W) x = ENNReal.ofReal (vcstar W x)) ∧
      ((∀ x : ℝ, (cstar W).toReal < x → X.GeneratorIntegrable (vcstar W) x ∧
        X.generator (vcstar W) x - q * vcstar W x ≤ 0) →
        ∀ x : ℝ, 0 ≤ x → IsAdmissible X x (barrierStrategy X x (cstar W).toReal) ∧
          valueFunction X q x = ENNReal.ofReal (vcstar W x)) := by
  have hc : cstar W < ⊤ := cstar_lt_top X hX q hq W hW
  have hLocal
      (w : ℝ → ℝ) (C : ℝ≥0∞) (hC : 0 < C)
      (hw_cont : ContinuousOn w (Ici 0)) (hw0 : 0 ≤ w 0)
      (hw_neg : ∀ y < 0, w y = 0)
      (hw_smooth : (¬ X.BoundedVariation → ContDiffOn ℝ 2 w {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C}) ∧
        (X.BoundedVariation → ContDiffOn ℝ 1 w {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C}))
      (hw_hjb : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C → X.GeneratorIntegrable w y ∧
        max (X.generator w y - q * w y) (1 - deriv w y) = 0)
      (hUBV : ¬ X.BoundedVariation → w 0 = 0 ∧ ContDiffOn ℝ 2 w (Ioi 0) ∧
        ∀ y : ℝ, 0 < y → 1 ≤ deriv w y) :
      (∀ x : ℝ, 0 ≤ x → ENNReal.ofReal x ≤ C → valueFunctionLe X q C x ≤ ENNReal.ofReal (w x)) ∧
      (C = ⊤ → ∀ x : ℝ, 0 ≤ x → valueFunction X q x ≤ ENNReal.ofReal (w x)) := by
    apply avram_sweep16_original_strategywise_cap_budget_to_both_values X q w C
    intro x hx hxc D hD
    by_cases hBV : X.BoundedVariation
    · exact admissible_cap_dividendValue_le_bounded_variation X hX hBV q hq w C hC
        hw_cont hw0 hw_neg (hw_smooth.2 hBV) hw_hjb x hx hxc D hD
    · obtain ⟨h00, hC2, hgrad⟩ := hUBV hBV
      exact verification_C2_halfline X q hq w C hC hw_cont h00 hw_neg hC2 hgrad
        (fun y hy hyC => (max_le_iff.mp (hw_hjb y hy hyC).2.le).1) x hx hxc D hD
  have hUBVv : ¬ X.BoundedVariation → vcstar W 0 = 0 ∧ ContDiffOn ℝ 2 (vcstar W) (Ioi 0) ∧
      ∀ y : ℝ, 0 < y → 1 ≤ deriv (vcstar W) y := by
    intro hBV
    refine ⟨avram_sweep16_ubv_vcstar_zero_reserve X hBV q hq W hW,
      (vcstar_unrestricted_verification_regularity X hX q hq W hW hc h_smooth).2.2.2.1 hBV,
      fun y hy => (vcstar_deriv_ge_one X hX q hq W hW y hy).2⟩
  have hUpper :
      (∀ x : ℝ, 0 ≤ x → valueFunctionLe X q (cstar W) x ≤ ENNReal.ofReal (vcstar W x)) ∧
      ((∀ y : ℝ, (cstar W).toReal < y → X.GeneratorIntegrable (vcstar W) y ∧
        X.generator (vcstar W) y - q * vcstar W y ≤ 0) →
        ∀ x : ℝ, 0 ≤ x → valueFunction X q x ≤ ENNReal.ofReal (vcstar W x)) := by
    constructor
    · by_cases hzero : cstar W = 0
      · intro x hx
        exact le_of_eq
          (avram_sweep16_zero_cstar_original_capped_optimality
            X hX q hq W hW hzero x hx)
      · have hcpos : (0 : ℝ≥0∞) < cstar W :=
          lt_of_le_of_ne bot_le (Ne.symm hzero)
        obtain ⟨hcont, hnonneg, hneg, hsmooth⟩ :=
          vcstar_local_verification_regular_of_positive_cstar
            X hX q hq W hW hc hcpos h_smooth
        have hhjb := avram_sweep17_vcstar_positive_cap_interior_HJB
          X hX q hq W hW hc hcpos h_smooth
        have hlocal := (hLocal (vcstar W) (cstar W)
          hcpos hcont hnonneg hneg hsmooth hhjb hUBVv).1
        exact avram_sweep16_finite_cstar_local_cap_upper_yields_global_upper
          X hX q hq W hW hc h_smooth hlocal
    · intro hgen
      obtain ⟨hcont, hnonneg, hneg, hsmooth, hhjb⟩ :=
        avram_sweep19_vcstar_top_original_verification_hypotheses
          X hX q hq W hW hc h_smooth hgen
      have htop : (0 : ℝ≥0∞) < ⊤ := by simp
      exact (hLocal
        (vcstar W) ⊤ htop hcont hnonneg hneg hsmooth hhjb hUBVv).2 rfl
  exact avram_sweep16_root_optimality_of_original_verification_pair X hX q hq W hW hUpper

