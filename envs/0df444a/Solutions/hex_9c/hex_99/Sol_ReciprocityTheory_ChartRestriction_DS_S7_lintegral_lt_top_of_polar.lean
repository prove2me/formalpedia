-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.S7.lintegral_lt_top_of_polar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T18:02:21.969751+00:00
-- url     : https://prove2.me/submissions/0710b143-31c3-413f-be55-b55192beb656

import Definitions.hex_1a.hex_7c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_HaarPolar
import Definitions.hex_68.hex_c6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_PhiDecayCore
import Definitions.hex_fb.hex_9e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_IntegrableOfDecayVG
import Definitions.hex_97.hex_15.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_ExpInPPosDef
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Definitions.hex_5b.hex_a5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_IntegrA
import Theorems.hex_43.hex_e2.Thm_ReciprocityTheory_ChartRestriction_DS_S7_pOfB_inP
import Theorems.hex_98.hex_b6.Thm_ReciprocityTheory_ChartRestriction_DS_S7_norm_le_sqrt_hs_pOfB
import Theorems.hex_7e.hex_26.Thm_ReciprocityTheory_ChartRestriction_DS_S7_lintegral_exp_neg_norm_lt_top
import Theorems.hex_46.hex_b6.Thm_ReciprocityTheory_ChartRestriction_DS_S7_compactSpace_KG
import Theorems.hex_a1.hex_c7.Thm_ReciprocityTheory_ChartRestriction_DS_S7_haar_polar_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory Matrix
open scoped ComplexOrder ContDiff ENNReal
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {ε : Fin n → Bool}
namespace ReciprocityTheory.ChartRestriction.DS.S7
theorem _root_.solution (hq : 1 ≤ q0 ε) (ν : Measure (UJ ε)) [ν.IsHaarMeasure]
    (F : UJ ε → ℝ≥0∞) (hF : Measurable F) {M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 < δ)
    (hb : ∀ (k : KG ε) (X : Matrix (Fin n) (Fin n) ℂ), inP ε X →
      F (toUJ ε (toMK k * NormedSpace.exp X)) ≤
        ENNReal.ofReal (M * Real.exp (-(δ + n * Real.sqrt (2 * q0 ε)) * Real.sqrt (hs X)))) :
    ∫⁻ g, F g ∂ν < ⊤ := by
  obtain ⟨C, hC, hpol⟩ := haar_polar_le ε hq ν
  have := compactSpace_KG ε
  have hK : muK ε Set.univ ≠ ⊤ := (isCompact_univ.measure_lt_top).ne
  set c := Real.sqrt (2 * q0 ε) with hcdef
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  have hpt : ∀ B : Pt ε → Qt ε → ℂ,
      (∫⁻ k, F (toUJ ε (toMK k * NormedSpace.exp (pOfB ε B))) ∂(muK ε)) *
        ENNReal.ofReal (Real.exp (n * c * Real.sqrt (hs (pOfB ε B)))) ≤
      muK ε Set.univ * ENNReal.ofReal (M * Real.exp (-δ * ‖B‖)) := by
    intro B
    set r := Real.sqrt (hs (pOfB ε B)) with hrdef
    have hr : ‖B‖ ≤ r := norm_le_sqrt_hs_pOfB B
    have h0 : 0 ≤ M * Real.exp (-(δ + n * c) * r) := by positivity
    calc (∫⁻ k, F (toUJ ε (toMK k * NormedSpace.exp (pOfB ε B))) ∂(muK ε)) *
          ENNReal.ofReal (Real.exp (n * c * r))
        ≤ (∫⁻ _k, ENNReal.ofReal (M * Real.exp (-(δ + n * c) * r)) ∂(muK ε)) *
          ENNReal.ofReal (Real.exp (n * c * r)) := by
          gcongr with k
          exact hb k _ (pOfB_inP ε B)
      _ = muK ε Set.univ * ENNReal.ofReal (M * Real.exp (-(δ + n * c) * r) * Real.exp (n * c * r)) := by
          rw [lintegral_const, ENNReal.ofReal_mul h0, mul_comm (ENNReal.ofReal _) (muK ε _), mul_assoc]
      _ ≤ muK ε Set.univ * ENNReal.ofReal (M * Real.exp (-δ * ‖B‖)) := by
          refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _
          rw [mul_assoc, ← Real.exp_add]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hM
          nlinarith
  have h1 : ∀ _ : Pt ε, (volume : Measure (Qt ε → ℂ)).IsAddHaarMeasure := fun _ => inferInstance
  have h2 : ∀ _ : Pt ε, SigmaFinite (volume : Measure (Qt ε → ℂ)) := fun _ => inferInstance
  have h3 : (volume : Measure (Pt ε → Qt ε → ℂ)).IsAddHaarMeasure := inferInstance
  calc ∫⁻ g, F g ∂ν
      ≤ C * ∫⁻ B : Pt ε → Qt ε → ℂ,
          (∫⁻ k, F (toUJ ε (toMK k * NormedSpace.exp (pOfB ε B))) ∂(muK ε)) *
            ENNReal.ofReal (Real.exp (n * c * Real.sqrt (hs (pOfB ε B)))) := hpol F hF
    _ ≤ C * ∫⁻ B : Pt ε → Qt ε → ℂ, muK ε Set.univ * ENNReal.ofReal (M * Real.exp (-δ * ‖B‖)) := by
        exact mul_le_mul_right (lintegral_mono fun B => hpt B) _
    _ = C * (muK ε Set.univ * (ENNReal.ofReal M *
          ∫⁻ B : Pt ε → Qt ε → ℂ, ENNReal.ofReal (Real.exp (-δ * ‖B‖)))) := by
        rw [lintegral_const_mul' _ _ hK]
        simp_rw [ENNReal.ofReal_mul hM]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ < ⊤ := ENNReal.mul_lt_top hC.lt_top (ENNReal.mul_lt_top hK.lt_top
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lintegral_exp_neg_norm_lt_top _ hδ)))
end ReciprocityTheory.ChartRestriction.DS.S7
