-- Prove2me | solution 1 for GlobalTheory.T.meanL_tsum_ofReal_eq_ofReal_re_meanC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T07:17:51.47364+00:00
-- url     : https://prove2.me/submissions/c9ef479c-0d74-496e-b21e-3ce494b16501

import Mathlib
import Definitions.hex_8a.hex_18.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeanLEqOfRealMeanCRe
import Mathlib
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_e6.hex_32.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeanLEqOfRealMeanCReStatement
import Theorems.hex_39.hex_18.Thm_GlobalTheory_meanL_eq_ofReal_meanC_re


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped TensorProduct ENNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (G : Type) [MeasurableSpace G] (μ : Measure G) (𝓕 : Set G) (ι : Type) [Countable ι] (f : ι → G → ℝ), (∀ i, Measurable (f i)) → (∀ i h, 0 ≤ f i h) → μ 𝓕 < ⊤ → ∫⁻ h in 𝓕, ∑' i, ‖((f i h : ℝ) : ℂ)‖ₑ ∂μ < ⊤ → meanL μ 𝓕 (fun h => ∑' i, ENNReal.ofReal (f i h)) = ENNReal.ofReal (meanC μ 𝓕 (fun h => ∑' i, ((f i h : ℝ) : ℂ))).re := by
  first | exact @GlobalTheory.meanL_eq_ofReal_meanC_re | exact GlobalTheory.meanL_eq_ofReal_meanC_re | (intros; apply GlobalTheory.meanL_eq_ofReal_meanC_re <;> assumption)
end _root_.GlobalTheory.T
