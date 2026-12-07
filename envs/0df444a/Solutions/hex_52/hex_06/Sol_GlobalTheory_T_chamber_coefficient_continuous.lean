-- Prove2me | solution 1 for GlobalTheory.T.chamber_coefficient_continuous
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:16:07.604345+00:00
-- url     : https://prove2.me/submissions/eee9da02-9a2e-45fa-a646-51492a19c069

import Mathlib
import Definitions.hex_e2.hex_32.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ChamberCoefficientContinuous
import Definitions.hex_de.hex_56.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LabesseWaldspurger
import Definitions.hex_b8.hex_09.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ChamberCoefficientContinuousStatement
import Theorems.hex_14.hex_30.Thm_GlobalTheory_FamCont_continuous_cM_expFam_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.Chamber
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : FamilySmooth → ∀ (k : ℕ) (𝔞 : Submodule ℝ (A0 k)), IsLevi 𝔞 → ∀ Q ∈ parF 𝔞 ∅, ∀ (Z : Type) [TopologicalSpace Z] (X : Z → Finset (SV k) → A0 k), (∀ z, IsOrth 𝔞 (X z)) → (∀ P ∈ parP 𝔞 Q, Continuous fun z => X z P) → Continuous fun z => cM 𝔞 Q (expFam (X z)) 0 := by
  first | exact @GlobalTheory.FamCont.continuous_cM_expFam_zero | exact GlobalTheory.FamCont.continuous_cM_expFam_zero | (intros; apply GlobalTheory.FamCont.continuous_cM_expFam_zero <;> assumption)
end _root_.GlobalTheory.T
