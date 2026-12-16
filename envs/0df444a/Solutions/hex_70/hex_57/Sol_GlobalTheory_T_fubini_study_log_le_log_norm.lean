-- Prove2me | solution 1 for GlobalTheory.T.fubini_study_log_le_log_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T14:23:17.664977+00:00
-- url     : https://prove2.me/submissions/d7f6906c-3b68-4347-b69a-d09c7b72055a

import Mathlib
import Definitions.hex_9b.hex_62.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FubiniStudyLogLeLogNorm
import Definitions.hex_3c.hex_68.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IsScaleStable
import Definitions.hex_7b.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FubiniStudyLogLeLogNormStatement
import Theorems.hex_37.hex_b0.Thm_GlobalTheory_CompanionTheory_Ar_Short_Crofton_fsLog_pointOf_le_log_norm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory.Heights₂.Heights MeasureTheory MvPolynomial Matrix GlobalTheory.CompanionTheory.Ar.Short.Crofton
open scoped ENNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (n : ℕ) (h : HermNorm n) (u : Fin n → ℂ) (y : EuclideanSpace ℂ (Fin n)), y ≠ 0 →
  ∑ j, u j * h.pointOf y j ≠ 0 → fsLog h u (h.pointOf y) ≤ Real.log (h.norm u) := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Short.Crofton.fsLog_pointOf_le_log_norm | exact GlobalTheory.CompanionTheory.Ar.Short.Crofton.fsLog_pointOf_le_log_norm | (intros; apply GlobalTheory.CompanionTheory.Ar.Short.Crofton.fsLog_pointOf_le_log_norm <;> assumption)
end _root_.GlobalTheory.T
