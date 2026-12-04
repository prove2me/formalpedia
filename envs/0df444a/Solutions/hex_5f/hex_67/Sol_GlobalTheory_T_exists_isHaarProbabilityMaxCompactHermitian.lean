-- Prove2me | solution 1 for GlobalTheory.T.exists_isHaarProbabilityMaxCompactHermitian
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T15:03:53.590771+00:00
-- url     : https://prove2.me/submissions/c88adb00-c2a1-4d7a-8217-ff98b5ba679c

import Mathlib
import Definitions.hex_45.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIsHaarProbabilityMaxCompactHermitian
import Definitions.hex_93.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsCompactKH
import Definitions.hex_cf.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIsHaarProbabilityMaxCompactHermitianStatement
import Theorems.hex_b5.hex_8d.Thm_GlobalTheory_KFinAvg_exists_isHaarKH


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ k r : ℕ, ∃ μ : Measure (Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ), GlobalTheory.KFinAvg.IsHaarKH k r μ := by
  first | exact @GlobalTheory.KFinAvg.exists_isHaarKH | exact GlobalTheory.KFinAvg.exists_isHaarKH | (intros; apply GlobalTheory.KFinAvg.exists_isHaarKH <;> assumption)
end _root_.GlobalTheory.T
