-- Prove2me | solution 1 for P2M_GlobalTheory_PositionData_mnLo_le_zero__529ddbe9a898
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T04:42:09.110051+00:00
-- url     : https://prove2.me/submissions/a883baa6-8c2d-4cc6-8667-22eae1eddcd6

import Mathlib
import Definitions.hex_33.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_TableLineDegreeTwo
import Definitions.hex_39.hex_79.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemIntPts
import Definitions.hex_7f.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JumpPositionConditionsAtLetter

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open GlobalTheory GlobalTheory.PositionData
namespace GlobalTheory.PositionData
theorem _root_.solution (Fl : Finset ℤ) : mnLo Fl ≤ 0 :=
  Finset.min'_le _ _ (Finset.mem_insert_self _ _)
end GlobalTheory.PositionData
