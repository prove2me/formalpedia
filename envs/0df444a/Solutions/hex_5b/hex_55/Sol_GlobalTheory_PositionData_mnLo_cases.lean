-- Prove2me | solution 1 for GlobalTheory.PositionData.mnLo_cases
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T22:43:10.487571+00:00
-- url     : https://prove2.me/submissions/de64aa3f-a472-441b-8c7e-3a47f6ce89bd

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
theorem _root_.solution (Fl : Finset ℤ) : mnLo Fl = 0 ∨ mnLo Fl ∈ Fl :=
  Finset.mem_insert.mp (Finset.min'_mem _ _)
end GlobalTheory.PositionData
