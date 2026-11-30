-- Prove2me | solution 1 for GlobalTheory.T.selfDualLattice_over_columnBaseLattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:31:34.241141+00:00
-- url     : https://prove2.me/submissions/a2265e54-00a7-48f6-bff7-6feb3fcf2082

import Mathlib
import Definitions.hex_57.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SelfDualLatticeOverColumnBaseLattice
import Definitions.hex_6b.hex_ab.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SplittingProjection
import Definitions.hex_4a.hex_98.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SelfDualLatticeOverColumnBaseLatticeStatement
import Theorems.hex_b2.hex_b6.Thm_GlobalTheory_OverObj_selfDualOverBase


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.IndefiniteRowSideFullHecke.SplittingProjection.SelfDualOverBase := by
  first | exact @GlobalTheory.OverObj.selfDualOverBase | exact GlobalTheory.OverObj.selfDualOverBase | (intros; apply GlobalTheory.OverObj.selfDualOverBase <;> assumption)
end _root_.GlobalTheory.T
