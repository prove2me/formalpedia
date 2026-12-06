-- Prove2me | solution 1 for GlobalTheory.T.stabiliser_self_dual_lattice_level_index_formula
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:33:06.736906+00:00
-- url     : https://prove2.me/submissions/0f641322-0434-4b99-b0ee-6eed4249ae9e

import Mathlib
import Definitions.hex_61.hex_35.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StabiliserSelfDualLatticeLevelIndexFormula
import Definitions.hex_5e.hex_85.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SelfDualLatticeIndex
import Definitions.hex_3a.hex_94.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StabiliserSelfDualLatticeLevelIndexFormulaStatement
import Theorems.hex_d2.hex_ce.Thm_GlobalTheory_LevelIndex_selfDualLatticeIndex_stabiliserLevelIndexFormula
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
theorem solution : GlobalTheory.IndefiniteRowSideFullHecke.SelfDualLatticeIndex.StabiliserLevelIndexFormula := by
  first | exact @GlobalTheory.LevelIndex.selfDualLatticeIndex_stabiliserLevelIndexFormula | exact GlobalTheory.LevelIndex.selfDualLatticeIndex_stabiliserLevelIndexFormula | (intros; apply GlobalTheory.LevelIndex.selfDualLatticeIndex_stabiliserLevelIndexFormula <;> assumption)
