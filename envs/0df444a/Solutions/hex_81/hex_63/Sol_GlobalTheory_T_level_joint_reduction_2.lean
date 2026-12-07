-- Prove2me | solution 2 for GlobalTheory.T.level_joint_reduction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:47:41.44395+00:00
-- url     : https://prove2.me/submissions/9b6bb89d-a4e4-4d8e-b165-afa86b06ee2c

import Mathlib
import Definitions.hex_66.hex_24.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelJointReduction
import Definitions.hex_a3.hex_d6.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnramifiedWhittaker_CProps
import Definitions.hex_16.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelJointReductionStatement
import Theorems.hex_c4.hex_e9.Thm_GlobalTheory_CompanionTheory_GunrJt_jtLev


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
theorem _root_.solution : PositivityTheory.SiegelWeilFormula.Gunr.JtLev := by
  first | exact @GlobalTheory.CompanionTheory.GunrJt.jtLev | exact GlobalTheory.CompanionTheory.GunrJt.jtLev | (intros; apply GlobalTheory.CompanionTheory.GunrJt.jtLev <;> assumption)
end _root_.GlobalTheory.T
