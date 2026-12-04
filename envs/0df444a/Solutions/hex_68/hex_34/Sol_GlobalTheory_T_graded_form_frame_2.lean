-- Prove2me | solution 2 for GlobalTheory.T.graded_form_frame
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-03T23:40:46.518296+00:00
-- url     : https://prove2.me/submissions/032a538d-c387-438e-a2f9-e245df65790c

import Mathlib
import Definitions.hex_e5.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedFormFrame
import Definitions.hex_01.hex_2f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GlobalSerreRelations_GlobSerreSt
import Definitions.hex_d0.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StCocycle
import Definitions.hex_9d.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsChartFromCoordinatesStatement
import Definitions.hex_58.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartIsGoodStatement
import Definitions.hex_c5.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartDividedPowersGradedConstantStatement
import Definitions.hex_3c.hex_37.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoordinatesRestrictAffineOpenStatement
import Definitions.hex_65.hex_18.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedFormFrameStatement
import Theorems.hex_cd.hex_31.Thm_GlobalTheory_CompanionTheory_GrForm_stFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
set_option maxHeartbeats 1000000
theorem _root_.solution : GlobalTheory.CompanionTheory.GrForm.StFrame := by
  first
  | exact GlobalTheory.CompanionTheory.GrForm.stFrame
  | (intros; exact GlobalTheory.CompanionTheory.GrForm.stFrame)
  | (apply GlobalTheory.CompanionTheory.GrForm.stFrame <;> first | assumption | infer_instance)
