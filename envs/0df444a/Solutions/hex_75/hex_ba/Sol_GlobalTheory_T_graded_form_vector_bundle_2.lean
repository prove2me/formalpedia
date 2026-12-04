-- Prove2me | solution 2 for GlobalTheory.T.graded_form_vector_bundle
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-03T23:47:00.849599+00:00
-- url     : https://prove2.me/submissions/33808151-5d99-4c53-9ff3-1f500fed79b4

import Mathlib
import Definitions.hex_11.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedFormVectorBundle
import Definitions.hex_01.hex_2f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GlobalSerreRelations_GlobSerreSt
import Definitions.hex_d0.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StCocycle
import Definitions.hex_9d.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsChartFromCoordinatesStatement
import Definitions.hex_58.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartIsGoodStatement
import Definitions.hex_c5.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartDividedPowersGradedConstantStatement
import Definitions.hex_3c.hex_37.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoordinatesRestrictAffineOpenStatement
import Definitions.hex_3e.hex_66.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedFormVectorBundleStatement
import Theorems.hex_b4.hex_e8.Thm_GlobalTheory_T_graded_form_cocycle
import Theorems.hex_15.hex_72.Thm_GlobalTheory_CompanionTheory_GrVB_main
import Theorems.hex_fc.hex_37.Thm_GlobalTheory_CompanionTheory_GrForm_stAdd
import Theorems.hex_de.hex_33.Thm_GlobalTheory_CompanionTheory_GrForm_exists_of_cocycle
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
theorem _root_.solution : GlobalTheory.CompanionTheory.GrForm.StExists → GlobalTheory.CompanionTheory.GrForm.StAdd → GlobalTheory.CompanionTheory.GrForm.StSmul → GlobalTheory.CompanionTheory.GrForm.StRes → GlobalTheory.CompanionTheory.GrForm.StAct → GlobalTheory.CompanionTheory.GrForm.StLoc → GlobalTheory.CompanionTheory.GrForm.StVB := by
  first
  | exact (fun hh1 => (fun hh2 => (fun hh3 => (fun hh4 => (fun hh5 => (fun hh6 => ((((((GlobalTheory.CompanionTheory.GrVB.main (GlobalTheory.CompanionTheory.GrForm.exists_of_cocycle GlobalTheory.T.graded_form_cocycle)) GlobalTheory.CompanionTheory.GrForm.stAdd) hh3) hh4) hh5) hh6)))))))
  | (intros; exact (fun hh1 => (fun hh2 => (fun hh3 => (fun hh4 => (fun hh5 => (fun hh6 => ((((((GlobalTheory.CompanionTheory.GrVB.main (GlobalTheory.CompanionTheory.GrForm.exists_of_cocycle GlobalTheory.T.graded_form_cocycle)) GlobalTheory.CompanionTheory.GrForm.stAdd) hh3) hh4) hh5) hh6))))))))
  | (apply GlobalTheory.CompanionTheory.GrForm.exists_of_cocycle <;> first | assumption | infer_instance)
