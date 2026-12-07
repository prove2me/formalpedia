-- Prove2me | solution 2 for GlobalTheory.T.local_matrix_integral
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:44:35.180912+00:00
-- url     : https://prove2.me/submissions/0608bd1c-494d-4221-a56f-187b82f27a54

import Mathlib
import Definitions.hex_6b.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalMatrixIntegral
import Definitions.hex_c6.hex_1c.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnramifiedWhittaker_BasisSet
import Definitions.hex_cc.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalMatrixIntegralStatement
import Theorems.hex_39.hex_29.Thm_GlobalTheory_CompanionTheory_Gunr_locMat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
theorem _root_.solution : PositivityTheory.SiegelWeilFormula.Gunr.LocMat := by
  first
  | exact GlobalTheory.CompanionTheory.Gunr.locMat
  | (intros; exact GlobalTheory.CompanionTheory.Gunr.locMat)
  | (apply GlobalTheory.CompanionTheory.Gunr.locMat <;> first | assumption | infer_instance)
