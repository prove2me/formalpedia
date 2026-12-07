-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.SecJC.continuous_det
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:40:06.795481+00:00
-- url     : https://prove2.me/submissions/e8838f8d-2090-41f9-835d-d5660d7382fd

import Mathlib
import Definitions.hex_00.hex_c1.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_SmoothMajorants_Bounds
import Definitions.hex_71.hex_35.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsRightTranslate
import Definitions.hex_9a.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_VolumeSingularMatricesZero
import Definitions.hex_a4.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondIntegrandOfBound
import Theorems.hex_ef.hex_6f.Thm_GroundTheory_Automorphic_AdelicGLn_continuous_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open Ad3.K Ad3.K.LC Ad3.K.LC.B
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SecJC
theorem solution : Continuous (fun h : M22 => (Matrix.of h).det) := by 
  first | fun_prop | continuity | exact continuous_const | exact continuous_id | (refine continuous_pi fun _ => ?_; fun_prop)
