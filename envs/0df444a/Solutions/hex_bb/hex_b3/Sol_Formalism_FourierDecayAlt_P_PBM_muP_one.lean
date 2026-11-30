-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBM.muP_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:33:08.82689+00:00
-- url     : https://prove2.me/submissions/30ddffa6-a56d-434f-bd7a-72530334e010

import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_e2.hex_7f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SubMulRight
import Definitions.hex_9a.hex_fe.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixMul
import Definitions.hex_c1.hex_f8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DirectionsInParabolic
import Definitions.hex_ff.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwoByOneBlock
import Definitions.hex_2f.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StrictUpperNeg
import Theorems.hex_c4.hex_c9.Thm_Formalism_FourierDecayAlt_P_Ux3_block3_one
import Theorems.hex_12.hex_a8.Thm_Formalism_FourierDecayAlt_P_Ux3_wMat_mul_self
import Theorems.hex_61.hex_46.Thm_Formalism_FourierDecayAlt_P_Ux4_block3_one
import Theorems.hex_12.hex_ec.Thm_Formalism_FourierDecayAlt_P_Ux4_wMat_mul_self
import Theorems.hex_69.hex_e5.Thm_Formalism_FourierDecayAlt_P_Ux5_wMat_mul_self


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBM
variable {k j ρ : ℕ}
namespace Formalism.FourierDecayAlt.P.PBM
theorem _root_.solution : U.muP k j ρ (1 : Matrix (Fin j) (Fin j) ℂ) = 1 := by
  unfold U.muP
  rw [Matrix.conjTranspose_one, inv_one, Matrix.mul_one, Ux3.wMat_mul_self, Ux3.block3_one]
end Formalism.FourierDecayAlt.P.PBM
