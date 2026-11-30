-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.StabilizerDisintegration.HC.cont_uMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T11:45:47.761642+00:00
-- url     : https://prove2.me/submissions/baee6f19-7abd-4a4a-acc4-ca3bc5f45570

import Definitions.hex_b3.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsHaarStabilizer
import Definitions.hex_d9.hex_50.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixTranspose
import Definitions.hex_9a.hex_fe.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixMul
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_bf.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ShearMeasurability
import Definitions.hex_9b.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ZhatSectionExists
import Definitions.hex_02.hex_65.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianFormRankZeroApply
import Theorems.hex_d7.hex_b4.Thm_Formalism_FourierDecayAlt_P_B2x5_continuous_herm
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.StabilizerDisintegration Formalism.FourierDecayAlt.P.StabilizerDisintegration.HC
open MeasureTheory Matrix Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.U Formalism.FourierDecayAlt.P.Ux2
open scoped ComplexConjugate
noncomputable section
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.StabilizerDisintegration.HC
theorem _root_.solution (z : Fin (2 * r + k + 1) → ℂ) : Continuous fun x : Mt k r => C2.uMap k r z (Matrix.of x) := by
  refine continuous_pi fun a => continuous_pi fun b => ?_
  show Continuous fun x : Mt k r => C2.uMap k r z (Matrix.of x) a b
  unfold C2.uMap
  split_ifs with h
  · exact (B2x5.continuous_herm _).comp ((Continuous.matrix_mulVec continuous_id continuous_const).prodMk continuous_const)
  · exact ((B2x5.continuous_herm _).comp ((Continuous.matrix_mulVec continuous_id continuous_const).prodMk
      continuous_const)).div_const _
end Formalism.FourierDecayAlt.P.StabilizerDisintegration.HC
