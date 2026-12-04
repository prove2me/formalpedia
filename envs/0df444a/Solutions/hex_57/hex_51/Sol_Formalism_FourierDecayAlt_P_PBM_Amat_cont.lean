-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBM.Amat_cont
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T18:31:52.18921+00:00
-- url     : https://prove2.me/submissions/77a5c94c-0068-4019-9a4c-aa5a58acd005

import Definitions.hex_3e.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PsiCStarMul
import Definitions.hex_75.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SliceContOn
import Definitions.hex_07.hex_5f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChiLIntegrable
import Theorems.hex_71.hex_40.Thm_Formalism_FourierDecayAlt_P_PBM_lowS_cont
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.U
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBM
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.PBM
theorem _root_.solution (σ : Equiv.Perm (Fin r)) (d : Fin r → ℂ) : Continuous (Amat σ d) := by
  unfold Amat
  exact (continuous_const.matrix_mul (lowS_cont σ.symm)).matrix_mul continuous_const
end Formalism.FourierDecayAlt.P.PBM
