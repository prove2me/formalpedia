-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx6.stp_good_QL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T11:43:42.274176+00:00
-- url     : https://prove2.me/submissions/744a7307-0c5e-4580-9db4-e90fd4841bb4

import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
import Theorems.hex_dd.hex_eb.Thm_Formalism_FourierDecayAlt_P_Qx6_open_slice
import Theorems.hex_03.hex_04.Thm_Formalism_FourierDecayAlt_P_Qx6_sf_good_grp
import Theorems.hex_9b.hex_ba.Thm_Formalism_FourierDecayAlt_P_Qx2_ll_tL
import Theorems.hex_85.hex_9b.Thm_Formalism_FourierDecayAlt_P_Qx3_pres_tL


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset Filter Topology
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Qx6
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {L : Fin (r + 1)} {Dc : (Fin r → ℂ) → Set (Mx k r)}
namespace Formalism.FourierDecayAlt.P.Qx6
theorem _root_.solution (ho : IsOpen (UU Dc)) (z z' : Fin (2 * r + k + 1) → ℂ) (Y : ℂ) (a b : Fin 2) :
    (sfData E L ho).Good (QL k r z z' L Y a b) :=
  sf_good_grp ho (Qx3.pres_tL z z' Y a b) (fun _ hc => Qx2.ll_tL (open_slice ho hc) z z' Y a b)
end Formalism.FourierDecayAlt.P.Qx6
