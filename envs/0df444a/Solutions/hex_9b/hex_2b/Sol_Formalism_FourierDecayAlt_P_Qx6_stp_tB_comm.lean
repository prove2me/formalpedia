-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx6.stp_tB_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T05:28:41.090782+00:00
-- url     : https://prove2.me/submissions/41265c9c-0531-4e2e-ae45-86d6b467ba9d

import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
import Theorems.hex_dd.hex_eb.Thm_Formalism_FourierDecayAlt_P_Qx6_open_slice
import Theorems.hex_dc.hex_98.Thm_Formalism_FourierDecayAlt_P_Qx6_mulB_grp_comm
import Theorems.hex_00.hex_02.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_succ
import Theorems.hex_46.hex_3e.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_succ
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
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {z z' : Fin (2 * r + k + 1) → ℂ} {l : Fin r}
  {D : Set (Mx k r)}
namespace Formalism.FourierDecayAlt.P.Qx6
theorem _root_.solution (hD : IsOpen D) (Y : ℂ) (a b : Fin 2) {α : (Fin r → ℂ) → ℂ}
    (hα : SmoothFam k r l.succ (UU (Dc1 l D)) (fun c _ => α c)) :
    Commute (mulB E l.succ (ho1 l hD) (fun c _ => α c)) (tB E l.succ (ho1 l hD) z z' Y a b) :=
  mulB_grp_comm _ hα (Qx3.pres_tL z z' Y a b) (fun _ hc => Qx2.ll_tL (open_slice (ho1 l hD) hc) z z' Y a b)
end Formalism.FourierDecayAlt.P.Qx6
