-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx6.stp_repTLs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T05:11:47.948714+00:00
-- url     : https://prove2.me/submissions/984ca08d-8a41-48ea-b985-8eeb61fe65b9

import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
import Theorems.hex_ad.hex_82.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_neg
import Theorems.hex_71.hex_fc.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_rep_zero
import Theorems.hex_99.hex_7a.Thm_Formalism_FourierDecayAlt_P_Qx6_IntQ_neg
import Theorems.hex_bc.hex_aa.Thm_Formalism_FourierDecayAlt_P_Qx6_sf_aCb
import Theorems.hex_05.hex_6b.Thm_Formalism_FourierDecayAlt_P_Qx6_sf_aCbi
import Theorems.hex_96.hex_25.Thm_Formalism_FourierDecayAlt_P_Qx6_IntJ_neg
import Theorems.hex_27.hex_22.Thm_Formalism_FourierDecayAlt_P_Qx6_stp_repS
import Theorems.hex_18.hex_45.Thm_Formalism_FourierDecayAlt_P_Qx6_stp_repM
import Theorems.hex_74.hex_59.Thm_Formalism_FourierDecayAlt_P_Qx2_LL_neg
import Theorems.hex_8e.hex_86.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_neg
import Theorems.hex_00.hex_02.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_succ
import Theorems.hex_46.hex_3e.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_succ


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
theorem _root_.solution (hD : IsOpen D) (Y : ℂ) (a b : Fin 2) :
    HatData.Rep (sfData E l.succ (ho1 l hD)) (TLs k l Y a b)
      (!![bTss E l hD Y, mulB E l.succ (ho1 l hD) (aCbi k l); -mulB E l.succ (ho1 l hD) (aCb k l), 0] a b) := by
  fin_cases a <;> fin_cases b
  · exact stp_repS hD Y
  · exact stp_repM hD (sf_aCbi l)
  · exact (stp_repM hD (sf_aCb l)).neg
  · exact HatData.rep_zero
end Formalism.FourierDecayAlt.P.Qx6
