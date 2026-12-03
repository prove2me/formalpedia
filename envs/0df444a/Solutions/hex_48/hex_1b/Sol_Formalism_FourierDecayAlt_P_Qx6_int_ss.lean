-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx6.int_ss
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T05:11:43.897835+00:00
-- url     : https://prove2.me/submissions/eb4cd2a1-65da-4b1c-b048-e303f1ea9902

import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
import Theorems.hex_5f.hex_56.Thm_Formalism_FourierDecayAlt_P_Qx6_level_generator_apply
import Theorems.hex_66.hex_ae.Thm_Formalism_FourierDecayAlt_P_Qx6_sf_hat_apply
import Theorems.hex_d6.hex_7a.Thm_Formalism_FourierDecayAlt_P_Qx6_sf_good_crd
import Theorems.hex_65.hex_81.Thm_Formalism_FourierDecayAlt_P_Qx6_level_position_last_basis
import Theorems.hex_f6.hex_f2.Thm_Formalism_FourierDecayAlt_P_Qx6_pt_mem
import Theorems.hex_b0.hex_f2.Thm_Formalism_FourierDecayAlt_P_Qx6_level_generator_preserves_left_space
import Theorems.hex_f4.hex_99.Thm_Formalism_FourierDecayAlt_P_Qx6_int_of
import Theorems.hex_1e.hex_3a.Thm_Formalism_FourierDecayAlt_P_Qx6_rho_germ
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_00.hex_02.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_succ
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_46.hex_3e.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_succ
import Theorems.hex_2e.hex_fe.Thm_Formalism_FourierDecayAlt_P_Qx6_opL_germ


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
theorem _root_.solution (hW : WeylLevelElementFacts) (hEP : EabPres) (hT : RuleTorus) (hD : IsDom k r z z' l.castSucc D) :
    IntQ (rho E hW l hD.1) (VLeft z l.castSucc hD.1) (E0 E l.castSucc hD.1 (es0 k l) (es0 k l))
      (-opB E l.succ (ho1 l hD.1) l 3) := by
  refine int_of hW hD (level_generator_preserves_left_space hEP hD _ _) (fun F _ c hc x hx hxD => ?_)
  rw [level_generator_apply hD.1 _ _ F (pt_mem hW l hc hx hxD), level_position_last_basis, LinearMap.neg_apply, Submodule.coe_neg]
  unfold opB
  rw [Pi.neg_apply, Pi.neg_apply, sf_hat_apply _ (sf_good_crd _ l 3) _ hc hx hxD]
  rw [(hT E k r l D F hD.1 F.2.1 c hc x hx hxD).2]
  congr 1
  exact (opL_germ l 3 (rho_germ hW hD.1 F hc hx hxD)).symm
end Formalism.FourierDecayAlt.P.Qx6
