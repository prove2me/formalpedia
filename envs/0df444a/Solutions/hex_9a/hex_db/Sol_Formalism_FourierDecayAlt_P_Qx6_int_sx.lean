-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx6.int_sx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T08:04:21.675281+00:00
-- url     : https://prove2.me/submissions/faec07c4-5d42-4f08-bc38-0e994309111f

import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
import Theorems.hex_5f.hex_56.Thm_Formalism_FourierDecayAlt_P_Qx6_level_generator_apply
import Theorems.hex_65.hex_81.Thm_Formalism_FourierDecayAlt_P_Qx6_level_position_last_basis
import Theorems.hex_46.hex_d1.Thm_Formalism_FourierDecayAlt_P_Qx6_level_position_inclusion
import Theorems.hex_d5.hex_95.Thm_Formalism_FourierDecayAlt_P_Qx6_rho_apply
import Theorems.hex_f6.hex_f2.Thm_Formalism_FourierDecayAlt_P_Qx6_pt_mem
import Theorems.hex_b0.hex_f2.Thm_Formalism_FourierDecayAlt_P_Qx6_level_generator_preserves_left_space
import Theorems.hex_05.hex_6b.Thm_Formalism_FourierDecayAlt_P_Qx6_sf_aCbi
import Theorems.hex_de.hex_13.Thm_Formalism_FourierDecayAlt_P_Qx6_sf_aY
import Theorems.hex_62.hex_52.Thm_Formalism_FourierDecayAlt_P_Qx6_mulB_apply
import Theorems.hex_f4.hex_99.Thm_Formalism_FourierDecayAlt_P_Qx6_int_of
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
theorem _root_.solution (hW : WeylLevelElementFacts) (hEP : EabPres) (hL : RuleLeft) (hz : inWb k r z) (hD : IsDom k r z z' l.castSucc D)
    (w : Fin (mdim k r l.succ)) :
    IntQ (rho E hW l hD.1) (VLeft z l.castSucc hD.1) (E0 E l.castSucc hD.1 (es0 k l) (v0 k l w))
      (mulB E l.succ (ho1 l hD.1) (aCbi k l) * mulB E l.succ (ho1 l hD.1) (aY z l.succ w)) := by
  refine int_of hW hD (level_generator_preserves_left_space hEP hD _ _) (fun F hF c hc x hx hxD => ?_)
  rw [level_generator_apply hD.1 _ _ F (pt_mem hW l hc hx hxD), level_position_last_basis, level_position_inclusion, Module.End.mul_apply,
    mulB_apply _ (sf_aCbi l) _ hc hx hxD, mulB_apply _ (sf_aY z w) _ hc hx hxD, rho_apply hW l hD.1 F hc hx hxD,
    smul_smul]
  exact (hL E k r z l D F hz hD.1 F.2.1 (fun g hg n hn => (dom_left hD hg hn).2) hF (c l) (hc l) x hx hxD).2.1 w
end Formalism.FourierDecayAlt.P.Qx6
