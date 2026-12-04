-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutBP.LimitNormalForms.hat_product_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T14:53:11.182483+00:00
-- url     : https://prove2.me/submissions/1f253edd-0f4f-40f1-9fd7-fd56076541b8

import Definitions.hex_85.hex_0d.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_HatProd
import Definitions.hex_d3.hex_1f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatOpRFinal
import Definitions.hex_d9.hex_b8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatBdd
import Definitions.hex_dd.hex_3b.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_HatCap
import Theorems.hex_77.hex_94.Thm_Formalism_FourierDecayAlt_P_CutBP_LimitNormalForms_cap_A_bound
import Theorems.hex_59.hex_be.Thm_Formalism_FourierDecayAlt_P_CutBP_LimitNormalForms_cap_R_bound
import Theorems.hex_60.hex_d5.Thm_Formalism_FourierDecayAlt_P_CutBP_LimitNormalForms_hatProdB_of
import Theorems.hex_c2.hex_af.Thm_Formalism_FourierDecayAlt_P_CutMP_hat_bounded_decay_holds
import Theorems.hex_70.hex_be.Thm_Formalism_FourierDecayAlt_P_CutMP_hat_lagrange_decay_holds
import Theorems.hex_b9.hex_69.Thm_Formalism_FourierDecayAlt_P_CutMP_hat_nodes_decay_holds
import Theorems.hex_31.hex_0e.Thm_Formalism_FourierDecayAlt_P_CutMP_mirror_residue_splitting_holds
import Theorems.hex_09.hex_19.Thm_Formalism_FourierDecayAlt_P_CutMP_residue_splitting_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
set_option linter.unusedSectionVars false
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutBP.LimitNormalForms
open Formalism.FourierDecayAlt.P.CutMP
namespace Formalism.FourierDecayAlt.P.CutBP.LimitNormalForms
theorem _root_.solution : HatProdB :=
  hatProdB_of cap_A_bound cap_R_bound hat_bounded_decay_holds residue_splitting_holds mirror_residue_splitting_holds hat_lagrange_decay_holds
    hat_nodes_decay_holds
end Formalism.FourierDecayAlt.P.CutBP.LimitNormalForms
