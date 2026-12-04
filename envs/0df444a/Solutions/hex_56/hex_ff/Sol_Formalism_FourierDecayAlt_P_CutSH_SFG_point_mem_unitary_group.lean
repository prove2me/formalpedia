-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutSH.SFG.point_mem_unitary_group
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T00:22:35.235812+00:00
-- url     : https://prove2.me/submissions/e4ffcc72-2007-406f-865c-4ba351354ed4

import Definitions.hex_34.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSHSFG
import Definitions.hex_df.hex_72.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowVLift
import Definitions.hex_33.hex_84.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateSizesOfHypotheses
import Definitions.hex_1b.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpApplyZeroNear
import Definitions.hex_f7.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSH_SFG_PtGV
import Theorems.hex_21.hex_eb.Thm_Formalism_FourierDecayAlt_P_CutSH_SFG_radial_embedding_mem_unitary_group
import Theorems.hex_80.hex_f5.Thm_Formalism_FourierDecayAlt_P_CutSH_SFG_mc_GV
import Theorems.hex_e8.hex_a1.Thm_CCRuleCW_UH_mul
import Theorems.hex_04.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x5_isUnit_det_Hpk
import Theorems.hex_3f.hex_78.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_UH_inv
import Theorems.hex_68.hex_b4.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_UH_mul
import Theorems.hex_fe.hex_f3.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_pt
import Theorems.hex_74.hex_8e.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_UH_mul
import Theorems.hex_15.hex_26.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_UH_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSH Formalism.FourierDecayAlt.P.CutSH.SFG
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.PBH
namespace Formalism.FourierDecayAlt.P.CutSH.SFG
theorem _root_.solution : PtGV := by
  intro k ρ m e t ht γ hγ xx
  unfold pt
  exact HermitianFormFactor.UH_mul (HermitianFormFactor.UH_mul (HermitianFormFactor.UH_inv (B2x5.isUnit_det_Hpk k m) (radial_embedding_mem_unitary_group e xx.1))
    (mc_GV e ht hγ)) (radial_embedding_mem_unitary_group e xx.2)
end Formalism.FourierDecayAlt.P.CutSH.SFG
