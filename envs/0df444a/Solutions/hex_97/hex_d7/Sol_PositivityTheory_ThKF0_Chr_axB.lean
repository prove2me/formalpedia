-- Prove2me | solution 1 for PositivityTheory.ThKF0.Chr.axB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:38:06.59548+00:00
-- url     : https://prove2.me/submissions/f4fef7c7-4073-437a-b5e8-8fb9b84830bb

import Definitions.hex_78.hex_3f.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_CharacterAdmissibility_ResAdm
import Definitions.hex_0a.hex_95.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_ExistsNeOfSurjOn
import Definitions.hex_79.hex_7c.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_LagrangianUniqueness_RealTest
import Definitions.hex_9b.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtendByZeroMemSchA
import Definitions.hex_42.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductFunctionOnSumCoordsMemAdelicSchwartzSpace
import Definitions.hex_11.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdelicSchwartzNeZeroAtOrigin
import Definitions.hex_60.hex_93.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_CharacterAdmissibility_AdelicCoordinatesEvalZeroFormMemAdmissible
import Theorems.hex_db.hex_7a.Thm_PositivityTheory_ThKF0_Chr_adelicCoordinatesEvalZeroForm_mem_admissible
import Theorems.hex_c6.hex_f7.Thm_PositivityTheory_ThKF0_Chr_box_adm
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_a7.hex_85.Thm_GlobalTheory_GaugeEx_HermMod_Scales_comp
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_f6.hex_02.Thm_GlobalTheory_RestrSchA_mem_schA_comp_extend
import Theorems.hex_24.hex_2c.Thm_GlobalTheory_RestrSchA_pureA_extend
import Theorems.hex_d7.hex_32.Thm_GlobalTheory_RestrSchA_sb_comp_extend
import Theorems.hex_f3.hex_9d.Thm_GlobalTheory_SchANonzero_exists_mem_schA_ne_zero
import Theorems.hex_7d.hex_65.Thm_GlobalTheory_SchwartzBox_boxFun_mem_schA
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_c4.hex_08.Thm_GlobalTheory_Segre_Embeds_box
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_54.hex_cc.Thm_GlobalTheory_T_theta_distribution_heisenberg_invariant
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_d3.hex_55.Thm_PositivityTheory_ThKF0_isStd_ne_one
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
noncomputable section
open PositivityTheory PositivityTheory.ThKF0 PositivityTheory.ThKF0.Chr
variable {F : Type} [Field F] [NumberField F] {ψ : AddChar (AF F) ℂ}
namespace PositivityTheory.ThKF0.Chr
theorem _root_.solution (hψ : IsStd ψ) : AxB (adeleClass F) ψ where
  schr κ _ := (GlobalTheory.T.theta_distribution_heisenberg_invariant F κ ψ hψ.1 (isStd_ne_one hψ) hψ.2.1).1
  ne κ _ := by
    obtain ⟨φ, h, h0⟩ := GlobalTheory.SchANonzero.exists_mem_schA_ne_zero F κ
    exact ⟨φ, h, fun e => h0 (congrFun e 0)⟩
  ev0 κ _ := adelicCoordinatesEvalZeroForm_mem_admissible κ
  res κ₁ κ _ _ j hj φ hφ := GlobalTheory.RestrSchA.mem_schA_comp_extend F j hj φ hφ
  res_adm κ₁ κ _ _ j hj l hl g hg := by
    obtain ⟨T, hT⟩ := hl _ (GlobalTheory.RestrSchA.sb_comp_extend F hj hg)
    refine ⟨T.comp (GlobalTheory.RestrSchA.restrS F hj), fun f => ?_⟩
    rw [ContinuousLinearMap.comp_apply, ← hT]
    exact congrArg l (funext fun y => GlobalTheory.RestrSchA.pureA_extend F hj f g y)
  box κ κ' _ _ := GlobalTheory.SchwartzBox.boxFun_mem_schA F κ κ'
  box_adm κ κ' _ _ := box_adm κ κ'
end PositivityTheory.ThKF0.Chr
