-- Prove2me | solution 1 for GlobalTheory.ThK.LemF.evInvB_of_hypotheses
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T13:45:22.87602+00:00
-- url     : https://prove2.me/submissions/9d5f8eff-1f2c-4397-9188-60b0b411a3ce

import Mathlib
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
import Definitions.hex_be.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExistsStatement
import Definitions.hex_6f.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalPartOperatorCompatibleStatement
import Definitions.hex_f0.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBUnipotentEvaluationStatement
import Definitions.hex_9a.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBLeviEvaluationIdentityStatement
import Definitions.hex_aa.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvalInvarianceSecondOfHyp
import Theorems.hex_06.hex_8d.Thm_GlobalTheory_ThK_EvInvBPf_one_mem_UAt
import Theorems.hex_2d.hex_36.Thm_GlobalTheory_ThK_EvInvBPf_isPair_small
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_bd.hex_8d.Thm_Formalism_FourierDecayAlt_P_A6x7_Ind_key
import Theorems.hex_17.hex_74.Thm_Formalism_FourierDecayAlt_P_B2x9_key
import Theorems.hex_21.hex_75.Thm_Formalism_FourierDecayAlt_P_FourTermExpansion_key
import Theorems.hex_b9.hex_77.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_key
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_92.hex_47.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_key
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_79.hex_62.Thm_Formalism_FourierDecayAlt_P_RecText_geo
import Theorems.hex_e3.hex_1d.Thm_Formalism_FourierDecayAlt_P_S3x8_key
import Theorems.hex_76.hex_bd.Thm_Formalism_FourierDecayAlt_P_StandardCharacterExists_key
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_6a.hex_e2.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_Orb_key
import Theorems.hex_3b.hex_c3.Thm_Formalism_FourierDecayAlt_P_WordNormLpLemmas_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_42.hex_7f.Thm_Formalism_IndefR_Cx_CxData_HeckeRowsC_key
import Theorems.hex_30.hex_58.Thm_Formalism_IndefR_Cx_CxData_HeckeWC_key
import Theorems.hex_07.hex_a4.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_TTyp_key
import Theorems.hex_69.hex_1c.Thm_Formalism_L2_Host_Frame_exists
import Theorems.hex_e8.hex_68.Thm_Formalism_L2_Host_HostTied_exists
import Theorems.hex_37.hex_99.Thm_Formalism_L2_SG_Pf_unitaryCongruence_SB
import Theorems.hex_cd.hex_83.Thm_Formalism_MainNotions_OnePlaceEstimates_GridOK_exists
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_7a.hex_5a.Thm_GlobalTheory_GaugeEx_HermMod_Scales_id
import Theorems.hex_b4.hex_9d.Thm_GlobalTheory_HeckeParts_CentralRel_key
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_91.hex_f7.Thm_GlobalTheory_IsotropicVectorExistence_key
import Theorems.hex_b5.hex_38.Thm_GlobalTheory_KeyLemmaTwo_key
import Theorems.hex_7e.hex_62.Thm_GlobalTheory_SecRingIso_FnCorresp_exists
import Theorems.hex_38.hex_43.Thm_GlobalTheory_T_config_b_levi_evaluation_identity
import Theorems.hex_c5.hex_42.Thm_GlobalTheory_T_config_b_unipotent_evaluation
import Theorems.hex_7d.hex_6a.Thm_GlobalTheory_T_local_part_operator_compatible
import Theorems.hex_92.hex_d0.Thm_GlobalTheory_T_theta_action_exists
import Theorems.hex_f2.hex_bb.Thm_GlobalTheory_ThK_locOp_of_fix
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_73.hex_94.Thm_PI_ET_HornW_key
import Theorems.hex_ad.hex_e3.Thm_PI_StabSplit_UnipW_key
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.ThK.EvInvBPf
namespace GlobalTheory.ThK.LemF
theorem _root_.solution : GlobalTheory.FunPr.Hypotheses₂ → EvInvB := by
  intro hP F E _ _ _ _ _ σ B a b G G₁ H H' hC e' he' ei' ev' hl X om om' om₁ om₁' hT hT₁ v l hlinv
  have hA := GlobalTheory.T.theta_action_exists hP
  have hp := hA F E σ B _ _ G.V' G.W G.M' _ _ om' _ _ _ _ (isPair_small hT) v
  have hp₁ := hA F E σ B _ _ G₁.V' G₁.W G₁.M' _ _ om₁' _ _ _ _ (isPair_small hT₁) v
  have hM := hT.geo.hM'
  have hM₁ := hT₁.geo.hM'
  have hid : ∀ φ ∈ SB (Fin b × Fin (a + b) → Fv F v), ∃ φ₁ ∈ SB (Fin b × Fin (a + b) → Fv F v),
      Acts (evFin F v) (id : Fn F b (a + b) → Fn F b (a + b)) φ φ₁ :=
    fun φ hφ => ⟨φ, hφ, fun _ _ => rfl⟩
  have hmem : ∀ φ ∈ SB (Fin (b + 2) × Fin (a + (b + 2)) → Fv F v), ev' v φ ∈ SB (Fin b × Fin (a + b) → Fv F v) :=
    fun φ hφ => (hl.2.1 v).2 ▸ Submodule.mem_map_of_mem hφ
  refine ⟨fun u hu huv φ hφ => ?_, fun g₀ g hL hg hg₀ φ hφ => ?_⟩
  · have key := GlobalTheory.T.local_part_operator_compatible F E σ B.ψ _ _ _ _ G.V' G.W G₁.V' G₁.W G.M' G₁.M' hM hM₁ e' ei' ev' hl v (om' (u, 1)) id
      (fun Φ hΦ => GlobalTheory.T.config_b_unipotent_evaluation hP F E σ B a b G G₁ H H' hC e' he' X om om' om₁ om₁' hT hT₁ u hu Φ hΦ)
      (fun φ hφ => ((hp.1 u huv 1 (one_mem_UAt _ v) φ hφ).exists))
      hid φ hφ
    rw [key, locOp_of_fix (T := id) (fun _ _ => rfl) (hmem φ hφ)]
  · have key := GlobalTheory.T.local_part_operator_compatible F E σ B.ψ _ _ _ _ G.V' G.W G₁.V' G₁.W G.M' G₁.M' hM hM₁ e' ei' ev' hl v (om' (g, 1)) (om₁' (g₀, 1))
      (fun Φ hΦ => GlobalTheory.T.config_b_levi_evaluation_identity hP F E σ B a b G G₁ H H' hC e' he' X om om' om₁ om₁' hT hT₁ g₀ g hL Φ hΦ)
      (fun φ hφ => ((hp.1 g hg 1 (one_mem_UAt _ v) φ hφ).exists))
      (fun φ hφ => ((hp₁.1 g₀ hg₀ 1 (one_mem_UAt _ v) φ hφ).exists)) φ hφ
    rw [key, hlinv g₀ hg₀ _ (hmem φ hφ)]
end GlobalTheory.ThK.LemF
