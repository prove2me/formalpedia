-- Prove2me | solution 1 for GlobalTheory.ThKAutV.isAut_thetaIntegral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T04:24:05.564595+00:00
-- url     : https://prove2.me/submissions/6436bfd9-dbb9-46da-8be0-83bb6421d6b8

import Mathlib
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_e0.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftInvariantRationalStatement
import Definitions.hex_c0.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOpenSubgroupInvariantStatement
import Definitions.hex_ac.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousThetaLiftTransferStatement
import Definitions.hex_3a.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftRealLineDerivativeStatement
import Definitions.hex_52.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftBoundedDerivativesStatement
import Definitions.hex_d1.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftFiniteKTypesStatement
import Definitions.hex_9f.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftFiniteCenterSpanStatement
import Definitions.hex_bd.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMaximalCompactInvariant
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_35.hex_3d.Thm_GlobalTheory_DoubleCosetAdjoint_Rel_symm
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_62.hex_e4.Thm_GlobalTheory_T_continuous_theta_lift_transfer
import Theorems.hex_14.hex_3a.Thm_GlobalTheory_T_exists_open_subgroup_invariant
import Theorems.hex_e7.hex_9e.Thm_GlobalTheory_T_theta_lift_finite_K_types
import Theorems.hex_da.hex_78.Thm_GlobalTheory_T_theta_lift_finite_center_span
import Theorems.hex_72.hex_3e.Thm_GlobalTheory_T_theta_lift_invariant_rational
import Theorems.hex_c6.hex_80.Thm_GlobalTheory_T_theta_lift_lineDer_uniform_moderate_growth
import Theorems.hex_02.hex_6a.Thm_GlobalTheory_T_theta_lift_real_line_derivative
import Theorems.hex_61.hex_b0.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_GS_hcc
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability
open GlobalTheory GlobalTheory.ThKAutV
namespace GlobalTheory.ThKAutV
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (hσ : ∀ x, σ (σ x) = x) (B : Base F E) (a a' : ℕ) (G : Geo σ a a') (X : Chars F E)
    (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W), GlobalTheory.ThK.KP → IsTriple B G X om om' →
    ∀ (c : E) (hc : c ≠ 0), σ c = -c → ∀ Φ ∈ GlobalTheory.ThK.PolData B G.M,
      ∃ K, IsMaxCpt σ (c • G.W.J.map σ) K ∧
        IsAut σ (c • G.W.J.map σ) K (fun x => G.M.I om Φ ((toGAd hσ G.W.J hc).symm x)) := by
  intro F E _ _ _ _ _ σ hσ B a a' G X om om' hK hT c hc hcc Φ hΦ
  obtain ⟨K, hKm, hKf⟩ := GlobalTheory.T.theta_lift_finite_K_types F E σ hσ B a a' G X om om' hK hT c hc hcc Φ hΦ
  exact ⟨K, hKm, ⟨⟨GlobalTheory.T.theta_lift_invariant_rational F E σ hσ B a a' G X om om' hK hT c hc hcc Φ hΦ, GlobalTheory.T.exists_open_subgroup_invariant F E σ hσ B a a' G X om om' hK hT c hc hcc Φ hΦ,
    GlobalTheory.T.continuous_theta_lift_transfer F E σ hσ B a a' G X om om' hK hT c hc hcc Φ hΦ, GlobalTheory.T.theta_lift_real_line_derivative F E σ hσ B a a' G X om om' hK hT c hc hcc Φ hΦ,
    GlobalTheory.T.theta_lift_lineDer_uniform_moderate_growth F E σ hσ B a a' G X om om' hK hT c hc hcc Φ hΦ⟩, hKf, GlobalTheory.T.theta_lift_finite_center_span F E σ hσ B a a' G X om om' hK hT c hc hcc Φ hΦ⟩⟩
end GlobalTheory.ThKAutV
