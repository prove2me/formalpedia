-- Prove2me | solution 1 for GlobalTheory.ThAutSmall.isAut_theta_small
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T04:35:23.338519+00:00
-- url     : https://prove2.me/submissions/e370455d-0faf-41e8-a257-5c0d7ae8929c

import Mathlib
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_b4.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyConstantFinprodSchwartzBruhatFiniteAdel
import Definitions.hex_52.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasCompactSupportFinprodSchwartzBruhatFiniteAdel
import Definitions.hex_61.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_EncardSmulMemLeEncardSmulInterNonempty
import Definitions.hex_8e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaBasicPropertiesStatement
import Definitions.hex_a0.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OpenSubgroupFixesPolynomialDatumStatement
import Definitions.hex_c7.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialThetaKernelContinuousStatement
import Definitions.hex_2d.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialThetaKernelSmoothStatement
import Definitions.hex_b5.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialThetaKernelModerateGrowthStatement
import Definitions.hex_52.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialThetaKernelFiniteTypeStatement
import Definitions.hex_92.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialThetaKernelCenterFiniteStatement
import Definitions.hex_9a.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMaximalCompactInvariantDual
import Theorems.hex_98.hex_75.Thm_GlobalTheory_ThAutSmall_left_inv
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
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
import Theorems.hex_a7.hex_01.Thm_GlobalTheory_T_open_subgroup_fixes_polynomial_datum
import Theorems.hex_f3.hex_19.Thm_GlobalTheory_T_polynomial_theta_kernel_center_finite
import Theorems.hex_36.hex_45.Thm_GlobalTheory_T_polynomial_theta_kernel_continuous
import Theorems.hex_1a.hex_cb.Thm_GlobalTheory_T_polynomial_theta_kernel_finite_type
import Theorems.hex_e1.hex_8a.Thm_GlobalTheory_T_polynomial_theta_kernel_moderate_growth
import Theorems.hex_44.hex_8b.Thm_GlobalTheory_T_polynomial_theta_kernel_smooth
import Theorems.hex_3f.hex_a8.Thm_GlobalTheory_UpqTopology_left_inv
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
noncomputable section
open scoped TensorProduct
open GlobalTheory GlobalTheory.ThAutSmall
open GlobalTheory.ThK
namespace GlobalTheory.ThAutSmall
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (hσ : ∀ x, σ (σ x) = x) (B : Base F E) (a a' : ℕ) (G : Geo σ a a') (X : Chars F E)
    (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W), GlobalTheory.ThK.KP → IsTriple B G X om om' →
    ∀ (c : E) (hc : c ≠ 0), σ c = -c → ∀ Φ ∈ GlobalTheory.ThK.PolData B G.M' ⊓ G.M'.So B.ψ B.τ₁,
      ∃ K, IsMaxCpt σ (c • G.W.J.map σ) K ∧
        IsAut σ (c • G.W.J.map σ) K (fun x => G.M'.I om' Φ ((toGAd hσ G.W.J hc).symm x)) := by
  intro F E _ _ _ _ _ σ hσ B a a' G X om om' hK hT c hc hcs Φ hΦ
  obtain ⟨K, hK1, hK2⟩ := GlobalTheory.T.polynomial_theta_kernel_finite_type F E σ hσ B a a' G X om om' hK hT c hc hcs Φ hΦ
  exact ⟨K, hK1, ⟨left_inv F E σ hσ B a a' G X om om' hK hT c hc hcs Φ hΦ, GlobalTheory.T.open_subgroup_fixes_polynomial_datum F E σ hσ B a a' G X om om' hK hT c hc hcs Φ hΦ,
    GlobalTheory.T.polynomial_theta_kernel_continuous F E σ hσ B a a' G X om om' hK hT c hc hcs Φ hΦ, GlobalTheory.T.polynomial_theta_kernel_smooth F E σ hσ B a a' G X om om' hK hT c hc hcs Φ hΦ,
    GlobalTheory.T.polynomial_theta_kernel_moderate_growth F E σ hσ B a a' G X om om' hK hT c hc hcs Φ hΦ⟩, hK2, GlobalTheory.T.polynomial_theta_kernel_center_finite F E σ hσ B a a' G X om om' hK hT c hc hcs Φ hΦ⟩
end GlobalTheory.ThAutSmall
