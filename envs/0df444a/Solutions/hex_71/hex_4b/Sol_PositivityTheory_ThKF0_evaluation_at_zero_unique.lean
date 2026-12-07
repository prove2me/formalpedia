-- Prove2me | solution 1 for PositivityTheory.ThKF0.evaluation_at_zero_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:07:18.754116+00:00
-- url     : https://prove2.me/submissions/2b2d7e49-e92c-4c4a-a513-a44bb11ef19e

import Definitions.hex_eb.hex_92.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_EvStmt
import Definitions.hex_d2.hex_d4.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_EvChange
import Definitions.hex_dc.hex_41.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_LagrangianUniqueness_GeoLeaves
import Definitions.hex_4d.hex_06.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_EigenIntertwinerSkewPlaneUnique
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_b9.hex_84.Thm_Formalism_L2_Host_HChar_IsUnitary_inv
import Theorems.hex_6d.hex_1a.Thm_Formalism_L2_Host_HChar_LevelLe_inv
import Theorems.hex_9d.hex_77.Thm_Formalism_L2_Host_HChar_TrivOn_inv
import Theorems.hex_e5.hex_e8.Thm_Formalism_L2_Host_HChar_UnrAt_inv
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_d1.hex_e7.Thm_GlobalTheory_HeckeGal_IsLAdicOf_inv
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_2a.hex_e6.Thm_GlobalTheory_LFun_UnrAt_inv
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_ee.hex_9a.Thm_GlobalTheory_Mem_Chr_HChar_IsUnitary_inv
import Theorems.hex_44.hex_2b.Thm_GlobalTheory_Mem_Chr_HChar_LevelLe_inv
import Theorems.hex_c5.hex_c0.Thm_GlobalTheory_Mem_Chr_HChar_TrivOn_inv
import Theorems.hex_fa.hex_0b.Thm_GlobalTheory_Mem_Chr_HChar_UnrAt_inv
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_71.hex_94.Thm_GlobalTheory_Phase_IsMu_inv
import Theorems.hex_44.hex_c2.Thm_GlobalTheory_Phase_Ph_inv
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_b2.hex_34.Thm_GlobalTheory_SmGL_IsSmoothChar_inv
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_26.hex_9e.Thm_GlobalTheory_SplitFlip_IsCoeffRing_inv
import Theorems.hex_d1.hex_14.Thm_GlobalTheory_SplitFlip_IsRightTranslationIsometric_inv
import Theorems.hex_2e.hex_43.Thm_GlobalTheory_SplitHecke_GInt_inv
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_8d.hex_09.Thm_PI_VolStabS_IsAdmS_adm
import Theorems.hex_72.hex_e4.Thm_PositivityTheory_ThKF0_Change_finPr_mem
import Theorems.hex_23.hex_6f.Thm_PositivityTheory_ThKF0_Geo_hasLagrangian_skew_adapted
import Theorems.hex_1f.hex_b2.Thm_PositivityTheory_ThKF0_Geo_map_line
import Theorems.hex_b5.hex_11.Thm_PositivityTheory_ThKF0_Geo_proj_adm
import Theorems.hex_96.hex_ab.Thm_PositivityTheory_ThKF0_evaluation_intertwining_of_models
import Theorems.hex_ac.hex_2d.Thm_PositivityTheory_ThKF0_evaluation_intertwining_support
import Theorems.hex_12.hex_1a.Thm_PositivityTheory_ThKF0_lagLine
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open PositivityTheory PositivityTheory.ThKF0
namespace PositivityTheory.ThKF0
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E)
    (n d d₁ r s r' s' i₀ i₁ : ℕ) (X : Spc F E n) (W : Spc F E d) (W₁ : Spc F E d₁) (H' : Plane E d d₁) (M : Model σ X W)
    (M₁ : Model σ X W₁), B.IsGood σ → X.IsHerm σ B r s → W.IsSkew σ B r' s' → M.IsGood B.ψ → H'.IsAdapted σ B W W₁ i₀ i₁ →
    M₁.IsGood B.ψ → ∀ e e' : Fn F n d →ₗ[ℂ] Fn F n d₁, IsEv B M M₁ 1 H'.ι (iso0 n H') e → IsEv B M M₁ 1 H'.ι (iso0 n H') e' →
      ∃ c : ℂ, c ≠ 0 ∧ ∀ Φ ∈ PolData B M, e' Φ = c • e Φ := by
  intro F E _ _ _ _ _ σ B n d d₁ r s r' s' i₀ i₁ X W W₁ H' M M₁ hB hX hW hM hH hM₁ e e' he he'
  have adm : ∀ e, IsEv B M M₁ 1 H'.ι (iso0 n H') e →
      (LinearMap.proj 0 : Fn F n d₁ →ₗ[ℂ] ℂ) ∘ₗ e ∈ (adeleClass F).adm (Fin n × Fin d) := fun e he =>
    evaluation_intertwining_of_models F E σ B n d n d₁ X W X W₁ M M₁ 1 H'.ι (iso0 n H') e hM hM₁ he _ (Geo.proj_adm F _ 0)
  obtain ⟨Φ₁, hΦ₁, hne'⟩ := evaluation_intertwining_support F E σ B n d n d₁ X W X W₁ M M₁ 1 H'.ι (iso0 n H') e' hM hM₁ he'
  obtain ⟨c, key⟩ := Geo.map_line lagLine hB.std (Geo.hasLagrangian_skew_adapted hB M M₁ hM hM₁ hH) e' e he'.Heisenberg₂ he.Heisenberg₂ he'.inv he.inv (adm e' he')
    (adm e he) (evaluation_intertwining_support F E σ B n d n d₁ X W X W₁ M M₁ 1 H'.ι (iso0 n H') e hM hM₁ he)
  refine ⟨c, fun h0 => hne' (by rw [key _ hΦ₁, h0, zero_smul]), fun Φ hΦ => key Φ (Submodule.span_le.2 ?_ hΦ)⟩
  rintro _ ⟨f, -, φ, h1, h2, rfl⟩
  exact Submodule.subset_span ⟨f, _, Change.finPr_mem φ h1 (by filter_upwards [h2, hM.std] with v a b using a.trans b), rfl⟩
end PositivityTheory.ThKF0
