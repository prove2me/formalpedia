-- Prove2me | solution 1 for GlobalTheory.TorRef.gw_tri_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-09T00:03:50.289052+00:00
-- url     : https://prove2.me/submissions/61ff8676-9f6c-42d6-85c5-fc78fdbb1e1b

import Mathlib
import Definitions.hex_43.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HomExtNormalSt
import Definitions.hex_92.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ArcGenericPointExtendsPowerSeries
import Definitions.hex_b1.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SectionFramesMoveToCoverAndRingExtension
import Definitions.hex_cc.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGenOfFrames
import Definitions.hex_74.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GenericSectionExtendsNormal
import Definitions.hex_fb.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSpecMapFromSpecOfRangeSubset
import Definitions.hex_95.hex_73.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SemiAbelianModelDeterminedByGenericFibre
import Definitions.hex_07.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PulledSectionsFormBasisIdOfPulledSectionsFormBas
import Definitions.hex_13.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LevelMapFiniteEtaleSurjective
import Definitions.hex_80.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllSixAbelianSchemeLawsHold
import Definitions.hex_13.hex_47.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsoUniqueOfRig
import Definitions.hex_30.hex_c8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbelianSchemeGerms
import Definitions.hex_20.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_CubePullbacks_CubePull
import Definitions.hex_2b.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFrameOfFreeSec
import Theorems.hex_62.hex_11.Thm_GlobalTheory_TorRef_exists_comp_rw
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_a7.hex_5b.Thm_GlobalTheory_ArcPull_IsFibreIso_base
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_58.hex_24.Thm_GlobalTheory_ShFam_Amb_cm
import Theorems.hex_3b.hex_87.Thm_GlobalTheory_SiegelComparison_isAbelianScheme_of_proper
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_1a.hex_f9.Thm_GlobalTheory_ZJ_TestNorm_IsLift_base
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_92.hex_2d.Thm_P2M_GlobalTheory_exists_baseChange_injective_of_dense__4624a04d1828
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_6d.hex_36.Thm_P2M_ReciprocityTheory_L2DbarEstimates_Y_grow__0127ce8a0150
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_0b.hex_d5.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_AbelianSchemeGerms_isAbelianScheme_of_proper
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_e2.hex_d0.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_iso_unique_of_rig
import Theorems.hex_4f.hex_2a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_maps_iff
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open MonoidalCategory CartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam
open scoped CategoryTheory.Obj Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.TorRef
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
open GlobalTheory.FramePull GlobalTheory.ConstFam
namespace GlobalTheory.TorRef
theorem _root_.solution (hG : GlobalFnsSt) {S₀ S₁ S₂ S : Scheme.{0}} {D : SAB H S₀} {t₁ : SAB H S₁} {t₂ : SAB H S₂} {t : SAB H S}
    {f₁ : S₀ ⟶ S₁} {f₂ : S₀ ⟶ S₂} {g₁ : S₁ ⟶ S} {g₂ : S₂ ⟶ S} (hD : IsProper D.G.hom) (c₁ : SABMap D t₁ f₁)
    (c₂ : SABMap D t₂ f₂) (a₁ : SABMap t₁ t g₁) (a₂ : SABMap t₂ t g₂) (hφ : c₁.φ ≫ a₁.φ = c₂.φ ≫ a₂.φ)
    (hb : f₁ ≫ g₁ = f₂ ≫ g₂) {wc₁ wc₂ wa₁ wa₂} (rc₁ : RW c₁ wc₁) (rc₂ : RW c₂ wc₂) (ra₁ : RW a₁ wa₁) (ra₂ : RW a₂ wa₂)
    (Y : Scheme.{0}) (ρ : Y ⟶ D.G.left) (y : Y) (j : t.PP.L.ι) (i₁ : t₁.PP.L.ι) (i₂ : t₂.PP.L.ι) (k : D.PP.L.ι)
    (hj : a₁.φ (c₁.φ (ρ y)) ∈ t.PP.L.U j) (hj₂ : a₂.φ (c₂.φ (ρ y)) ∈ t.PP.L.U j) (h₁ : c₁.φ (ρ y) ∈ t₁.PP.L.U i₁)
    (h₂ : c₂.φ (ρ y) ∈ t₂.PP.L.U i₂) (hk : ρ y ∈ D.PP.L.U k) :
    gw wa₁ (ρ ≫ c₁.φ) y j i₁ * gw wc₁ ρ y i₁ k = gw wa₂ (ρ ≫ c₂.φ) y j i₂ * gw wc₂ ρ y i₂ k := by
  obtain ⟨W₁, g₁', p₁, T₁⟩ := exists_comp_rw c₁ a₁ rc₁ ra₁ rfl
  obtain ⟨W₂, g₂', p₂, T₂⟩ := exists_comp_rw c₂ a₂ rc₂ ra₂ hφ.symm
  have he : c₂.cm.e ≫ a₂.cm.e = c₁.cm.e ≫ a₁.cm.e := by
    rw [c₁.base, c₂.base, a₁.base, a₂.base]; exact hb.symm
  rw [he] at p₂
  have he' : eSec D.G ≫ c₁.φ ≫ a₁.φ = (c₁.cm.e ≫ a₁.cm.e) ≫ eSec t.G := by
    rw [← Category.assoc, c₁.cm.e_comm, Category.assoc, a₁.cm.e_comm, Category.assoc]
  have m₁ := (maps_iff W₁ _ (fun _ : PUnit => eSec t.G) _ D.PP.rig t.PP.rig (c₁.cm.e ≫ a₁.cm.e)
    (rigPullOf _ _ he' t.PP.L t.PP.rig) (rigPull_le _ _ he' t.PP.L) (fun _ => rfl)).2 p₁
  have m₂ := (maps_iff W₂ _ (fun _ : PUnit => eSec t.G) _ D.PP.rig t.PP.rig (c₁.cm.e ≫ a₁.cm.e)
    (rigPullOf _ _ he' t.PP.L t.PP.rig) (rigPull_le _ _ he' t.PP.L) (fun _ => rfl)).2 p₂
  have hA : IsAbelianScheme D.G := AbelianSchemeGerms.isAbelianScheme_of_proper D.G D.semi
  have e : W₁ = W₂ := iso_unique_of_rig hG D.G hA D.PP.isLB t.PP.isLB ((isGen_iff _).2 g₁') ((isGen_iff _).2 g₂') m₁ m₂
  subst e
  rw [← T₁ Y ρ y j i₁ k hj h₁ hk, ← T₂ Y ρ y j i₂ k hj₂ h₂ hk]
end GlobalTheory.TorRef
