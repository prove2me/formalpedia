-- Prove2me | solution 1 for GlobalTheory.TripleGlue.exists_sab_glue
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T06:08:02.094296+00:00
-- url     : https://prove2.me/submissions/273ec02e-bcf4-4e8e-bb5a-603010bbd998

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6a.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Splits
import Definitions.hex_42.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GtBaseChangeSt
import Definitions.hex_92.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_AuxiliaryInertOddPrime
import Definitions.hex_c4.hex_6b.Def_Development_AbelianVarietyTheory_Statements_HeckeInFamilies_GenericMemChart
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_9a.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EqOneOfAppLESectionEqOne
import Definitions.hex_60.hex_77.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SmoothGeometricallyIntegralAbLocusTensorObj
import Definitions.hex_58.hex_03.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsGenOfRigid
import Definitions.hex_be.hex_61.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CubicalStructureAndSymmetricOfCubeGen
import Definitions.hex_99.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabMapOfLbIso
import Definitions.hex_0c.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsGlueTwo
import Definitions.hex_b0.hex_22.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_MemOfMemImage
import Definitions.hex_d5.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsTripleGlueTwoOpens
import Theorems.hex_ca.hex_bf.Thm_GlobalTheory_TripleGlue_cls_cubeLB
import Theorems.hex_e9.hex_09.Thm_GlobalTheory_TripleGlue_isLB_cubeLB
import Theorems.hex_95.hex_bd.Thm_GlobalTheory_TripleGlue_pull_cub
import Theorems.hex_07.hex_2c.Thm_GlobalTheory_TripleGlue_pull_one
import Theorems.hex_43.hex_bf.Thm_GlobalTheory_TripleGlue_cub_one
import Theorems.hex_55.hex_a2.Thm_GlobalTheory_TripleGlue_eq_zero_of_cover
import Theorems.hex_f1.hex_3e.Thm_GlobalTheory_TripleGlue_local_identities
import Theorems.hex_67.hex_09.Thm_GlobalTheory_TripleGlue_isReduced_of_cover
import Theorems.hex_8a.hex_d3.Thm_GlobalTheory_TripleGlue_mem_genericPoints_open
import Theorems.hex_b3.hex_e5.Thm_GlobalTheory_TripleGlue_pull_rigidify
import Theorems.hex_69.hex_74.Thm_GlobalTheory_CechPic_pull_comp
import Theorems.hex_66.hex_a1.Thm_GlobalTheory_CubeGen_cubical_and_symmetric
import Theorems.hex_a4.hex_19.Thm_GlobalTheory_GlueTwoLB_glue
import Theorems.hex_57.hex_ab.Thm_GlobalTheory_GroupGlue_MulCompat_inv
import Theorems.hex_ba.hex_35.Thm_GlobalTheory_GroupGlue_exists_glue_two
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_e4.hex_a8.Thm_GlobalTheory_exists_sabMap_of_lbIso
import Theorems.hex_12.hex_2e.Thm_GlobalTheory_grpObj_geometricallyIntegral_of_smooth
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_7d.hex_76.Thm_GlobalTheory_smooth_geometricallyIntegral_abLocus_tensorObj
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_51.hex_e4.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_abLocusOne
import Theorems.hex_ca.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_abLocus_pullback
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
import Theorems.hex_4a.hex_f3.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_glue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct Pointwise
open GlobalTheory.Models
open GlobalTheory GlobalTheory.TripleGlue
open GlobalTheory.CechPic
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
namespace GlobalTheory.TripleGlue
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (X : Scheme.{0}) (U V : X.Opens) (t₁ : SAB H U.toScheme) (t₂ : SAB H V.toScheme) (t₀ : SAB H (U ⊓ V).toScheme) (m₁ : SABMap t₀ t₁ (X.homOfLE inf_le_left)) (m₂ : SABMap t₀ t₂ (X.homOfLE inf_le_right)), U ⊔ V = ⊤ → (IsReduced U.toScheme ∧ genericPoints U.toScheme ⊆ abLocus t₁.G) → (IsReduced V.toScheme ∧ genericPoints V.toScheme ⊆ abLocus t₂.G) → ∃ (t : SAB H X) (n₁ : SABMap t₁ t U.ι) (n₂ : SABMap t₂ t V.ι), m₁.φ ≫ n₁.φ = m₂.φ ≫ n₂.φ := by
  intro E _ _ _ H X U V t₁ t₂ t₀ m₁ m₂ hUV h₁ h₂
  obtain ⟨G, _, a, ψ₁, ψ₂, hG, gp₁, gp₂, hφ, ha⟩ := GlobalTheory.GroupGlue.exists_glue_two (𝓞 E) X U V t₁.G t₂.G t₀.G t₁.act t₂.act t₀.act
    m₁.φ m₂.φ hUV t₁.semi t₂.semi m₁.cart m₂.cart fun x => ⟨m₁.act x, m₂.act x⟩
  have := hG.comm
  have o₁ : IsOpenImmersion ψ₁ := MorphismProperty.of_isPullback gp₁.1.flip inferInstance
  have o₂ : IsOpenImmersion ψ₂ := MorphismProperty.of_isPullback gp₂.1.flip inferInstance
  have sq : IsPullback m₁.φ m₂.φ ψ₁ ψ₂ := by
    have big := m₁.cart.1.paste_vert (isPullback_opens_inf U V)
    rw [← m₂.cart.1.w, ← gp₁.1.w] at big
    exact big.of_bot hφ gp₂.1
  have cov : Set.range ψ₁ ∪ Set.range ψ₂ = Set.univ := by
    refine Set.eq_univ_of_forall fun g => ?_
    have hx : G.hom g ∈ U ⊔ V := hUV ▸ trivial
    rcases hx with hx | hx
    · obtain ⟨z, hz, -⟩ := Scheme.exists_preimage_of_isPullback gp₁.1 g ⟨_, hx⟩ rfl
      exact .inl ⟨z, hz⟩
    · obtain ⟨z, hz, -⟩ := Scheme.exists_preimage_of_isPullback gp₂.1 g ⟨_, hx⟩ rfl
      exact .inr ⟨z, hz⟩
  obtain ⟨w₁, hw₁, -⟩ := m₁.lin
  obtain ⟨w₂, hw₂, -⟩ := m₂.lin
  obtain ⟨L, hL, i₁, i₂⟩ := GlobalTheory.GlueTwoLB.glue G.left t₀.G.left t₁.G.left t₂.G.left ψ₁ ψ₂ m₁.φ m₂.φ t₁.PP.L t₂.PP.L o₁ o₂
    sq cov t₁.PP.isLB t₂.PP.isLB (LBIso.trans (pull_isLB t₁.PP.isLB _) t₀.PP.isLB (pull_isLB t₂.PP.isLB _)
      (LBIso.symm ⟨w₁, hw₁⟩) ⟨w₂, hw₂⟩)
  obtain ⟨M, hM, hc⟩ := cls_surj (cls L hL - pull ((toUnit G).left ≫ eSec G) (cls L hL))
  have c₁ : pull ψ₁ (cls M hM) = cls t₁.PP.L t₁.PP.isLB :=
    hc ▸ pull_rigidify gp₁ _ t₁.PP ((cls_eq_iff _ (pull_isLB hL _)).2 i₁)
  have c₂ : pull ψ₂ (cls M hM) = cls t₂.PP.L t₂.PP.isLB :=
    hc ▸ pull_rigidify gp₂ _ t₂.PP ((cls_eq_iff _ (pull_isLB hL _)).2 i₂)
  have c₀ : pull (eSec G) (cls M hM) = 0 := by
    have e : eSec G ≫ (toUnit G).left = 𝟙 _ := Over.w η[G]
    rw [hc, map_sub, ← pull_comp, ← Category.assoc, e, Category.id_comp, sub_self]
  obtain ⟨ρ, hρ⟩ := (cls_eq_zero_iff (pull_isLB hM _)).1 c₀
  let PP : RigLB G := ⟨M, ρ, hM, hρ⟩
  have hr : IsReduced X := by
    have := h₁.1
    have := h₂.1
    exact isReduced_of_cover hUV
  have hab : genericPoints X ⊆ abLocus G := fun x hx => by
    have hx' : x ∈ U ⊔ V := hUV ▸ trivial
    rcases hx' with hx' | hx'
    · exact (abLocus_pullback abLocusOne hG gp₁.1 ⟨x, hx'⟩).2 (h₁.2 (mem_genericPoints_open U ⟨x, hx'⟩ hx))
    · exact (abLocus_pullback abLocusOne hG gp₂.1 ⟨x, hx'⟩).2 (h₂.2 (mem_genericPoints_open V ⟨x, hx'⟩ hx))
  have a₁ := hG.smooth
  have := hG.geomConnected
  have b₁ := GlobalTheory.grpObj_geometricallyIntegral_of_smooth X G
  obtain ⟨a₂, b₂, d₂⟩ := GlobalTheory.smooth_geometricallyIntegral_abLocus_tensorObj X G G a₁ a₁ b₁ b₁
  have g₂ := (Set.subset_inter hab hab).trans d₂
  obtain ⟨a₃, b₃, d₃⟩ := GlobalTheory.smooth_geometricallyIntegral_abLocus_tensorObj X G _ a₁ a₂ b₁ b₂
  have g₃ := (Set.subset_inter hab g₂).trans d₃
  obtain ⟨p₁, q₁, r₁, s₁⟩ := local_identities a (cls M hM) t₁ gp₁ (fun x => (ha x).1) c₁
  obtain ⟨p₂, q₂, r₂, s₂⟩ := local_identities a (cls M hM) t₂ gp₂ (fun x => (ha x).2) c₂
  have one_act : ∀ b, (1 : 𝟙_ (Over X) ⟶ G) ≫ a.act b = 1 := fun b => by
    have := a.hom b
    exact MonObj.one_comp _
  have z₀ : pull (1 : 𝟙_ (Over X) ⟶ G).left (cls M hM) = 0 := pull_one c₀
  have p := eq_zero_of_cover (G3 G) (lift 1 (lift 1 1)) a₃ b₃ hr g₃ hUV _
    ((pull_cub _ _ _).trans (cub_one (fun i => by fin_cases i <;> simp [x3]) c₀)) p₁ p₂
  have q := eq_zero_of_cover G 1 a₁ b₁ hr hab hUV _ (by
    have e : (1 : 𝟙_ (Over X) ⟶ G) ≫ GrpObj.inv (X := G) = 1 := (Hom.inv_def _).symm.trans inv_one
    rw [map_sub, ← pull_comp, ← Over.comp_left, e, sub_self]) q₁ q₂
  have r := fun b => eq_zero_of_cover (G ⊗ G) (lift 1 1) a₂ b₂ hr g₂ hUV _ (by
    rw [map_sub, pull_cub, pull_cub, cub_one (fun i => by fin_cases i <;> simp [one_act]) c₀,
      cub_one (fun i => by fin_cases i <;> simp [one_act]) c₀, sub_self]) (r₁ b) (r₂ b)
  have s := eq_zero_of_cover G 1 a₁ b₁ hr hab hUV _ (by
    rw [map_sub, pull_cub, cub_one (fun i => by fin_cases i <;> simp [one_act]) c₀, z₀, sub_self]) s₁ s₂
  obtain ⟨k₁, k₂⟩ := GlobalTheory.CubeGen.cubical_and_symmetric X G PP hG ⟨hr, hab⟩
  obtain ⟨cb⟩ := k₁ ((cls_eq_zero_iff (isLB_cubeLB _ hM)).1 ((cls_cubeLB _ hM _).trans p))
  let t : SAB H X :=
    { G := G, semi := hG, act := a, PP := PP, cub := cb
      sym := k₂ ((cls_eq_iff hM (pull_isLB hM _)).1 (sub_eq_zero.1 q))
      adj := fun b => (cls_eq_iff (isLB_cubeLB _ hM) (isLB_cubeLB _ hM)).1
        ((cls_cubeLB _ hM _).trans ((sub_eq_zero.1 (r b)).trans (cls_cubeLB _ hM _).symm))
      prim := (cls_eq_iff hM (isLB_cubeLB _ hM)).1 ((sub_eq_zero.1 s).trans (cls_cubeLB _ hM _).symm) }
  obtain ⟨n₁, hn₁⟩ := GlobalTheory.exists_sabMap_of_lbIso E H X U t t₁ U.ι ψ₁ h₁ gp₁ (fun x => (ha x).1)
    ((cls_eq_iff t₁.PP.isLB (pull_isLB hM _)).1 c₁.symm)
  obtain ⟨n₂, hn₂⟩ := GlobalTheory.exists_sabMap_of_lbIso E H X V t t₂ V.ι ψ₂ h₂ gp₂ (fun x => (ha x).2)
    ((cls_eq_iff t₂.PP.isLB (pull_isLB hM _)).1 c₂.symm)
  exact ⟨t, n₁, n₂, by rw [hn₁, hn₂]; exact hφ⟩
end GlobalTheory.TripleGlue
