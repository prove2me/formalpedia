-- Prove2me | solution 1 for GlobalTheory.ArcDataDescent.exists_desc_pol
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T11:15:45.992499+00:00
-- url     : https://prove2.me/submissions/930ef40d-8dfb-4983-bba7-c93b09dec95f

import Mathlib
import Definitions.hex_54.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TranslationBySection
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_43.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricallyIntegralIffGeometricallyConnectedOf
import Definitions.hex_1c.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGtExtOfTorsion
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_fb.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_GeometricallyReducedOfPerfectField
import Definitions.hex_56.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_IsPullbackOfFpqcLeft
import Definitions.hex_6f.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsGenOfFieldExtension
import Definitions.hex_c9.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PolAVIsoExtendsOfIsIntegrallyClosed
import Definitions.hex_59.hex_42.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsRigidifiedIso
import Definitions.hex_ef.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsoEqOfMapsAlongSection
import Definitions.hex_60.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsDescOfPoints
import Theorems.hex_40.hex_9b.Thm_GlobalTheory_ArcDataDescent_exists_desc_of_points
import Theorems.hex_14.hex_ed.Thm_GlobalTheory_ArcDataDescent_ext_of_injective
import Theorems.hex_bf.hex_0d.Thm_GlobalTheory_ArcDataDescent_lbIso_pull
import Theorems.hex_1e.hex_3f.Thm_GlobalTheory_ArcDataDescent_lbIso_pull_pull
import Theorems.hex_da.hex_58.Thm_GlobalTheory_ArcDataDescent_exists_polPull
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_ef.hex_10.Thm_GlobalTheory_FieldTriv_exists_gen_of_field_extension
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_ce.hex_3f.Thm_GlobalTheory_geometricallyReduced_of_smooth
import Theorems.hex_46.hex_25.Thm_GlobalTheory_isGrpPullback_of_fpqc
import Theorems.hex_1c.hex_08.Thm_GlobalTheory_polAV_iso_extends_of_isIntegrallyClosed
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_90.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_comp
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_da.hex_62.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_cancel
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_d9.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gen_chartPull
import Theorems.hex_77.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_grpPullback_iso
import Theorems.hex_58.hex_e5.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_of_iso
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
import Theorems.hex_16.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_spMap_comp
import Theorems.hex_51.hex_e3.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_div
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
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
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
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
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.LN
noncomputable section
open GlobalTheory GlobalTheory.ArcDataDescent
set_option maxHeartbeats 1600000
namespace GlobalTheory.ArcDataDescent
theorem _root_.solution (hL : Laws) (h2 : Laws2) (hH : HomExtSt) {O' R V : Type} [CommRing O'] [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [IsIntegrallyClosed R] [IsLocalRing R] [CharZero R] [CommRing V] [IsDomain V] (f : O' →+* R)
    {g : R →+* V} (hg : Function.Injective g) (P₀ : PolAV (Sp O')) (P : PolAV (Sp R)) (P' : PolAV (Sp V))
    {Φ : P'.A.left ⟶ P.A.left} {φ' : P'.A.left ⟶ P₀.A.left} (gp : IsGrpPullback P'.A P.A (spMap g) Φ)
    (gp' : IsGrpPullback P'.A P₀.A (spMap (g.comp f)) φ') (w : LBIso P'.L (P.L.pull Φ)) (w' : LBIso P'.L (P₀.L.pull φ'))
    (H : ∀ (F : Type) [Field F] [IsAlgClosed F] (i₁ i₂ : V →+* F), Function.Injective i₁ → Function.Injective i₂ →
      ∀ x₁ x₂ : Sp F ⟶ P'.A.left, x₁ ≫ P'.A.hom = spMap i₁ → x₂ ≫ P'.A.hom = spMap i₂ → x₁ ≫ Φ = x₂ ≫ Φ →
      x₁ ≫ φ' = x₂ ≫ φ') :
    ∃ φ : P.A.left ⟶ P₀.A.left, IsGrpPullback P.A P₀.A (spMap f) φ ∧ Φ ≫ φ = φ' ∧ LBIso P.L (P₀.L.pull φ) := by
  let gam : FractionRing R →+* FractionRing V :=
    IsFractionRing.lift (g := (algebraMap V (FractionRing V)).comp g) ((IsFractionRing.injective V _).comp hg)
  have hgam : ∀ r, gam (algebraMap R _ r) = algebraMap V _ (g r) := fun r => IsFractionRing.lift_algebraMap _ r
  have sq : spMap gam ≫ jK R = jK V ≫ spMap g :=
    (spMap_comp _ gam).symm.trans ((congrArg spMap (RingHom.ext hgam)).trans (spMap_comp g _))
  have := P.isAb.smooth
  have := P.isAb.proper
  have := P'.isAb.smooth
  have := P₀.isAb.proper
  let AK := (Over.pullback (jK R)).obj P.A
  let AL := (Over.pullback (jK V)).obj P'.A
  have gK : IsGrpPullback AK P.A (jK R) (pullback.fst P.A.hom (jK R)) := isGrpPullback_pullback P.A (jK R)
  have gL : IsGrpPullback AL P'.A (jK V) (pullback.fst P'.A.hom (jK V)) := isGrpPullback_pullback P'.A (jK V)
  have gL' : IsGrpPullback AL P.A (spMap gam ≫ jK R) (pullback.fst P'.A.hom (jK V) ≫ Φ) := (gL.comp gp).congr sq.symm rfl
  obtain ⟨π, hπ₁, hπ₂⟩ : ∃ π : AL.left ⟶ AK.left, π ≫ pullback.fst P.A.hom (jK R) = pullback.fst P'.A.hom (jK V) ≫ Φ ∧
      π ≫ AK.hom = AL.hom ≫ spMap gam :=
    ⟨gK.1.lift _ (AL.hom ≫ spMap gam) (gL'.1.w.trans (Category.assoc _ _ _).symm), gK.1.lift_fst _ _ _, gK.1.lift_snd _ _ _⟩
  have gπ : IsGrpPullback AL AK (spMap gam) π := gK.cancel (gL'.congr rfl hπ₁.symm) hπ₂
  have sL : Smooth AL.hom := MorphismProperty.of_isPullback gL.1 inferInstance
  have : GeometricallyReduced AL.hom := geometricallyReduced_of_smooth _
  have : IsReduced AL.left := GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian AL.hom
  have bs : (pullback.fst P'.A.hom (jK V) ≫ φ') ≫ P₀.A.hom = π ≫ AK.hom ≫ jK R ≫ spMap f := by
    rw [Category.assoc, gp'.1.w, ← Category.assoc, gL.1.w, reassoc_of% hπ₂, reassoc_of% sq, spMap_comp, Category.assoc]
  obtain ⟨ψ, hψ⟩ := exists_desc_of_points gam gπ.1 P₀.A.hom (pullback.fst P'.A.hom (jK V) ≫ φ') _ bs
    (fun F _ _ x₁ x₂ hx => by
      obtain ⟨j₁, e₁⟩ := Spec.map_surjective (x₁ ≫ AL.hom)
      obtain ⟨j₂, e₂⟩ := Spec.map_surjective (x₂ ≫ AL.hom)
      have k : ∀ (x : Sp F ⟶ AL.left) (j : CommRingCat.of (FractionRing V) ⟶ CommRingCat.of F), Spec.map j = x ≫ AL.hom →
          (x ≫ pullback.fst P'.A.hom (jK V)) ≫ P'.A.hom = spMap (j.hom.comp (algebraMap V (FractionRing V))) :=
        fun x j e => by
          rw [Category.assoc, gL.1.w, ← Category.assoc, ← e, spMap_comp]; rfl
      simpa only [Category.assoc] using H F _ _ (j₁.hom.injective.comp (IsFractionRing.injective V _))
        (j₂.hom.injective.comp (IsFractionRing.injective V _)) _ _ (k x₁ j₁ e₁) (k x₂ j₂ e₂)
        (by rw [Category.assoc, Category.assoc, ← hπ₁, reassoc_of% hx]))
  have f₁ : Flat (spMap gam) := inferInstance
  have f₂ : Surjective (spMap gam) := ⟨fun y => ⟨default, Subsingleton.elim _ _⟩⟩
  have : Flat π := MorphismProperty.of_isPullback gπ.1.flip f₁
  have : Surjective π := MorphismProperty.of_isPullback gπ.1.flip f₂
  have : Epi π := Flat.epi_of_flat_of_surjective _
  have gψ : IsGrpPullback AK P₀.A (jK R ≫ spMap f) ψ :=
    isGrpPullback_of_fpqc _ _ _ _ (spMap gam) P₀.A AK AL π ψ f₁ f₂ inferInstance gπ
      ((gL.comp gp').congr (by rw [reassoc_of% sq, spMap_comp]) hψ.symm)
      (by rw [← cancel_epi π, ← Category.assoc, hψ, bs])
  have ab : IsAbelianScheme AK := ⟨by have := P.isAb.comm; infer_instance, MorphismProperty.of_isPullback gK.1 inferInstance,
    MorphismProperty.of_isPullback gK.1 inferInstance, MorphismProperty.of_isPullback gK.1 P.isAb.geomConnected⟩
  have lK := pull_isLB P.isLB (pullback.fst P.A.hom (jK R))
  have l₀ := pull_isLB P₀.isLB ψ
  have wK : LBIso (P.L.pull (pullback.fst P.A.hom (jK R))) (P₀.L.pull ψ) := by
    refine FieldTriv.exists_gen_of_field_extension _ _ gam AK ab _ π AL.hom gπ.1 _ (LB.isLB_div l₀ lK) ?_
    have u : LBIso ((P.L.pull (pullback.fst P.A.hom (jK R))).pull π) ((P₀.L.pull ψ).pull π) :=
      LBIso.trans (pull_isLB lK _) (pull_isLB P.isLB _) (pull_isLB l₀ _) (lbIso_pull_pull P.isLB _ π rfl)
        (LBIso.trans (pull_isLB P.isLB _) (pull_isLB P'.isLB _) (pull_isLB l₀ _)
          (LBIso.symm (lbIso_pull w (pullback.fst P'.A.hom (jK V)) hπ₁))
          (LBIso.trans (pull_isLB P'.isLB _) (pull_isLB P₀.isLB _) (pull_isLB l₀ _)
            (lbIso_pull w' (pullback.fst P'.A.hom (jK V)) hψ) (LBIso.symm (lbIso_pull_pull P₀.isLB ψ π rfl))))
    obtain ⟨t, ht⟩ := u
    exact gen_chartPull (chartQuot _ _ π) t ht
  obtain ⟨P₁, g₁, gp₁, w₁⟩ := exists_polPull hL.polBaseChange (spMap f) P₀
  obtain ⟨e, me, he⟩ := grpPullback_iso gψ ((isGrpPullback_pullback P₁.A (jK R)).comp gp₁)
  obtain ⟨Ψ, mΨ, hΨ, wΨ⟩ := polAV_iso_extends_of_isIntegrallyClosed hL h2 R P₁ P e me
    (LBIso.trans lK l₀ (pull_isLB P₁.isLB _) wK
      (LBIso.symm (lbIso_pull w₁ _ (he.symm.trans (Category.assoc _ _ _).symm)))) hH
  have hΨ' : pullback.fst P.A.hom (jK R) ≫ Ψ.hom.left = e.hom.left ≫ pullback.fst P₁.A.hom (jK R) := by
    rw [← hΨ]; exact (pullback.lift_fst _ _ _).symm
  have gφ : IsGrpPullback P.A P₀.A (spMap f) (Ψ.hom.left ≫ g₁) :=
    ((isGrpPullback_of_iso Ψ).comp gp₁).congr (Category.id_comp _) rfl
  refine ⟨Ψ.hom.left ≫ g₁, gφ, ?_,
    LBIso.trans P.isLB (pull_isLB P₁.isLB _) (pull_isLB P₀.isLB _) wΨ (lbIso_pull w₁ _ rfl)⟩
  refine ext_of_injective (IsFractionRing.injective V (FractionRing V)) gL.1 P₀.A.hom ?_ ?_
  · rw [Category.assoc, gφ.1.w, ← Category.assoc, gp.1.w, gp'.1.w, spMap_comp, Category.assoc]
  · rw [← hψ, ← he, ← reassoc_of% hπ₁, reassoc_of% hΨ']
end GlobalTheory.ArcDataDescent
