-- Prove2me | solution 1 for GlobalTheory.ModFam.isFinite_of_full
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T10:16:38.349833+00:00
-- url     : https://prove2.me/submissions/92767523-db1f-4769-b4f2-36307f786f6b

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6a.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Splits
import Definitions.hex_42.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GtBaseChangeSt
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_27.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_TopAmpExists
import Definitions.hex_5e.hex_b6.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_ArcFamSt
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_9c.hex_d5.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_ImmersedBy
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_fa.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SemistableReduction__SemistableReductionSt_184d2c70c106979e
import Definitions.hex_9f.hex_a6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabMapCubical
import Definitions.hex_be.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAbelianSchemeOfIsGrpPullback
import Definitions.hex_97.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_RelAmpleOfLocallyOnBase
import Definitions.hex_f1.hex_70.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PushEquivSymmLeft
import Definitions.hex_91.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFormEqOne
import Definitions.hex_17.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFiniteEtaleLatticeTorsionHom
import Definitions.hex_77.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_RangeSubsetOfGeom
import Definitions.hex_a9.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsCoprimeZpow
import Definitions.hex_ac.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SpMapComp
import Definitions.hex_36.hex_49.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsReducedIsNormalSchemeIsLocallyNoetherianOfSmoo
import Definitions.hex_79.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CmModelCoefficientSubringDedekindCompatibleEmbed
import Definitions.hex_31.hex_37.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FullObjOfObj
import Definitions.hex_fb.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_GeometricallyReducedOfPerfectField
import Definitions.hex_a2.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSimilitudeOfAutModLevelIdealStatement
import Definitions.hex_5a.hex_82.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ModuliFiniteSurjectiveOverGenericFamily
import Theorems.hex_e0.hex_61.Thm_GlobalTheory_ModFam_fullObj_pull
import Theorems.hex_3a.hex_a2.Thm_GlobalTheory_ModFam_isLev_obj
import Theorems.hex_96.hex_17.Thm_GlobalTheory_ModFam_IsLev_push
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_41.hex_b0.Thm_GlobalTheory_ModFam_exists_closure
import Theorems.hex_11.hex_8c.Thm_GlobalTheory_ModFam_exists_sabPull
import Theorems.hex_78.hex_b5.Thm_GlobalTheory_ModFam_exists_cancel
import Theorems.hex_ef.hex_6d.Thm_GlobalTheory_ModFam_sec_cancel
import Theorems.hex_d9.hex_ec.Thm_GlobalTheory_AmpleLocal_IsLoc_unit
import Theorems.hex_74.hex_c7.Thm_GlobalTheory_Cartier_SecMaps_unique
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_a1.hex_bb.Thm_GlobalTheory_LevCover_M_pos
import Theorems.hex_8f.hex_76.Thm_GlobalTheory_LevCover_add_map_nsmul
import Theorems.hex_d5.hex_af.Thm_GlobalTheory_LevCover_datum_free
import Theorems.hex_0a.hex_3f.Thm_GlobalTheory_LevCover_nsmul_M_mem
import Theorems.hex_1c.hex_e9.Thm_GlobalTheory_LevelTwist_twist_ev
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_69.hex_d3.Thm_GlobalTheory_ObjComp_sec_cancel
import Theorems.hex_4a.hex_6d.Thm_GlobalTheory_ObjPull_secPull_left
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_66.hex_da.Thm_GlobalTheory_UU_CubWeil_unique
import Theorems.hex_84.hex_5b.Thm_GlobalTheory_UU_IsWt_add
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_27.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_unique
import Theorems.hex_19.hex_f7.Thm_GlobalTheory_exists_finiteEtale_latticeTorsionHom
import Theorems.hex_42.hex_6c.Thm_GlobalTheory_isReduced_isNormalScheme_isLocallyNoetherian_of_smooth_over_field
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_c4.hex_c1.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_add
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_0b.hex_d5.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_AbelianSchemeGerms_isAbelianScheme_of_proper
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_79.hex_ed.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_cancel
import Theorems.hex_76.hex_d2.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pullCubComp
import Theorems.hex_6d.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sabComp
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
attribute [local simp] GlobalTheory.LevelTwist.twist_ev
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
open GlobalTheory.Models GlobalTheory.ZM
open GlobalTheory GlobalTheory.ModFam
open GlobalTheory.LevCover GlobalTheory.ObjPull
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {S S' : Scheme.{0}}
namespace GlobalTheory.ModFam
theorem _root_.solution (hc : l.A.Coprime l.M) {n : ℕ} {β : RZ H n l.A →+* KA l}
    (hβ : IsInc (RZ H n l.A).subtype (KA l).val.toRingHom β) (Xo : Moduli D l) {s : S ⟶ Sp (KA l)} [IsSeparated s]
    {t : SAB H S} {lev : D.La → (𝟙_ (Over S) ⟶ t.G)} (o : FullObj D (s ≫ spMap β) t lev) (a : Xo.X ⟶ S)
    (ha : a ≫ s = Xo.s) (ν : SABMap Xo.univ.t t a) (hν : ∀ x, (Xo.univ.etaA x).left ≫ ν.φ = a ≫ (lev x).left) :
    IsFinite a := by
  have := Xo.smooth
  have hsm : Smooth Xo.s := SmoothOfRelativeDimension.smooth D.dim Xo.s
  have hred : IsReduced Xo.X := (isReduced_isNormalScheme_isLocallyNoetherian_of_smooth_over_field _ _ _ hsm).1
  have := o.proper
  have hG : IsAbelianScheme t.G := AbelianSchemeGerms.isAbelianScheme_of_proper t.G t.semi
  have hn : IsUnit (l.M : Γ(S, ⊤)) := by
    simpa using ((baseKA l).unit _ (M_pos l)).map ((Scheme.ΓSpecIso (CommRingCat.of (KA l))).inv ≫ s.appTop).hom
  obtain ⟨_, _⟩ := datum_free D
  obtain ⟨Z, et, _, -, hadd, hpow, huniv⟩ := exists_finiteEtale_latticeTorsionHom S t.G l.M D.La hG hn
  obtain ⟨χ, hχ, eχ⟩ := (isLev_obj Xo.univ).push ν
  obtain ⟨h, hh, -⟩ := huniv _ χ hχ.add fun x => by rw [← add_map_nsmul hχ.add, hχ.ker _ (nsmul_M_mem l x)]
  obtain ⟨V, i, j, _, _, hj, hi⟩ := exists_closure (T := Xo.X) h.left
  have hja : j ≫ i ≫ Z.hom = a := by rw [← Category.assoc, hj]; exact Over.w h
  let i' : Over.mk (i ≫ Z.hom) ⟶ Z := Over.homMk i rfl
  have hV := IsLev.closure hG hn hadd hpow h (by simpa only [hh] using hχ) i' hi
  obtain ⟨tV, ⟨m⟩⟩ := exists_sabPull (i ≫ Z.hom) t
  obtain ⟨χV, hχV, eV⟩ := hV.pull m
  have oV : FullObj D (((i ≫ Z.hom) ≫ s) ≫ spMap β) tV _ :=
    (Category.assoc (i ≫ Z.hom) s (spMap β)).symm ▸ fullObj_pull o m
  obtain ⟨g, ⟨hg, ⟨p⟩⟩, -⟩ := Xo.rep V _ inferInstance (objOfFull hc hβ oV hχV)
  obtain ⟨q, hq⟩ := exists_cancel hja m ν
  have q1 : ∀ x, (Xo.univ.eta x).left ≫ q.φ = j ≫ (χV x).left := fun x => sec_cancel m q _ _ (by
    rw [← hq, ← eχ, ← eV, ← hh, Over.comp_left, Over.comp_left, ← hj]
    exact Category.assoc _ _ _)
  have q2 : ∀ x, (Xo.univ.etaA x).left ≫ q.φ = j ≫ (ObjPull.secPull m.cart (lev x)).left := fun x =>
    sec_cancel m q _ _ (by
      rw [← hq, hν, ← hja]
      exact (Category.assoc _ _ _).trans (congrArg (j ≫ ·) (secPull_left m.cart _).symm))
  obtain ⟨r, hr⟩ := sabComp pullCubComp E H _ _ _ _ _ _ _ _ p.toSABMap q
  have hjg : j ≫ g = 𝟙 _ := (Xo.rep _ _ hred Xo.univ).unique
    ⟨by rw [Category.assoc, hg, ← Category.assoc, hja, ha], ⟨⟨r, fun x => by
        refine (congrArg _ hr).trans (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (q1 x))).trans ?_)
        exact (Category.assoc _ _ _).trans ((congrArg (j ≫ ·) (p.eta x)).trans (Category.assoc _ _ _).symm), fun x => by
        refine (congrArg _ hr).trans (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (q2 x))).trans ?_)
        exact (Category.assoc _ _ _).trans ((congrArg (j ≫ ·) (p.etaA x)).trans (Category.assoc _ _ _).symm)⟩⟩⟩
    ⟨Category.id_comp _, ⟨⟨LevelTwist.sabMapId _, fun _ => (Category.comp_id _).trans (Category.id_comp _).symm,
      fun _ => (Category.comp_id _).trans (Category.id_comp _).symm⟩⟩⟩
  have : IsSeparated (g ≫ Xo.s) := by rw [hg]; infer_instance
  have : IsSeparated g := IsSeparated.of_comp g Xo.s
  have : IsClosedImmersion (j ≫ g) := by rw [hjg]; infer_instance
  have : IsClosedImmersion j := IsClosedImmersion.of_comp j g
  rw [← hja]
  infer_instance
end GlobalTheory.ModFam
