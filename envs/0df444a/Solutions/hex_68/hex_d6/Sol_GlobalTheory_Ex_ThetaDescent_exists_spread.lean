-- Prove2me | solution 1 for GlobalTheory.Ex.ThetaDescent.exists_spread
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T22:59:38.291477+00:00
-- url     : https://prove2.me/submissions/65fe2e55-a538-482a-a28c-116b3ed086fc

import Mathlib
import Definitions.hex_fb.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CharZeroOfIsPrimitiveRoot
import Definitions.hex_01.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HasThetaConstantsIffOfThetaLevelPullback
import Definitions.hex_94.hex_73.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HasThetaConstantsRingBaseChange
import Definitions.hex_ee.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaConstantsLocallyOnBase
import Definitions.hex_a7.hex_27.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaConstantsUniqueUpToUnit
import Definitions.hex_17.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFiniteEtaleLatticeTorsionHom
import Definitions.hex_f1.hex_70.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PushEquivSymmLeft
import Definitions.hex_f8.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsTateIsoZetaEq
import Definitions.hex_90.hex_42.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsAlternatingSkewNatural
import Definitions.hex_7c.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsTateIsoOfLevel
import Theorems.hex_5d.hex_9c.Thm_GlobalTheory_Ex_ThetaDescent_exists_retract
import Theorems.hex_92.hex_aa.Thm_GlobalTheory_Ex_ThetaDescent_isThetaPt_unit_mul
import Theorems.hex_86.hex_d3.Thm_GlobalTheory_Ex_ThetaDescent_exists_affine
import Theorems.hex_d1.hex_0a.Thm_GlobalTheory_Ex_ThetaDescent_finite_range
import Theorems.hex_73.hex_37.Thm_GlobalTheory_Ex_ThetaDescent_appTop_fnA
import Theorems.hex_7e.hex_ca.Thm_GlobalTheory_Ex_ThetaDescent_fnA_bijective
import Theorems.hex_8c.hex_c6.Thm_GlobalTheory_Ex_ThetaDescent_appTop_injective
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_d5.hex_a4.Thm_GlobalTheory_AmpleLocal_Sc_pow
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_de.hex_32.Thm_GlobalTheory_Ex_Roots_pow
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_ca.hex_b9.Thm_GlobalTheory_HasQExpansion_pow
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_32.hex_27.Thm_GlobalTheory_IsGenerated_pow
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_1c.hex_e9.Thm_GlobalTheory_LevelTwist_twist_ev
import Theorems.hex_b3.hex_13.Thm_GlobalTheory_PrincipalDatum_act_tmul
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_b8.hex_3e.Thm_GlobalTheory_PushInv_exists_affine
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_db.hex_65.Thm_GlobalTheory_Retract_exists_affine
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_39.hex_f0.Thm_GlobalTheory_ThetaBaseChange_isThetaPt_pull
import Theorems.hex_44.hex_80.Thm_GlobalTheory_ThetaUniq_exists_unit_over
import Theorems.hex_39.hex_7f.Thm_GlobalTheory_ThetaUniq_isThetaPtOver_of_local
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_19.hex_f7.Thm_GlobalTheory_exists_finiteEtale_latticeTorsionHom
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_90.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_comp
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_16.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_spMap_comp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.LevelTwist.twist_ev
attribute [local simp] GlobalTheory.PrincipalDatum.act_tmul
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
noncomputable section
open GlobalTheory GlobalTheory.Ex GlobalTheory.Ex.ThetaDescent
namespace GlobalTheory.Ex.ThetaDescent
theorem _root_.solution (hG : GlobalFnsSt) (hB : SecBaseChangeAnySt) {F K κ : Type} [Field F] [Field K] [IsAlgClosed K]
    [Field κ] {S : Scheme.{0}} (sF : S ⟶ Sp F) [LocallyOfFiniteType sF] (P : PolAV S) (b : F →+* K) (i : K →+* κ)
    (y : Sp κ ⟶ S) (hy : y ≫ sF = spMap (i.comp b)) {La : Type} [AddCommGroup La] [Module.Free ℤ La]
    [Module.Finite ℤ La] (m : ℕ) (hm : Odd m) (hu : IsUnit (m : Γ(S, ⊤))) (x : La → (Over.mk y ⟶ P.A))
    (hadd : ∀ a c, x (a + c) = x a * x c) (hpow : ∀ a, x a ^ m ^ 2 = 1) (v : La → K)
    (hv : IsThetaPt P m x fun a => fnOf (i (v a))) :
    ∃ (A : Type) (_ : CommRing A) (_ : IsDomain A) (j : A →+* κ) (s : A →+* K) (k : K →+* A) (t : Sp A ⟶ S)
      (J : Over.mk y ⟶ Over.mk t) (xA : La → (Over.mk t ⟶ P.A)), Function.Injective j ∧ j.comp k = i ∧
      (∀ x, s (k x) = x) ∧ J.left = spMap j ∧ t ≫ sF = spMap (k.comp b) ∧ (∀ a, J ≫ xA a = x a) ∧
      IsThetaPt P m xA fun a => fnA (k (v a)) := by
  haveI := P.isAb.comm
  obtain ⟨Z, et, hfin, -, eadd, epow, huniv⟩ := GlobalTheory.exists_finiteEtale_latticeTorsionHom S P.A (m ^ 2) La P.isAb
    (by rw [Nat.cast_pow]; exact hu.pow 2)
  obtain ⟨h, hh, -⟩ := huniv _ x hadd hpow
  obtain ⟨W, hW, x₀, r, hp, hr, w, hw⟩ := exists_affine hG hB P m hm hu et
    (finite_range (pow_ne_zero 2 hm.pos.ne') et eadd epow) epow (h.left (IsLocalRing.closedPoint κ))
  obtain ⟨y', hy'⟩ : ∃ y' : Sp κ ⟶ Sp Γ(Z.left, W), y' ≫ hW.fromSpec = h.left :=
    ⟨IsOpenImmersion.lift hW.fromSpec h.left (by
      rw [hW.range_fromSpec]
      rintro _ ⟨q, rfl⟩
      rwa [Subsingleton.elim (α := PrimeSpectrum κ) q (IsLocalRing.closedPoint κ)]), IsOpenImmersion.lift_fac _ _ _⟩
  obtain ⟨φ, rfl⟩ : ∃ φ : Γ(Z.left, W) →+* κ, spMap φ = y' := ⟨(Spec.preimage y').hom, Spec.map_preimage y'⟩
  obtain ⟨g, hg⟩ : ∃ g : F →+* Γ(Z.left, W), spMap g = x₀ ≫ sF :=
    ⟨(Spec.preimage (x₀ ≫ sF)).hom, Spec.map_preimage _⟩
  have hx₀ : hW.fromSpec ≫ Z.hom = x₀ := hr ▸ Over.w r
  have hφ : spMap φ ≫ x₀ = y := by rw [← hx₀, ← Category.assoc, hy']; exact Over.w h
  have hgf : g.FiniteType := (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType) (φ := CommRingCat.ofHom g)).1 (by
    change LocallyOfFiniteType (spMap g)
    rw [hg, ← hx₀]
    infer_instance)
  have hφg : φ.comp g = i.comp b := by
    have : spMap (φ.comp g) = spMap (i.comp b) := by rw [spMap_comp, hg, ← Category.assoc, hφ, hy]
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective this)
  have aff : ∀ {A : Type} [CommRing A] (t : Sp A ⟶ S), IsAffine (Over.mk t).left := fun t =>
    inferInstanceAs (IsAffine (Spec _))
  let hκ : Over.mk y ⟶ Over.mk x₀ := Over.homMk (spMap φ) hφ
  have eκ : hκ ≫ r = h := Over.OverMorphism.ext ((congrArg (spMap φ ≫ ·) hr).trans hy')
  haveI := aff x₀
  haveI := aff y
  have w₁ := ThetaBaseChange.isThetaPt_pull P hB hκ hw
  simp only [← Category.assoc, eκ, hh] at w₁
  haveI : IsLocalRing Γ((Over.mk y).left, ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of κ)).commRingCatIsoToRingEquiv.symm.isLocalRing
  obtain ⟨u, hu₁⟩ := ThetaUniq.exists_unit_over hG P hm (ThetaUniq.isThetaPtOver_of_local P y w₁)
    (ThetaUniq.isThetaPtOver_of_local P y hv)
  obtain ⟨u₀, hu₀⟩ := (fnA_bijective κ).2 u.val
  have hne : u₀ ≠ 0 := fun h0 => u.ne_zero (hu₀.symm.trans (h0 ▸ map_zero _))
  obtain ⟨A, _, _, j, s, k, ψ, u', hj, h₁, h₂, h₃, h₄⟩ := exists_retract g hgf b i φ hφg (Units.mk0 u₀ hne)
  let hA : Over.mk (spMap ψ ≫ x₀) ⟶ Over.mk x₀ := Over.homMk (spMap ψ) rfl
  have e₁ : spMap j ≫ spMap ψ = spMap φ := by rw [← spMap_comp, h₁]
  let J : Over.mk y ⟶ Over.mk (spMap ψ ≫ x₀) := Over.homMk (spMap j) (by
    change spMap j ≫ spMap ψ ≫ x₀ = y
    rw [← Category.assoc, e₁, hφ])
  have eJ : J ≫ hA = hκ := Over.OverMorphism.ext e₁
  haveI := aff (spMap ψ ≫ x₀)
  refine ⟨A, inferInstance, inferInstance, j, s, k, _, J, fun a => hA ≫ r ≫ et a, hj, h₂, h₃, rfl, ?_, fun a => ?_, ?_⟩
  · rw [Category.assoc, ← hg, ← spMap_comp]
    congr 1
    ext c
    apply hj
    exact (RingHom.congr_fun h₁ _).trans ((RingHom.congr_fun hφg c).trans (RingHom.congr_fun h₂ _).symm)
  · rw [← Category.assoc, eJ, ← Category.assoc, eκ, hh]
  · refine isThetaPt_unit_mul P m _ _ _ (fnA u'.val) (u'.isUnit.map _) (fun a => appTop_injective hj ?_)
      (ThetaBaseChange.isThetaPt_pull P hB hA hw)
    refine (appTop_fnA j _).trans (Eq.trans ?_ (map_mul _ _ _).symm)
    refine (congrArg fnA (RingHom.congr_fun h₂ _)).trans ((hu₁ a).trans (congrArg₂ (· * ·) ?_ ?_))
    · exact hu₀.symm.trans ((congrArg fnA h₄.symm).trans (appTop_fnA j _).symm)
    · exact (congrArg (fun q => q.left.appTop.hom (w a)) eJ).symm
end GlobalTheory.Ex.ThetaDescent
