-- Prove2me | solution 1 for GlobalTheory.WmodRank.rankAtStalk_wmod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T06:02:46.739883+00:00
-- url     : https://prove2.me/submissions/3ca5d71d-fd60-4484-b04e-550188d73e8c

import Mathlib
import Definitions.hex_a7.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteProjectiveCotangentGlobalSectionsGroupSche
import Definitions.hex_e5.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteProjectiveOfLocalBasis
import Definitions.hex_97.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankAtStalkInvariantDifferentials
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_aa.hex_12.Thm_GlobalTheory_Cube_SemiHom_homology_cechClass
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_55.hex_aa.Thm_GlobalTheory_FramesFGP_finite_projective_wmod
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_74.hex_c1.Thm_GlobalTheory_Kempf_interSheaf_map_hom_app
import Theorems.hex_e3.hex_78.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_map
import Theorems.hex_ef.hex_3f.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_obj
import Theorems.hex_55.hex_a0.Thm_GlobalTheory_Kempf_toInter_app_hom_app
import Theorems.hex_33.hex_82.Thm_GlobalTheory_OmegaGlobal_isQuasicoherent_of_frames
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_5e.hex_ce.Thm_GlobalTheory_PDivGroup_rigExtMap_id
import Theorems.hex_0a.hex_70.Thm_GlobalTheory_PDivGroup_rigExtMap_mk
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f6.hex_5b.Thm_GlobalTheory_QCoh_biprodSectionsEquiv_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_c6.hex_59.Thm_GlobalTheory_QCoh_isLocalizedModule_resBasicOpen
import Theorems.hex_17.hex_6c.Thm_GlobalTheory_QCoh_pointOfPrime_primeIdealOf
import Theorems.hex_b0.hex_a7.Thm_GlobalTheory_QCoh_primeIdealOf_pointOfPrime
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_88.hex_86.Thm_GlobalTheory_QCoh_sectionsBaseLinear_apply
import Theorems.hex_1f.hex_5a.Thm_GlobalTheory_QCoh_stalkLinearEquiv_apply
import Theorems.hex_ee.hex_20.Thm_GlobalTheory_QCoh_stalkLinear_add
import Theorems.hex_7a.hex_61.Thm_GlobalTheory_QCoh_stalkLinear_zero
import Theorems.hex_4e.hex_fa.Thm_GlobalTheory_QCoh_structureRingHom_id
import Theorems.hex_95.hex_3e.Thm_GlobalTheory_SS_FrobField_Q_res
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_19.hex_66.Thm_GlobalTheory_SheafLES_map_id
import Theorems.hex_f3.hex_c1.Thm_GlobalTheory_SheafLES_map_zero_hom
import Theorems.hex_28.hex_c3.Thm_GlobalTheory_SheafLES_res_id
import Theorems.hex_19.hex_92.Thm_GlobalTheory_SheafLES_toAbSheaf_map_hom
import Theorems.hex_83.hex_e0.Thm_GlobalTheory_SheafLES_toAbSheaf_obj_obj
import Theorems.hex_b0.hex_1d.Thm_GlobalTheory_SheafPull_closedEquiv_apply
import Theorems.hex_fc.hex_64.Thm_GlobalTheory_SheafPull_pushEquiv_apply
import Theorems.hex_38.hex_d8.Thm_GlobalTheory_Twist_zfun_zpowSec
import Theorems.hex_99.hex_c5.Thm_GlobalTheory_Twist_zfun_zpull
import Theorems.hex_66.hex_3a.Thm_GlobalTheory_VB_IsCohSub_comp
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_27.hex_b5.Thm_GlobalTheory_cechAbAug_apply
import Theorems.hex_46.hex_e3.Thm_GlobalTheory_cechAbCubeMap_app_apply
import Theorems.hex_82.hex_57.Thm_GlobalTheory_cechAbHMap_id
import Theorems.hex_73.hex_ea.Thm_GlobalTheory_cechAbHZeroEquiv_symm_apply
import Theorems.hex_72.hex_b0.Thm_GlobalTheory_coh_disjointEquiv_apply
import Theorems.hex_45.hex_09.Thm_GlobalTheory_coh_sigmaEquiv_lof
import Theorems.hex_c9.hex_f6.Thm_GlobalTheory_interNumOn_id
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_a8.hex_a9.Thm_GlobalTheory_presheafCechHZeroEquiv_symm_apply
import Theorems.hex_db.hex_dd.Thm_GlobalTheory_sectionsOn_equivOfSMul_apply
import Theorems.hex_78.hex_d6.Thm_GlobalTheory_topSelf_zero
import Theorems.hex_eb.hex_38.Thm_P2M_GlobalTheory_SheafLES___map_026ec4bafb10
import Theorems.hex_66.hex_b3.Thm_P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
import Theorems.hex_02.hex_41.Thm_P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
import Theorems.hex_11.hex_b7.Thm_P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.Cube.SemiHom.homology_cechClass
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.Kempf.interSheaf_map_hom_app
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_map
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_obj
attribute [local simp] GlobalTheory.Kempf.toInter_app_hom_app
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
attribute [local simp] GlobalTheory.PDivGroup.rigExtMap_id
attribute [local simp] GlobalTheory.PDivGroup.rigExtMap_mk
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.biprodSectionsEquiv_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.pointOfPrime_primeIdealOf
attribute [local simp] GlobalTheory.QCoh.primeIdealOf_pointOfPrime
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.QCoh.sectionsBaseLinear_apply
attribute [local simp] GlobalTheory.QCoh.stalkLinearEquiv_apply
attribute [local simp] GlobalTheory.QCoh.stalkLinear_add
attribute [local simp] GlobalTheory.QCoh.stalkLinear_zero
attribute [local simp] GlobalTheory.QCoh.structureRingHom_id
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul
attribute [local simp] GlobalTheory.SheafLES.map_id
attribute [local simp] GlobalTheory.SheafLES.map_zero_hom
attribute [local simp] GlobalTheory.SheafLES.res_id
attribute [local simp] GlobalTheory.SheafLES.toAbSheaf_map_hom
attribute [local simp] GlobalTheory.SheafLES.toAbSheaf_obj_obj
attribute [local simp] GlobalTheory.SheafPull.closedEquiv_apply
attribute [local simp] GlobalTheory.SheafPull.pushEquiv_apply
attribute [local simp] GlobalTheory.Twist.zfun_zpowSec
attribute [local simp] GlobalTheory.Twist.zfun_zpull
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.cechAbAug_apply
attribute [local simp] GlobalTheory.cechAbCubeMap_app_apply
attribute [local simp] GlobalTheory.cechAbHMap_id
attribute [local simp] GlobalTheory.cechAbHZeroEquiv_symm_apply
attribute [local simp] GlobalTheory.coh.disjointEquiv_apply
attribute [local simp] GlobalTheory.coh.sigmaEquiv_lof
attribute [local simp] GlobalTheory.interNumOn_id
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.presheafCechHZeroEquiv_symm_apply
attribute [local simp] GlobalTheory.sectionsOn.equivOfSMul_apply
attribute [local simp] GlobalTheory.topSelf_zero
attribute [local simp] P2M_GlobalTheory_SheafLES___map_026ec4bafb10
attribute [local simp] P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
attribute [local simp] P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
attribute [local simp] P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp)
open GlobalTheory GlobalTheory.WmodRank
namespace GlobalTheory.WmodRank
theorem _root_.solution : ∀ (O : Type) [CommRing O] (A : Over (Sp O)) [GrpObj A] (d : ℕ),
    GlobalTheory.VB.IsVB (GlobalTheory.LieVB.omega A) d → ∀ p : PrimeSpectrum O,
      Module.rankAtStalk (R := O) (GlobalTheory.SqZeroPt.Wmod A) p = d := by
  intro O _ A _ d h p
  have hfr : ∀ x : Sp O, ∃ (U : (Sp O).Opens) (n : ℕ) (s : Fin n → Γ(GlobalTheory.LieVB.omega A, U)),
      x ∈ U ∧ GlobalTheory.VB.IsFrame s := fun x => by
    obtain ⟨U, e, hx, he⟩ := h x
    exact ⟨U, d, e, hx, he⟩
  haveI : (GlobalTheory.LieVB.omega A).IsQuasicoherent := GlobalTheory.OmegaGlobal.isQuasicoherent_of_frames hfr
  obtain ⟨hfin, hproj⟩ := GlobalTheory.FramesFGP.finite_projective_wmod O A hfr
  have hb : Function.Bijective (GlobalTheory.LieVB.cst O) :=
    ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of O)).inv
  obtain ⟨U, e, hx, he⟩ := h p
  have hU := isAffineOpen_top (Sp O)
  obtain ⟨f, hf, hpf⟩ := hU.exists_basicOpen_le (V := U) ⟨p, hx⟩ trivial
  obtain ⟨r, rfl⟩ := hb.2 f
  have hrp : r ∉ p.asIdeal := by
    have : p ∈ (Sp O).basicOpen ((Scheme.ΓSpecIso (CommRingCat.of O)).inv r) := hpf
    rw [AlgebraicGeometry.basicOpen_eq_of_affine] at this
    exact this
  set F := GlobalTheory.LieVB.omega A
  set f := GlobalTheory.LieVB.cst O r with hfdef
  let S := Γ(Sp O, (Sp O).basicOpen f)
  let M' := Γ(F, (Sp O).basicOpen f)
  let res : Γ(Sp O, ⊤) →+* S := ((Sp O).presheaf.map (homOfLE ((Sp O).basicOpen_le f)).op).hom
  letI : Algebra O S := (res.comp (GlobalTheory.LieVB.cst O)).toAlgebra
  letI : Module O M' := Module.compHom M' (algebraMap O S)
  haveI : IsScalarTower O S M' := .of_algebraMap_smul fun _ _ => rfl
  let l : GlobalTheory.SqZeroPt.Wmod A →ₗ[O] M' :=
    { toFun := GlobalTheory.QCoh.resBasicOpen F f
      map_add' := map_add _
      map_smul' := fun c w => (GlobalTheory.QCoh.resBasicOpen F f).map_smul (GlobalTheory.LieVB.cst O c) w }
  haveI hL := GlobalTheory.QCoh.isLocalizedModule_resBasicOpen F hU f
  haveI hS := hU.isLocalization_basicOpen f
  have hSO : IsLocalization (Submonoid.powers r) S := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨y, n, rfl⟩
      have := IsLocalization.map_units S (⟨f ^ n, n, rfl⟩ : Submonoid.powers f)
      simpa [RingHom.algebraMap_toAlgebra, hfdef, map_pow] using this
    · intro z
      obtain ⟨⟨a, ⟨s, n, rfl⟩⟩, hz⟩ := IsLocalization.surj (Submonoid.powers f) z
      obtain ⟨a', rfl⟩ := hb.2 a
      refine ⟨⟨a', ⟨r ^ n, n, rfl⟩⟩, ?_⟩
      simpa [RingHom.algebraMap_toAlgebra, hfdef, map_pow] using hz
    · intro x y hxy
      have hxy' : algebraMap Γ(Sp O, ⊤) S (GlobalTheory.LieVB.cst O x) = algebraMap Γ(Sp O, ⊤) S (GlobalTheory.LieVB.cst O y) := hxy
      obtain ⟨⟨c, n, rfl⟩, hc⟩ := IsLocalization.exists_of_eq (M := Submonoid.powers f) hxy'
      refine ⟨⟨r ^ n, n, rfl⟩, hb.1 ?_⟩
      simpa [hfdef, map_pow] using hc
  have hLO : IsLocalizedModule (Submonoid.powers r) l := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨y, n, rfl⟩
      have := IsLocalizedModule.map_units (GlobalTheory.QCoh.resBasicOpen F f) (⟨f ^ n, n, rfl⟩ : Submonoid.powers f)
      rw [Module.End.isUnit_iff] at this ⊢
      have hfun : ⇑(algebraMap O (Module.End O M') (r ^ n)) =
          ⇑(algebraMap Γ(Sp O, ⊤) (Module.End Γ(Sp O, ⊤) M') (f ^ n)) := by
        funext m
        simp only [Module.algebraMap_end_apply]
        show res (GlobalTheory.LieVB.cst O (r ^ n)) • m = res (f ^ n) • m
        rw [map_pow]
      simpa only [hfun] using this
    · intro z
      obtain ⟨⟨a, ⟨s, n, rfl⟩⟩, hz⟩ := IsLocalizedModule.surj (Submonoid.powers f) (GlobalTheory.QCoh.resBasicOpen F f) z
      refine ⟨⟨a, ⟨r ^ n, n, rfl⟩⟩, ?_⟩
      show res (GlobalTheory.LieVB.cst O (r ^ n)) • z = GlobalTheory.QCoh.resBasicOpen F f a
      rw [map_pow]
      exact hz
    · intro x y hxy
      obtain ⟨⟨c, n, rfl⟩, hc⟩ := IsLocalizedModule.exists_of_eq (S := Submonoid.powers f) (f := GlobalTheory.QCoh.resBasicOpen F f) hxy
      refine ⟨⟨r ^ n, n, rfl⟩, ?_⟩
      have hc' : f ^ n • (show Γ(F, ⊤) from x) = f ^ n • (show Γ(F, ⊤) from y) := hc
      rw [hfdef, ← map_pow] at hc'
      exact hc'
  have hbc : IsBaseChange S l := (isLocalizedModule_iff_isBaseChange (Submonoid.powers r) S l).1 hLO
  have hq : p ∈ Set.range (PrimeSpectrum.comap (algebraMap O S)) := by
    rw [PrimeSpectrum.localization_away_comap_range S r]
    exact hrp
  obtain ⟨q, rfl⟩ := hq
  let bas : Module.Basis (Fin d) S M' := he.basis hf
  haveI := Module.Free.of_basis bas
  haveI : Nontrivial S := q.nontrivial
  rw [← Module.rankAtStalk_isBaseChange hbc q, Module.rankAtStalk_eq_finrank_of_free]
  change Module.finrank S M' = d
  rw [Module.finrank_eq_card_basis bas, Fintype.card_fin]
end GlobalTheory.WmodRank
