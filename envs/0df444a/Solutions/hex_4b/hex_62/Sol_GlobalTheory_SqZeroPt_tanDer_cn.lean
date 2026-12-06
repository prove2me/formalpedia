-- Prove2me | solution 1 for GlobalTheory.SqZeroPt.tanDer_cn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T05:57:18.885215+00:00
-- url     : https://prove2.me/submissions/630b78a6-b88c-4984-944d-98b32a86d203

import Mathlib
import Definitions.hex_f0.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiCompactZeroSec
import Definitions.hex_e6.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsoToBidualOfLocalFrames
import Definitions.hex_03.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentPhiNaturalityPair
import Theorems.hex_05.hex_db.Thm_GlobalTheory_AbLaw_SecOnR_smul_def
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_ad.hex_b1.Thm_GlobalTheory_CatCoh_H1_mk_surjective
import Theorems.hex_4f.hex_f3.Thm_GlobalTheory_CatCoh_H2_mk_surjective
import Theorems.hex_19.hex_8f.Thm_GlobalTheory_Conormal_map_id
import Theorems.hex_aa.hex_12.Thm_GlobalTheory_Cube_SemiHom_homology_cechClass
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_b9.hex_ea.Thm_GlobalTheory_GrpTangent_epsScale_zero_comp
import Theorems.hex_20.hex_27.Thm_GlobalTheory_GrpTangent_pow_eq_epsScale_comp
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_74.hex_c1.Thm_GlobalTheory_Kempf_interSheaf_map_hom_app
import Theorems.hex_e3.hex_78.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_map
import Theorems.hex_ef.hex_3f.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_obj
import Theorems.hex_55.hex_a0.Thm_GlobalTheory_Kempf_toInter_app_hom_app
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
import Theorems.hex_17.hex_6c.Thm_GlobalTheory_QCoh_pointOfPrime_primeIdealOf
import Theorems.hex_b0.hex_a7.Thm_GlobalTheory_QCoh_primeIdealOf_pointOfPrime
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_88.hex_86.Thm_GlobalTheory_QCoh_sectionsBaseLinear_apply
import Theorems.hex_1f.hex_5a.Thm_GlobalTheory_QCoh_stalkLinearEquiv_apply
import Theorems.hex_ee.hex_20.Thm_GlobalTheory_QCoh_stalkLinear_add
import Theorems.hex_7a.hex_61.Thm_GlobalTheory_QCoh_stalkLinear_zero
import Theorems.hex_4e.hex_fa.Thm_GlobalTheory_QCoh_structureRingHom_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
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
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_08.hex_61.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Rosenlicht_toUnit_left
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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap epsR IsTangent)
open GlobalTheory.SqZeroPt GlobalTheory.PDivGroup GlobalTheory.DeRham
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory.PDiv
open GlobalTheory GlobalTheory.SqZeroPt
namespace GlobalTheory.SqZeroPt
theorem _root_.solution : ∀ (p : ℕ) (O : Type) [CommRing O] (G : GlobalTheory.PDivGroup p O) (A : Over (Sp O)) [GrpObj A] (t : G.TorsionTower A), (∀ (M N : Type) [AddCommGroup M] [Module O M] [Module Oᵐᵒᵖ M] [IsCentralScalar O M] [AddCommGroup N] [Module O N] [Module Oᵐᵒᵖ N] [IsCentralScalar O N] (l : M →ₗ[O] N) (z : TM O M ⟶ A) (h : zeroSec O M ≫ z = η[A]) (h' : zeroSec O N ≫ (GlobalTheory.GrpTangent.sqZeroMap l ≫ z) = η[A]) (w : Wmod A), Phi (GlobalTheory.GrpTangent.sqZeroMap l ≫ z) h' w = l (Phi z h w)) → (∀ (M : Type) [AddCommGroup M] [Module O M] [Module Oᵐᵒᵖ M] [IsCentralScalar O M] (n : ℕ) (φ : G.A n →ₐ[O] TrivSqZeroExt O M) (hφ : (TrivSqZeroExt.fstHom O O M).comp φ = Bialgebra.counitAlgHom O (G.A n)) (w : Wmod A), Phi (spOver φ ≫ t.y n) (zeroSec_spOver_y t n φ hφ) w = GlobalTheory.AugCot.sqZeroEquiv (Bialgebra.counitAlgHom O (G.A n)) M ⟨φ, hφ⟩ (cn t n w)) → ∀ (v : epsR O ⟶ A) (hv : IsTangent v) (h : zeroSec O O ≫ v = η[A]) (n : ℕ) (w : Wmod A), t.tanDer hv n (cn t n w) = Ideal.Quotient.mk _ (Phi v h w) := by
  intro p O _ G A _ t hlin hpt v hv h n w
  haveI : IsCentralScalar O (ModPow p O n) := ⟨fun r m => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective m
    change (Submodule.Quotient.mk (MulOpposite.op r • x) : ModPow p O n) =
      Submodule.Quotient.mk (r • x)
    rw [op_smul_eq_smul]⟩
  let mk : O →ₗ[O] ModPow p O n := (Ideal.Quotient.mkₐ O _).toLinearMap
  let v' : TM O (ModPow p O n) ⟶ A := GlobalTheory.GrpTangent.sqZeroMap mk ≫ v
  have hsq : ∀ l : O →ₗ[O] ModPow p O n,
      GlobalTheory.GrpTangent.sqZeroMap l = spOver (TrivSqZeroExt.map l) := fun _ => rfl
  have hsc : ∀ c : O, GlobalTheory.GrpTangent.epsScale c =
      spOver (TrivSqZeroExt.map (c • (LinearMap.id : O →ₗ[O] O))) := fun _ => rfl
  have hpow : v' ^ p ^ n = 1 := by
    have h0 : mk ∘ₗ (((p ^ n : ℕ) : O) • (LinearMap.id : O →ₗ[O] O)) =
        mk ∘ₗ ((0 : O) • (LinearMap.id : O →ₗ[O] O)) := by
      refine LinearMap.ext fun x => ?_
      have hz : mk ((p ^ n : ℕ) : O) = 0 := by
        change Ideal.Quotient.mk (Ideal.span {(p : O) ^ n}) ((p ^ n : ℕ) : O) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem, Nat.cast_pow]
        exact Ideal.mem_span_singleton_self _
      change mk (((p ^ n : ℕ) : O) • x) = mk ((0 : O) • x)
      rw [zero_smul, map_zero, smul_eq_mul, mul_comm, ← smul_eq_mul, map_smul, hz, smul_zero]
    have e1 : GlobalTheory.GrpTangent.sqZeroMap mk ≫ GlobalTheory.GrpTangent.epsScale ((p ^ n : ℕ) : O) =
        GlobalTheory.GrpTangent.sqZeroMap mk ≫ GlobalTheory.GrpTangent.epsScale 0 := by
      rw [hsq, hsc, hsc, spOver_comp, spOver_comp, ← TrivSqZeroExt.map_comp_map,
        ← TrivSqZeroExt.map_comp_map, h0]
    change (GlobalTheory.GrpTangent.sqZeroMap mk ≫ v) ^ p ^ n = 1
    rw [← MonObj.comp_pow, GlobalTheory.GrpTangent.pow_eq_epsScale_comp hv, ← Category.assoc, e1,
      Category.assoc, GlobalTheory.GrpTangent.epsScale_zero_comp hv, MonObj.comp_one]
  obtain ⟨φ, hφv⟩ := t.surj n (TrivSqZeroExt O (ModPow p O n)) v' hpow
  have hone : spOver (TrivSqZeroExt.fstHom O O O) ≫ v = 1 := by
    have h2 := congrArg Over.Hom.left h
    simp only [Over.comp_left] at h2
    ext1
    simp only [Over.comp_left]
    change (zeroSec O O).left ≫ v.left = _
    rw [h2]
    have hu : (toUnit (Over.mk (spMap (algebraMap O O)))).left = 𝟙 (Sp O) := by
      rw [Over.toUnit_left]; exact Spec.map_id _
    change _ = (toUnit (Over.mk (spMap (algebraMap O O)))).left ≫ η[A].left
    erw [hu]
    exact (Category.id_comp _).symm
  have hφ : (TrivSqZeroExt.fstHom O O (ModPow p O n)).comp φ =
      Bialgebra.counitAlgHom O (G.A n) := by
    have e : (TrivSqZeroExt.fstHom O O (ModPow p O n)).comp (TrivSqZeroExt.map mk) =
        TrivSqZeroExt.fstHom O O O := by
      ext; simp
    have h1 : spOver ((TrivSqZeroExt.fstHom O O (ModPow p O n)).comp φ) ≫ t.y n = 1 := by
      rw [← spOver_comp, Category.assoc, hφv]
      change spOver _ ≫ GlobalTheory.GrpTangent.sqZeroMap mk ≫ v = 1
      rw [hsq, ← Category.assoc, spOver_comp, e, hone]
    exact AlgHom.ext fun a => ((t.eq_one_iff n _).1 h1 a).trans (by simp)
  let q := Ideal.Quotient.mk (Ideal.span {(p : O) ^ n})
  let κ : TrivSqZeroExt O (ModPow p O n) →ₐ[O] DualNumber (ModPow p O n) :=
    { toFun := fun z => TrivSqZeroExt.inl (q z.fst) + TrivSqZeroExt.inr z.snd
      map_one' := by ext <;> simp
      map_mul' := fun x y => by
        ext
        · simp
        · simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr]
          simp [Algebra.smul_def, q, mul_comm]
      map_zero' := by ext <;> simp
      map_add' := fun x y => by ext <;> simp [q]
      commutes' := fun r => by ext <;> simp [q, TrivSqZeroExt.algebraMap_eq_inl', Ideal.Quotient.algebraMap_eq] }
  have key : κ.comp (TrivSqZeroExt.map mk) = epsTo O (ModPow p O n) := by
    ext <;> simp [κ, q, mk]
  have htan : t.tanPt hv n = κ.comp φ := by
    refine t.inj n _ _ _ ?_
    rw [t.tanPt_y hv n, ← spOver_comp, Category.assoc, hφv]
    change _ = spOver κ ≫ GlobalTheory.GrpTangent.sqZeroMap mk ≫ v
    rw [hsq, ← Category.assoc, spOver_comp, key]
  have hder : t.tanDer hv n =
      GlobalTheory.AugCot.sqZeroEquiv (Bialgebra.counitAlgHom O (G.A n)) (ModPow p O n) ⟨φ, hφ⟩ :=
    GlobalTheory.AugCot.hom_ext fun a => by
      change t.tanDer hv n (dUnit O a) = _
      rw [t.tanDer_d hv n, GlobalTheory.AugCot.sqZeroEquiv_d, htan]
      simp [κ]
  have h' : zeroSec O (ModPow p O n) ≫ GlobalTheory.GrpTangent.sqZeroMap mk ≫ v = η[A] :=
    by have e := zeroSec_spOver_y t n φ hφ; rw [hφv] at e; exact e
  have hc : ∀ (z z' : TM O (ModPow p O n) ⟶ A) (e : z = z') (hz : zeroSec O (ModPow p O n) ≫ z = η[A])
      (hz' : zeroSec O (ModPow p O n) ≫ z' = η[A]), Phi z hz w = Phi z' hz' w := by
    intro z z' e hz hz'; subst e; rfl
  rw [hder, ← hpt (ModPow p O n) n φ hφ w, hc _ _ hφv _ h']
  exact hlin O (ModPow p O n) mk v h h' w
end GlobalTheory.SqZeroPt
