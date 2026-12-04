-- Prove2me | solution 1 for GlobalTheory.T.exists_affine_etale_finite_nbhd_generic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T08:50:11.930127+00:00
-- url     : https://prove2.me/submissions/277d7bfc-5300-4edb-aadd-c6da1b8b311a

import Mathlib
import Mathlib
import Definitions.hex_31.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsClosedImmersionGenericPoint
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodCover
import Definitions.hex_bf.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAffineEtaleFiniteNbhdGeneric
import Theorems.hex_05.hex_db.Thm_GlobalTheory_AbLaw_SecOnR_smul_def
import Theorems.hex_bf.hex_4c.Thm_GlobalTheory_AlgChart_restr_source
import Theorems.hex_03.hex_70.Thm_GlobalTheory_Cartier_IsDivOfForm_smul
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_30.hex_d6.Thm_GlobalTheory_Cartier_formOf_resForm
import Theorems.hex_aa.hex_12.Thm_GlobalTheory_Cube_SemiHom_homology_cechClass
import Theorems.hex_b5.hex_71.Thm_GlobalTheory_Descent_finite
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_66.hex_fa.Thm_GlobalTheory_ExactSeq_finite
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_08.hex_f7.Thm_GlobalTheory_IsArithVar_isLocallyNoetherian
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_74.hex_c1.Thm_GlobalTheory_Kempf_interSheaf_map_hom_app
import Theorems.hex_e3.hex_78.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_map
import Theorems.hex_ef.hex_3f.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_obj
import Theorems.hex_55.hex_a0.Thm_GlobalTheory_Kempf_toInter_app_hom_app
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_5b.hex_0c.Thm_GlobalTheory_ProjSpace_ptEquiv_mk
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
import Theorems.hex_a7.hex_ba.Thm_GlobalTheory_Segre_IsWideProduct_resLE
import Theorems.hex_19.hex_66.Thm_GlobalTheory_SheafLES_map_id
import Theorems.hex_f3.hex_c1.Thm_GlobalTheory_SheafLES_map_zero_hom
import Theorems.hex_28.hex_c3.Thm_GlobalTheory_SheafLES_res_id
import Theorems.hex_19.hex_92.Thm_GlobalTheory_SheafLES_toAbSheaf_map_hom
import Theorems.hex_83.hex_e0.Thm_GlobalTheory_SheafLES_toAbSheaf_obj_obj
import Theorems.hex_b0.hex_1d.Thm_GlobalTheory_SheafPull_closedEquiv_apply
import Theorems.hex_fc.hex_64.Thm_GlobalTheory_SheafPull_pushEquiv_apply
import Theorems.hex_bb.hex_5a.Thm_GlobalTheory_TopForm_formMap_dForm
import Theorems.hex_2a.hex_96.Thm_GlobalTheory_Twist_SecModule_of_injective
import Theorems.hex_38.hex_d8.Thm_GlobalTheory_Twist_zfun_zpowSec
import Theorems.hex_99.hex_c5.Thm_GlobalTheory_Twist_zfun_zpull
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_04.hex_f6.Thm_GlobalTheory_altRestrictScalars_apply
import Theorems.hex_27.hex_b5.Thm_GlobalTheory_cechAbAug_apply
import Theorems.hex_46.hex_e3.Thm_GlobalTheory_cechAbCubeMap_app_apply
import Theorems.hex_82.hex_57.Thm_GlobalTheory_cechAbHMap_id
import Theorems.hex_73.hex_ea.Thm_GlobalTheory_cechAbHZeroEquiv_symm_apply
import Theorems.hex_72.hex_b0.Thm_GlobalTheory_coh_disjointEquiv_apply
import Theorems.hex_45.hex_09.Thm_GlobalTheory_coh_sigmaEquiv_lof
import Theorems.hex_c9.hex_f6.Thm_GlobalTheory_interNumOn_id
import Theorems.hex_1f.hex_47.Thm_GlobalTheory_jacAlt_apply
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
import Theorems.hex_9a.hex_c6.Thm_P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_da.hex_97.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_smul
import Theorems.hex_86.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_smul
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_f3.hex_4e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isProper_str
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AlgChart.restr_source
attribute [local simp] GlobalTheory.Cartier.formOf_resForm
attribute [local simp] GlobalTheory.Cube.SemiHom.homology_cechClass
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.Kempf.interSheaf_map_hom_app
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_map
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_obj
attribute [local simp] GlobalTheory.Kempf.toInter_app_hom_app
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.ProjSpace.ptEquiv_mk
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
attribute [local simp] GlobalTheory.SheafLES.map_id
attribute [local simp] GlobalTheory.SheafLES.map_zero_hom
attribute [local simp] GlobalTheory.SheafLES.res_id
attribute [local simp] GlobalTheory.SheafLES.toAbSheaf_map_hom
attribute [local simp] GlobalTheory.SheafLES.toAbSheaf_obj_obj
attribute [local simp] GlobalTheory.SheafPull.closedEquiv_apply
attribute [local simp] GlobalTheory.SheafPull.pushEquiv_apply
attribute [local simp] GlobalTheory.TopForm.formMap_dForm
attribute [local simp] GlobalTheory.Twist.zfun_zpowSec
attribute [local simp] GlobalTheory.Twist.zfun_zpull
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.altRestrictScalars_apply
attribute [local simp] GlobalTheory.cechAbAug_apply
attribute [local simp] GlobalTheory.cechAbCubeMap_app_apply
attribute [local simp] GlobalTheory.cechAbHMap_id
attribute [local simp] GlobalTheory.cechAbHZeroEquiv_symm_apply
attribute [local simp] GlobalTheory.coh.disjointEquiv_apply
attribute [local simp] GlobalTheory.coh.sigmaEquiv_lof
attribute [local simp] GlobalTheory.interNumOn_id
attribute [local simp] GlobalTheory.jacAlt_apply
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
attribute [local simp] P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
attribute [local simp] P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15


section
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.Points
namespace GlobalTheory.GenFinEt
private theorem generic_finite (A B : Type) [CommRing A] [IsDomain A] [CommRing B] [Algebra A B]
    [Algebra.FiniteType A B] [Algebra.IsAlgebraic A B] :
    ∃ a : A, a ≠ 0 ∧ ∀ (A' B' : Type) [CommRing A'] [CommRing B'] [Algebra A A'] [Algebra B B']
      [Algebra A' B'] [Algebra A B'] [IsScalarTower A A' B'] [IsScalarTower A B B'],
      IsLocalization.Away a A' → IsLocalization.Away (algebraMap A B a) B' → Module.Finite A' B' := by
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := A) (A := B)
  obtain ⟨y, hy, hint⟩ := Algebra.IsAlgebraic.exists_integral_multiples A s
  refine ⟨y, hy, fun A' B' _ _ _ _ _ _ _ _ hA hB => ?_⟩
  obtain ⟨u, hu⟩ : IsUnit (algebraMap A A' y) := IsLocalization.Away.algebraMap_isUnit y
  have hyy : algebraMap B B' (algebraMap A B y) = algebraMap A' B' (u : A') := by
    rw [hu, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  have hcancel : ∀ (n : ℕ) (x : B'), _root_.IsIntegral A' (x * algebraMap A' B' (u : A') ^ n) →
      _root_.IsIntegral A' x := by
    intro n x hx
    have : x = ((u⁻¹ : A'ˣ) : A') ^ n • (x * algebraMap A' B' (u : A') ^ n) := by
      rw [Algebra.smul_def, map_pow, mul_left_comm, ← mul_pow, ← map_mul, Units.inv_mul, map_one,
        one_pow, mul_one]
    rw [this]
    exact hx.smul _
  have hB1 : ∀ b : B, _root_.IsIntegral A' (algebraMap B B' b) := by
    have hle : Algebra.adjoin A (s : Set B) ≤
        ((integralClosure A' B').restrictScalars A).comap (IsScalarTower.toAlgHom A B B') := by
      refine Algebra.adjoin_le fun z hz => ?_
      have h1 : _root_.IsIntegral A' (algebraMap B B' (y • z)) :=
        ((hint z hz).map (IsScalarTower.toAlgHom A B B')).tower_top
      refine hcancel 1 _ ?_
      rw [Algebra.smul_def, map_mul, hyy, mul_comm] at h1
      rw [pow_one]
      exact h1
    intro b
    exact hle (hs ▸ Algebra.mem_top)
  haveI : Algebra.IsIntegral A' B' := ⟨fun x => by
    obtain ⟨⟨b, ⟨_, n, rfl⟩⟩, hx⟩ := IsLocalization.surj (Submonoid.powers (algebraMap A B y)) x
    refine hcancel n x ?_
    simp only [map_pow, hyy] at hx
    rw [hx]
    exact hB1 b⟩
  haveI : Algebra.FiniteType B B' := IsLocalization.finiteType_of_monoid_fg
    (Submonoid.powers (algebraMap A B y)) B'
  haveI : Algebra.FiniteType A B' := Algebra.FiniteType.trans (S := B) inferInstance inferInstance
  haveI : Algebra.FiniteType A' B' := Algebra.FiniteType.of_restrictScalars_finiteType A A' B'
  exact Algebra.IsIntegral.finite
private theorem generic_free (A B : Type) [CommRing A] [IsDomain A] [IsNoetherianRing A] [CommRing B]
    [Algebra A B] [Module.Finite A B] :
    ∃ a : A, a ≠ 0 ∧ ∀ (c : A) (A' B' : Type) [CommRing A'] [CommRing B'] [Algebra A A'] [Algebra B B']
      [Algebra A' B'] [Algebra A B'] [IsScalarTower A A' B'] [IsScalarTower A B B'],
      IsLocalization.Away (a * c) A' → IsLocalization.Away (algebraMap A B (a * c)) B' →
      Module.Free A' B' := by
  haveI : Module.FinitePresentation A B := Module.finitePresentation_of_finite A B
  obtain ⟨r, hr, hfree, -⟩ := Module.FinitePresentation.exists_free_localizedModule_powers
    (nonZeroDivisors A) (LocalizedModule.mkLinearMap (nonZeroDivisors A) B) (FractionRing A)
  refine ⟨r, nonZeroDivisors.ne_zero hr, fun c A' B' _ _ _ _ _ _ _ _ hA hB => ?_⟩
  have hu : IsUnit (algebraMap A A' r) :=
    isUnit_of_mul_isUnit_left (y := algebraMap A A' c)
      (by rw [← map_mul]; exact IsLocalization.Away.algebraMap_isUnit (r * c))
  letI : Algebra (Localization.Away r) A' := (IsLocalization.Away.lift r hu).toAlgebra
  haveI : IsScalarTower A (Localization.Away r) A' :=
    IsScalarTower.of_algebraMap_eq fun x => (IsLocalization.Away.lift_eq r hu x).symm
  haveI : Module.Free (Localization.Away r) (TensorProduct A (Localization.Away r) B) :=
    Module.Free.of_equiv (IsLocalizedModule.isBaseChange (Submonoid.powers r) (Localization.Away r)
      (LocalizedModule.mkLinearMap (Submonoid.powers r) B)).equiv.symm
  haveI : Module.Free A' (TensorProduct A A' B) :=
    Module.Free.of_equiv
      (TensorProduct.AlgebraTensorModule.cancelBaseChange A (Localization.Away r) A' A' B)
  haveI : IsLocalization (Algebra.algebraMapSubmonoid B (Submonoid.powers (r * c))) B' := by
    rw [Algebra.algebraMapSubmonoid_powers]; exact hB
  exact Module.Free.of_equiv (IsLocalizedModule.isBaseChange (Submonoid.powers (r * c)) A'
    (IsScalarTower.toAlgHom A B B').toLinearMap).equiv
private theorem generic_etale (A B : Type) [CommRing A] [IsDomain A] [IsNoetherianRing A] [CharZero A]
    [CommRing B] [IsDomain B] [Algebra A B] [FaithfulSMul A B] [Module.Finite A B] :
    ∃ a : A, a ≠ 0 ∧ ∀ (c : A) (A' B' : Type) [CommRing A'] [CommRing B'] [Algebra A A'] [Algebra B B']
      [Algebra A' B'] [Algebra A B'] [IsScalarTower A A' B'] [IsScalarTower A B B'],
      IsLocalization.Away (a * c) A' → IsLocalization.Away (algebraMap A B (a * c)) B' →
      Algebra.Etale A' B' := by
  haveI : Algebra.FinitePresentation A B := Algebra.FinitePresentation.of_finiteType.1 inferInstance
  letI : Algebra (FractionRing A) (FractionRing B) := FractionRing.liftAlgebra A (FractionRing B)
  haveI : Algebra.IsAlgebraic (FractionRing A) (FractionRing B) := inferInstance
  haveI : Algebra.FormallyEtale (FractionRing A) (FractionRing B) :=
    Algebra.FormallyEtale.of_isSeparable _ _
  haveI : Algebra.FormallyEtale A (FractionRing A) :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors A)
  haveI : Algebra.FormallyEtale A (FractionRing B) :=
    Algebra.FormallyEtale.comp A (FractionRing A) (FractionRing B)
  haveI : IsLocalization (⊥ : Ideal B).primeCompl (FractionRing B) := by
    rw [Ideal.primeCompl_bot]; infer_instance
  haveI : Algebra.IsEtaleAt A (⊥ : Ideal B) :=
    Algebra.FormallyEtale.of_equiv ((IsLocalization.algEquiv (⊥ : Ideal B).primeCompl (FractionRing B)
      (Localization.AtPrime (⊥ : Ideal B))).restrictScalars A)
  obtain ⟨f, hf, het⟩ := Algebra.exists_etale_of_isEtaleAt (R := A) (⊥ : Ideal B)
  have hf0 : f ≠ 0 := by simpa using hf
  obtain ⟨a, ha, hfa⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := A) f).exists_nonzero_dvd
    (mem_nonZeroDivisors_of_ne_zero hf0)
  refine ⟨a, ha, fun c A' B' _ _ _ _ _ _ _ _ hA hB => ?_⟩
  have h1 : Algebra.Etale A (Localization.Away (algebraMap A B (a * c))) := by
    rw [← Algebra.basicOpen_subset_etaleLocus_iff_etale] at het ⊢
    refine subset_trans ?_ het
    obtain ⟨g, hg⟩ := hfa
    rw [map_mul, hg, mul_assoc]
    exact PrimeSpectrum.basicOpen_mul_le_left _ _
  haveI : Algebra.Etale A B' :=
    Algebra.Etale.of_equiv ((IsLocalization.algEquiv (Submonoid.powers (algebraMap A B (a * c)))
      (Localization.Away (algebraMap A B (a * c))) B').restrictScalars A)
  haveI : Algebra.FormallyEtale A' B' :=
    Algebra.FormallyEtale.localization_base (Submonoid.powers (a * c))
  haveI : Algebra.FiniteType A A' := IsLocalization.finiteType_of_monoid_fg
    (Submonoid.powers (a * c)) A'
  haveI : Algebra.FinitePresentation A' B' :=
    Algebra.FinitePresentation.of_restrict_scalars_finitePresentation A A' B'
  exact ⟨inferInstance, inferInstance⟩
private theorem isFractionRing_evaluation (X : Scheme.{0}) [IsIntegral X] {U : X.Opens}
    (hU : IsAffineOpen U) {x : X} (hx : x = genericPoint X) (hxU : x ∈ U) :
    letI := (X.evaluation U x hxU).hom.toAlgebra
    IsFractionRing Γ(X, U) (X.residueField x) := by
  subst hx
  letI := (X.evaluation U _ hxU).hom.toAlgebra
  haveI : Nonempty U := ⟨⟨_, hxU⟩⟩
  have := functionField_isFractionRing_of_isAffineOpen X U hU
  let φ : X.functionField →+* X.residueField (genericPoint X) := (X.residue _).hom
  let e : X.functionField ≃ₐ[Γ(X, U)] X.residueField (genericPoint X) :=
    { RingEquiv.ofBijective φ ⟨φ.injective, X.residue_surjective _⟩ with
      commutes' := fun _ => rfl }
  exact IsLocalization.isLocalization_of_algEquiv _ e
private theorem inj_alg_rank {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y] (f : Y ⟶ X)
    (h : f (genericPoint Y) = genericPoint X) (hδ : f.residueDegree (genericPoint Y) ≠ 0)
    {U : X.Opens} {V : Y.Opens} (hU : IsAffineOpen U)
    (hV : IsAffineOpen V) (hyV : genericPoint Y ∈ V) (e : V ≤ f ⁻¹ᵁ U) :
    letI := (f.appLE U V e).hom.toAlgebra
    FaithfulSMul Γ(X, U) Γ(Y, V) ∧ Algebra.IsAlgebraic Γ(X, U) Γ(Y, V) ∧
      Module.finrank Γ(X, U) Γ(Y, V) = f.residueDegree (genericPoint Y) := by
  have hxU : f (genericPoint Y) ∈ U := e hyV
  letI := (f.appLE U V e).hom.toAlgebra
  letI := (X.evaluation U _ hxU).hom.toAlgebra
  letI : Algebra Γ(Y, V) (Y.residueField (genericPoint Y)) :=
    (Y.evaluation V _ hyV).hom.toAlgebra
  letI := (f.residueFieldMap (genericPoint Y)).hom.toAlgebra
  letI : Algebra Γ(X, U) (Y.residueField (genericPoint Y)) :=
    (f.appLE U V e ≫ Y.evaluation V _ hyV).hom.toAlgebra
  haveI : IsScalarTower Γ(X, U) Γ(Y, V) (Y.residueField (genericPoint Y)) :=
    IsScalarTower.of_algebraMap_eq' rfl
  have hnat : X.evaluation U _ hxU ≫ f.residueFieldMap (genericPoint Y) =
      f.appLE U V e ≫ Y.evaluation V _ hyV := by
    rw [Scheme.evaluation_naturality f _ hxU]
    simp [Scheme.Hom.appLE, Scheme.evaluation]
  haveI : IsScalarTower Γ(X, U) (X.residueField (f (genericPoint Y)))
      (Y.residueField (genericPoint Y)) :=
    IsScalarTower.of_algebraMap_eq' congr($(hnat).hom).symm
  haveI := isFractionRing_evaluation X hU h hxU
  haveI := isFractionRing_evaluation Y hV rfl hyV
  haveI : FiniteDimensional (X.residueField (f (genericPoint Y))) (Y.residueField (genericPoint Y)) :=
    Module.finite_of_finrank_pos (Nat.pos_of_ne_zero hδ)
  haveI : Nonempty U := ⟨⟨_, hxU⟩⟩
  haveI : Nonempty V := ⟨⟨_, hyV⟩⟩
  have hinj : Function.Injective (algebraMap Γ(X, U) (Y.residueField (genericPoint Y))) := by
    rw [IsScalarTower.algebraMap_eq Γ(X, U) (X.residueField (f (genericPoint Y)))]
    exact (f.residueFieldMap (genericPoint Y)).hom.injective.comp
      (IsFractionRing.injective Γ(X, U) (X.residueField (f (genericPoint Y))))
  refine ⟨?_, ?_, (IsFractionRing.finrank_eq Γ(X, U) (X.residueField (f (genericPoint Y)))
    Γ(Y, V) (Y.residueField (genericPoint Y))).symm⟩
  · rw [faithfulSMul_iff_algebraMap_injective]
    rw [IsScalarTower.algebraMap_eq Γ(X, U) Γ(Y, V)] at hinj
    exact Function.Injective.of_comp (f := algebraMap Γ(Y, V) (Y.residueField (genericPoint Y))) hinj
  · haveI : Algebra.IsAlgebraic Γ(X, U) (Y.residueField (genericPoint Y)) :=
      (IsFractionRing.comap_isAlgebraic_iff (K := X.residueField (f (genericPoint Y)))).2 inferInstance
    exact Algebra.IsAlgebraic.of_injective
      (IsScalarTower.toAlgHom Γ(X, U) Γ(Y, V) (Y.residueField (genericPoint Y)))
      (IsFractionRing.injective _ _)
set_option backward.isDefEq.respectTransparency.types false in
private theorem preimage_eq_of_finite {X Y : Scheme.{0}} [IsIntegral Y] (π : Y ⟶ X) [IsSeparated π]
    {U : X.Opens} {V : Y.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (hyV : genericPoint Y ∈ V) (e : V ≤ π ⁻¹ᵁ U) (hfin : (π.appLE U V e).hom.Finite) :
    π ⁻¹ᵁ U = V := by
  haveI : IsAffine U := hU
  haveI : IsAffine V := hV
  haveI : IsFinite (π.resLE U V e) := by
    rw [HasAffineProperty.iff_of_isAffine (P := @IsFinite)]
    refine ⟨inferInstance, ?_⟩
    rw [Scheme.Hom.appTop, Scheme.Hom.resLE_app_top]
    simp only [CommRingCat.hom_comp]
    refine RingHom.Finite.comp (RingHom.Finite.comp ?_ hfin) ?_
    · exact RingHom.Finite.of_surjective _ (ConcreteCategory.bijective_of_isIso _).2
    · exact RingHom.Finite.of_surjective _ (ConcreteCategory.bijective_of_isIso _).2
  haveI : IsFinite (Y.homOfLE e ≫ π ∣_ U) := this
  haveI : IsFinite (Y.homOfLE e) := IsFinite.of_comp _ (π ∣_ U)
  haveI : Nonempty (π ⁻¹ᵁ U : Y.Opens) := ⟨⟨_, e hyV⟩⟩
  have hcl : IsClopen (Set.range (Y.homOfLE e)) :=
    ⟨(Y.homOfLE e).isClosedMap.isClosed_range, (Y.homOfLE e).isOpenEmbedding.isOpen_range⟩
  have huniv := hcl.eq_univ ⟨_, ⟨⟨_, hyV⟩, rfl⟩⟩
  refine le_antisymm (fun y hy => ?_) e
  obtain ⟨z, hz⟩ : (⟨y, hy⟩ : (π ⁻¹ᵁ U : Y.Opens)) ∈ Set.range (Y.homOfLE e) := huniv ▸ trivial
  have : z.1 = y := by
    have := congrArg Subtype.val hz
    exact (Scheme.homOfLE_apply e z).symm.trans this
  exact this ▸ z.2
private theorem shrink {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y] (π : Y ⟶ X) [IsSeparated π]
    (hg : π (genericPoint Y) = genericPoint X) {U₀ : X.Opens} {V₀ : Y.Opens} (hU₀ : IsAffineOpen U₀)
    (hV₀ : IsAffineOpen V₀) (hyV₀ : genericPoint Y ∈ V₀) (hVle : V₀ ≤ π ⁻¹ᵁ U₀)
    (P : ∀ (A' B' : Type) [CommRing A'] [CommRing B'] [Algebra A' B'], Prop)
    (a : Γ(X, U₀)) (ha : a ≠ 0)
    (H : letI := (π.appLE U₀ V₀ hVle).hom.toAlgebra
      ∀ (A' B' : Type) [CommRing A'] [CommRing B'] [Algebra Γ(X, U₀) A'] [Algebra Γ(Y, V₀) B']
      [Algebra A' B'] [Algebra Γ(X, U₀) B'] [IsScalarTower Γ(X, U₀) A' B']
      [IsScalarTower Γ(X, U₀) Γ(Y, V₀) B'],
      IsLocalization.Away a A' → IsLocalization.Away (algebraMap Γ(X, U₀) Γ(Y, V₀) a) B' →
      Module.Finite A' B' ∧ P A' B') :
    ∃ U : X.Opens, IsAffineOpen U ∧ genericPoint X ∈ U ∧ IsAffineOpen (π ⁻¹ᵁ U) ∧
      (letI := (π.appLE U (π ⁻¹ᵁ U) le_rfl).hom.toAlgebra
       Module.Finite Γ(X, U) Γ(Y, π ⁻¹ᵁ U) ∧ P Γ(X, U) Γ(Y, π ⁻¹ᵁ U)) := by
  letI : Algebra Γ(X, U₀) Γ(Y, V₀) := (π.appLE U₀ V₀ hVle).hom.toAlgebra
  have hUU₀ : X.basicOpen a ≤ U₀ := X.basicOpen_le _
  have hUa : IsAffineOpen (X.basicOpen a) := hU₀.basicOpen _
  have hxU : genericPoint X ∈ X.basicOpen a := by
    have hne : X.basicOpen a ≠ ⊥ := fun h => ha ((basicOpen_eq_bot_iff _).1 h)
    obtain ⟨z, hz⟩ := (TopologicalSpace.Opens.ne_bot_iff_nonempty _).1 hne
    exact ((genericPoint_spec X).mem_open_set_iff (X.basicOpen a).isOpen).2 ⟨z, trivial, hz⟩
  set U : X.Opens := X.basicOpen a with hU_def
  set V : Y.Opens := Y.basicOpen (π.appLE U₀ V₀ hVle a) with hV_def
  have hVV₀ : V ≤ V₀ := Y.basicOpen_le _
  have hVe : V = V₀ ⊓ π ⁻¹ᵁ U := Scheme.basicOpen_appLE π V₀ U₀ hVle _
  have hVU : V ≤ π ⁻¹ᵁ U := by rw [hVe]; exact inf_le_right
  have hVa : IsAffineOpen V := hV₀.basicOpen _
  have hyV : genericPoint Y ∈ V := by
    rw [hVe]; exact ⟨hyV₀, show π (genericPoint Y) ∈ U from hg ▸ hxU⟩
  letI iA : Algebra Γ(X, U₀) Γ(X, U) := (X.presheaf.map (homOfLE hUU₀).op).hom.toAlgebra
  letI iB : Algebra Γ(Y, V₀) Γ(Y, V) := (Y.presheaf.map (homOfLE hVV₀).op).hom.toAlgebra
  letI iAB : Algebra Γ(X, U) Γ(Y, V) := (π.appLE U V hVU).hom.toAlgebra
  letI iAB' : Algebra Γ(X, U₀) Γ(Y, V) := (π.appLE U₀ V (hVV₀.trans hVle)).hom.toAlgebra
  haveI : IsScalarTower Γ(X, U₀) Γ(X, U) Γ(Y, V) := IsScalarTower.of_algebraMap_eq'
    (congrArg CommRingCat.Hom.hom (π.map_appLE hVU (homOfLE hUU₀).op).symm)
  haveI : IsScalarTower Γ(X, U₀) Γ(Y, V₀) Γ(Y, V) := IsScalarTower.of_algebraMap_eq'
    (congrArg CommRingCat.Hom.hom (π.appLE_map hVle (homOfLE hVV₀).op).symm)
  have hlA : IsLocalization.Away a Γ(X, U) :=
    hU₀.isLocalization_of_eq_basicOpen _ (homOfLE hUU₀) rfl
  have hlB : IsLocalization.Away (algebraMap Γ(X, U₀) Γ(Y, V₀) a) Γ(Y, V) :=
    hV₀.isLocalization_of_eq_basicOpen _ (homOfLE hVV₀) rfl
  obtain ⟨hfin, hP⟩ := H Γ(X, U) Γ(Y, V) hlA hlB
  have hpre : π ⁻¹ᵁ U = V := preimage_eq_of_finite π hUa hVa hyV hVU hfin
  have key : ∀ (W : Y.Opens) (hW : W ≤ π ⁻¹ᵁ U), W = π ⁻¹ᵁ U →
      (letI := (π.appLE U W hW).hom.toAlgebra
       Module.Finite Γ(X, U) Γ(Y, W) ∧ P Γ(X, U) Γ(Y, W)) →
      (letI := (π.appLE U (π ⁻¹ᵁ U) le_rfl).hom.toAlgebra
       Module.Finite Γ(X, U) Γ(Y, π ⁻¹ᵁ U) ∧ P Γ(X, U) Γ(Y, π ⁻¹ᵁ U)) := by
    rintro W hW rfl h1
    exact h1
  exact ⟨U, hUa, hxU, hpre ▸ hVa, key V hVU hpre.symm ⟨hfin, hP⟩⟩
end GlobalTheory.GenFinEt
end

set_option autoImplicit false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.Points
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {k : Type} [CommRing k] {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y] {p : X ⟶ Sp k} {q : Y ⟶ Sp k} {D : ℕ}, IsArithVar p D → IsArithVar q D → ∀ (π : Y ⟶ X), π ≫ p = q → π (genericPoint Y) = genericPoint X → π.residueDegree (genericPoint Y) ≠ 0 → ∃ U : X.Opens, IsAffineOpen U ∧ genericPoint X ∈ U ∧ IsAffineOpen (π ⁻¹ᵁ U) ∧ (π.app U).hom.Etale ∧ (π.app U).hom.Finite ∧ (letI := (π.app U).hom.toAlgebra; Module.Free Γ(X, U) Γ(Y, π ⁻¹ᵁ U) ∧ Module.finrank Γ(X, U) Γ(Y, π ⁻¹ᵁ U) = π.residueDegree (genericPoint Y)) := by
  intro k _ X Y _ _ p q D hX hY π hπ hg hδ
  have hqP : IsProper q := by
    obtain ⟨N, j, _, hj⟩ := hY.isProjOver
    have := isProper_str k N
    exact hj ▸ inferInstance
  have : IsSeparated (π ≫ p) := hπ ▸ (inferInstance : IsSeparated q)
  have hsep : IsSeparated π := IsSeparated.of_comp π p
  have : LocallyOfFiniteType (π ≫ p) := hπ ▸ (inferInstance : LocallyOfFiniteType q)
  have hlft : LocallyOfFiniteType π := locallyOfFiniteType_of_comp π p
  have := hX.isLocallyNoetherian
  obtain ⟨U₁, hU₁, hxU₁, hV₁, hfin₁, -⟩ : ∃ U : X.Opens, IsAffineOpen U ∧ genericPoint X ∈ U ∧
      IsAffineOpen (π ⁻¹ᵁ U) ∧ (letI := (π.appLE U (π ⁻¹ᵁ U) le_rfl).hom.toAlgebra
       Module.Finite Γ(X, U) Γ(Y, π ⁻¹ᵁ U) ∧ True) := by
    obtain ⟨U₀, hU₀, hxU₀, -⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.1 X.isBasis_affineOpens
      (TopologicalSpace.Opens.mem_top (genericPoint X))
    have hyU₀ : genericPoint Y ∈ π ⁻¹ᵁ U₀ := by
      show π (genericPoint Y) ∈ U₀
      rw [hg]; exact hxU₀
    obtain ⟨V₀, hV₀, hyV₀, hVle⟩ :=
      TopologicalSpace.Opens.isBasis_iff_nbhd.1 Y.isBasis_affineOpens hyU₀
    haveI : Nonempty U₀ := ⟨⟨_, hxU₀⟩⟩
    letI : Algebra Γ(X, U₀) Γ(Y, V₀) := (π.appLE U₀ V₀ hVle).hom.toAlgebra
    haveI : Algebra.FiniteType Γ(X, U₀) Γ(Y, V₀) :=
      HasRingHomProperty.appLE @LocallyOfFiniteType π hlft ⟨U₀, hU₀⟩ ⟨V₀, hV₀⟩ hVle
    haveI : Algebra.IsAlgebraic Γ(X, U₀) Γ(Y, V₀) :=
      (GenFinEt.inj_alg_rank π hg hδ hU₀ hV₀ hyV₀ hVle).2.1
    obtain ⟨a, ha, H⟩ := GenFinEt.generic_finite Γ(X, U₀) Γ(Y, V₀)
    exact GenFinEt.shrink π hg hU₀ hV₀ hyV₀ hVle (fun _ _ _ _ _ => True) a ha
      fun A' B' _ _ _ _ _ _ _ _ hA hB => ⟨H A' B' hA hB, trivial⟩
  have hyV₁ : genericPoint Y ∈ π ⁻¹ᵁ U₁ := by
    show π (genericPoint Y) ∈ U₁
    rw [hg]; exact hxU₁
  obtain ⟨U, hU, hxU, hV, hfin, hfree, het⟩ : ∃ U : X.Opens, IsAffineOpen U ∧ genericPoint X ∈ U ∧
      IsAffineOpen (π ⁻¹ᵁ U) ∧ (letI := (π.appLE U (π ⁻¹ᵁ U) le_rfl).hom.toAlgebra
       Module.Finite Γ(X, U) Γ(Y, π ⁻¹ᵁ U) ∧ Module.Free Γ(X, U) Γ(Y, π ⁻¹ᵁ U) ∧
        Algebra.Etale Γ(X, U) Γ(Y, π ⁻¹ᵁ U)) := by
    haveI : Nonempty U₁ := ⟨⟨_, hxU₁⟩⟩
    haveI : Nonempty (π ⁻¹ᵁ U₁ : Y.Opens) := ⟨⟨_, hyV₁⟩⟩
    letI : Algebra Γ(X, U₁) Γ(Y, π ⁻¹ᵁ U₁) := (π.appLE U₁ (π ⁻¹ᵁ U₁) le_rfl).hom.toAlgebra
    haveI : IsNoetherianRing Γ(X, U₁) := IsLocallyNoetherian.component_noetherian ⟨U₁, hU₁⟩
    haveI : CharZero Γ(X, U₁) :=
      ((resG X (le_top : U₁ ≤ ⊤)).charZero_iff (map_injective_of_isIntegral X _)).1 hX.charZero
    haveI : FaithfulSMul Γ(X, U₁) Γ(Y, π ⁻¹ᵁ U₁) :=
      (GenFinEt.inj_alg_rank π hg hδ hU₁ hV₁ hyV₁ le_rfl).1
    obtain ⟨a, ha, Ha⟩ := GenFinEt.generic_free Γ(X, U₁) Γ(Y, π ⁻¹ᵁ U₁)
    obtain ⟨b, hb, Hb⟩ := GenFinEt.generic_etale Γ(X, U₁) Γ(Y, π ⁻¹ᵁ U₁)
    refine GenFinEt.shrink π hg hU₁ hV₁ hyV₁ le_rfl
      (fun A' B' _ _ _ => Module.Free A' B' ∧ Algebra.Etale A' B') (a * b) (mul_ne_zero ha hb)
      fun A' B' _ _ _ _ _ _ _ _ hA hB => ⟨?_, Ha b A' B' hA hB,
        Hb a A' B' (by rw [mul_comm]; exact hA) (by rw [mul_comm]; exact hB)⟩
    haveI : IsLocalization (Algebra.algebraMapSubmonoid Γ(Y, π ⁻¹ᵁ U₁) (Submonoid.powers (a * b))) B' := by
      rw [Algebra.algebraMapSubmonoid_powers]; exact hB
    exact Module.Finite.of_isLocalization Γ(X, U₁) Γ(Y, π ⁻¹ᵁ U₁) (Submonoid.powers (a * b))
  have hyV : genericPoint Y ∈ π ⁻¹ᵁ U := by
    show π (genericPoint Y) ∈ U
    rw [hg]; exact hxU
  refine ⟨U, hU, hxU, hV, ?_⟩
  rw [Scheme.Hom.app_eq_appLE]
  exact ⟨het, hfin, hfree, (GenFinEt.inj_alg_rank π hg hδ hU hV hyV le_rfl).2.2⟩
end _root_.GlobalTheory.T
