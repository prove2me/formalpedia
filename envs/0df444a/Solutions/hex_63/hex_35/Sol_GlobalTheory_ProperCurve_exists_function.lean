-- Prove2me | solution 1 for GlobalTheory.ProperCurve.exists_function
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T15:31:27.093983+00:00
-- url     : https://prove2.me/submissions/1c1b432d-d19c-4da1-88d8-d9d9ccab0903

import Mathlib
import Definitions.hex_d5.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsionFreeOfForallExists
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_13.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsLineBundleExtension
import Definitions.hex_82.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RingKrullDimQuotientEqOfMemMinimalPrimes
import Definitions.hex_9a.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLocalSubringGenericPoint
import Theorems.hex_11.hex_b6.Thm_GlobalTheory_ProperCurve_exists_pow_mem_maximalIdeal
import Theorems.hex_e2.hex_9d.Thm_GlobalTheory_ProperCurve_valuation_div_lt_one
import Theorems.hex_8a.hex_52.Thm_GlobalTheory_ProperCurve_exists_polynomial
import Theorems.hex_de.hex_a3.Thm_GlobalTheory_ProperCurve_exists_polynomial_integral
import Theorems.hex_a4.hex_03.Thm_GlobalTheory_ProperCurve_exists_ne_genericPoint
import Theorems.hex_fa.hex_11.Thm_GlobalTheory_ProperCurve_finite_of_isClosed
import Theorems.hex_11.hex_40.Thm_GlobalTheory_ProperCurve_krullDimLE_stalk
import Theorems.hex_bf.hex_15.Thm_GlobalTheory_ProperCurve_exists_mem_maximalIdeal
import Theorems.hex_a2.hex_57.Thm_GlobalTheory_ProperCurve_ringKrullDim_eq_one
import Theorems.hex_aa.hex_12.Thm_GlobalTheory_Cube_SemiHom_homology_cechClass
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_3d.hex_bd.Thm_GlobalTheory_DiffVanish_exists_polynomial
import Theorems.hex_20.hex_f1.Thm_GlobalTheory_ExtendLineBundle_germ_mem
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_74.hex_c1.Thm_GlobalTheory_Kempf_interSheaf_map_hom_app
import Theorems.hex_e3.hex_78.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_map
import Theorems.hex_ef.hex_3f.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_obj
import Theorems.hex_55.hex_a0.Thm_GlobalTheory_Kempf_toInter_app_hom_app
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
import Theorems.hex_40.hex_65.Thm_GlobalTheory_SS_FrobField_Good_sup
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
import Theorems.hex_98.hex_65.Thm_GlobalTheory_VB_IsSplitBy_injective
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
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Cube.SemiHom.homology_cechClass
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.Kempf.interSheaf_map_hom_app
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_map
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_obj
attribute [local simp] GlobalTheory.Kempf.toInter_app_hom_app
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
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits Polynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ProperCurve
open GlobalTheory.ExtendLineBundle GlobalTheory.ProjSpace
variable {C : Scheme.{0}} [IsIntegral C]
attribute [local instance] GlobalTheory.ProperCurve.specOrder
namespace GlobalTheory.ProperCurve
theorem _root_.solution {k : Type} [Field k] (f : C ⟶ Sp k) [LocallyOfFiniteType f]
    [NoetherianSpace C] (hd : topologicalKrullDim C = 1) :
    ∃ τ : C.functionField, τ ≠ 0 ∧ (∃ x, τ⁻¹ ∉ localSubring x) ∧
      ∀ x, τ ∈ localSubring x ∨ τ⁻¹ ∈ localSubring x := by
  classical
  obtain ⟨x₀, hx₀⟩ := exists_ne_genericPoint hd
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := x₀) trivial
  have hη := genericPoint_mem hxU
  have : Nonempty U := ⟨⟨_, hxU⟩⟩
  let ρ : k →+* Γ(C, U) := ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ U le_top).hom
  have hρ : ρ.FiniteType :=
    (f.finiteType_appLE (isAffineOpen_top _) hU le_top).comp
      (RingHom.FiniteType.of_surjective _
        (Scheme.ΓSpecIso (.of k)).symm.commRingCatIsoToRingEquiv.surjective)
  let := ρ.toAlgebra
  have : Algebra.FiniteType k Γ(C, U) := hρ
  obtain ⟨g, hg, hint⟩ := exists_polynomial_integral (k := k) Γ(C, U) (ringKrullDim_eq_one hd hU hxU hx₀)
  have := functionField_isFractionRing_of_isAffineOpen C U hU
  let := g.toRingHom.toAlgebra
  let : Algebra k[X] C.functionField :=
    ((algebraMap Γ(C, U) C.functionField).comp g.toRingHom).toAlgebra
  have : IsScalarTower k[X] Γ(C, U) C.functionField := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FaithfulSMul k[X] Γ(C, U) := (faithfulSMul_iff_algebraMap_injective _ _).mpr hg
  have : Algebra.IsIntegral k[X] Γ(C, U) := ⟨hint⟩
  have : Algebra.IsAlgebraic Γ(C, U) C.functionField :=
    IsLocalization.isAlgebraic _ (nonZeroDivisors _)
  have : Algebra.IsAlgebraic k[X] C.functionField := Algebra.IsAlgebraic.trans _ Γ(C, U) _
  have hinj : Function.Injective (algebraMap k[X] C.functionField) :=
    (IsFractionRing.injective Γ(C, U) C.functionField).comp hg
  have hconst : ∀ (c : k) (x : C), algebraMap k[X] C.functionField (Polynomial.C c) ∈ localSubring x := by
    intro c x
    have e : algebraMap k[X] C.functionField (Polynomial.C c) =
        C.presheaf.germ ⊤ _ trivial (f.appTop ((Scheme.ΓSpecIso (.of k)).inv c)) := by
      change C.presheaf.germ U _ hη (g (algebraMap k k[X] c)) = _
      rw [g.commutes]
      exact C.presheaf.germ_res_apply (homOfLE le_top) _ hη _
    rw [e]
    exact germ_mem (U := ⊤) trivial _ _
  let S : Set C := insert x₀ (U : Set C)ᶜ
  have hSη : ∀ x : S, x.1 ≠ genericPoint C := by
    rintro ⟨x, rfl | hx⟩
    · exact hx₀
    · rintro rfl; exact hx hη
  have : Finite S := ((finite_of_isClosed hd U.isOpen.isClosed_compl fun h => h hη).insert x₀).to_subtype
  have := Fintype.ofFinite S
  choose a ha ha0 using fun x : S => exists_mem_maximalIdeal (hSη x)
  choose p hp0 hp using fun x : S => exists_polynomial (k := k)
    ((map_ne_zero_iff _ (IsFractionRing.injective _ C.functionField)).2 (ha0 x))
  let q : k[X] := X * ∏ x, p x
  have hq0 : q ≠ 0 := mul_ne_zero X_ne_zero (Finset.prod_ne_zero_iff.2 fun x _ => hp0 x)
  have hq : q.natDegree ≠ 0 := by
    rw [natDegree_X_mul (right_ne_zero_of_mul hq0)]; omega
  set c := algebraMap k[X] C.functionField q with hc
  have hc0 : c ≠ 0 := (map_ne_zero_iff _ hinj).2 hq0
  have hc1 : 1 + c ^ 2 ≠ 0 := by
    rw [hc, ← map_pow, ← map_one (algebraMap k[X] C.functionField), ← map_add, map_ne_zero_iff _ hinj]
    intro h
    simpa [q] using congrArg (eval 0) h
  have ht := div_ne_zero hc0 hc1
  choose N hN using fun x : S =>
    have := krullDimLE_stalk hd x.1
    exists_pow_mem_maximalIdeal (ha x) (ha0 x) ht fun V hV h => valuation_div_lt_one _
      (hp x q ((Finset.dvd_prod_of_mem p (Finset.mem_univ x)).mul_left X) hq V
        (fun c => by obtain ⟨r, hr⟩ := hconst c x; exact hr ▸ hV r) h)
  have hN' := fun x : S => hN x _ (Finset.le_sup (f := N) (Finset.mem_univ x))
  refine ⟨(c / (1 + c ^ 2)) ^ Finset.univ.sup N, pow_ne_zero _ ht, ⟨x₀, ?_⟩, fun x => ?_⟩
  · obtain ⟨r, hr, e⟩ := hN' ⟨x₀, Set.mem_insert _ _⟩
    rintro ⟨s, hs⟩
    refine hr (IsUnit.of_mul_eq_one s (IsFractionRing.injective _ C.functionField ?_))
    rw [map_mul, map_one, e, hs, mul_inv_cancel₀ (pow_ne_zero _ ht)]
  · by_cases hx : x ∈ U
    · obtain ⟨r, hr⟩ : c ∈ localSubring x := germ_mem hx hη (g q)
      have key : ∀ u v : C.presheaf.stalk x, IsUnit v →
          algebraMap _ C.functionField u / algebraMap _ C.functionField v ∈ localSubring x := by
        rintro u _ ⟨v, rfl⟩
        exact ⟨u * ↑v⁻¹, by rw [map_mul, map_units_inv, div_eq_mul_inv]⟩
      by_cases hu : IsUnit r
      · right
        rw [← inv_pow, inv_div]
        refine pow_mem ?_ _
        have := key (1 + r ^ 2) r hu
        rwa [map_add, map_one, map_pow, hr] at this
      · left
        refine pow_mem ?_ _
        have hu' : IsUnit (1 + r ^ 2) := by
          refine (IsLocalRing.isUnit_or_isUnit_of_add_one (a := 1 + r ^ 2) (b := -r ^ 2)
            (by ring)).resolve_right fun h => hu ?_
          exact (isUnit_pow_iff two_ne_zero).1 ((IsUnit.neg_iff _).1 h)
        simpa only [map_add, map_one, map_pow, hr] using key r (1 + r ^ 2) hu'
    · obtain ⟨r, -, e⟩ := hN' ⟨x, Set.mem_insert_of_mem _ hx⟩
      exact .inl ⟨r, e⟩
end GlobalTheory.ProperCurve
