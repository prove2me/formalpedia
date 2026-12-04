-- Prove2me | solution 1 for GlobalTheory.EtUnit.unit_mul_monomial_of_forall_height_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T13:43:51.637744+00:00
-- url     : https://prove2.me/submissions/f25cb197-08c4-4e13-98ca-285399713122

import Mathlib
import Definitions.hex_a7.hex_c2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CechFam
import Definitions.hex_34.hex_a8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLifted
import Definitions.hex_13.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsEtCoord
import Definitions.hex_b5.hex_76.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__KawamataViehweg_a8796e91b38fe205
import Definitions.hex_b8.hex_ba.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsLogCanonicalMultipleCanonical_ba147a4b1805030e
import Definitions.hex_e6.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAffineOpenPreimageOfIsPullback
import Definitions.hex_a8.hex_97.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_FiniteCohPushforwardIffOfIsClosedImmersion
import Definitions.hex_95.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CechModulesFunctorShortExactOfIsAffineOpen
import Definitions.hex_cb.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSubsingletonCohTwistTensLbPow
import Definitions.hex_c0.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsRegularRingOfSmooth
import Definitions.hex_33.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RegularLocalRingNormalDomain
import Definitions.hex_1d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MemRangeOfForallHeightEqOneOfIsReflexive
import Definitions.hex_db.hex_54.Def_Development_WeilBound_CoreStatements_PublishedTheorems_NadelVanishingPairs_NadelVanishingLemmas_EtaleCoordinateQuotientRegular
import Definitions.hex_06.hex_98.Def_Development_WeilBound_CoreStatements_PublishedTheorems_NadelVanishingPairs_NadelVanishingLemmas_RegularQuotientPrimeElement
import Definitions.hex_72.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsStripFinitelyManyPrimeFactorsStatement
import Definitions.hex_81.hex_8a.Def_Development_WeilBound_CoreStatements_PublishedTheorems_NadelVanishingPairs_NadelVanishingLemmas_AssociatedOfHeightOneAgree
import Definitions.hex_6b.hex_9c.Def_Development_WeilBound_CoreStatements_PublishedTheorems_NadelVanishingPairs_NadelVanishingLemmas_UnitOfHeightOnePrimes
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_bf.hex_4c.Thm_GlobalTheory_AlgChart_restr_source
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_30.hex_d6.Thm_GlobalTheory_Cartier_formOf_resForm
import Theorems.hex_4c.hex_b0.Thm_GlobalTheory_CechDR_SemiHom_coe_mOm
import Theorems.hex_1f.hex_30.Thm_GlobalTheory_ChowHt_IsChowFormCycle_ne_zero
import Theorems.hex_aa.hex_12.Thm_GlobalTheory_Cube_SemiHom_homology_cechClass
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_74.hex_c1.Thm_GlobalTheory_Kempf_interSheaf_map_hom_app
import Theorems.hex_e3.hex_78.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_map
import Theorems.hex_ef.hex_3f.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_obj
import Theorems.hex_55.hex_a0.Thm_GlobalTheory_Kempf_toInter_app_hom_app
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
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
import Theorems.hex_19.hex_66.Thm_GlobalTheory_SheafLES_map_id
import Theorems.hex_f3.hex_c1.Thm_GlobalTheory_SheafLES_map_zero_hom
import Theorems.hex_28.hex_c3.Thm_GlobalTheory_SheafLES_res_id
import Theorems.hex_19.hex_92.Thm_GlobalTheory_SheafLES_toAbSheaf_map_hom
import Theorems.hex_83.hex_e0.Thm_GlobalTheory_SheafLES_toAbSheaf_obj_obj
import Theorems.hex_b0.hex_1d.Thm_GlobalTheory_SheafPull_closedEquiv_apply
import Theorems.hex_fc.hex_64.Thm_GlobalTheory_SheafPull_pushEquiv_apply
import Theorems.hex_dc.hex_05.Thm_GlobalTheory_T_associated_of_height_one_agree
import Theorems.hex_43.hex_12.Thm_GlobalTheory_T_exists_strip_finitely_many_prime_factors
import Theorems.hex_bb.hex_5a.Thm_GlobalTheory_TopForm_formMap_dForm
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
import Theorems.hex_b4.hex_b7.Thm_GlobalTheory_dlogWedge_empty
import Theorems.hex_12.hex_20.Thm_GlobalTheory_fracKaehlerBasis_apply
import Theorems.hex_c9.hex_f6.Thm_GlobalTheory_interNumOn_id
import Theorems.hex_1f.hex_47.Thm_GlobalTheory_jacAlt_apply
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_7f.hex_35.Thm_GlobalTheory_ordTop_vw_zero
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_a8.hex_a9.Thm_GlobalTheory_presheafCechHZeroEquiv_symm_apply
import Theorems.hex_1a.hex_17.Thm_GlobalTheory_quotientMapCSupSpanLinFormEquiv_mk
import Theorems.hex_58.hex_27.Thm_GlobalTheory_quotientSpanLinFormEquiv_mk
import Theorems.hex_db.hex_dd.Thm_GlobalTheory_sectionsOn_equivOfSMul_apply
import Theorems.hex_49.hex_1b.Thm_GlobalTheory_topFormCoeff_topFormGen
import Theorems.hex_78.hex_d6.Thm_GlobalTheory_topSelf_zero
import Theorems.hex_eb.hex_38.Thm_P2M_GlobalTheory_SheafLES___map_026ec4bafb10
import Theorems.hex_66.hex_b3.Thm_P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
import Theorems.hex_02.hex_41.Thm_P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
import Theorems.hex_11.hex_b7.Thm_P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60
import Theorems.hex_9a.hex_c6.Thm_P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
import Theorems.hex_4a.hex_37.Thm_P2M_GlobalTheory_formMap__Multi_014b852379ac
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.AlgChart.restr_source
attribute [local simp] GlobalTheory.Cartier.formOf_resForm
attribute [local simp] GlobalTheory.CechDR.SemiHom.coe_mOm
attribute [local simp] GlobalTheory.Cube.SemiHom.homology_cechClass
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.Kempf.interSheaf_map_hom_app
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_map
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_obj
attribute [local simp] GlobalTheory.Kempf.toInter_app_hom_app
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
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
attribute [local simp] GlobalTheory.dlogWedge_empty
attribute [local simp] GlobalTheory.fracKaehlerBasis_apply
attribute [local simp] GlobalTheory.interNumOn_id
attribute [local simp] GlobalTheory.jacAlt_apply
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.ordTop_vw_zero
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.presheafCechHZeroEquiv_symm_apply
attribute [local simp] GlobalTheory.quotientMapCSupSpanLinFormEquiv_mk
attribute [local simp] GlobalTheory.quotientSpanLinFormEquiv_mk
attribute [local simp] GlobalTheory.sectionsOn.equivOfSMul_apply
attribute [local simp] GlobalTheory.topFormCoeff_topFormGen
attribute [local simp] GlobalTheory.topSelf_zero
attribute [local simp] P2M_GlobalTheory_SheafLES___map_026ec4bafb10
attribute [local simp] P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
attribute [local simp] P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
attribute [local simp] P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60
attribute [local simp] P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
attribute [local simp] P2M_GlobalTheory_formMap__Multi_014b852379ac
attribute [local simp] P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15



set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CechPic GlobalTheory.Cartier GlobalTheory.LogDR GlobalTheory.LogPair
open GlobalTheory GlobalTheory.EtUnit
namespace GlobalTheory.EtUnit
theorem _root_.solution (R K : Type) [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [IsIntegrallyClosed R] [Field K] [Algebra R K] [IsFractionRing R K]
    {n : ℕ} (π : Fin n → R) (J : Finset (Fin n)) (hπ : ∀ j ∈ J, IsUnit (π j) ∨ Prime (π j))
    (x : K) (hx : x ≠ 0)
    (h : ∀ Q : Ideal R, Q.IsPrime → Q.height = 1 → (∀ j ∈ J, π j ∉ Q) →
      ∃ c d : R, c ∉ Q ∧ d ∉ Q ∧ x * algebraMap R K d = algebraMap R K c) :
    ∃ (u : Rˣ) (m : Fin n → ℤ), x = algebraMap R K u * ∏ j ∈ J, (algebraMap R K (π j)) ^ m j := by
  obtain ⟨a0, b0, hb0, rfl⟩ := IsFractionRing.div_surjective (A := R) x
  have hb0' : b0 ≠ 0 := nonZeroDivisors.ne_zero hb0
  have hb0K : algebraMap R K b0 ≠ 0 := by
    rw [Ne, IsFractionRing.to_map_eq_zero_iff]; exact hb0'
  have ha0 : a0 ≠ 0 := by rintro rfl; simp at hx
  obtain ⟨α, a, ha, hna⟩ := GlobalTheory.T.exists_strip_finitely_many_prime_factors R π J a0 ha0
  obtain ⟨β, b, hb, hnb⟩ := GlobalTheory.T.exists_strip_finitely_many_prime_factors R π J b0 hb0'
  have hπ0 : ∀ j ∈ J, π j ≠ 0 := fun j hj =>
    (hπ j hj).elim (fun hu => hu.ne_zero) (fun hp => hp.ne_zero)
  have han : a ≠ 0 := by rintro rfl; rw [zero_mul] at ha; exact ha0 ha
  have hbn : b ≠ 0 := by rintro rfl; rw [zero_mul] at hb; exact hb0' hb
  have hprodQ : ∀ (Q : Ideal R), Q.IsPrime → (∀ j ∈ J, π j ∉ Q) →
      ∀ e : Fin n → ℕ, ∏ j ∈ J, π j ^ e j ∉ Q := by
    intro Q hQ hQJ e hmem
    obtain ⟨j, hj, hjm⟩ := Ideal.IsPrime.prod_mem_iff.mp hmem
    exact hQJ j hj (hQ.mem_of_pow_mem _ hjm)
  obtain ⟨u, hu⟩ := GlobalTheory.T.associated_of_height_one_agree R π J a b han hbn hπ
    (fun j hj hp => ⟨hna j hj hp, hnb j hj hp⟩) (fun Q hQ h1 hQJ => by
      obtain ⟨c, d, hc, hd, hcd⟩ := h Q hQ h1 hQJ
      refine ⟨c * ∏ j ∈ J, π j ^ β j, d * ∏ j ∈ J, π j ^ α j,
        hQ.mul_notMem hc (hprodQ Q hQ hQJ β), hQ.mul_notMem hd (hprodQ Q hQ hQJ α), ?_⟩
      have e1 : algebraMap R K a0 * algebraMap R K d = algebraMap R K b0 * algebraMap R K c := by
        rw [← hcd]; field_simp
      have e2 : a0 * d = b0 * c := IsFractionRing.injective R K (by rw [map_mul, map_mul, e1])
      rw [ha, hb] at e2
      linear_combination e2)
  refine ⟨u, fun j => (α j : ℤ) - β j, ?_⟩
  have hK : ∀ j ∈ J, algebraMap R K (π j) ≠ 0 := fun j hj => by
    rw [Ne, IsFractionRing.to_map_eq_zero_iff]; exact hπ0 j hj
  have hprodK : ∏ j ∈ J, algebraMap R K (π j) ^ ((α j : ℤ) - β j) =
      (∏ j ∈ J, algebraMap R K (π j) ^ α j) / ∏ j ∈ J, algebraMap R K (π j) ^ β j := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [zpow_sub₀ (hK j hj), zpow_natCast, zpow_natCast]
  have hβK : ∏ j ∈ J, algebraMap R K (π j) ^ β j ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j hj => pow_ne_zero _ (hK j hj)
  have hbK : algebraMap R K b ≠ 0 := by
    rw [Ne, IsFractionRing.to_map_eq_zero_iff]; exact hbn
  rw [hprodK, ha, hb, hu]
  simp only [map_mul, map_prod, map_pow]
  field_simp
end GlobalTheory.EtUnit
