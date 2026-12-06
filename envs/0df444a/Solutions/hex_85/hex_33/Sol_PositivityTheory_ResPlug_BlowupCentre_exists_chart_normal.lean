-- Prove2me | solution 1 for PositivityTheory.ResPlug.BlowupCentre.exists_chart_normal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:48:50.01687+00:00
-- url     : https://prove2.me/submissions/fb69f2ae-2329-46bc-b3e7-f0ff99779567

import Mathlib
import Definitions.hex_1d.hex_3b.Def_Development_ResolutionOfSingularities_Statements
import Definitions.hex_fe.hex_90.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossingsClopen
import Definitions.hex_85.hex_ae.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossingsChartNormalization
import Definitions.hex_05.hex_79.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__NotSubsetOfDenseCompl_8b1e5979a66a1baf
import Definitions.hex_09.hex_a3.Def_Development_WeilBound_CoreStatements_ResolutionCharZero_ExistsFinsetComapProdIdealEqSpanProdCoord
import Theorems.hex_41.hex_01.Thm_PositivityTheory_ResPlug_BlowupCentre_eq_some_and_not_of_bind_ite_eq_some
import Theorems.hex_61.hex_53.Thm_PositivityTheory_ResPlug_BlowupCentre_of_bind_ite_eq_none
import Theorems.hex_d6.hex_20.Thm_PositivityTheory_ResPlug_BlowupCentre_mem_basicOpen_iff_notMem_primeIdealOf
import Theorems.hex_8c.hex_6f.Thm_PositivityTheory_ResPlug_BlowupCentre_mem_support_of_ideal_eq_span_singleton
import Theorems.hex_d4.hex_d0.Thm_PositivityTheory_ResPlug_BlowupCentre_mem_primeIdealOf_of_mem_support_of_ideal_eq_span_singleton
import Theorems.hex_14.hex_b4.Thm_PositivityTheory_ResPlug_BlowupCentre_restrictIdeal_eq_top_of_le_basicOpen
import Theorems.hex_d3.hex_80.Thm_Derivation_liftToLocalization_algebraMap
import Theorems.hex_02.hex_df.Thm_Derivation_mapToLocalization_algebraMap
import Theorems.hex_60.hex_82.Thm_FunctorialResolution_EmbeddedResolution_EtaleChart_coordRingHom_X
import Theorems.hex_7d.hex_4b.Thm_FunctorialResolution_EmbeddedResolution_EtaleChart_ideal_eq_span_coord
import Theorems.hex_f4.hex_b7.Thm_FunctorialResolution_EmbeddedResolution_EtaleChart_ofCoords_map
import Theorems.hex_5d.hex_6a.Thm_FunctorialResolution_EmbeddedResolution_EtaleCoordinates_basisDerivation_apply
import Theorems.hex_af.hex_48.Thm_FunctorialResolution_EmbeddedResolution_coordVectorInl_inl
import Theorems.hex_1a.hex_80.Thm_FunctorialResolution_EmbeddedResolution_coordVectorInl_inr
import Theorems.hex_5b.hex_9a.Thm_FunctorialResolution_EmbeddedResolution_coordVectorInr_inl
import Theorems.hex_a3.hex_3a.Thm_FunctorialResolution_EmbeddedResolution_coordVectorInr_inr
import Theorems.hex_5f.hex_d0.Thm_FunctorialResolution_EmbeddedResolution_derivIdealSheafIterate_ideal
import Theorems.hex_86.hex_e6.Thm_FunctorialResolution_EmbeddedResolution_derivIdealSheafIterate_zero
import Theorems.hex_65.hex_b1.Thm_FunctorialResolution_EmbeddedResolution_derivIdealSheaf_ideal
import Theorems.hex_46.hex_a4.Thm_FunctorialResolution_EmbeddedResolution_pullbackCoord_def
import Theorems.hex_d8.hex_d4.Thm_FunctorialResolution_EmbeddedResolution_restrictIdeal_eq_restrict_coordIdeal_of_le
import Theorems.hex_1e.hex_ff.Thm_FunctorialResolution_EmbeddedResolution_restrictIdeal_eq_top_of_le
import Theorems.hex_aa.hex_12.Thm_GlobalTheory_Cube_SemiHom_homology_cechClass
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_74.hex_c1.Thm_GlobalTheory_Kempf_interSheaf_map_hom_app
import Theorems.hex_e3.hex_78.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_map
import Theorems.hex_ef.hex_3f.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_obj
import Theorems.hex_55.hex_a0.Thm_GlobalTheory_Kempf_toInter_app_hom_app
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_5b.hex_0c.Thm_GlobalTheory_ProjSpace_ptEquiv_mk
import Theorems.hex_2f.hex_dd.Thm_GlobalTheory_QCoh_IsFlatOver_restrict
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
import Theorems.hex_38.hex_d8.Thm_GlobalTheory_Twist_zfun_zpowSec
import Theorems.hex_99.hex_c5.Thm_GlobalTheory_Twist_zfun_zpull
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
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Derivation.liftToLocalization_algebraMap
attribute [local simp] Derivation.mapToLocalization_algebraMap
attribute [local simp] FunctorialResolution.EmbeddedResolution.EtaleChart.coordRingHom_X
attribute [local simp] FunctorialResolution.EmbeddedResolution.EtaleChart.ofCoords_map
attribute [local simp] FunctorialResolution.EmbeddedResolution.EtaleCoordinates.basisDerivation_apply
attribute [local simp] FunctorialResolution.EmbeddedResolution.coordVectorInl_inl
attribute [local simp] FunctorialResolution.EmbeddedResolution.coordVectorInl_inr
attribute [local simp] FunctorialResolution.EmbeddedResolution.coordVectorInr_inl
attribute [local simp] FunctorialResolution.EmbeddedResolution.coordVectorInr_inr
attribute [local simp] FunctorialResolution.EmbeddedResolution.derivIdealSheafIterate_ideal
attribute [local simp] FunctorialResolution.EmbeddedResolution.derivIdealSheafIterate_zero
attribute [local simp] FunctorialResolution.EmbeddedResolution.derivIdealSheaf_ideal
attribute [local simp] FunctorialResolution.EmbeddedResolution.pullbackCoord_def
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
universe u
noncomputable section
open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace
open PositivityTheory PositivityTheory.ResPlug PositivityTheory.ResPlug.BlowupCentre
open FunctorialResolution FunctorialResolution.EmbeddedResolution
variable {X : Scheme.{u}} {k : Type u} [Field k] {p : X ⟶ Spec (CommRingCat.of k)}
namespace PositivityTheory.ResPlug.BlowupCentre
theorem _root_.solution (F : List X.IdealSheafData) (y : ↥X) (U : X.Opens)
    (hU : IsAffineOpen U) (hyU : y ∈ U) {n : ℕ} (c : EtaleChart p U n) (γ : ℕ → Option (Fin n))
    (hdesc : ∀ i, ∀ hi : i < F.length,
      (γ i = none → restrictIdeal (F[i]'hi) U = ⊤) ∧
        ∀ j, γ i = some j → restrictIdeal (F[i]'hi) U = c.coordIdeal {j})
    (hinj : ∀ i i', i < F.length → i' < F.length → ∀ j, γ i = some j → γ i' = some j → i = i')
    (Z : X.IdealSheafData) (S : Finset (Fin n)) (hZ : restrictIdeal Z U = c.coordIdeal S) :
    ∃ (U' : X.Opens) (hU' : IsAffineOpen U') (hy' : y ∈ U')
      (c' : EtaleChart p U' n) (γ' : ℕ → Option (Fin n)),
      (∀ i, ∀ hi : i < F.length,
        (γ' i = none → restrictIdeal (F[i]'hi) U' = ⊤) ∧
          ∀ j, γ' i = some j → restrictIdeal (F[i]'hi) U' = c'.coordIdeal {j}) ∧
      (∀ i i', i < F.length → i' < F.length → ∀ j, γ' i = some j → γ' i' = some j → i = i') ∧
      (∀ i, i < F.length → ∀ j, γ' i = some j →
        c'.coord j ∈ (hU'.primeIdealOf ⟨y, hy'⟩).asIdeal) ∧
      restrictIdeal Z U' = c'.coordIdeal S := by
  classical
  set notInPrime : Finset (Fin n) :=
    Finset.univ.filter (fun j => c.coord j ∉ (hU.primeIdealOf ⟨y, hyU⟩).asIdeal) with hBadDef
  have hBad : ∀ j : Fin n, j ∈ notInPrime ↔ c.coord j ∉ (hU.primeIdealOf ⟨y, hyU⟩).asIdeal := by
    intro j
    rw [hBadDef]
    simp
  set t : Γ(X, U) := ∏ j ∈ notInPrime, c.coord j with htdef
  have ht : t ∉ (hU.primeIdealOf ⟨y, hyU⟩).asIdeal := by
    have hmem : ∀ j ∈ notInPrime, c.coord j ∈ Ideal.primeCompl (hU.primeIdealOf ⟨y, hyU⟩).asIdeal :=
      fun j hj => (hBad j).mp hj
    have hprod := Submonoid.prod_mem (Ideal.primeCompl (hU.primeIdealOf ⟨y, hyU⟩).asIdeal) hmem
    rw [← htdef] at hprod
    exact hprod
  have hUt : IsAffineOpen (X.basicOpen t) := hU.basicOpen t
  have hle : X.basicOpen t ≤ U := X.basicOpen_le t
  have hy' : y ∈ X.basicOpen t := (mem_basicOpen_iff_notMem_primeIdealOf hU t ⟨y, hyU⟩).mpr ht
  have hbasic_le : ∀ j ∈ notInPrime, X.basicOpen t ≤ X.basicOpen (c.coord j) := by
    intro j hj
    have hsplit : t = c.coord j * ∏ i ∈ notInPrime.erase j, c.coord i := by
      rw [htdef]
      exact (Finset.mul_prod_erase notInPrime (fun i => c.coord i) hj).symm
    rw [hsplit, Scheme.basicOpen_mul]
    exact inf_le_left
  refine ⟨X.basicOpen t, hUt, hy', c.restrict hle,
    fun i => (γ i).bind (fun j0 => if j0 ∈ notInPrime then none else some j0), ?_, ?_, ?_,
    restrictIdeal_eq_restrict_coordIdeal_of_le hle c Z S hZ⟩
  · intro i hi
    obtain ⟨hA, hB⟩ := hdesc i hi
    constructor
    · intro hnone
      have hnone' : (γ i).bind (fun j0 => if j0 ∈ notInPrime then none else some j0) = none := hnone
      by_cases hg : γ i = none
      · exact restrictIdeal_eq_top_of_le _ hle (hA hg)
      · obtain ⟨j0, hj0⟩ := Option.ne_none_iff_exists'.mp hg
        have hb : j0 ∈ notInPrime := of_bind_ite_eq_none (fun j1 => j1 ∈ notInPrime) hj0 hnone'
        have hideal : (F[i]'hi).ideal ⟨U, hU⟩ = Ideal.span {c.coord j0} := by
          rw [c.ideal_eq_span_coord hU _ _ (hB j0 hj0), Finset.coe_singleton,
            Set.image_singleton]
        exact restrictIdeal_eq_top_of_le_basicOpen hU _ (c.coord j0) hideal (hbasic_le j0 hb)
    · intro j hj
      have hj' : (γ i).bind (fun j0 => if j0 ∈ notInPrime then none else some j0) = some j := hj
      obtain ⟨hg, hb⟩ := eq_some_and_not_of_bind_ite_eq_some (fun j1 => j1 ∈ notInPrime) hj'
      exact restrictIdeal_eq_restrict_coordIdeal_of_le hle c _ _ (hB j hg)
  · intro i i' hi hi' j hj hj'
    have hja : (γ i).bind (fun j0 => if j0 ∈ notInPrime then none else some j0) = some j := hj
    have hjb : (γ i').bind (fun j0 => if j0 ∈ notInPrime then none else some j0) = some j := hj'
    exact hinj i i' hi hi' j (eq_some_and_not_of_bind_ite_eq_some (fun j1 => j1 ∈ notInPrime) hja).1
      (eq_some_and_not_of_bind_ite_eq_some (fun j1 => j1 ∈ notInPrime) hjb).1
  · intro i hi j hj
    obtain ⟨_, hB⟩ := hdesc i hi
    have hj' : (γ i).bind (fun j0 => if j0 ∈ notInPrime then none else some j0) = some j := hj
    obtain ⟨hg, hb⟩ := eq_some_and_not_of_bind_ite_eq_some (fun j1 => j1 ∈ notInPrime) hj'
    have hmemP : c.coord j ∈ (hU.primeIdealOf ⟨y, hyU⟩).asIdeal := by
      by_contra hcon
      exact hb ((hBad j).mpr hcon)
    have hidU : (F[i]'hi).ideal ⟨U, hU⟩ = Ideal.span {c.coord j} := by
      rw [c.ideal_eq_span_coord hU _ _ (hB j hg), Finset.coe_singleton, Set.image_singleton]
    have hynb : y ∉ X.basicOpen (c.coord j) := fun hc =>
      (mem_basicOpen_iff_notMem_primeIdealOf hU (c.coord j) ⟨y, hyU⟩).mp hc hmemP
    have hysup : y ∈ (F[i]'hi).support :=
      mem_support_of_ideal_eq_span_singleton _ hU hyU (c.coord j) hidU hynb
    have hidU' : (F[i]'hi).ideal ⟨X.basicOpen t, hUt⟩
        = Ideal.span {(c.restrict hle).coord j} := by
      rw [(c.restrict hle).ideal_eq_span_coord hUt _ _
        (restrictIdeal_eq_restrict_coordIdeal_of_le hle c _ _ (hB j hg)), Finset.coe_singleton,
        Set.image_singleton]
    exact mem_primeIdealOf_of_mem_support_of_ideal_eq_span_singleton _ hUt hy' _ hidU' hysup
end PositivityTheory.ResPlug.BlowupCentre
