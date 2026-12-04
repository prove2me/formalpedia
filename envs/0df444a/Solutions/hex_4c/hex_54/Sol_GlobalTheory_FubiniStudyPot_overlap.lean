-- Prove2me | solution 1 for GlobalTheory.FubiniStudyPot.overlap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T16:49:08.012815+00:00
-- url     : https://prove2.me/submissions/19322341-632e-4da9-bebe-2e1f130b588b

import Mathlib
import Definitions.hex_a9.hex_09.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_BoundaryPolynomialFunctions
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_8b.hex_a1.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailCutA
import Definitions.hex_ce.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PositivePotentialMinusSmallMultiplePsh
import Definitions.hex_5a.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviFormLogNormPositiveStatement
import Definitions.hex_00.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveAtlasPositivePotential
import Theorems.hex_6e.hex_5d.Thm_GlobalTheory_FubiniStudyPot_exists_smul_eq
import Theorems.hex_bf.hex_4c.Thm_GlobalTheory_AlgChart_restr_source
import Theorems.hex_aa.hex_12.Thm_GlobalTheory_Cube_SemiHom_homology_cechClass
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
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
import Theorems.hex_19.hex_66.Thm_GlobalTheory_SheafLES_map_id
import Theorems.hex_f3.hex_c1.Thm_GlobalTheory_SheafLES_map_zero_hom
import Theorems.hex_28.hex_c3.Thm_GlobalTheory_SheafLES_res_id
import Theorems.hex_19.hex_92.Thm_GlobalTheory_SheafLES_toAbSheaf_map_hom
import Theorems.hex_83.hex_e0.Thm_GlobalTheory_SheafLES_toAbSheaf_obj_obj
import Theorems.hex_b0.hex_1d.Thm_GlobalTheory_SheafPull_closedEquiv_apply
import Theorems.hex_fc.hex_64.Thm_GlobalTheory_SheafPull_pushEquiv_apply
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
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
import Theorems.hex_f2.hex_01.Thm_ReciprocityTheory_AnForm_P_LeviFormBoundaryTopology_continuousAt_of_holoOn
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AlgChart.restr_source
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



set_option autoImplicit false
open GlobalTheory GlobalTheory.FubiniStudyPot
open Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions
open scoped ContDiff LinearAlgebra.Projectivization
noncomputable section
variable {n : ℕ} {Y : Type} [TopologicalSpace Y]
namespace GlobalTheory.FubiniStudyPot
theorem _root_.solution (B : FinHolAtlas n Y) {N : ℕ} (F : Y → ℙ ℂ (Fin (N + 1) → ℂ)) {W W' : Set Y}
    (hW : IsOpen W) (hW' : IsOpen W') (G G' : Y → Fin (N + 1) → ℂ)
    (hG : ∀ i, B.HoloOn W fun y => G y i) (hG' : ∀ i, B.HoloOn W' fun y => G' y i)
    (hr : ∀ y ∈ W, ∃ h : G y ≠ 0, F y = Projectivization.mk ℂ (G y) h)
    (hr' : ∀ y ∈ W', ∃ h : G' y ≠ 0, F y = Projectivization.mk ℂ (G' y) h)
    (y : Y) (hy : y ∈ W ∩ W') :
    ∃ V : Set Y, IsOpen V ∧ y ∈ V ∧ ∃ H : Y → ℂ, B.HoloOn V H ∧ ∀ z ∈ V ∩ W ∩ W',
      (1 / 2 : ℝ) * Real.log (∑ i, ‖G z i‖ ^ 2) - (1 / 2 : ℝ) * Real.log (∑ i, ‖G' z i‖ ^ 2) =
        (H z).re := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (hr' y hy.2).1
  simp only [Pi.zero_apply] at hi
  set a : Y → ℂ := fun z => G z i / G' z i with ha_def
  have ha : ∀ z ∈ W ∩ W', G' z i ≠ 0 → a z ≠ 0 ∧ G z = a z • G' z := by
    intro z hz hz0
    obtain ⟨c, hc0, hc⟩ := exists_smul_eq F G G' hr hr' hz
    have hci : G z i = c * G' z i := by rw [hc]; rfl
    have : a z = c := by simp only [ha_def]; rw [hci, mul_div_assoc, div_self hz0, mul_one]
    exact ⟨this ▸ hc0, this ▸ hc⟩
  have hlog : ∀ z ∈ W ∩ W', G' z i ≠ 0 →
      (1 / 2 : ℝ) * Real.log (∑ k, ‖G z k‖ ^ 2) - (1 / 2 : ℝ) * Real.log (∑ k, ‖G' z k‖ ^ 2) =
        Real.log ‖a z‖ := by
    intro z hz hz0
    obtain ⟨ha0, hGz⟩ := ha z hz hz0
    have hS : 0 < ∑ k, ‖G' z k‖ ^ 2 :=
      Finset.sum_pos' (fun k _ => by positivity)
        ⟨i, Finset.mem_univ _, pow_pos (norm_pos_iff.2 hz0) 2⟩
    have hsum : ∑ k, ‖G z k‖ ^ 2 = ‖a z‖ ^ 2 * ∑ k, ‖G' z k‖ ^ 2 := by
      rw [hGz, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]
    have hn : ‖a z‖ ≠ 0 := norm_ne_zero_iff.2 ha0
    rw [hsum, Real.log_mul (pow_ne_zero 2 hn) hS.ne', Real.log_pow]
    push_cast
    ring
  have hay : a y ≠ 0 := (ha y hy hi).1
  refine ⟨{z | z ∈ W ∩ W' ∧ G' z i ≠ 0 ∧ a z / a y ∈ Complex.slitPlane}, ?_, ?_,
    fun z => Complex.log (a z / a y) + (Real.log ‖a y‖ : ℂ), ?_, ?_⟩
  · rw [isOpen_iff_mem_nhds]
    rintro z ⟨hz, hz0, hzs⟩
    have hg := ReciprocityTheory.AnForm.P.LeviFormBoundaryTopology.continuousAt_of_holoOn B (hG i) hz.1
    have hg' := ReciprocityTheory.AnForm.P.LeviFormBoundaryTopology.continuousAt_of_holoOn B (hG' i) hz.2
    have hac : ContinuousAt (fun z => a z / a y) z := (hg.div hg' hz0).div_const _
    filter_upwards [(hW.inter hW').mem_nhds hz, hg'.eventually_ne hz0,
      hac.preimage_mem_nhds (Complex.isOpen_slitPlane.mem_nhds hzs)] with v hv1 hv2 hv3
    exact ⟨hv1, hv2, hv3⟩
  · exact ⟨hy, hi, by rw [div_self hay]; exact Complex.one_mem_slitPlane⟩
  · intro j u hu
    obtain ⟨hut, ⟨hv, hv0, hvs⟩⟩ := hu
    have hg : AnalyticAt ℂ (fun u => G ((B.chart j).symm u) i) u := hG i j u ⟨hut, hv.1⟩
    have hg' : AnalyticAt ℂ (fun u => G' ((B.chart j).symm u) i) u := hG' i j u ⟨hut, hv.2⟩
    exact (((hg.div hg' hv0).div analyticAt_const hay).clog hvs).add analyticAt_const
  · rintro z ⟨⟨⟨hz, hz0, -⟩, -⟩, -⟩
    rw [hlog z hz hz0, Complex.add_re, Complex.log_re, Complex.ofReal_re, norm_div (a z) (a y),
      Real.log_div (norm_ne_zero_iff.2 (ha z hz hz0).1) (norm_ne_zero_iff.2 hay)]
    ring
end GlobalTheory.FubiniStudyPot
