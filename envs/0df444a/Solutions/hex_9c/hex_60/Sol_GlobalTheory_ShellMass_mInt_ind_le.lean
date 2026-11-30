-- Prove2me | solution 1 for GlobalTheory.ShellMass.mInt_ind_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T04:16:13.756383+00:00
-- url     : https://prove2.me/submissions/43b07e14-d040-4158-bdbd-db37a6c3c004

import Mathlib
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant
import Definitions.hex_9f.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedIntegralBoundScaledPotentialsStatement
import Definitions.hex_ce.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PshExtensionOffClosedSetStatement
import Definitions.hex_4f.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedIntegralCutoffLogDecay
import Theorems.hex_1b.hex_92.Thm_GlobalTheory_ShellMass_chartMeasure_apply
import Theorems.hex_c4.hex_9a.Thm_GlobalTheory_ShellMass_aemeas_ind
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_a3.hex_15.Thm_ReciprocityTheory_AnForm_M_chi_comp_continuousOn
import Theorems.hex_0d.hex_02.Thm_ReciprocityTheory_AnForm_M_existsPartition
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_7c.hex_af.Thm_ReciprocityTheory_AnForm_M_mInt_eq_integralWith
import Theorems.hex_21.hex_25.Thm_ReciprocityTheory_AnForm_M_maMeasure_eq_sum
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4 GlobalTheory.Mean4O
open MeasureTheory
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.ShellMass
variable {e : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas e X}
variable [MeasurableSpace X] [BorelSpace X]
variable [CompactSpace X] [T2Space X]
namespace GlobalTheory.ShellMass
theorem _root_.solution {Φ : Fin e → LocPot X} {U E : Set X} (hU : IsOpen U) (hE : MeasurableSet E)
    (hEU : E ⊆ U)
    (hc : ∀ j, ContinuousOn (locDens A Φ j) ((A.chart j).target ∩ (A.chart j).symm ⁻¹' U))
    (h0 : ∀ j, ∀ y ∈ (A.chart j).target, (A.chart j).symm y ∈ U → 0 ≤ locDens A Φ j y)
    {C : ℝ} (hC : 0 ≤ C) (hle : maMeasure A Φ E ≤ ENNReal.ofReal C) :
    mInt A Φ (E.indicator fun _ => 1) ≤ C := by
  have hne : Nonempty (ChartPartition A) := existsPartition A
  rw [mInt_eq_integralWith A Φ hne]
  rw [maMeasure_eq_sum A Φ hne] at hle
  simp only [Measure.coe_finsetSum, Finset.sum_apply] at hle
  have hfin : ∀ j ∈ Finset.univ, chartMeasure A hne.some Φ j E ≠ ⊤ := fun j hj =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      ((Finset.single_le_sum (f := fun j => chartMeasure A hne.some Φ j E) (fun _ _ => by positivity) hj).trans hle)
  refine le_trans (le_of_eq ?_) (ENNReal.toReal_le_of_le_ofReal hC hle)
  rw [ENNReal.toReal_sum hfin]
  unfold integralWith
  refine Finset.sum_congr rfl fun j _ => ?_
  have hTm := (A.chart j).open_target.measurableSet
  obtain ⟨hn, h1⟩ := chartMeasure_apply hne.some Φ j hE
  rw [h1, integral_eq_lintegral_of_nonneg_ae, ← lintegral_indicator₀ hn]
  · congr 1
    refine lintegral_congr fun y => ?_
    by_cases h : (A.chart j).symm y ∈ E
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show y ∈ (A.chart j).symm ⁻¹' E from h), mul_one]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (show y ∉ (A.chart j).symm ⁻¹' E from h)]
      simp
  · refine ae_restrict_of_forall_mem hTm fun y hy => ?_
    by_cases h : (A.chart j).symm y ∈ E
    · simp only [Set.indicator_of_mem h, mul_one, Pi.zero_apply]
      exact mul_nonneg (hne.some.nonneg j _) (h0 j y hy (hEU h))
    · simp [Set.indicator_of_notMem h]
  · simp only [mul_assoc]
    exact (((chi_comp_continuousOn hne.some j).aemeasurable hTm).mul
      (aemeas_ind hU hE hEU j (hc j))).aestronglyMeasurable
end GlobalTheory.ShellMass
