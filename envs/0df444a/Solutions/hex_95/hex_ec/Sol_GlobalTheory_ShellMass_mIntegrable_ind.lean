-- Prove2me | solution 1 for GlobalTheory.ShellMass.mIntegrable_ind
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T04:26:18.607238+00:00
-- url     : https://prove2.me/submissions/c622c3c9-73d8-41b5-92f9-6d819df84e6d

import Mathlib
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant
import Definitions.hex_9f.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedIntegralBoundScaledPotentialsStatement
import Definitions.hex_ce.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PshExtensionOffClosedSetStatement
import Definitions.hex_4f.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedIntegralCutoffLogDecay
import Theorems.hex_c4.hex_9a.Thm_GlobalTheory_ShellMass_aemeas_ind
import Theorems.hex_5c.hex_51.Thm_GlobalTheory_ShellMass_chart_le_mass
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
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
theorem _root_.solution {Φ : Fin e → LocPot X} {U : Set X} (hU : IsOpen U)
    (hc : ∀ j, ContinuousOn (locDens A Φ j) ((A.chart j).target ∩ (A.chart j).symm ⁻¹' U))
    (h0 : ∀ j, ∀ y ∈ (A.chart j).target, (A.chart j).symm y ∈ U → 0 ≤ locDens A Φ j y)
    (O : ℕ → Set X) (hO : ∀ n, IsOpen (O n)) (hm : Monotone O) (hU' : ⋃ n, O n = U)
    (Ψ : ℕ → Fin e → LocPot X) (hΨ : ∀ n i, IsPotential A (Ψ n i)) (hp : ∀ n i, IsPsh A (Ψ n i))
    (hle : ∀ n j, ∀ y ∈ (A.chart j).target, (A.chart j).symm y ∈ O n →
      locDens A Φ j y ≤ locDens A (Ψ n) j y) {C : ℝ} (hC : ∀ n, mInt A (Ψ n) (fun _ => 1) ≤ C) :
    MIntegrable A Φ (U.indicator fun _ => 1) := by
  intro j S hS hSc
  have hSm := hSc.measurableSet
  refine ⟨((aemeas_ind hU hU.measurableSet le_rfl j (hc j)).mono_measure
    (Measure.restrict_mono hS le_rfl)).aestronglyMeasurable, ?_⟩
  set W : ℕ → Set (Fin e → ℂ) := fun n => S ∩ ((A.chart j).target ∩ (A.chart j).symm ⁻¹' O n) with hW
  have hWm : ∀ n, MeasurableSet (W n) := fun n =>
    hSm.inter ((A.chart j).isOpen_inter_preimage_symm (hO n)).measurableSet
  have hWmono : Monotone W := fun n m h y hy => ⟨hy.1, hy.2.1, hm h hy.2.2⟩
  have h1 : ∫⁻ y in S, ‖U.indicator (fun _ => (1 : ℝ)) ((A.chart j).symm y) * locDens A Φ j y‖ₑ =
      ∫⁻ y in ⋃ n, W n, ENNReal.ofReal (locDens A Φ j y) := by
    rw [← lintegral_indicator hSm, ← lintegral_indicator (MeasurableSet.iUnion hWm)]
    refine lintegral_congr fun y => ?_
    by_cases hy : y ∈ ⋃ n, W n
    · obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hy
      have hyU : (A.chart j).symm y ∈ U := hU' ▸ Set.mem_iUnion.2 ⟨n, hn.2.2⟩
      rw [Set.indicator_of_mem hy, Set.indicator_of_mem hn.1, Set.indicator_of_mem hyU, one_mul,
        Real.enorm_eq_ofReal (h0 j y hn.2.1 hyU)]
    · rw [Set.indicator_of_notMem hy]
      by_cases hyS : y ∈ S
      · have hyU : (A.chart j).symm y ∉ U := fun h => by
          rw [← hU'] at h
          obtain ⟨n, hn⟩ := Set.mem_iUnion.1 h
          exact hy (Set.mem_iUnion.2 ⟨n, hyS, hS hyS, hn⟩)
        rw [Set.indicator_of_mem hyS, Set.indicator_of_notMem hyU]
        simp
      · rw [Set.indicator_of_notMem hyS]
  unfold HasFiniteIntegral
  rw [h1, setLIntegral_iUnion_of_directed _ hWmono.directed_le]
  refine lt_of_le_of_lt (iSup_le fun n => ?_) (ENNReal.ofReal_lt_top (r := C))
  calc ∫⁻ y in W n, ENNReal.ofReal (locDens A Φ j y)
      ≤ ∫⁻ y in W n, ENNReal.ofReal (locDens A (Ψ n) j y) :=
        setLIntegral_mono' (hWm n) fun y hy => ENNReal.ofReal_le_ofReal (hle n j y hy.2.1 hy.2.2)
    _ ≤ ∫⁻ y in S, ENNReal.ofReal (locDens A (Ψ n) j y) := lintegral_mono_set Set.inter_subset_left
    _ ≤ _ := (chart_le_mass _ (hΨ n) (hp n) j hS hSc).trans (ENNReal.ofReal_le_ofReal (hC n))
end GlobalTheory.ShellMass
