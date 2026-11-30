-- Prove2me | solution 1 for GlobalTheory.Mean4O.LogTail.tail
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T05:57:25.697385+00:00
-- url     : https://prove2.me/submissions/6b79da08-c240-44a7-b292-1ec57e79d61d

import Mathlib
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant
import Definitions.hex_6b.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedIntegralCutoffLogDecayStatement
import Definitions.hex_cf.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TailLogIntegralBoundOfDistributionStatement
import Definitions.hex_4d.hex_c2.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_DegreeIntA
import Definitions.hex_5b.hex_07.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_MaMeasureB
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_ca.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedIntegralTailBoundExists
import Theorems.hex_2f.hex_2d.Thm_GlobalTheory_Mean4O_LogTail_potOff_of_listForm
import Theorems.hex_14.hex_68.Thm_GlobalTheory_Mean4O_LogTail_exists_measure
import Theorems.hex_4d.hex_95.Thm_GlobalTheory_Mean4O_LogTail_listForm_mono
import Theorems.hex_b7.hex_07.Thm_GlobalTheory_Mean4O_LogTail_measurable_off
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_0f.hex_8f.Thm_GlobalTheory_T_mixed_integral_cutoff_log_decay
import Theorems.hex_d9.hex_21.Thm_GlobalTheory_T_tail_log_integral_bound_of_distribution
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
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
noncomputable section
open GlobalTheory GlobalTheory.Mean4O GlobalTheory.Mean4O.LogTail
variable {e : ℕ} {X : Type} [TopologicalSpace X]
namespace GlobalTheory.Mean4O.LogTail
theorem _root_.solution : ∀ (e : ℕ) (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] (A : FinHolAtlas e X) (Z : Set X)
    (r : X → ℝ) (Om : LocPot X), IsBd A Z r Om → ∀ K : ℝ, ∃ C : ℝ, Tail A Z r Om K C := by
  intro e X _ _ _ A Z r Om hb K
  borelize X
  obtain ⟨C, hC⟩ := GlobalTheory.T.mixed_integral_cutoff_log_decay e X A Z r Om hb (max K 1) (le_max_right _ _)
  set c : ℝ := ∑' k : ℕ, ((k : ℝ) + 2) ^ (e + 1) / 2 ^ k with hc
  have hc0 : 0 ≤ c := tsum_nonneg fun k => by positivity
  refine ⟨max C (max C 0 * c), fun T hT => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hC T fun i => listForm_mono hb (le_max_left _ _) (hT i)
  have hZ : IsClosed Z := hb.1
  have hre : ∀ x, x ∉ Z → Real.exp 1 ≤ r x := hb.2.2.2.2.2.1
  have hm : Measurable (Zᶜ.indicator r) := measurable_off hZ hb.2.2.2.2.1
  obtain ⟨μ, hμ⟩ := exists_measure hZ (fun i => potOff_of_listForm (hT i))
    (fun i => by obtain ⟨_, _, h⟩ := hT i; exact h.2.2.2.2.2.2.2)
  have hset : ∀ R : ℝ, Real.exp 1 ≤ R → {x | R ≤ Zᶜ.indicator r x} = {x | R ≤ r x} ∩ Zᶜ := by
    intro R hR
    have hR0 : 0 < R := (Real.exp_pos 1).trans_le hR
    ext x
    by_cases hx : x ∈ Z
    · simp [hx, hR0]
    · simp [hx]
  have hms : ∀ R : ℝ, MeasurableSet {x | R ≤ Zᶜ.indicator r x} := fun R => measurableSet_le measurable_const hm
  have hcut0 : ∀ (S : Set X) (f : X → ℝ), ∀ x ∈ Z, cut Z S f x = 0 := fun S f x hx =>
    Set.indicator_of_notMem (fun h => h.2 hx) _
  have huniv : ∀ f : X → ℝ, cut Z Set.univ f = cut Z {x | Real.exp 1 ≤ r x} f := by
    intro f
    unfold cut
    congr 1
    ext x
    exact ⟨fun h => ⟨hre x h.2, h.2⟩, fun h => ⟨trivial, h.2⟩⟩
  have hm1 : ∀ R : ℝ, Real.exp 1 ≤ R → Measurable (cut Z {x | R ≤ r x} fun _ => (1 : ℝ)) := fun R hR => by
    unfold cut
    rw [← hset R hR]
    exact measurable_const.indicator (hms R)
  have hi1 : Integrable (cut Z {x | Real.exp 1 ≤ r x} fun _ => (1 : ℝ)) μ :=
    (hμ _ (hm1 _ le_rfl) (hcut0 _ _)).1.1 (huniv _ ▸ h1)
  have hiR : ∀ R : ℝ, Real.exp 1 ≤ R → Integrable (cut Z {x | R ≤ r x} fun _ => (1 : ℝ)) μ := fun R hR => by
    refine hi1.mono (hm1 R hR).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    unfold cut
    have hs : {x | R ≤ r x} ∩ Zᶜ ⊆ {x | Real.exp 1 ≤ r x} ∩ Zᶜ := fun y hy => ⟨hR.trans hy.1, hy.2⟩
    exact norm_indicator_le_of_subset hs _ _
  have hmass : ∀ ρ : ℝ, Real.exp 1 ≤ ρ →
      μ {x | ρ ≤ Zᶜ.indicator r x} ≤ ENNReal.ofReal (max C 0 * Real.log ρ ^ e / ρ) := by
    intro ρ hρ
    have hρ0 : 0 < ρ := (Real.exp_pos 1).trans_le hρ
    have hl : 0 ≤ Real.log ρ := Real.log_nonneg ((Real.one_le_exp zero_le_one).trans hρ)
    have e1 := (hμ _ (hm1 ρ hρ) (hcut0 _ _)).2 (hiR ρ hρ)
    have e2 := h3 ρ hρ
    have hI := hiR ρ hρ
    rw [e1] at e2
    unfold cut at e2 hI
    rw [← hset ρ hρ] at e2 hI
    have hfin : μ {x | ρ ≤ Zᶜ.indicator r x} ≠ ⊤ := by
      rw [integrable_indicator_iff (hms ρ), integrableOn_const_iff] at hI
      simpa [lt_top_iff_ne_top] using hI
    rw [integral_indicator (hms ρ)] at e2
    simp only [integral_const, MeasurableSet.univ, measureReal_restrict_apply, Set.univ_inter, smul_eq_mul,
      mul_one] at e2
    rw [← ENNReal.ofReal_toReal hfin]
    refine ENNReal.ofReal_le_ofReal (e2.trans ?_)
    gcongr
    exact le_max_left _ _
  have hlog : ∀ R : ℝ, Real.exp 1 ≤ R → MIntegrable A T (cut Z {x | R ≤ r x} fun x => Real.log (r x)) ∧
      mInt A T (cut Z {x | R ≤ r x} fun x => Real.log (r x)) ≤ max C 0 * c * Real.log R ^ (e + 1) / R := by
    intro R hR
    have hR0 : 0 < R := (Real.exp_pos 1).trans_le hR
    have hR1 : 1 ≤ R := (Real.one_le_exp zero_le_one).trans hR
    have hl : 0 ≤ Real.log R := Real.log_nonneg hR1
    have hs := GlobalTheory.T.tail_log_integral_bound_of_distribution X μ _ e (max C 0) R hm (le_max_right _ _) hR fun ρ hρ => hmass ρ (hR.trans hρ)
    have heq : (cut Z {x | R ≤ r x} fun x => Real.log (r x)) =
        {x | R ≤ Zᶜ.indicator r x}.indicator fun x => Real.log (Zᶜ.indicator r x) := by
      rw [hset R hR]
      unfold cut
      refine Set.indicator_congr fun x hx => ?_
      simp only [Set.indicator_of_mem hx.2]
    have hmg : Measurable (cut Z {x | R ≤ r x} fun x => Real.log (r x)) := by
      rw [heq]
      exact hm.log.indicator (hms R)
    have hnn : 0 ≤ᵐ[μ.restrict {x | R ≤ Zᶜ.indicator r x}] fun x => Real.log (Zᶜ.indicator r x) :=
      ae_restrict_of_forall_mem (hms R) fun x hx => Real.log_nonneg (hR1.trans hx)
    have hio : IntegrableOn (fun x => Real.log (Zᶜ.indicator r x)) {x | R ≤ Zᶜ.indicator r x} μ :=
      ⟨hm.log.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hnn).2 (hs.trans_lt ENNReal.ofReal_lt_top)⟩
    have hig : Integrable (cut Z {x | R ≤ r x} fun x => Real.log (r x)) μ := by
      rw [heq]
      exact (integrable_indicator_iff (hms R)).2 hio
    refine ⟨(hμ _ hmg (hcut0 _ _)).1.2 hig, ?_⟩
    rw [(hμ _ hmg (hcut0 _ _)).2 hig, heq, integral_indicator (hms R)]
    rw [← ofReal_integral_eq_lintegral_ofReal hio hnn] at hs
    have h0 : 0 ≤ max C 0 := le_max_right _ _
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hs
  refine ⟨huniv _ ▸ (hlog _ le_rfl).1, h2.trans (le_max_left _ _), fun R hR => (hlog R hR).2.trans ?_⟩
  have hR0 : 0 < R := (Real.exp_pos 1).trans_le hR
  have hl : 0 ≤ Real.log R := Real.log_nonneg ((Real.one_le_exp zero_le_one).trans hR)
  gcongr
  exact le_max_right _ _
end GlobalTheory.Mean4O.LogTail
