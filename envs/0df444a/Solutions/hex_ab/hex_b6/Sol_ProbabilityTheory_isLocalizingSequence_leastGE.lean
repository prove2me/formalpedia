-- Prove2me | solution 1 for ProbabilityTheory.isLocalizingSequence_leastGE
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T21:16:50.732195+00:00
-- url     : https://prove2.me/submissions/05ec8327-77ce-4c8f-abbc-d7171399b6d9

import Definitions.hex_2e.hex_8e.Def_BrownianMotion_StochasticIntegral_LocalizingLeastGE_F000
import Definitions.hex_18.hex_8b.Def_BrownianMotion_StochasticIntegral_Predictable_F002
import Theorems.hex_88.hex_17.Thm_MeasureTheory_IsStronglyProgressive_isStoppingTime_leastGE
import Theorems.hex_fc.hex_dc.Thm_MeasureTheory_StronglyAdapted_isStronglyProgressive_of_rightContinuous
open MeasureTheory Function
open scoped Topology
open ProbabilityTheory
variable {Ω E : Type*} [NormedAddCommGroup E] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
theorem solution {ι : Type*} [ConditionallyCompleteLinearOrderBot ι]
    [TopologicalSpace ι] [OrderTopology ι] [PolishSpace ι]
    (𝓕 : Filtration ι mΩ) {X : ι → Ω → ℝ} (hX1 : StronglyAdapted 𝓕 X)
    (hX2 : ∀ ω, IsCadlag (X · ω)) [𝓕.IsComplete P] [𝓕.IsRightContinuous] [IsFiniteMeasure P] :
    IsLocalizingSequence 𝓕 (fun n => leastGE X n) P := {
  isStoppingTime n := by
    borelize ι
    refine IsStronglyProgressive.isStoppingTime_leastGE P ?_ _
    · exact hX1.isStronglyProgressive_of_rightContinuous (fun ω ↦ (hX2 ω).isRightContinuous)
  mono := by filter_upwards with ω n m hnm using
    hittingAfter_anti X ⊥ (Set.Ici_subset_Ici.2 (Nat.cast_le.2 hnm)) ω
  tendsto_top := by
    filter_upwards with ω
    rcases topOrderOrNoTopOrder ι with ha | hb
    · have : Bornology.IsBounded (Set.range (X · ω)) := by
        have : Set.Icc (⊥ : ι) ⊤ = Set.univ := Set.Icc_bot_top
        exact Set.image_univ ▸ this ▸ isBounded_image_of_isCadlag_of_isCompact (hX2 ω) isCompact_Icc
      obtain ⟨m, hm⟩ : ∃ (m : ℕ), ∀ i, X i ω ≤ m := by
        obtain ⟨x, hx⟩ := bddAbove_def.1 this.bddAbove
        exact ⟨⌈x⌉₊, fun i => (hx (X i ω) (Set.mem_range_self i)).trans (Nat.le_ceil x)⟩
      apply tendsto_nhds_of_eventually_eq
      filter_upwards [Filter.Ioi_mem_atTop m] with n hn
      simpa [leastGE, hittingAfter] using fun i => lt_of_le_of_lt (hm i) (Nat.cast_lt.2 hn)
    refine nhds_top_basis.tendsto_right_iff.2 fun i hi => ?_
    obtain ⟨c, hc⟩ := (NoTopOrder.to_noMaxOrder ι).exists_gt (i.untop (lt_top_iff_ne_top.1 hi))
    have : Bornology.IsBounded ((X · ω) '' (Set.Icc ⊥ c)) :=
      isBounded_image_of_isCadlag_of_isCompact (hX2 ω) isCompact_Icc
    obtain ⟨m, hm⟩ : ∃ (m : ℕ), ∀ j ≤ c, X j ω ≤ m := by
      obtain ⟨x, hx⟩ := bddAbove_def.1 this.bddAbove
      exact ⟨⌈x⌉₊, fun i hi => (hx (X i ω)
        (Set.mem_image_of_mem _ ⟨bot_le, hi⟩)).trans (Nat.le_ceil x)⟩
    filter_upwards [Filter.Ioi_mem_atTop m] with n hn
    simp only [leastGE, hittingAfter]
    by_cases hj : ∃ j, X j ω ∈ Set.Ici ↑n
    · simp_all only [bot_le, true_and, ↓reduceIte]
      have : c ≤ sInf {j | ↑n ≤ X j ω} := by
        refine le_csInf hj fun k hk1 => ?_
        by_contra! hk2
        grind [Nat.cast_le.1 (hk1.trans (hm k hk2.le))]
      exact lt_of_le_of_lt' (mod_cast this) (by simp_all : i < c)
    · grind
}
