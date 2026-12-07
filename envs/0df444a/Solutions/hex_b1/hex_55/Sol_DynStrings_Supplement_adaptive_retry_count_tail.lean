-- Prove2me | solution 1 for DynStrings.Supplement.adaptive_retry_count_tail
-- status  : ACCEPTED   (prove)
-- author  : @ajhconway
-- created : 2026-12-07T18:31:54.730681+00:00
-- url     : https://prove2.me/submissions/7728750f-b2a8-45c3-96ac-d5b83bd5037e

import Definitions.hex_33.hex_f3.Def_DynStrings_Supplement_WordRAM

open MeasureTheory
open scoped ENNReal

theorem solution {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (bad : ℕ → Set Ω) (decides : ∀ i, DecidablePred (· ∈ bad i)) (q : ENNReal)
    (conditional : ∀ i (prior : Finset ℕ), (∀ j ∈ prior, j < i) →
      μ ({ω | ∀ j ∈ prior, ω ∈ bad j} ∩ bad i) ≤ μ {ω | ∀ j ∈ prior, ω ∈ bad j} * q)
    (T r : ℕ) :
    μ {ω | r ≤ ((Finset.range T).filter (fun i => ω ∈ bad i)).card} ≤
      (T.choose r : ENNReal) * q ^ r := by
  let F (s : Finset ℕ) : Set Ω := {ω | ∀ i ∈ s, ω ∈ bad i}
  have mass (s : Finset ℕ) : μ (F s) ≤ q ^ s.card := by
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      by_cases empty : s = ∅
      · subst s
        simp [F]
      · have nonempty := Finset.nonempty_iff_ne_empty.mpr empty
        let i := s.max' nonempty
        let prior := s.erase i
        have found : i ∈ s := Finset.max'_mem _ _
        have priorSmall : prior ⊂ s := Finset.erase_ssubset found
        have earlier : ∀ j ∈ prior, j < i := fun _ hj => Finset.lt_max'_of_mem_erase_max' s nonempty hj
        have factor : F s = F prior ∩ bad i := by
          ext ω
          change (∀ j ∈ s, ω ∈ bad j) ↔ (∀ j ∈ prior, ω ∈ bad j) ∧ ω ∈ bad i
          constructor
          · intro all
            exact ⟨fun j hj => all j (Finset.mem_of_mem_erase hj), all i found⟩
          · rintro ⟨before, last⟩ j hj
            by_cases eq : j = i
            · exact eq.symm ▸ last
            · exact before j (Finset.mem_erase.mpr ⟨eq, hj⟩)
        have card : prior.card + 1 = s.card := by
          unfold prior
          rw [Finset.card_erase_of_mem found]
          exact Nat.sub_add_cancel (Finset.card_pos.mpr nonempty)
        calc
          μ (F s) = μ (F prior ∩ bad i) := by rw [factor]
          _ ≤ μ (F prior) * q := conditional i prior earlier
          _ ≤ q ^ prior.card * q := by gcongr; exact ih prior priorSmall
          _ = q ^ s.card := by rw [← card, pow_succ]
  let options := (Finset.range T).powersetCard r
  have cover : {ω | r ≤ ((Finset.range T).filter (fun i => ω ∈ bad i)).card} ⊆ ⋃ s ∈ options, F s := by
    intro ω h
    obtain ⟨s, included, exactSize⟩ := Finset.exists_subset_card_eq h
    have allowed : s ∈ options := Finset.mem_powersetCard.mpr ⟨included.trans (Finset.filter_subset _ _), exactSize⟩
    exact Set.mem_iUnion.mpr ⟨s, Set.mem_iUnion.mpr ⟨allowed, fun i hi => (Finset.mem_filter.mp (included hi)).2⟩⟩
  calc
    _ ≤ μ (⋃ s ∈ options, F s) := measure_mono cover
    _ ≤ ∑ s ∈ options, μ (F s) := measure_biUnion_finset_le (μ := μ) options F
    _ ≤ ∑ _s ∈ options, q ^ r := by
      refine Finset.sum_le_sum fun s hs => ?_
      rw [← (Finset.mem_powersetCard.mp hs).2]
      exact mass s
    _ = _ := by simp [options, Finset.card_powersetCard, nsmul_eq_mul]

#print axioms solution
