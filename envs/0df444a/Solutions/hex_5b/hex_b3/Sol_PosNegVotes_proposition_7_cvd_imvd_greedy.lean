-- Prove2me | solution 1 for PosNegVotes.proposition_7_cvd_imvd_greedy
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:03:40.19426+00:00
-- url     : https://prove2.me/submissions/3029c24a-3296-4d1e-93c8-2a448a472e99

import Mathlib
import Definitions.hex_67.hex_3a.Def_PosNegVotes_VetoDeletion

open PosNegVotes Finset

theorem solution {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V]
    [DecidableEq C] (R : Rule V C) (hR : IsRule R) (E : Election V C) :
    (∃ T : Finset C, SatisfiesCVD R E T ∧ SatisfiesIMVD R E T) ∧
    (∃ (Ts : ℕ → Finset C) (r : ℕ), IsGreedyVetoRun R E Ts r) ∧
    ∀ (Ts : ℕ → Finset C) (r : ℕ), IsGreedyVetoRun R E Ts r →
      r ≤ Fintype.card C ∧ SatisfiesCVD R E (Ts r) ∧ SatisfiesIMVD R E (Ts r) ∧
      (greedyQueries Ts r).card ≤ (Fintype.card C + 1) ^ 2 ∧
      ∀ R' : Rule V C, (∀ T' ∈ greedyQueries Ts r,
          R' (E.restrictVetoes T') = R (E.restrictVetoes T')) → IsGreedyVetoRun R' E Ts r := by
  classical
  have runs : ∀ T : Finset C, ∃ (Ts : ℕ → Finset C) (r : ℕ), Ts 0 = T ∧
      (∀ j < r, ∃ c, GreedyRemovable R E (Ts j) c ∧ Ts (j + 1) = (Ts j).erase c) ∧
      ¬ ∃ c, GreedyRemovable R E (Ts r) c := by
    intro T
    induction T using Finset.strongInductionOn with
    | _ T ih =>
      by_cases h : ∃ c, GreedyRemovable R E T c
      · obtain ⟨c, hc⟩ := h
        obtain ⟨Us, r, h0, hs, he⟩ := ih (T.erase c) (erase_ssubset hc.1)
        refine ⟨fun j => Nat.casesOn j T Us, r + 1, rfl, ?_, he⟩
        rintro (_ | j) hj
        · exact ⟨c, hc, h0⟩
        · exact hs j (by omega)
      · exact ⟨fun _ => T, 0, rfl, by simp, h⟩
  have endprop : ∀ (Ts : ℕ → Finset C) (r : ℕ), IsGreedyVetoRun R E Ts r →
      r ≤ Fintype.card C ∧ SatisfiesCVD R E (Ts r) ∧ SatisfiesIMVD R E (Ts r) := by
    rintro Ts r ⟨h0, hs, he⟩
    have inv : ∀ j ≤ r, (Ts j).card + j = Fintype.card C ∧ SatisfiesCVD R E (Ts j) := by
      intro j hj
      induction j with
      | zero => simp [h0, SatisfiesCVD]
      | succ j ih =>
        obtain ⟨c, hc, hstep⟩ := hs j hj
        rw [hstep]
        refine ⟨?_, hc.2.2⟩
        rw [card_erase_of_mem hc.1]
        have := (ih (by omega)).1
        have := card_pos.mpr (show (Ts j).Nonempty from ⟨c, hc.1⟩)
        omega
    obtain ⟨hlen, hc⟩ := inv r le_rfl
    exact ⟨by omega, hc, fun c hm hn hv => he ⟨c, hm, hn, hv⟩⟩
  obtain ⟨Us, n, hu⟩ := runs univ
  refine ⟨⟨Us n, (endprop Us n hu).2⟩, ⟨Us, n, hu⟩, ?_⟩
  intro Ts r h
  obtain ⟨hr, hc, hi⟩ := endprop Ts r h
  refine ⟨hr, hc, hi, ?_, ?_⟩
  · unfold greedyQueries
    refine le_trans card_biUnion_le ?_
    calc
      _ ≤ ∑ _j ∈ range (r + 1), (Fintype.card C + 1) := by
        apply sum_le_sum
        intro j hj
        exact le_trans (card_insert_le _ _) (Nat.add_le_add_right
          (le_trans card_image_le (Ts j).card_le_univ) 1)
      _ = (r + 1) * (Fintype.card C + 1) := by simp
      _ ≤ (Fintype.card C + 1) ^ 2 := by
        rw [sq]
        exact Nat.mul_le_mul_right _ (by omega)
  · intro R' hagree
    have iffRem : ∀ j ≤ r, ∀ c, GreedyRemovable R' E (Ts j) c ↔ GreedyRemovable R E (Ts j) c := by
      intro j hj c
      by_cases hm : c ∈ Ts j
      · have hq : Ts j ∈ greedyQueries Ts r := mem_biUnion.mpr
          ⟨j, mem_range.mpr (by omega), mem_insert_self _ _⟩
        have hd : (Ts j).erase c ∈ greedyQueries Ts r := mem_biUnion.mpr
          ⟨j, mem_range.mpr (by omega), mem_insert_of_mem (mem_image_of_mem _ hm)⟩
        simp only [GreedyRemovable, SatisfiesCVD, hagree _ hq, hagree _ hd]
      · simp [GreedyRemovable, hm]
    refine ⟨h.1, ?_, ?_⟩
    · intro j hj
      obtain ⟨c, hm, hd⟩ := h.2.1 j hj
      exact ⟨c, (iffRem j hj.le c).mpr hm, hd⟩
    · rintro ⟨c, hm⟩
      exact h.2.2 ⟨c, (iffRem r le_rfl c).mp hm⟩
