-- Prove2me | solution 1 for MixedPB.exists_value_greedy_outcome
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T00:33:44.228836+00:00
-- url     : https://prove2.me/submissions/bc07fdf6-a712-4a95-859f-0bab151d6a0f

import Definitions.hex_8c.hex_d6.Def_MixedPB_ValueGreedy

set_option autoImplicit false

open MixedPB

theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (μ : P → ℝ) (B : ℝ) (P₀ : Finset P) :
    ∃ Pstar, IsValueGreedyOutcome I μ B P₀ Pstar := by
  classical
  unfold IsValueGreedyOutcome
  -- strong induction on the number of unselected projects
  suffices h : ∀ k : ℕ, ∀ S : Finset P, (Finset.univ \ S).card = k → ∃ T, ValueGreedyRun I μ B S T by
    exact h _ P₀ rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro S hk
    by_cases hnex : ExhaustiveAt I B S
    · exact ⟨S, ValueGreedyRun.stop S hnex⟩
    ·       -- the affordable projects form a nonempty finite set
      have hne : (Finset.univ.filter fun p => AffordableAt I B S p).Nonempty := by
        have : ∃ p, p ∉ S ∧ costSet I S + I.cost p ≤ B := by
          by_contra hcon
          apply hnex
          intro p hp
          by_contra hle
          exact hcon ⟨p, hp, not_lt.mp hle⟩
        obtain ⟨p, hpS, hp⟩ := this
        exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hpS, hp⟩⟩⟩
      obtain ⟨p, hpmem, hpmax⟩ := Finset.exists_max_image _ (fun q => projectValue I μ q) hne
      have hpaff : AffordableAt I B S p := by simpa using hpmem
      have hlt : (Finset.univ \ insert p S).card < k := by
        rw [← hk]
        apply Finset.card_lt_card
        refine ⟨Finset.sdiff_subset_sdiff subset_rfl (Finset.subset_insert p S), ?_⟩
        intro hsub
        have : p ∈ Finset.univ \ S := by simp [hpaff.1]
        have := hsub this
        simp at this
      obtain ⟨T, hT⟩ := ih _ hlt (insert p S) rfl
      exact ⟨T, ValueGreedyRun.step S T p hpaff
        (fun q hq => hpmax q (by simpa using hq)) hT⟩
