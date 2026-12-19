-- Prove2me | solution 1 for MixedPB.exists_greedy_cc_outcome
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T00:22:37.402984+00:00
-- url     : https://prove2.me/submissions/26c388c2-cf29-427a-a4e9-788f3da9fa85

import Definitions.hex_48.hex_1c.Def_MixedPB_GreedyCC

set_option autoImplicit false

open MixedPB

theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (B : ℝ) (P₀ : Finset P) :
    ∃ Pstar, IsGreedyCCOutcome I B P₀ Pstar := by
  classical
  unfold IsGreedyCCOutcome
  -- strong induction on the number of unselected projects
  suffices h : ∀ k : ℕ, ∀ S : Finset P, (Finset.univ \ S).card = k → ∃ T, GreedyCCRun I B S T by
    exact h _ P₀ rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro S hk
    by_cases hstop : ExhaustiveAt I B S ∨ ∀ i, (I.approvals i ∩ S).Nonempty
    · exact ⟨S, GreedyCCRun.stop S hstop⟩
    · rw [not_or] at hstop; simp only [not_forall, Finset.not_nonempty_iff_eq_empty] at hstop
      obtain ⟨hnex, ⟨i, hi⟩⟩ := hstop
      have hi' : I.approvals i ∩ S = ∅ := hi
      -- the affordable projects form a nonempty finite set
      have hne : (Finset.univ.filter fun p => AffordableAt I B S p).Nonempty := by
        have : ∃ p, p ∉ S ∧ costSet I S + I.cost p ≤ B := by
          by_contra hcon
          apply hnex
          intro p hp
          by_contra hle
          exact hcon ⟨p, hp, not_lt.mp hle⟩
        obtain ⟨p, hpS, hp⟩ := this
        exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hpS, hp⟩⟩⟩
      obtain ⟨p, hpmem, hpmax⟩ := Finset.exists_max_image _ (fun q => greedyCCScore I S q) hne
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
      exact ⟨T, GreedyCCRun.step S T p ⟨i, hi'⟩ hpaff
        (fun q hq => hpmax q (by simpa using hq)) hT⟩
