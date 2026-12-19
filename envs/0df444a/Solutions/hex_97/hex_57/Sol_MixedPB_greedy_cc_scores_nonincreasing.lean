-- Prove2me | solution 1 for MixedPB.greedy_cc_scores_nonincreasing
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T05:15:20.576074+00:00
-- url     : https://prove2.me/submissions/8e3a5a94-acf7-416b-8c11-5a7c71d65bff

import Definitions.hex_48.hex_1c.Def_MixedPB_GreedyCC
set_option autoImplicit false
open MixedPB

theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P] (I : Instance n P) (B : ℝ) :
    (∀ (S T : Finset P) (q : P), S ⊆ T → greedyCCScore I T q ≤ greedyCCScore I S q) ∧
    (∀ (S : Finset P) (p q : P), AffordableAt I B S p →
      (∀ r, AffordableAt I B S r → greedyCCScore I S r ≤ greedyCCScore I S p) →
      AffordableAt I B (insert p S) q →
      greedyCCScore I (insert p S) q ≤ greedyCCScore I S p) := by
  have mono : ∀ (S T : Finset P) (q : P), S ⊆ T → greedyCCScore I T q ≤ greedyCCScore I S q := by
    intro S T q hST
    unfold greedyCCScore
    apply div_le_div_of_nonneg_right _ (I.cost_pos q).le
    have hsub : ((supporters I q).filter fun i => I.approvals i ∩ T = ∅) ⊆
        ((supporters I q).filter fun i => I.approvals i ∩ S = ∅) := by
      intro i hi
      rw [Finset.mem_filter] at hi ⊢
      refine ⟨hi.1, ?_⟩
      rw [Finset.eq_empty_iff_forall_notMem] at hi ⊢
      intro x hx
      rw [Finset.mem_inter] at hx
      exact hi.2 x (Finset.mem_inter.mpr ⟨hx.1, hST hx.2⟩)
    exact_mod_cast Finset.card_le_card hsub
  refine ⟨mono, ?_⟩
  intro S p q hp hmax hq
  have hqS : AffordableAt I B S q := by
    refine ⟨fun h => hq.1 (Finset.mem_insert_of_mem h), ?_⟩
    have hc : costSet I (insert p S) = I.cost p + costSet I S := by
      unfold costSet; rw [Finset.sum_insert hp.1]
    have := hq.2
    rw [hc] at this
    linarith [I.cost_pos p]
  exact (mono S (insert p S) q (Finset.subset_insert _ _)).trans (hmax q hqS)
