-- Prove2me | solution 1 for MixedPB.value_greedy_selected_values_nonincreasing
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T06:26:26.546905+00:00
-- url     : https://prove2.me/submissions/ef1c43e4-c977-4e40-b182-96107b862a6a

import Definitions.hex_8c.hex_d6.Def_MixedPB_ValueGreedy

set_option autoImplicit false

namespace MixedPB
namespace ValueGreedyMono

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

lemma sub_of_run (I : Instance n P) (μ : P → ℝ) (B : ℝ) {S T : Finset P}
    (h : ValueGreedyRun I μ B S T) : S ⊆ T := by
  induction h with
  | stop _ _ => exact subset_rfl
  | step S' T' p' _ _ _ ih => exact (Finset.subset_insert p' S').trans ih

lemma added_affordable (I : Instance n P) (μ : P → ℝ) (B : ℝ) {S T : Finset P}
    (h : ValueGreedyRun I μ B S T) : ∀ q ∈ T \ S, AffordableAt I B S q := by
  induction h with
  | stop S _ => intro q hq; simp at hq
  | step S T p haff _ _ ih =>
    intro q hq
    rw [Finset.mem_sdiff] at hq
    by_cases hqp : q = p
    · subst hqp; exact haff
    · have hq' : q ∈ T \ insert p S := by
        rw [Finset.mem_sdiff, Finset.mem_insert]; exact ⟨hq.1, by tauto⟩
      obtain ⟨hqn, hqc⟩ := ih q hq'
      obtain ⟨hpS, -⟩ := haff
      refine ⟨fun h => hqn (Finset.mem_insert_of_mem h), ?_⟩
      have hc : costSet I (insert p S) = costSet I S + I.cost p := by
        unfold costSet; rw [Finset.sum_insert hpS]; ring
      have := I.cost_pos p
      rw [hc] at hqc; linarith

end ValueGreedyMono
end MixedPB

open MixedPB MixedPB.ValueGreedyMono in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (μ : P → ℝ) (B : ℝ) (S T : Finset P) (p : P)
    (haff : AffordableAt I B S p)
    (hmax : ∀ q, AffordableAt I B S q → projectValue I μ q ≤ projectValue I μ p)
    (hrun : ValueGreedyRun I μ B (insert p S) T) :
    p ∈ T ∧ ∀ q ∈ T \ insert p S, projectValue I μ q ≤ projectValue I μ p := by
  refine ⟨sub_of_run I μ B hrun (Finset.mem_insert_self p S), fun q hq => ?_⟩
  obtain ⟨hqn, hqc⟩ := added_affordable I μ B hrun q hq
  apply hmax q
  obtain ⟨hpS, -⟩ := haff
  refine ⟨fun h => hqn (Finset.mem_insert_of_mem h), ?_⟩
  have hc : costSet I (insert p S) = costSet I S + I.cost p := by
    unfold costSet; rw [Finset.sum_insert hpS]; ring
  have := I.cost_pos p
  rw [hc] at hqc; linarith
