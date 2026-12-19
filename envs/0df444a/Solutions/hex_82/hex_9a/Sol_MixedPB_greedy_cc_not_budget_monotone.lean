-- Prove2me | solution 1 for MixedPB.greedy_cc_not_budget_monotone
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T07:24:00.890221+00:00
-- url     : https://prove2.me/submissions/04d51da0-b51c-4bf2-b928-4b1050c85f54

import Definitions.hex_48.hex_1c.Def_MixedPB_GreedyCC

set_option autoImplicit false

namespace MixedPB
namespace GCCNotMono

/-- Project 0 (cost 3) approved by all three voters; project 1 (cost 6/5) by voter 0. -/
noncomputable def inst : Instance 3 (Fin 2) where
  budget := 3
  approvals := ![{0, 1}, {0}, {0}]
  cost := ![3, 6 / 5]
  n_pos := by norm_num
  budget_pos := by norm_num
  cost_pos := by intro p; fin_cases p <;> simp
  support_nonempty := by intro p; fin_cases p <;> decide

lemma c0 : inst.cost 0 = 3 := rfl
lemma c1 : inst.cost 1 = 6 / 5 := rfl

lemma score0 : greedyCCScore inst ∅ 0 = 1 := by
  unfold greedyCCScore
  have : ((supporters inst 0).filter fun i => inst.approvals i ∩ ∅ = ∅) = Finset.univ := by
    simp only [supporters, inst]; decide
  rw [this, c0]; simp

lemma score1 : greedyCCScore inst ∅ 1 = 5 / 6 := by
  unfold greedyCCScore
  have : ((supporters inst 1).filter fun i => inst.approvals i ∩ ∅ = ∅) = {0} := by
    simp only [supporters, inst]; decide
  rw [this, c1]; simp

lemma run_small : GreedyCCRun inst (6 / 5) ∅ {1} := by
  refine GreedyCCRun.step ∅ {1} 1 ⟨0, by simp⟩ ⟨by simp, by simp [costSet, c1]⟩ ?_ ?_
  · intro q hq
    fin_cases q
    · exfalso; have := hq.2; simp [costSet, c0] at this; norm_num at this
    · exact le_rfl
  · refine GreedyCCRun.stop _ (Or.inl ?_)
    intro p hp
    fin_cases p
    · simp [costSet, c0, c1]
    · simp at hp

lemma all_rep_after0 (i : Fin 3) : (inst.approvals i ∩ {0}).Nonempty :=
  ⟨0, by fin_cases i <;> simp [inst]⟩

lemma from0 {U : Finset (Fin 2)} (h : GreedyCCRun inst 3 {0} U) : U = {0} := by
  cases h with
  | stop => rfl
  | step _ _ _ hunrep =>
    obtain ⟨i, hi⟩ := hunrep
    exact absurd hi (Finset.nonempty_iff_ne_empty.mp (all_rep_after0 i))

lemma aff0 : AffordableAt inst 3 ∅ 0 := ⟨by simp, by simp [costSet, c0]⟩
lemma aff1 : AffordableAt inst 3 ∅ 1 := ⟨by simp, by simp [costSet, c1]; norm_num⟩

lemma run_large {U : Finset (Fin 2)} (h : GreedyCCRun inst 3 ∅ U) : U = {0} := by
  cases h with
  | stop _ hstop =>
    exfalso
    rcases hstop with hex | hall
    · have := hex 1 (by simp); simp [costSet, c1] at this; norm_num at this
    · obtain ⟨p, hp⟩ := hall 0; simp at hp
  | step _ _ p _ _ hmax hrest =>
    have hp : p = 0 := by
      by_contra hne
      have hp1 : p = 1 := by fin_cases p <;> simp_all
      subst hp1
      have := hmax 0 aff0; rw [score0, score1] at this; norm_num at this
    subst hp
    exact from0 (by simpa using hrest)

end GCCNotMono
end MixedPB

open MixedPB MixedPB.GCCNotMono in
theorem solution : ∃ (n : ℕ) (I : Instance n (Fin 2)) (B₁ B₂ : ℝ) (T : Finset (Fin 2)),
    B₁ ≤ B₂ ∧ IsGreedyCCOutcome I B₁ ∅ T ∧
      ∀ U, IsGreedyCCOutcome I B₂ ∅ U → ¬ T ⊆ U := by
  refine ⟨3, inst, 6 / 5, 3, {1}, by norm_num, run_small, ?_⟩
  intro U h
  rw [run_large h]; decide
