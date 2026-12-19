-- Prove2me | solution 1 for MixedPB.value_greedy_approval_not_budget_monotone
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T07:25:04.826964+00:00
-- url     : https://prove2.me/submissions/ca997106-5bbe-48b7-b9ed-e0db869e9211

import Definitions.hex_8c.hex_d6.Def_MixedPB_ValueGreedy

set_option autoImplicit false

namespace MixedPB
namespace VGNotMono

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
lemma sup0 : supporters inst 0 = Finset.univ := by simp only [supporters, inst]; decide
lemma sup1 : supporters inst 1 = {0} := by simp only [supporters, inst]; decide

lemma v0 : projectValue inst (fun _ => 1) 0 = 1 := by
  unfold projectValue; rw [sup0, c0]; simp
lemma v1 : projectValue inst (fun _ => 1) 1 = 5 / 6 := by
  unfold projectValue; rw [sup1, c1]; norm_num

lemma run_small : ValueGreedyRun inst (fun _ => 1) (6 / 5) ∅ {1} := by
  refine ValueGreedyRun.step ∅ {1} 1 ⟨by simp, by simp [costSet, c1]⟩ ?_ ?_
  · intro q hq
    fin_cases q
    · exfalso; have := hq.2; simp [costSet, c0] at this; norm_num at this
    · exact le_rfl
  · refine ValueGreedyRun.stop _ ?_
    intro p hp
    fin_cases p
    · simp [costSet, c0, c1]
    · simp at hp

lemma from0 {U : Finset (Fin 2)} (h : ValueGreedyRun inst (fun _ => 1) 3 {0} U) : U = {0} := by
  cases h with
  | stop => rfl
  | step _ _ q haff =>
    exfalso
    obtain ⟨hq, hc⟩ := haff
    fin_cases q
    · simp at hq
    · simp [costSet, c0, c1] at hc; norm_num at hc

lemma aff0 : AffordableAt inst 3 ∅ 0 := ⟨by simp, by simp [costSet, c0]⟩

lemma run_large {U : Finset (Fin 2)} (h : ValueGreedyRun inst (fun _ => 1) 3 ∅ U) : U = {0} := by
  cases h with
  | stop _ hstop =>
    exfalso
    have := hstop 1 (by simp); simp [costSet, c1] at this; norm_num at this
  | step _ _ p _ hmax hrest =>
    have hp : p = 0 := by
      by_contra hne
      have hp1 : p = 1 := by fin_cases p <;> simp_all
      subst hp1
      have := hmax 0 aff0; rw [v0, v1] at this; norm_num at this
    subst hp
    exact from0 (by simpa using hrest)

end VGNotMono
end MixedPB

open MixedPB MixedPB.VGNotMono in
theorem solution : ∃ (n : ℕ) (I : Instance n (Fin 2)) (B₁ B₂ : ℝ) (T : Finset (Fin 2)),
    B₁ ≤ B₂ ∧ IsValueGreedyOutcome I (fun _ => 1) B₁ ∅ T ∧
      (∃ U, IsValueGreedyOutcome I (fun _ => 1) B₂ ∅ U) ∧
      ∀ U, IsValueGreedyOutcome I (fun _ => 1) B₂ ∅ U → ¬ T ⊆ U := by
  refine ⟨3, inst, 6 / 5, 3, {1}, by norm_num, run_small, ⟨{0}, ?_⟩, ?_⟩
  · refine ValueGreedyRun.step ∅ {0} 0 aff0 (fun q hq => ?_) ?_
    · fin_cases q
      · exact le_rfl
      · show projectValue inst (fun _ => 1) 1 ≤ projectValue inst (fun _ => 1) 0
        rw [v0, v1]; norm_num
    · refine ValueGreedyRun.stop _ ?_
      intro p hp
      fin_cases p
      · simp at hp
      · simp [costSet, c0, c1]
  · intro U h
    rw [run_large h]; decide
