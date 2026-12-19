-- Prove2me | solution 1 for MixedPB.full_representation_can_force_arbitrarily_small_utilitarian_ratio
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T08:03:19.94403+00:00
-- url     : https://prove2.me/submissions/09abd700-c257-45cb-be13-d282176c9e26

import Definitions.hex_83.hex_31.Def_MixedPB_Instance

set_option autoImplicit false

namespace MixedPB
namespace RepWelfareTradeoff

/-- Voter 0 approves project 0 (cost 1) and project 1 (cost `δ`); voter 1 approves project 2
(cost `δ`); budget 1. -/
noncomputable def inst (δ : ℝ) (hδ : 0 < δ) : Instance 2 (Fin 3) where
  budget := 1
  approvals := ![{0, 1}, {2}]
  cost := ![1, δ, δ]
  n_pos := by norm_num
  budget_pos := by norm_num
  cost_pos := by intro p; fin_cases p <;> simp [hδ]
  support_nonempty := by intro p; fin_cases p <;> decide

variable (δ : ℝ) (hδ : 0 < δ)

lemma cs (S : Finset (Fin 3)) : costSet (inst δ hδ) S =
    (if (0 : Fin 3) ∈ S then 1 else 0) + (if (1 : Fin 3) ∈ S then δ else 0) +
      (if (2 : Fin 3) ∈ S then δ else 0) := by
  unfold costSet
  have h : S = Finset.univ.filter (· ∈ S) := by ext; simp
  conv_lhs => rw [h]
  rw [Finset.sum_filter, Fin.sum_univ_three]
  simp [inst]

lemma welfare_eq (S : Finset (Fin 3)) : welfare (inst δ hδ) S =
    costSet (inst δ hδ) (S ∩ {0, 1}) + costSet (inst δ hδ) (S ∩ {2}) := by
  unfold welfare costSatisfaction
  rw [Fin.sum_univ_two]
  rfl

end RepWelfareTradeoff
end MixedPB

open MixedPB MixedPB.RepWelfareTradeoff in
theorem solution :
    ∀ ε : ℝ, 0 < ε → ∃ (I : Instance 2 (Fin 3)) (S₀ Sopt : Finset (Fin 3)),
      FeasibleAt I I.budget S₀ ∧ (∀ i, (I.approvals i ∩ S₀).Nonempty) ∧
      FeasibleAt I I.budget Sopt ∧ 0 < welfare I Sopt ∧
      ∀ S, FeasibleAt I I.budget S → (∀ i, (I.approvals i ∩ S).Nonempty) →
        welfare I S ≤ ε * welfare I Sopt := by
  intro ε hε
  set δ := min (ε / 2) (1 / 4) with hδdef
  have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ1 : δ ≤ 1 / 4 := min_le_right _ _
  have hδ2 : δ ≤ ε / 2 := min_le_left _ _
  have hw0 : welfare (inst δ hδ) {0} = 1 := by
    rw [welfare_eq, cs, cs]; simp
  refine ⟨inst δ hδ, {1, 2}, {0}, ?_, ?_, ?_, ?_, ?_⟩
  · show costSet _ _ ≤ 1
    rw [cs]; simp; linarith
  · intro i; fin_cases i
    · exact ⟨1, by simp [inst]⟩
    · exact ⟨2, by simp [inst]⟩
  · show costSet _ _ ≤ 1
    rw [cs]; simp
  · rw [hw0]; norm_num
  · intro S hS hrep
    rw [hw0, mul_one]
    have h2 : (2 : Fin 3) ∈ S := by
      obtain ⟨x, hx⟩ := hrep 1
      rw [Finset.mem_inter] at hx
      have hx2 : x = 2 := by simpa [inst] using hx.1
      rw [← hx2]; exact hx.2
    have h0 : (0 : Fin 3) ∉ S := by
      intro h0
      have := hS
      unfold FeasibleAt at this
      rw [cs] at this
      simp [h0, h2] at this
      have hb : (inst δ hδ).budget = 1 := rfl
      rw [hb] at this
      split_ifs at this <;> linarith
    rw [welfare_eq, cs, cs]
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    simp [h0]
    split_ifs <;> linarith
