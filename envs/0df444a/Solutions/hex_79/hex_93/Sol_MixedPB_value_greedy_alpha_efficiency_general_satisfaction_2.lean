-- Prove2me | solution 2 for MixedPB.value_greedy_alpha_efficiency_general_satisfaction
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T08:28:40.909571+00:00
-- url     : https://prove2.me/submissions/334839b1-16ca-4ec9-b8c0-cec3d387ab58

import Theorems.hex_cb.hex_d9.Thm_MixedPB_value_greedy_efficient_up_to_one_among_outcomes_containing_preselection
import Definitions.hex_e1.hex_b2.Def_MixedPB_AvailableShare

set_option autoImplicit false

open MixedPB

namespace VGEffViaP0

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

lemma sat_mono (I : Instance n P) (μ : P → ℝ) (hμ : ∀ p, 0 ≤ μ p) (S T : Finset P)
    (h : S ⊆ T) : ∑ i, voterSatisfaction I μ i S ≤ ∑ i, voterSatisfaction I μ i T := by
  refine Finset.sum_le_sum fun i _ => ?_
  unfold voterSatisfaction
  exact Finset.sum_le_sum_of_subset_of_nonneg h
    (fun q _ _ => by split_ifs <;> simp [hμ q])

lemma cost_union_le (I : Instance n P) (A C : Finset P) :
    costSet I (A ∪ C) ≤ costSet I A + costSet I C := by
  unfold costSet
  have h := Finset.sum_union_inter (s₁ := A) (s₂ := C) (f := I.cost)
  have h0 : 0 ≤ ∑ q ∈ A ∩ C, I.cost q :=
    Finset.sum_nonneg fun q _ => (I.cost_pos q).le
  linarith

end VGEffViaP0

open VGEffViaP0 in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (μ : P → ℝ) (hμ : ∀ p, 0 ≤ μ p) (B_G α : ℝ) (P₀ Pstar : Finset P)
    (hshare : AvailableShare I B_G P₀ α)
    (h : IsValueGreedyOutcome I μ B_G P₀ Pstar) :
    (∀ Q, FeasibleAt I (α * I.budget) Q →
        ∑ i, voterSatisfaction I μ i Q ≤ ∑ i, voterSatisfaction I μ i Pstar) ∨
      ∃ p ∉ Pstar, ∀ Q, FeasibleAt I (α * I.budget) Q →
        ∑ i, voterSatisfaction I μ i Q ≤ ∑ i, voterSatisfaction I μ i (insert p Pstar) := by
  have hαB : α * I.budget = B_G - costSet I P₀ := by
    unfold AvailableShare at hshare
    rw [hshare]; field_simp [I.budget_pos.ne']
  have lift : ∀ Q', FeasibleAt I (α * I.budget) Q' →
      P₀ ⊆ Q' ∪ P₀ ∧ FeasibleAt I B_G (Q' ∪ P₀) ∧
        ∑ i, voterSatisfaction I μ i Q' ≤ ∑ i, voterSatisfaction I μ i (Q' ∪ P₀) := by
    intro Q' hQ'
    refine ⟨Finset.subset_union_right, ?_, sat_mono I μ hμ _ _ Finset.subset_union_left⟩
    have h1 := cost_union_le I Q' P₀
    have h2 : costSet I Q' ≤ α * I.budget := hQ'
    show costSet I (Q' ∪ P₀) ≤ B_G
    linarith
  rcases value_greedy_efficient_up_to_one_among_outcomes_containing_preselection
      I μ hμ B_G P₀ Pstar h with h | ⟨p, hp, h⟩
  · left
    intro Q' hQ'
    obtain ⟨h0, hf, hw⟩ := lift Q' hQ'
    exact hw.trans (h _ h0 hf)
  · right
    refine ⟨p, hp, fun Q' hQ' => ?_⟩
    obtain ⟨h0, hf, hw⟩ := lift Q' hQ'
    exact hw.trans (h _ h0 hf)
