-- Prove2me | solution 1 for MixedPB.equal_split_greedy_half_ejr_k
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T15:39:19.619059+00:00
-- url     : https://prove2.me/submissions/7b1e13b3-06dd-4c91-81df-d7539c10d9b7

import Theorems.hex_f7.hex_83.Thm_MixedPB_theorem_3_equal_split_half_ejr_plus_up_to_one_project
import Theorems.hex_22.hex_d6.Thm_MixedPB_alpha_budget_ejr_plus_k_implies_ejr_k
import Theorems.hex_93.hex_93.Thm_MixedPB_figure_7_ejr_variant_implications
import Theorems.hex_bf.hex_e5.Thm_MixedPB_observation_2_minimum_share_bounds

set_option autoImplicit false

open MixedPB in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (v : GreedyVariant) (B_G : ℝ) (hBG : 0 ≤ B_G)
    (pre Pstar : Finset P) (B_MES α αE : ℝ) (π b : Fin n → ℝ)
    (hgreedy : IsGreedyOutcome I v B_G ∅ pre)
    (hequal : IsEqualSplitPayment I pre π)
    (hbudget : B_MES = costSet I pre + α * I.budget)
    (hBMES : B_MES ≤ I.budget)
    (hprofile : IsPreallocationProfile I pre α π b)
    (hmin : IsMinimumVoterBudgetShare I π b αE)
    (hmes : IsCostMESOutcome I pre b Pstar)
    (k : ℕ) (hk : 1 ≤ k) :
    EJRk I (αE * (1 / 2)) k Pstar ∧ EJRk I (α * (1 / 2)) k Pstar := by
  have h1 : EJRk I (αE * (1 / 2)) 1 Pstar :=
    alpha_budget_ejr_plus_k_implies_ejr_k I _ 1 Pstar
      (theorem_3_equal_split_half_ejr_plus_up_to_one_project I v B_G hBG pre Pstar α αE π b
        hgreedy hequal hprofile hmin hmes)
  have hup : ∀ j : ℕ, EJRk I (αE * (1 / 2)) (1 + j) Pstar := by
    intro j
    induction j with
    | zero => simpa using h1
    | succ j ih =>
      have := (figure_7_ejr_variant_implications I (αE * (1 / 2)) Pstar).2.1 (1 + j) ih
      simpa [Nat.add_assoc] using this
  have hE : EJRk I (αE * (1 / 2)) k Pstar := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    exact hup j
  refine ⟨hE, ?_⟩
  have hαle : α ≤ αE :=
    (observation_2_minimum_share_bounds I pre B_MES α αE π b hbudget hBMES hprofile hmin).1
  exact ((figure_7_ejr_variant_implications I (αE * (1 / 2)) Pstar).2.2.2 (α * (1 / 2))
    (by linarith)).2.2 k hE
