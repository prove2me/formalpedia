-- Prove2me | solution 1 for MixedPB.theorem_3_equal_split_ejr_plus_one_project_criterion
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T10:10:30.790635+00:00
-- url     : https://prove2.me/submissions/5c25adb0-5d6d-4a27-b7da-3b0e067b83f0

import Theorems.hex_f3.hex_bf.Thm_MixedPB_theorem_3_equal_split_ejr_plus_k_log_condition

set_option autoImplicit false

open MixedPB

namespace MixedPB.T3LogOne

/-- `ln (1000/317) ≤ 366/317`, via `e^{183/317} ≥ ∑_{i<5} (183/317)^i/i!`. -/
theorem log_bound : Real.log (1000 / 317) ≤ 366 / 317 := by
  have h1 : ∑ i ∈ Finset.range 5, (183 / 317 : ℝ) ^ i / (i.factorial : ℝ) ≤
      Real.exp (183 / 317) := Real.sum_le_exp_of_nonneg (by norm_num) 5
  have h1' : (178 / 100 : ℝ) ≤ Real.exp (183 / 317) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h1
    norm_num at h1
    linarith
  have h2 : (1000 / 317 : ℝ) ≤ Real.exp (366 / 317) := by
    have : Real.exp (366 / 317) = Real.exp (183 / 317) * Real.exp (183 / 317) := by
      rw [← Real.exp_add]; norm_num
    rw [this]; nlinarith
  rw [Real.log_le_iff_le_exp (by norm_num)]; exact h2

theorem crit_317 : 2 * (317 / 1000 : ℝ) ≤ 1 + 317 / 1000 * Real.log (317 / 1000) := by
  have h := log_bound
  have e : Real.log (317 / 1000) = - Real.log (1000 / 317) := by
    rw [← Real.log_inv]; norm_num
  rw [e]; nlinarith

/-- For `k = 1`, condition (C) follows from `2γ ≤ 1 + γ ln γ`. -/
theorem cond_one (γ : ℝ) (hγ : 2 * γ ≤ 1 + γ * Real.log γ) :
    ∀ u : ℝ, 0 < u → ((1 : ℕ) : ℝ) * u ≤ γ →
      u ≤ 1 - (γ - (((1 : ℕ) : ℝ) - 1) * u) +
        (γ - (((1 : ℕ) : ℝ) - 1) * u) * Real.log (γ - (((1 : ℕ) : ℝ) - 1) * u) := by
  intro u _ hu
  simp only [Nat.cast_one, sub_self, zero_mul, sub_zero, one_mul] at hu ⊢
  linarith

end MixedPB.T3LogOne

open MixedPB MixedPB.T3LogOne in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (v : GreedyVariant) (B_G : ℝ) (hBG : 0 ≤ B_G)
    (pre Pstar : Finset P) (α αE : ℝ) (π b : Fin n → ℝ)
    (hgreedy : IsGreedyOutcome I v B_G ∅ pre)
    (hequal : IsEqualSplitPayment I pre π)
    (hprofile : IsPreallocationProfile I pre α π b)
    (hmin : IsMinimumVoterBudgetShare I π b αE)
    (hmes : IsCostMESOutcome I pre b Pstar) :
    (∀ γ : ℝ, 0 < γ → γ ≤ 1 → 2 * γ ≤ 1 + γ * Real.log γ → EJRPlusK I (αE * γ) 1 Pstar) ∧
    EJRPlusK I (αE * (317 / 1000)) 1 Pstar := by
  have main : ∀ γ : ℝ, 0 < γ → γ ≤ 1 → 2 * γ ≤ 1 + γ * Real.log γ →
      EJRPlusK I (αE * γ) 1 Pstar := fun γ h0 h1 hc =>
    theorem_3_equal_split_ejr_plus_k_log_condition I v B_G hBG pre Pstar α αE π b hgreedy
      hequal hprofile hmin hmes 1 le_rfl γ h0 h1 (cond_one γ hc)
  exact ⟨main, main _ (by norm_num) (by norm_num) crit_317⟩
