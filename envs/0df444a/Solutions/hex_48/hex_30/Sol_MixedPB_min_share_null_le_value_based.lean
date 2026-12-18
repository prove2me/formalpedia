-- Prove2me | solution 1 for MixedPB.min_share_null_le_value_based
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T11:18:44.47103+00:00
-- url     : https://prove2.me/submissions/303254ea-a434-4acc-8010-ed20c8d29591

import Definitions.hex_3e.hex_00.Def_MixedPB_ValueBased
import Definitions.hex_a0.hex_8e.Def_MixedPB_NullMESStyle
import Theorems.hex_0f.hex_d5.Thm_MixedPB_min_share_mono_of_payments_le

set_option autoImplicit false

open MixedPB in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (μ : P → ℝ) (B_MES α : ℝ) (P₀ : Finset P)
    (π₀ π b₀ b : Fin n → ℝ) (vstar : ℝ)
    (hN : IsNullPayment π₀) (hVB : IsValueBasedPayment I μ B_MES P₀ π vstar)
    (hb₀ : IsRebalanced I α π₀ b₀) (hb : IsRebalanced I α π b) (αN αVB : ℝ)
    (h₀ : IsMinimumVoterBudgetShare I π₀ b₀ αN) (h : IsMinimumVoterBudgetShare I π b αVB) :
    αN ≤ αVB := by
  obtain ⟨hμ, -, rfl⟩ := hVB
  refine MixedPB.min_share_mono_of_payments_le I α _ _ b₀ b ?_ hb₀ hb I.budget_pos αN αVB h₀ h
  intro i
  rw [hN i]
  unfold valueBasedPayment
  refine Finset.sum_nonneg fun p _ => ?_
  have hk : (0 : ℝ) < (supporters I p).card := by
    exact_mod_cast (I.support_nonempty p).card_pos
  have hval : 0 < projectValue I μ p := by
    unfold projectValue
    exact div_pos (mul_pos hk (hμ p)) (I.cost_pos p)
  exact div_nonneg (hμ p).le (hval.le.trans (le_max_left _ _))
