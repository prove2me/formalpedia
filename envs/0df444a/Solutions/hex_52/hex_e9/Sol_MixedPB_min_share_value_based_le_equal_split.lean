-- Prove2me | solution 1 for MixedPB.min_share_value_based_le_equal_split
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T11:15:39.136981+00:00
-- url     : https://prove2.me/submissions/856e6caf-7877-4328-a3b3-2e86e32092dd

import Definitions.hex_3e.hex_00.Def_MixedPB_ValueBased
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
import Theorems.hex_0f.hex_d5.Thm_MixedPB_min_share_mono_of_payments_le

set_option autoImplicit false

open MixedPB in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (μ : P → ℝ) (B_MES α : ℝ) (P₀ : Finset P)
    (π π' b b' : Fin n → ℝ) (vstar : ℝ)
    (hVB : IsValueBasedPayment I μ B_MES P₀ π vstar) (hES : IsEqualSplitPayment I P₀ π')
    (hb : IsRebalanced I α π b) (hb' : IsRebalanced I α π' b') (αVB αES : ℝ)
    (h : IsMinimumVoterBudgetShare I π b αVB) (h' : IsMinimumVoterBudgetShare I π' b' αES) :
    αVB ≤ αES := by
  obtain ⟨hμ, -, rfl⟩ := hVB
  rw [IsEqualSplitPayment] at hES
  subst hES
  refine MixedPB.min_share_mono_of_payments_le I α _ _ b b' ?_ hb hb' I.budget_pos αVB αES h h'
  intro i
  unfold valueBasedPayment equalSplitPayment
  refine Finset.sum_le_sum fun p _ => ?_
  have hk : (0 : ℝ) < (supporters I p).card := by
    exact_mod_cast (I.support_nonempty p).card_pos
  have hval : 0 < projectValue I μ p := by
    unfold projectValue
    exact div_pos (mul_pos hk (hμ p)) (I.cost_pos p)
  calc μ p / max (projectValue I μ p) vstar ≤ μ p / projectValue I μ p :=
        div_le_div_of_nonneg_left (hμ p).le hval (le_max_left _ _)
    _ = I.cost p / (supporters I p).card := by
        unfold projectValue
        have := hμ p; have := I.cost_pos p
        field_simp
