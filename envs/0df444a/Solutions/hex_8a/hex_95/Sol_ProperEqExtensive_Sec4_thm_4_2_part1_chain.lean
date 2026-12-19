-- Prove2me | solution 1 for ProperEqExtensive.Sec4.thm_4_2_part1_chain
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T19:59:41.23301+00:00
-- url     : https://prove2.me/submissions/9b88c716-573e-4c32-b8a4-bbf8db605027

import Mathlib

namespace ProperEqExtensive.Sec4

theorem thm_4_2_part1_chain' {E : Type} (Sσ : Finset E) (lam : E → ℝ) (s0 : E) (N : ℕ)
    (ε εh xσ' : ℝ) (hεh0 : 0 ≤ εh) (hl0 : 0 ≤ lam s0) (hcard : Sσ.card ≤ N)
    (h : ∀ s ∈ Sσ, lam s ≤ εh * lam s0) (h0 : lam s0 ≤ xσ') (hN : (N : ℝ) * εh ≤ ε) :
    ∑ s ∈ Sσ, lam s ≤ ε * xσ' := by
  have hc : (Sσ.card : ℝ) ≤ N := by exact_mod_cast hcard
  have hx0 : 0 ≤ xσ' := le_trans hl0 h0
  have hq : 0 ≤ εh * lam s0 := mul_nonneg hεh0 hl0
  calc ∑ s ∈ Sσ, lam s ≤ ∑ _s ∈ Sσ, εh * lam s0 := Finset.sum_le_sum h
    _ = Sσ.card * (εh * lam s0) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ N * (εh * lam s0) := mul_le_mul_of_nonneg_right hc hq
    _ ≤ N * (εh * xσ') := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        exact mul_le_mul_of_nonneg_left h0 hεh0
    _ = (N * εh) * xσ' := by ring
    _ ≤ ε * xσ' := mul_le_mul_of_nonneg_right hN hx0

end ProperEqExtensive.Sec4

theorem solution {E : Type} (Sσ : Finset E) (lam : E → ℝ) (s0 : E) (N : ℕ)
    (ε εh xσ' : ℝ) (hεh0 : 0 ≤ εh) (hl0 : 0 ≤ lam s0) (hcard : Sσ.card ≤ N)
    (h : ∀ s ∈ Sσ, lam s ≤ εh * lam s0) (h0 : lam s0 ≤ xσ') (hN : (N : ℝ) * εh ≤ ε) :
    ∑ s ∈ Sσ, lam s ≤ ε * xσ' :=
  ProperEqExtensive.Sec4.thm_4_2_part1_chain' Sσ lam s0 N ε εh xσ' hεh0 hl0 hcard h h0 hN
