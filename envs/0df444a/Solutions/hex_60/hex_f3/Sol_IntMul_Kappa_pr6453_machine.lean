-- Prove2me | solution 1 for IntMul.Kappa.pr6453_machine
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-11-30T22:17:35.590995+00:00
-- url     : https://prove2.me/submissions/ea083606-8620-43ba-8c0a-98233c6f7847
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_80.hex_75.Thm_IntMul_Kappa_near_sqrt_log_fixed

set_option autoImplicit false

open IntMul

theorem solution :
    ∃ (M : MultitapeTM) (g C : ℝ) (A n₀ : ℕ),
      0.003287014 < g ∧ 0 < C ∧
      (∀ n : ℕ, 1 ≤ n → ∃ T : ℝ, MultipliesAt M n T) ∧
      (∀ n : ℕ, n₀ ≤ n →
        MultipliesAt M n (C * n * (lg n : ℝ) ^ (1 - g) * (Real.log (lg n) + 1) ^ A)) := by
  obtain ⟨M, C, n₀, hC, hcorr, htime⟩ :=
    IntMul.Kappa.near_sqrt_log_fixed (3 / 4 : ℝ) (by norm_num)
  refine ⟨M, (1 / 4 : ℝ), C, 0, n₀, by norm_num, hC, hcorr, ?_⟩
  intro n hn
  have hexp : (1 : ℝ) - 1 / 4 = 3 / 4 := by norm_num
  simpa only [hexp, pow_zero, mul_one] using htime n hn
