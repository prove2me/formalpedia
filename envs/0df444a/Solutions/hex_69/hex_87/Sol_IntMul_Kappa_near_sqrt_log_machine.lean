-- Prove2me | solution 1 for IntMul.Kappa.near_sqrt_log_machine
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @nirsi_math
-- created : 2026-11-30T19:09:49.52701+00:00
-- url     : https://prove2.me/submissions/5569f95e-dc6d-4040-9b64-bc1b3afe6dbe
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_47.hex_ff.Def_IntMul_MultitapeModel
import Theorems.hex_80.hex_75.Thm_IntMul_Kappa_near_sqrt_log_fixed

theorem solution :
    ∃ (M : IntMul.MultitapeTM) (C : ℝ) (A n₀ : ℕ),
      0 < C ∧
      (∀ n : ℕ, 1 ≤ n → ∃ T : ℝ, IntMul.MultipliesAt M n T) ∧
      (∀ n : ℕ, n₀ ≤ n →
        IntMul.MultipliesAt M n
          (C * (n : ℝ) * (IntMul.lg n : ℝ) ^ ((10001 / 20000 : ℝ)) *
            (Real.log (IntMul.lg n) + 1) ^ A)) := by
  obtain ⟨M, C, n₀, hC, hcorr, hT⟩ :=
    IntMul.Kappa.near_sqrt_log_fixed (10001 / 20000) (by norm_num)
  refine ⟨M, C, 0, n₀, hC, hcorr, ?_⟩
  intro n hn
  simpa using hT n hn
