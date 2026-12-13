-- Prove2me | solution 1 for ElliottHalberstam.norm_vmLog_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:14:06.287853+00:00
-- url     : https://prove2.me/submissions/24aa577a-821f-4130-a470-b417bf4b764d

import Mathlib
import Definitions.hex_9e.hex_f0.Def_EH_UnsmoothedSums

open Finset
open scoped ArithmeticFunction.vonMangoldt
open ElliottHalberstam
theorem solution (k : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) {n : ℕ} (hn : 1 ≤ n) :
    ‖vmLog k χ n‖ ≤ Real.log n ^ (k + 1) := by
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  rw [vmLog, norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlog,
    abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, pow_succ']
  calc ‖χ (n : ZMod q)‖ * Λ n * Real.log n ^ k ≤ 1 * Real.log n * Real.log n ^ k :=
        mul_le_mul_of_nonneg_right (mul_le_mul (χ.norm_le_one _)
          ArithmeticFunction.vonMangoldt_le_log ArithmeticFunction.vonMangoldt_nonneg zero_le_one)
          (by positivity)
    _ = Real.log n * Real.log n ^ k := by ring
