-- Prove2me | solution 1 for ElliottHalberstam.primeCounting_ge
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:24:36.468868+00:00
-- url     : https://prove2.me/submissions/fa6d341b-6b4c-4182-8a3e-f9b06bc42276

import Mathlib
import Definitions.hex_c9.hex_52.Def_EH_Endpoint

open Finset Real
open ElliottHalberstam
theorem solution {n : ℕ} (hn : 18 ≤ n) :
    (n : ℝ) / (2 * Real.log n) ≤ Nat.primeCounting n := by
  have hn' : (18 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog : 0 < Real.log n := Real.log_pos (by linarith)
  refine le_trans ?_ (Chebyshev.pi_ge n)
  rw [div_le_div_iff₀ (by positivity) hlog]
  have h8 : Real.log ((n + 1) / 8) ≤ (n + 1) / 8 - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_div (by positivity) (by norm_num),
    show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow] at h8
  have := Real.log_two_gt_d9
  have := Real.log_two_lt_d9
  have key : (n : ℝ) / 2 ≤ n * Real.log 2 - Real.log (n + 1) := by
    push_cast at h8
    nlinarith
  calc (n : ℝ) * Real.log n = (n : ℝ) / 2 * (2 * Real.log n) := by ring
    _ ≤ (n * Real.log 2 - Real.log (n + 1)) * (2 * Real.log n) :=
        mul_le_mul_of_nonneg_right key (by positivity)
