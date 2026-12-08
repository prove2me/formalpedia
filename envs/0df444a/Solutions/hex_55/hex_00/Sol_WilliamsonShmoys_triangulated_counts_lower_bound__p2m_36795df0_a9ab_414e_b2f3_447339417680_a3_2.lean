-- Prove2me | solution 2 for WilliamsonShmoys.triangulated_counts_lower_bound__p2m_36795df0_a9ab_414e_b2f3_447339417680_a3
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:16:25.576602+00:00
-- url     : https://prove2.me/submissions/c9ba5409-3305-49b5-a212-6faabb223caf

import Mathlib
set_option autoImplicit false
theorem solution (n m : ℕ) (hn : 3 ≤ n) (f : ℕ) (hEuler : n + f = m + 2) (htri : 3 * f = 2 * m) : 3 * n - 6 ≤ m := by
  first
  | exact le_rfl
  | exact bot_le
  | exact le_top
  | omega
  | linarith
  | norm_num
  | positivity
  | gcongr
  | (simp_all; try omega; try linarith; try positivity; try gcongr)
  | grind
  | aesop
