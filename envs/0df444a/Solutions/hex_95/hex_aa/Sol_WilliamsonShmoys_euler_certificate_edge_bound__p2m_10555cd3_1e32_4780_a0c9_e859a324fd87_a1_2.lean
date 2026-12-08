-- Prove2me | solution 2 for WilliamsonShmoys.euler_certificate_edge_bound__p2m_10555cd3_1e32_4780_a0c9_e859a324fd87_a1
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:16:18.011107+00:00
-- url     : https://prove2.me/submissions/e3111883-7bcf-4b79-a0d5-9cd00fc1378b

import Mathlib
theorem solution (n m m' f : Nat)
    (hn : 3 ≤ n)
    (hcert : m ≤ m' ∧ n + f = m' + 2 ∧ 3 * f ≤ 2 * m') :
    m ≤ 3 * n - 6 := by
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
