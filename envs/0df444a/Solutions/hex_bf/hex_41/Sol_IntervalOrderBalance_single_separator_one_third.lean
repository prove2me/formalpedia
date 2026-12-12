-- Prove2me | solution 1 for IntervalOrderBalance.single_separator_one_third
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:25:30.043672+00:00
-- url     : https://prove2.me/submissions/d0957d26-a4f2-4cbb-b8c8-e28139dfde34

import Definitions.hex_99.hex_a6.Def_IntervalOrderBalanceCore_9TT8J0
import Theorems.hex_d9.hex_35.Thm_IntervalOrderBalance_k_separator_balance

open IntervalOrderBalance

theorem solution (e0 e1 e2 : Nat)
    (heq : e0 = e1) (hub : e2 ≤ e1) :
    e0 + e1 + e2 ≤ 3 * e0 ∧ 2 * e0 ≤ e0 + e1 + e2 :=
  k_separator_balance e0 e1 e2 1 heq (by simpa using hub)
