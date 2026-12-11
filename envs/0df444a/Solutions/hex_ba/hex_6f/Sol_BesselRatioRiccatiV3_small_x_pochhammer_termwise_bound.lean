-- Prove2me | solution 1 for BesselRatioRiccatiV3.small_x_pochhammer_termwise_bound
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T20:31:27.644403+00:00
-- url     : https://prove2.me/submissions/a3434820-0698-44b1-a184-6e9b54ebeca8

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
theorem solution (n q : Int) (k : Nat) (hn : 0 ≤ n) (hq : 0 < q) :
    (n + q ≤ n + ((k + 1 : Nat) : Int) * q) ∧
    (0 < n + ((k + 1 : Nat) : Int) * q) ∧
    ((n + q) * (n + 2 * q) ≤ (n + ((k + 1 : Nat) : Int) * q) * (n + ((k + 2 : Nat) : Int) * q)) := by
  have hk : (0 : Int) ≤ (k : Int) := Int.natCast_nonneg k
  push_cast
  have h1 : 0 ≤ (k : Int) * q := mul_nonneg hk hq.le
  refine ⟨by nlinarith, by nlinarith, ?_⟩
  nlinarith [mul_nonneg h1 hn, mul_nonneg h1 hq.le, mul_nonneg hn h1, mul_nonneg h1 h1, mul_nonneg hk hq.le]
