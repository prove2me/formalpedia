-- Prove2me | solution 1 for ProperEqExtensive.L41.order_step
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T20:01:22.22088+00:00
-- url     : https://prove2.me/submissions/6d2c28d4-9227-4ef2-a780-9ff592c053f7

import Mathlib

namespace ProperEqExtensive.L41

theorem order_step' (k k' : ℕ) (hk : k' + 1 ≤ k) (ε εh xσ xσ' : ℝ) (h0 : 0 ≤ εh) (h1 : εh ≤ 1)
    (hx : xσ ≤ εh ^ k) (hx' : εh ^ k' / 2 ≤ xσ') (h2 : 2 * εh ≤ ε) : xσ ≤ ε * xσ' := by
  have hp : εh ^ k ≤ εh ^ (k' + 1) := pow_le_pow_of_le_one h0 h1 hk
  have hk0 : 0 ≤ εh ^ k' := pow_nonneg h0 _
  have hx'0 : 0 ≤ xσ' := le_trans (by positivity) hx'
  have e1 : εh ^ (k' + 1) = εh * εh ^ k' := by ring
  have e2 : εh * εh ^ k' ≤ εh * (2 * xσ') := mul_le_mul_of_nonneg_left (by linarith) h0
  have e3 : εh * (2 * xσ') ≤ ε * xσ' := by nlinarith
  linarith

end ProperEqExtensive.L41

theorem solution (k k' : ℕ) (hk : k' + 1 ≤ k) (ε εh xσ xσ' : ℝ) (h0 : 0 ≤ εh) (h1 : εh ≤ 1)
    (hx : xσ ≤ εh ^ k) (hx' : εh ^ k' / 2 ≤ xσ') (h2 : 2 * εh ≤ ε) : xσ ≤ ε * xσ' :=
  ProperEqExtensive.L41.order_step' k k' hk ε εh xσ xσ' h0 h1 hx hx' h2
