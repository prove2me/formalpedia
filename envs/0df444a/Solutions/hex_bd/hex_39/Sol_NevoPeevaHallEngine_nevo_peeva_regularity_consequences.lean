-- Prove2me | solution 1 for NevoPeevaHallEngine.nevo_peeva_regularity_consequences
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T04:00:32.289278+00:00
-- url     : https://prove2.me/submissions/f68ac361-51fe-4153-a343-f92c4a2a8316

import Definitions.hex_61.hex_fa.Def_NevoPeevaHallEngine_8Y9A8P

open NevoPeevaHallEngine

theorem solution (R q : Nat) (hR : 2 ≤ R) (hq : 1 ≤ q) :
    regPow R q ≤ 2 * q + R - 2 ∧
    (regPow R q = 2 * q + R - 2 ↔ q = 1 ∨ R = 2) ∧
    (q ≤ R - 2 → regPow R (q + 1) = regPow R q + 1) ∧
    (R - 1 ≤ q → regPow R (q + 1) = regPow R q + 2) ∧
    (regPow R 2 = 4 ↔ R ≤ 3) := by
  unfold regPow
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · omega
  · constructor <;> intro h <;> omega
  · intro h; omega
  · intro h; omega
  · omega
