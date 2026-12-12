-- Prove2me | solution 1 for BealCycle14.bezout_c4_coprimality_and_wave10b_ledger
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:48:38.912439+00:00
-- url     : https://prove2.me/submissions/571ca856-b871-4e11-82ab-776f9e4e5f1a

import Definitions.hex_fb.hex_26.Def_BealCycle14_94SV37

set_option maxRecDepth 200000
set_option maxHeartbeats 4000000
open BealCycle14

theorem solution (a b : Int) :
    -- Exact invariants of W_{a,b} and W_{a,b}^{(-1)}: c_4 = 2^4 * 5 * Q(a,b) = 80 * Q(a,b)
    -- and Delta = 2^4 * 5^3 * (a+b)^4 * phi_5(a,b)^2 = 2000 * (a+b)^4 * phi_5(a,b)^2!
    (4 * (5 * (a ^ 2 + b ^ 2))) ^ 2 - 24 * (2 * (5 * (a ^ 4 - a ^ 3 * b + a ^ 2 * b ^ 2 - a * b ^ 3 + b ^ 4))) =
      80 * (2 * a ^ 4 + 3 * a ^ 3 * b + 7 * a ^ 2 * b ^ 2 + 3 * a * b ^ 3 + 2 * b ^ 4) ∧
    -(4 * (5 * (a ^ 2 + b ^ 2))) ^ 2 * (-(5 * (a ^ 4 - a ^ 3 * b + a ^ 2 * b ^ 2 - a * b ^ 3 + b ^ 4)) ^ 2) -
      8 * (2 * (5 * (a ^ 4 - a ^ 3 * b + a ^ 2 * b ^ 2 - a * b ^ 3 + b ^ 4))) ^ 3 =
      2000 * (a + b) ^ 4 * (a ^ 4 - a ^ 3 * b + a ^ 2 * b ^ 2 - a * b ^ 3 + b ^ 4) ^ 2 ∧
    -- Exact Bezout identity proving q nmid Q(a,b) for every prime q != 5 dividing a^5 + b^5:
    (31 * b ^ 3 + 3 * a * b ^ 2 + 8 * a ^ 2 * b - 4 * a ^ 3) * (a ^ 5 + b ^ 5) +
    (-3 * b ^ 4 + 3 * a * b ^ 3 + 2 * a ^ 2 * b ^ 2 - 7 * a ^ 3 * b + 2 * a ^ 4) *
      (2 * a ^ 4 + 3 * a ^ 3 * b + 7 * a ^ 2 * b ^ 2 + 3 * a * b ^ 3 + 2 * b ^ 4) = 25 * b ^ 8 ∧
    -- Exact Wave 1-10b overflow-free 128-bit ledger:
    (4262557898704 + 348588427689 + 2794755544 + 390706904654 + 168942803080 : Nat) = 5173590789671 := by
  refine ⟨by grind, by grind, by grind, by decide⟩
