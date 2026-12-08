-- Prove2me | solution 1 for ApproxNashCore.kite_one_fifth_regret_closure
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T20:13:48.177015+00:00
-- url     : https://prove2.me/submissions/02a82af2-51f2-4792-889c-9ef1806cea9c

import Definitions.hex_2b.hex_6d.Def_ApproxNashCore_8X7R1F

open ApproxNashCore

theorem solution (P D w u1 u2 br1 br2 R1 R2 : Int)
    (hw0 : 0 ≤ w) (hwD : w ≤ D)
    (hreg1 : br1 - u1 ≤ R1) (hreg2 : br2 - u2 ≤ R2)
    (hkite : 5 * (w * R1 + (D - w) * R2) ≤ D * P) :
    5 * (w * (br1 - u1) + (D - w) * (br2 - u2)) ≤ D * P := by
  have h1 : w * (br1 - u1) ≤ w * R1 := Int.mul_le_mul_of_nonneg_left hreg1 hw0
  have h2 : (D - w) * (br2 - u2) ≤ (D - w) * R2 := Int.mul_le_mul_of_nonneg_left hreg2 (by omega)
  omega
