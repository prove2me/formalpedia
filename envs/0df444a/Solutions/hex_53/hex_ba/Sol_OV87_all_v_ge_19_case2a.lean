-- Prove2me | solution 1 for OV87.all_v_ge_19_case2a
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-07T18:34:06.896923+00:00
-- url     : https://prove2.me/submissions/e1b4685b-f0e2-41a3-aaf1-046e6d4f4ca2

import Definitions.hex_dd.hex_68.Def_OV87

open OV87 in
theorem solution (v s : Nat) (hv : v ≥ 19) (hs1 : 1 ≤ s) (hs2 : s ≤ 8) :
    6 * v - 12 + 5 * (s + 2) + (s + 2) * (s + 2) < (v - 1) * (v - 2) := by
  have hr : s + 2 ≤ 10 := by omega
  have hr2 : (s + 2) * (s + 2) ≤ 100 := by
    have := Nat.mul_le_mul hr hr
    omega
  have hv2 : (v - 1) * (v - 2) ≥ 18 * (v - 2) := Nat.mul_le_mul_right (v - 2) (by omega)
  omega
