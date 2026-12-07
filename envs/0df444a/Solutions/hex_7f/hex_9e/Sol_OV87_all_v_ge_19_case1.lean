-- Prove2me | solution 1 for OV87.all_v_ge_19_case1
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-07T18:33:52.196504+00:00
-- url     : https://prove2.me/submissions/8f85b9fc-1e8c-425e-9e7e-52de7022ba83

import Definitions.hex_dd.hex_68.Def_OV87

open OV87 in
theorem solution (v s : Nat) (hv : v ≥ 19) (hs1 : s ≥ 9) (_hs2 : s ≤ v - 6) :
    6 * v + 5 * (v - 1) + (v - 3 - s) * (v - 1) < v * (v - 1) := by
  have h1 : v - 3 - s ≤ v - 12 := by omega
  have h2 : (v - 3 - s) * (v - 1) ≤ (v - 12) * (v - 1) := Nat.mul_le_mul_right (v - 1) h1
  have h3 : 6 * v + 5 * (v - 1) + (v - 12) * (v - 1) < v * (v - 1) := by
    have heq : v * (v - 1) = (v - 12) * (v - 1) + 12 * (v - 1) := by
      rw [← Nat.add_mul]; congr 1; omega
    omega
  omega
