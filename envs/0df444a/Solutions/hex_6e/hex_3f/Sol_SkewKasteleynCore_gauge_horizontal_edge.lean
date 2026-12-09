-- Prove2me | solution 1 for SkewKasteleynCore.gauge_horizontal_edge
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T14:08:32.657935+00:00
-- url     : https://prove2.me/submissions/52e9b2a8-a5a5-4561-b870-a608929485a1

import Definitions.hex_7b.hex_b9.Def_SkewKasteleynSNFCore_8VCTZ2

open SkewKasteleynCore

theorem solution (r c : Nat) :
    (r * c + r * (c + 1)) % 2 = r % 2 := by
  have h : r * c + r * (c + 1) = 2 * (r * c) + r := by
    rw [Nat.mul_add, Nat.mul_one]
    omega
  rw [h]
  omega
