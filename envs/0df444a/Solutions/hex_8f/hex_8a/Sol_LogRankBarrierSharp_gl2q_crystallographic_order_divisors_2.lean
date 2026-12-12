-- Prove2me | solution 2 for LogRankBarrierSharp.gl2q_crystallographic_order_divisors
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:54:02.635686+00:00
-- url     : https://prove2.me/submissions/c9c5809a-3d62-461f-9ff4-50ff26b8fdf4

import Definitions.hex_b0.hex_72.Def_LogRankBarrierSharp_8E0S7E

open LogRankBarrierSharp LogRankBarrierSharp.PosRat LogRankBarrierSharp.Mat2Int LogRankBarrierSharp.Mat3Int LogRankBarrierSharp.Z23 PosRat

theorem solution (m d : Nat)
    (hm : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 6 ∨ m = 8 ∨ m = 12)
    (hd : 3 ≤ d) (hdiv : m % d = 0) :
    d = 3 ∨ d = 4 ∨ d = 6 ∨ d = 8 ∨ d = 12 := by
  have hle : d ≤ 12 := by
    have hpos : 0 < m := by rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    have hdm : d ≤ m := Nat.le_of_dvd hpos (Nat.dvd_of_mod_eq_zero hdiv)
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have hcases : d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 10 ∨ d = 11 ∨ d = 12 := by
    omega
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp_all
