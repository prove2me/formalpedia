-- Prove2me | solution 1 for LogRankBarrierSharp.gl2q_crystallographic_order_divisors
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T19:52:47.525385+00:00
-- url     : https://prove2.me/submissions/5f46ad5c-3358-4ad3-b39c-30a3e6ea3651

import Definitions.hex_b0.hex_72.Def_LogRankBarrierSharp_8E0S7E

open LogRankBarrierSharp LogRankBarrierSharp.PosRat LogRankBarrierSharp.Mat2Int LogRankBarrierSharp.Mat3Int LogRankBarrierSharp.Z23 PosRat

theorem solution (m d : Nat)
    (hm : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 6 ∨ m = 8 ∨ m = 12)
    (hd : 3 ≤ d) (hdiv : m % d = 0) :
    d = 3 ∨ d = 4 ∨ d = 6 ∨ d = 8 ∨ d = 12 := by
  have hm0 : 0 < m := by omega
  have hdvd := Nat.dvd_of_mod_eq_zero hdiv
  have hle := Nat.le_of_dvd hm0 hdvd
  have he : d ∣ 24 := Nat.dvd_trans hdvd (by
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
  have finite : ∀ t : Fin 13, 3 ≤ t.val → 24 % t.val = 0 →
      t.val = 3 ∨ t.val = 4 ∨ t.val = 6 ∨ t.val = 8 ∨ t.val = 12 := by decide
  exact finite ⟨d, by omega⟩ hd (Nat.mod_eq_zero_of_dvd he)
