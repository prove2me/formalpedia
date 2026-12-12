-- Prove2me | solution 2 for LogRankBarrierSharp.int_pow_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T20:00:09.867261+00:00
-- url     : https://prove2.me/submissions/c0098c9b-f968-4547-976a-a88ddd036b1b

import Definitions.hex_b0.hex_72.Def_LogRankBarrierSharp_8E0S7E

open LogRankBarrierSharp LogRankBarrierSharp.PosRat LogRankBarrierSharp.Mat2Int LogRankBarrierSharp.Mat3Int LogRankBarrierSharp.Z23 PosRat

theorem solution {c : Int} (hc : c ≠ 0) : ∀ n : Nat, c ^ n ≠ 0 := by
  intro n
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Int.pow_succ]
    intro h
    cases Int.mul_eq_zero.mp h with
    | inl hm => exact ih hm
    | inr hc0 => exact hc hc0
