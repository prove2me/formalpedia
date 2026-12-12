-- Prove2me | solution 1 for SetColoringErdosGyarfasSharp.int_mul_pos_pure
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:35:24.941695+00:00
-- url     : https://prove2.me/submissions/0a1aa62b-a66d-43a6-986f-1cfa64d9a89f

import Definitions.hex_5e.hex_c2.Def_SetColoringErdosGyarfasSharpComplete_9XZARR

open SetColoringErdosGyarfasSharp

theorem solution {a b : Int} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      have hm : 0 < m := Int.ofNat_lt.mp ha
      have hn : 0 < n := Int.ofNat_lt.mp hb
      exact Int.ofNat_lt.mpr (Nat.mul_pos hm hn)
    | negSucc n =>
      have h : Int.NonNeg (Int.negSucc n - 0) := Int.le_def.mp (Int.le_of_lt hb)
      rw [Int.sub_zero] at h
      cases h
  | negSucc m =>
    have h : Int.NonNeg (Int.negSucc m - 0) := Int.le_def.mp (Int.le_of_lt ha)
    rw [Int.sub_zero] at h
    cases h
