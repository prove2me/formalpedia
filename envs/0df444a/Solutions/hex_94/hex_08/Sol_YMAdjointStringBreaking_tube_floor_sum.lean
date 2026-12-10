-- Prove2me | solution 1 for YMAdjointStringBreaking.tube_floor_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T19:27:38.898963+00:00
-- url     : https://prove2.me/submissions/f5ec3566-c2c8-429d-8ffd-ddb8eea6bbf3

import Definitions.hex_32.hex_1c.Def_StringBreakingCerts_924BYJ

open YMAdjointStringBreaking

theorem solution (slabs : List Nat) (h : ∀ s, s ∈ slabs -> 4 <= s) :
    4 * slabs.length <= slabSum slabs := by
  induction slabs with
  | nil => exact Nat.le_refl 0
  | cons s ss ih =>
    have hs : 4 <= s := h s (List.Mem.head _)
    have hss : 4 * ss.length <= slabSum ss := ih (fun x hx => h x (List.Mem.tail _ hx))
    have hmul : 4 * (ss.length + 1) = 4 + 4 * ss.length := by
      rw [Nat.mul_succ, Nat.add_comm]
    change 4 * (ss.length + 1) <= s + slabSum ss
    rw [hmul]
    exact Nat.add_le_add hs hss
