-- Prove2me | solution 1 for GoodSlopesFiniteRingsCore.sumList_le_len_mul_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T03:11:25.21247+00:00
-- url     : https://prove2.me/submissions/010776b1-dfea-4b74-8b06-82fbd46cbe16

import Definitions.hex_ae.hex_52.Def_GoodSlopesFiniteRingsCore_8MWA0S

open GoodSlopesFiniteRingsCore

theorem solution (xs : List Nat) (B : Nat)
    (hle : ∀ x ∈ xs, x ≤ B) : sumList xs ≤ xs.length * B := by
  induction xs with
  | nil => simp [sumList]
  | cons a t ih =>
    simp only [sumList, List.length_cons]
    have ha : a ≤ B := hle a (List.mem_cons_self ..)
    have ht : sumList t ≤ t.length * B :=
      ih (fun x hx => hle x (List.mem_cons_of_mem a hx))
    have hmul : (t.length + 1) * B = B + t.length * B := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    rw [hmul]
    exact Nat.add_le_add ha ht
