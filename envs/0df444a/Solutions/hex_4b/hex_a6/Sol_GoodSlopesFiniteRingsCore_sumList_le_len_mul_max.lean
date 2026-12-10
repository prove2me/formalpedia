-- Prove2me | solution 1 for GoodSlopesFiniteRingsCore.sumList_le_len_mul_max
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T03:11:41.6554+00:00
-- url     : https://prove2.me/submissions/b2d86e2e-59c4-4750-9a67-841b8d8644c8

import Definitions.hex_ae.hex_52.Def_GoodSlopesFiniteRingsCore_8MWA0S
import Theorems.hex_96.hex_f9.Thm_GoodSlopesFiniteRingsCore_sumList_le_len_mul_bound

open GoodSlopesFiniteRingsCore

theorem solution (xs : List Nat) :
    sumList xs ≤ xs.length * maxList xs := by
  apply sumList_le_len_mul_bound
  intro x hx
  induction xs with
  | nil => cases hx
  | cons a t ih =>
    simp only [maxList]
    cases hx with
    | head => exact Nat.le_max_left x (maxList t)
    | tail _ hmem => exact Nat.le_trans (ih hmem) (Nat.le_max_right a (maxList t))
