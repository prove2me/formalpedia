-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise515.mem_kpow_singleton
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:33:41.300613+00:00
-- url     : https://prove2.me/submissions/1590a7cc-6f9e-4792-b244-9ae40bc1fae7

import Definitions.hex_04.hex_db.Def_Scott1980_Neighborhood_Exercise414
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.FreeMonoid.Basic
import Definitions.hex_37.hex_4d.Def_Scott1980_Neighborhood_Exercise515
import Theorems.hex_06.hex_9c.Thm_Scott1980_Neighborhood_Exercise515_kpow_zero
import Theorems.hex_91.hex_e8.Thm_Scott1980_Neighborhood_Exercise515_kpow_succ
attribute [local simp] Scott1980.Neighborhood.Exercise515.kpow_zero
attribute [local simp] Scott1980.Neighborhood.Exercise515.kpow_succ

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise515
open Pointwise
open Scott1980.Neighborhood.Exercise414
variable {S : Type*} [Monoid S]
namespace Scott1980.Neighborhood.Exercise515
theorem _root_.solution (e s : S) (n : ℕ) : s ∈ kpow ({e} : Set S) n ↔ s = e ^ n := by
  induction n generalizing s with
  | zero => rw [kpow_zero, pow_zero]; exact Set.mem_one
  | succ m ih =>
      rw [kpow_succ, pow_succ', Set.mem_mul]
      constructor
      · rintro ⟨a, ha, t, ht, rfl⟩
        rw [Set.mem_singleton_iff] at ha
        rw [(ih t).mp ht, ha]
      · rintro rfl
        exact ⟨e, Set.mem_singleton_iff.mpr rfl, e ^ m, (ih (e ^ m)).mpr rfl, rfl⟩
end Scott1980.Neighborhood.Exercise515
