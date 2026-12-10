-- Prove2me | solution 1 for Romaniv2026ClearRings.int_isClear_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T03:48:23.810911+00:00
-- url     : https://prove2.me/submissions/08837b3a-58e1-4717-a30a-5cddb2b93fc7

import Definitions.hex_e2.hex_3d.Def_Romaniv2026ClearRings_Defs
import Mathlib
open Romaniv2026ClearRings
open Matrix

theorem solution (a : ℤ) : IsClear a ↔ -2 ≤ a ∧ a ≤ 2 := by
  have key : ∀ r : ℤ, IsUnitRegular r ↔ (r = 0 ∨ r = 1 ∨ r = -1) := by
    intro r
    constructor
    · rintro ⟨v, hv, h⟩
      rcases Int.isUnit_iff.mp hv with rfl | rfl
      · have : r * (r - 1) = 0 := by nlinarith
        rcases mul_eq_zero.mp this with h | h <;> omega
      · have : r * (r + 1) = 0 := by nlinarith
        rcases mul_eq_zero.mp this with h | h <;> omega
    · rintro (rfl | rfl | rfl)
      · exact ⟨1, isUnit_one, by simp⟩
      · exact ⟨1, isUnit_one, by simp⟩
      · exact ⟨-1, by simp, by simp⟩
  constructor
  · rintro ⟨r, u, hr, hu, rfl⟩
    rcases (key r).mp hr with h | h | h <;> rcases Int.isUnit_iff.mp hu with h' | h' <;> omega
  · intro h
    have : a = -2 ∨ a = -1 ∨ a = 0 ∨ a = 1 ∨ a = 2 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl
    · exact ⟨-1, -1, (key _).mpr (by omega), by simp, by norm_num⟩
    · exact ⟨0, -1, (key _).mpr (by omega), by simp, by norm_num⟩
    · exact ⟨-1, 1, (key _).mpr (by omega), by simp, by norm_num⟩
    · exact ⟨0, 1, (key _).mpr (by omega), by simp, by norm_num⟩
    · exact ⟨1, 1, (key _).mpr (by omega), by simp, by norm_num⟩
