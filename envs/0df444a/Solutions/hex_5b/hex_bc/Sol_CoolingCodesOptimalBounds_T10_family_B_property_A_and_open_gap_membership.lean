-- Prove2me | solution 1 for CoolingCodesOptimalBounds.T10_family_B_property_A_and_open_gap_membership
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T23:44:21.376768+00:00
-- url     : https://prove2.me/submissions/e2f75fb1-c5f8-4bd4-94d3-d5e6c8ea6bb2

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Definitions.hex_fe.hex_ce.Def_CoolingCodesCert_8QF96M

open CoolingCodesOptimalBounds

theorem solution (w ell : Nat) (hw : 8 ≤ w) (hl : 1 ≤ ell) :
    (2 * w - 1) - (w - 1) = w ∧
    ell * w > ell * w - 1 ∧
    w - 3 ≤ w - 1 ∧
    w - 1 < (w - 3) * ((w - 2) / 3) - 1 := by
  refine ⟨by omega, ?_, by omega, ?_⟩
  · have : 0 < ell * w := Nat.mul_pos (by omega) (by omega)
    omega
  · have hq : 2 ≤ (w - 2) / 3 := by omega
    have hq2 : w - 4 ≤ 3 * ((w - 2) / 3) := by omega
    obtain ⟨m, rfl⟩ : ∃ m, w = m + 8 := ⟨w - 8, by omega⟩
    have : m + 8 - 3 = m + 5 := by omega
    rw [this]
    generalize (m + 8 - 2) / 3 = q at hq hq2
    have : m + 4 ≤ 3 * q := by omega
    have : (m + 5) * q ≥ (m + 5) * 2 := Nat.mul_le_mul_left _ hq
    generalize (m + 5) * q = r at this
    omega
