-- Prove2me | solution 1 for CoolingCodesOptimalBounds.T06_family_A_unconditional_z_exact
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T23:44:19.466618+00:00
-- url     : https://prove2.me/submissions/b1fedc5a-309f-445a-9bd4-141268c0ae4b

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Definitions.hex_fe.hex_ce.Def_CoolingCodesCert_8QF96M

open CoolingCodesOptimalBounds

theorem solution (w ell : Nat) (hw : 4 ≤ w) (hl1 : 1 ≤ ell) (hl3 : 3 * ell ≤ w - 1) :
    zClosedForm w (ell * (w - 3)) = ell := by
  obtain ⟨m, rfl⟩ : ∃ m, w = m + 4 := ⟨w - 4, by omega⟩
  have h1 : m + 4 - 1 = m + 3 := by omega
  have h2 : m + 4 - 2 = m + 2 := by omega
  have h3 : m + 4 - 3 = m + 1 := by omega
  rw [h1] at hl3
  unfold zClosedForm
  simp only [h1, h2, h3]
  obtain ⟨k, rfl⟩ : ∃ k, ell = k + 1 := ⟨ell - 1, by omega⟩
  have hp : (k + 1) * (m + 1) / (m + 3) = k := by
    apply Nat.div_eq_of_lt_le
    · nlinarith
    · nlinarith
  rw [hp]
  have e1 : (k + 1) * (m + 1) - k * (m + 3) = m + 1 - 2 * k := by
    have : k * (m + 3) ≤ (k + 1) * (m + 1) := by nlinarith
    zify [this]; rw [Nat.cast_sub (by omega)]; push_cast; ring
  have e2 : (k + 1) * (m + 2) - (k + 1) * (m + 1) = k + 1 := by
    rw [← Nat.mul_sub]; simp
  rw [e1, e2]; omega
