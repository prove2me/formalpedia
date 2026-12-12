-- Prove2me | solution 2 for CoolingCodesOptimalBounds.T03_z_closed_form_attained
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T23:45:35.855592+00:00
-- url     : https://prove2.me/submissions/222ab4c6-c0aa-4ad7-833c-027235c529f6

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Definitions.hex_fe.hex_ce.Def_CoolingCodesCert_8QF96M

open CoolingCodesOptimalBounds

theorem solution (w x : Nat) (hw : 4 ≤ w) :
    let p := x / (w - 1)
    zClosedForm w x = min (intervalDist w p x) (intervalDist w (p + 1) x) := by
  intro p
  obtain ⟨m, rfl⟩ : ∃ m, w = m + 4 := ⟨w - 4, by omega⟩
  have e1 : m + 4 - 1 = m + 3 := by omega
  have e2 : m + 4 - 2 = m + 2 := by omega
  have h1 : p * (m + 3) ≤ x := by
    have := Nat.div_mul_le_self x (m + 4 - 1); rwa [e1] at this
  have h2 : x < (p + 1) * (m + 3) := by
    have := Nat.lt_div_mul_add (a := x) (b := m + 3) (by omega)
    have h : p = x / (m + 3) := by simp only [p, e1]
    rw [h]; nlinarith [Nat.div_add_mod x (m + 3), Nat.mod_lt x (show m + 3 > 0 by omega)]
  unfold zClosedForm intervalDist
  simp only [e1, e2]
  change min (x - p * (m + 3)) ((p + 1) * (m + 2) - x) = _
  have a1 : p * (m + 3) = p * (m + 2) + p := by ring
  have a2 : (p + 1) * (m + 3) = (p + 1) * (m + 2) + (p + 1) := by ring
  have a3 : (p + 1) * (m + 2) = p * (m + 2) + (m + 2) := by ring
  rw [a1] at h1 ⊢
  rw [a2] at h2 ⊢
  rw [a3] at h2 ⊢
  generalize p * (m + 2) = A at *
  clear a1 a2 a3 e1 e2
  clear_value p
  split_ifs <;> omega
