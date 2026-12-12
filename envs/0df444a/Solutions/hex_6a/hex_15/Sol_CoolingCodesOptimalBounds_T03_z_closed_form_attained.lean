-- Prove2me | solution 1 for CoolingCodesOptimalBounds.T03_z_closed_form_attained
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:44:05.406324+00:00
-- url     : https://prove2.me/submissions/351a8995-fb16-4139-aa24-d87424e29199

import Definitions.hex_fe.hex_ce.Def_CoolingCodesCert_8QF96M

open CoolingCodesOptimalBounds

theorem solution (w x : Nat) (hw : 4 ≤ w) :
    let p := x / (w - 1)
    zClosedForm w x = min (intervalDist w p x) (intervalDist w (p + 1) x) := by
  dsimp [zClosedForm, intervalDist]
  have hpos : 0 < w - 1 := by omega
  have hdiv : (w - 1) * (x / (w - 1)) + x % (w - 1) = x := Nat.div_add_mod x (w - 1)
  have hmod : x % (w - 1) < w - 1 := Nat.mod_lt x hpos
  have hp_le : (x / (w - 1)) * (w - 1) ≤ x := by rw [Nat.mul_comm]; omega
  have hp2_le : (x / (w - 1)) * (w - 2) ≤ (x / (w - 1)) * (w - 1) := Nat.mul_le_mul_left _ (by omega)
  have hsucc_gt : x < (x / (w - 1) + 1) * (w - 1) := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (x / (w - 1)) (w - 1)]
    omega
  have h1 : ¬(x < (x / (w - 1)) * (w - 2)) := by omega
  have h2 : ¬((x / (w - 1) + 1) * (w - 1) < x) := by omega
  simp only [h1, h2, ↓reduceIte]
  cases Nat.decLt ((x / (w - 1)) * (w - 1)) x with
  | isTrue hlt1 =>
    simp only [hlt1, ↓reduceIte]
    cases Nat.decLt x ((x / (w - 1) + 1) * (w - 2)) with
    | isTrue hlt2 => simp only [hlt2, ↓reduceIte]
    | isFalse hge2 =>
      simp only [hge2, ↓reduceIte]
      have hz : (x / (w - 1) + 1) * (w - 2) - x = 0 := by omega
      rw [hz]
  | isFalse hge1 =>
    simp only [hge1, ↓reduceIte]
    have hz : x - (x / (w - 1)) * (w - 1) = 0 := by omega
    rw [hz]
    simp
