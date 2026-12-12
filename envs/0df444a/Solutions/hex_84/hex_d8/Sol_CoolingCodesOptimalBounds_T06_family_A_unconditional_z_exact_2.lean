-- Prove2me | solution 2 for CoolingCodesOptimalBounds.T06_family_A_unconditional_z_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:44:50.618467+00:00
-- url     : https://prove2.me/submissions/c39b95ed-1922-463c-b15a-75d0e220caa1

import Definitions.hex_fe.hex_ce.Def_CoolingCodesCert_8QF96M

open CoolingCodesOptimalBounds

theorem solution (w ell : Nat) (hw : 4 ≤ w) (hl1 : 1 ≤ ell) (hl3 : 3 * ell ≤ w - 1) :
    zClosedForm w (ell * (w - 3)) = ell := by
  have hpos : 0 < w - 1 := by omega
  have h1 : (ell - 1) * (w - 1) + (w - 1) = ell * (w - 1) := by
    have he : (ell - 1) + 1 = ell := by omega
    calc (ell - 1) * (w - 1) + (w - 1)
        = (ell - 1) * (w - 1) + 1 * (w - 1) := by rw [Nat.one_mul]
      _ = ((ell - 1) + 1) * (w - 1) := (Nat.add_mul (ell - 1) 1 (w - 1)).symm
      _ = ell * (w - 1) := by rw [he]
  have h2 : ell * (w - 3) + 2 * ell = ell * (w - 1) := by
    have hw2 : (w - 3) + 2 = w - 1 := by omega
    calc ell * (w - 3) + 2 * ell
        = ell * (w - 3) + ell * 2 := by rw [Nat.mul_comm 2 ell]
      _ = ell * ((w - 3) + 2) := (Nat.mul_add ell (w - 3) 2).symm
      _ = ell * (w - 1) := by rw [hw2]
  have hx : ell * (w - 3) = (ell - 1) * (w - 1) + (w - 1 - 2 * ell) := by omega
  have hrem_lt : w - 1 - 2 * ell < w - 1 := by omega
  have hdiv : ell * (w - 3) / (w - 1) = ell - 1 := by
    rw [hx, Nat.mul_comm (ell - 1) (w - 1), Nat.mul_add_div hpos, Nat.div_eq_of_lt hrem_lt, Nat.add_zero]
  dsimp [zClosedForm]
  rw [hdiv]
  have hp1 : ell - 1 + 1 = ell := by omega
  rw [hp1]
  have hleft : ell * (w - 3) - (ell - 1) * (w - 1) = w - 1 - 2 * ell := by omega
  have hright : ell * (w - 2) - ell * (w - 3) = ell := by
    have hw3 : (w - 3) + 1 = w - 2 := by omega
    have hmul : ell * (w - 2) = ell * (w - 3) + ell := by
      calc ell * (w - 2) = ell * ((w - 3) + 1) := by rw [hw3]
        _ = ell * (w - 3) + ell * 1 := Nat.mul_add ell (w - 3) 1
        _ = ell * (w - 3) + ell := by rw [Nat.mul_one]
    omega
  rw [hleft, hright]
  exact Nat.min_eq_right (by omega)
