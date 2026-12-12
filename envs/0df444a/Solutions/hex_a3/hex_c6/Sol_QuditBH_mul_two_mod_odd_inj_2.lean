-- Prove2me | solution 2 for QuditBH.mul_two_mod_odd_inj
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:01:04.332011+00:00
-- url     : https://prove2.me/submissions/393b312e-c292-4d49-843e-0b19d70dfc08

import Definitions.hex_ff.hex_42.Def_QuditBH_8X0BP3

open QuditBH

theorem solution (r a b : Nat)
    (ha : a < 2 * r + 1) (hb : b < 2 * r + 1)
    (h : (2 * a) % (2 * r + 1) = (2 * b) % (2 * r + 1)) : a = b := by
  have hd1 := Nat.div_add_mod (2 * a) (2 * r + 1)
  have hd2 := Nat.div_add_mod (2 * b) (2 * r + 1)
  have hq1 : (2 * a) / (2 * r + 1) < 2 :=
    (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
  have hq2 : (2 * b) / (2 * r + 1) < 2 :=
    (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
  have hsub : 2 * a + (2 * r + 1) * ((2 * b) / (2 * r + 1)) =
      2 * b + (2 * r + 1) * ((2 * a) / (2 * r + 1)) := by omega
  match h1 : (2 * a) / (2 * r + 1), h2 : (2 * b) / (2 * r + 1) with
  | 0, 0 => rw [h1, h2] at hsub; omega
  | 0, 1 => rw [h1, h2] at hsub; omega
  | 1, 0 => rw [h1, h2] at hsub; omega
  | 1, 1 => rw [h1, h2] at hsub; omega
  | _ + 2, _ => omega
  | _, _ + 2 => omega
