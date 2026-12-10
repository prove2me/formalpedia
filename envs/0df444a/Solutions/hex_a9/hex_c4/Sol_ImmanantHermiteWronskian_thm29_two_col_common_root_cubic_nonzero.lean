-- Prove2me | solution 1 for ImmanantHermiteWronskian.thm29_two_col_common_root_cubic_nonzero
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T07:39:33.755502+00:00
-- url     : https://prove2.me/submissions/117f1fce-29c0-496e-97b6-5963e3765766

import Definitions.hex_2c.hex_71.Def_ImmanantHermiteWronskian_8279GG

open ImmanantHermiteWronskian

theorem solution (k1 k2 : Nat) (hlt : k1 < k2)
    (a b : Int) (ha : a ≠ 0) (hb : b ≠ 0) :
    (-2 : Int) * ((k2 : Int) - (k1 : Int)) * a * b ≠ 0 := by
  have hd : (k2 : Int) - (k1 : Int) ≠ 0 := by omega
  have h1 : (-2 : Int) * ((k2 : Int) - (k1 : Int)) ≠ 0 := by
    intro h
    cases Int.mul_eq_zero.mp h with
    | inl h2 => omega
    | inr h3 => exact hd h3
  have h2 : (-2 : Int) * ((k2 : Int) - (k1 : Int)) * a ≠ 0 := by
    intro h
    cases Int.mul_eq_zero.mp h with
    | inl hl => exact h1 hl
    | inr hr => exact ha hr
  intro h
  cases Int.mul_eq_zero.mp h with
  | inl hl => exact h2 hl
  | inr hr => exact hb hr
