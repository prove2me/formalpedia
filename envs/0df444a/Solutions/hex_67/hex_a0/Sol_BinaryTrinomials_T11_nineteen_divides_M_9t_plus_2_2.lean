-- Prove2me | solution 2 for BinaryTrinomials.T11_nineteen_divides_M_9t_plus_2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:12:47.602889+00:00
-- url     : https://prove2.me/submissions/146ee53c-cd5d-431b-9f96-23484f322b68

import Definitions.hex_47.hex_91.Def_BinaryTrinomialsCert_8PBBTY
import Theorems.hex_6e.hex_11.Thm_BinaryTrinomials_pow4_mod19_period9

open BinaryTrinomials

theorem solution (t : Nat) : M_mod (9 * t + 2) % 19 = 0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    unfold M_mod at ih ⊢
    have hstep : 9 * (t + 1) + 2 = (9 * t + 2) + 9 := by omega
    rw [hstep]
    have hp := pow4_mod19_period9 (9 * t + 2)
    omega
