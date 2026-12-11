-- Prove2me | solution 2 for BinaryTrinomials.T09_seven_divides_M_3t_plus_1
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:11:23.408466+00:00
-- url     : https://prove2.me/submissions/a6b76970-48e8-4686-8a45-b27917721e40

import Definitions.hex_47.hex_91.Def_BinaryTrinomialsCert_8PBBTY
import Theorems.hex_6a.hex_2b.Thm_BinaryTrinomials_pow4_mod7_period3

open BinaryTrinomials

theorem solution (t : Nat) : M_mod (3 * t + 1) % 7 = 0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    unfold M_mod at ih ⊢
    have hstep : 3 * (t + 1) + 1 = (3 * t + 1) + 3 := by omega
    rw [hstep]
    have hp := pow4_mod7_period3 (3 * t + 1)
    omega
