-- Prove2me | solution 2 for BinaryTrinomials.T10_thirteen_divides_M_6t_plus_5
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:12:13.915871+00:00
-- url     : https://prove2.me/submissions/45f8e67f-5d21-4a1e-a861-8f7eff308fae

import Definitions.hex_47.hex_91.Def_BinaryTrinomialsCert_8PBBTY
import Theorems.hex_45.hex_3a.Thm_BinaryTrinomials_pow4_mod13_period6

open BinaryTrinomials

theorem solution (t : Nat) : M_mod (6 * t + 5) % 13 = 0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    unfold M_mod at ih ⊢
    have hstep : 6 * (t + 1) + 5 = (6 * t + 5) + 6 := by omega
    rw [hstep]
    have hp := pow4_mod13_period6 (6 * t + 5)
    omega
