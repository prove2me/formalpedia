-- Prove2me | solution 1 for YM199.thm3_gauge_b_chord_dominance_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T11:23:07.25543+00:00
-- url     : https://prove2.me/submissions/112d2a15-3d97-4e68-ae1a-8ff582946f2d

import Theorems.hex_74.hex_89.Thm_YM199_lt_of_add_witness
import Theorems.hex_2a.hex_2f.Thm_YM199_mul_assoc_z

open YM199

theorem solution (xsq dpsq : Nat) :
    3 * (xsq * dpsq) = 3 * xsq * dpsq /\
    (1 + 1 + 1 = 3) /\
    (3 * 3 = 9) /\
    (1 * 3 < 9) :=
  And.intro (Eq.symm (mul_assoc_z 3 xsq dpsq)) (And.intro rfl (And.intro rfl (lt_of_add_witness 5 rfl)))
