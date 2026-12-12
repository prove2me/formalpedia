-- Prove2me | solution 1 for CliffordSchurWeyl.mul_cp
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:30:25.119424+00:00
-- url     : https://prove2.me/submissions/1b2d3ad3-706f-4f78-9815-d3f396746fef

import Definitions.hex_b0.hex_a9.Def_CliffordSchurWeyl_99ETTD

open CliffordSchurWeyl

theorem solution (a b x y : Int) : (a * x) * (b * y) = (a * b) * (x * y) := by ac_rfl
