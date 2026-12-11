-- Prove2me | solution 1 for ExteriorOperatorJensen.hessian_exceeds_schur_ostrowski
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-11T21:08:02.2578+00:00
-- url     : https://prove2.me/submissions/17ab8b14-5e93-4cfb-a925-8b1831541800

import Definitions.hex_1a.hex_01.Def_ExteriorOperatorJensen_9QC8WS

open ExteriorOperatorJensen
theorem solution (d r : Int) (_hd : 2 ≤ d) (hr1 : 1 ≤ r) (hr2 : r ≤ d - 1) :
    (d - 1) < d ∧ 0 < 2 * r * (d - r) := by
  refine ⟨by omega, ?_⟩
  exact Int.mul_pos (by omega) (by omega)
