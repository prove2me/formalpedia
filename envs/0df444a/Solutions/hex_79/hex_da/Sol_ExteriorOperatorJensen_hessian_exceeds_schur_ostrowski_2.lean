-- Prove2me | solution 2 for ExteriorOperatorJensen.hessian_exceeds_schur_ostrowski
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:14:13.454313+00:00
-- url     : https://prove2.me/submissions/43177bff-96a5-492b-a605-eae4591a6652

import Definitions.hex_1a.hex_01.Def_ExteriorOperatorJensen_9QC8WS

open ExteriorOperatorJensen

theorem solution (d r : Int) (_hd : 2 ≤ d) (hr1 : 1 ≤ r) (hr2 : r ≤ d - 1) :
    (d - 1) < d ∧ 0 < 2 * r * (d - r) := by
  have hpos : 0 < r * (d - r) := Int.mul_pos (by omega) (by omega)
  have h2 : 2 * r * (d - r) = 2 * (r * (d - r)) := Int.mul_assoc 2 r (d - r)
  exact ⟨by omega, by omega⟩
