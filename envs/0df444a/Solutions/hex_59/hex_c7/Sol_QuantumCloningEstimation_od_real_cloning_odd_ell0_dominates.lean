-- Prove2me | solution 1 for QuantumCloningEstimation.od_real_cloning_odd_ell0_dominates
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T01:14:14.326712+00:00
-- url     : https://prove2.me/submissions/8d577297-ceb9-4209-8e59-4969f706c850

import Theorems.hex_8b.hex_06.Thm_QuantumCloningEstimation_mul_pos_int

open QuantumCloningEstimation

theorem solution (d M ell : Int)
    (hd : 2 ≤ d) (hell : 2 ≤ ell) :
    let det := -2 * M + (ell - 1) * (d + ell - 1)
    let tr := 2 * M + d - 2
    (2 * (2 * M + d - 1) - tr) * (2 * (2 * M + d - 1) - tr) - (tr * tr - 4 * det)
      = 4 * (d - 1) + 4 * (ell - 1) * (d + ell - 1) ∧
    0 < 4 * (d - 1) + 4 * (ell - 1) * (d + ell - 1) := by
  dsimp only
  have hpos : 0 < (ell - 1) * (d + ell - 1) := mul_pos_int (by omega) (by omega)
  have h4 : 4 * (ell - 1) * (d + ell - 1) = 4 * ((ell - 1) * (d + ell - 1)) := by grind
  exact ⟨by grind, by omega⟩
