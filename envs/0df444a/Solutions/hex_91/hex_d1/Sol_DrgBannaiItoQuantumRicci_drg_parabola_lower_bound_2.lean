-- Prove2me | solution 2 for DrgBannaiItoQuantumRicci.drg_parabola_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T09:07:08.818428+00:00
-- url     : https://prove2.me/submissions/c42efd7c-b71b-4cc7-a1a1-038c691baf08

import Theorems.hex_0d.hex_23.Thm_DrgBannaiItoQuantumRicci_sq_nonneg_int

open DrgBannaiItoQuantumRicci

theorem solution (k a1 c2 x : Int) :
    4 * (x * x - a1 * x) + (2 * k + a1) * c2 - 4 * k + 4 * c2
      = (2 * x - a1) * (2 * x - a1) + (2 * k * c2 + a1 * c2 - 4 * k + 4 * c2 - a1 * a1) ∧
    (2 * x - a1) * (2 * x - a1) ≥ 0 := by
  constructor
  · grind
  · exact sq_nonneg_int (2 * x - a1)
