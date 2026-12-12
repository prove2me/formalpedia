-- Prove2me | solution 2 for QuantumMetrologyGeometry.mixed_full_tomography_advantage
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:28:37.911226+00:00
-- url     : https://prove2.me/submissions/368baab3-8441-42ce-9084-bedf2e24646b

import Definitions.hex_e9.hex_f2.Def_QuantumMetrologyGeometry_8BRT3Q

open QuantumMetrologyGeometry

theorem solution (d : Int) :
    let p := d * d - 1
    p * p = (d - 1) * ((d + 1) * p) := by
  dsimp only
  grind
