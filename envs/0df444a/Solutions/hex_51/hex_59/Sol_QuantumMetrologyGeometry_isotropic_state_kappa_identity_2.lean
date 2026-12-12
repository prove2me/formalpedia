-- Prove2me | solution 2 for QuantumMetrologyGeometry.isotropic_state_kappa_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:27:31.254224+00:00
-- url     : https://prove2.me/submissions/cf701674-f06d-46d9-ac8f-0fe95b630431

import Definitions.hex_e9.hex_f2.Def_QuantumMetrologyGeometry_8BRT3Q

open QuantumMetrologyGeometry

theorem solution (d a b : Int) :
    let pmax := a * (d - 1) + b
    let pmin := b - a
    (pmax - pmin) * ((d - 2) * a + 2 * b) = (d * a) * (pmax + pmin) := by
  dsimp only
  grind
