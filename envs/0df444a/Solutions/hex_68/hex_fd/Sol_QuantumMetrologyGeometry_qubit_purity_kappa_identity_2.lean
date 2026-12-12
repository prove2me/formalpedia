-- Prove2me | solution 2 for QuantumMetrologyGeometry.qubit_purity_kappa_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:27:14.861246+00:00
-- url     : https://prove2.me/submissions/011832ca-00d4-4872-afe1-c1717791241b

import Definitions.hex_e9.hex_f2.Def_QuantumMetrologyGeometry_8BRT3Q

open QuantumMetrologyGeometry

theorem solution (pmax pmin : Int) :
    2 * (pmax * pmax + pmin * pmin) - (pmax + pmin) * (pmax + pmin) =
    (pmax - pmin) * (pmax - pmin) := by
  grind
