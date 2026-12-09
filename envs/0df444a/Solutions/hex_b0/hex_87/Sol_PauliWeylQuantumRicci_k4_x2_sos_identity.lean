-- Prove2me | solution 1 for PauliWeylQuantumRicci.k4_x2_sos_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T22:14:01.590537+00:00
-- url     : https://prove2.me/submissions/26abc193-6d31-4d0f-b08e-3f375b553fad

import Definitions.hex_18.hex_b1.Def_PauliWeylQuantumRicci_97STG2

open PauliWeylQuantumRicci

theorem solution (x2 x3 x4 : Int) :
    18 * (x2 * x2 + x3 * x3 + x4 * x4) - 8 * (2 * x2 * x2 + x2 * x3 + x2 * x4) =
    (x2 - 4 * x3) * (x2 - 4 * x3) + (x2 - 4 * x4) * (x2 - 4 * x4) +
    2 * (x3 * x3 + x4 * x4) := by
  grind
