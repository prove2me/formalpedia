-- Prove2me | solution 1 for Airr_9SJV2G.CliffordOddLocaliser.clifford_d5_diagonal_traces
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T09:42:58.291758+00:00
-- url     : https://prove2.me/submissions/ba1fb5f6-fd58-417b-947e-38ca67e81bc5

import Definitions.hex_08.hex_39.Def_CliffordOddLocaliser_9SJV2G

open Airr_9SJV2G.CliffordOddLocaliser Airr_9SJV2G.CliffordOddLocaliser.GInt Airr_9SJV2G CliffordOddLocaliser GInt

theorem solution :
    let L2 := mat16MulI d5L0Int d5L0Int
    mat16TrI d5L0Int = 0 ∧
    mat16TrI L2 = 80 ∧
    mat16TrI (mat16MulI L2 d5L0Int) = 0 := by
  decide
