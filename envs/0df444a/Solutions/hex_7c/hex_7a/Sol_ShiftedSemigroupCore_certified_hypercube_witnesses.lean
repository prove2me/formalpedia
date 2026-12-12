-- Prove2me | solution 1 for ShiftedSemigroupCore.certified_hypercube_witnesses
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T08:07:00.010697+00:00
-- url     : https://prove2.me/submissions/d12cfa0d-c8c6-4b21-948d-6b584cbd3cf2

import Definitions.hex_be.hex_69.Def_ShiftedSemigroupCore_9RP8T2

open ShiftedSemigroupCore

theorem solution :
    geomSpan 4 2 = 5 ∧ hypercubePeakCount 2 4 = 2 ∧ hypercubeTypeR1 2 4 = 7 ∧
    geomSpan 3 3 = 13 ∧ hypercubePeakCount 3 3 = 6 ∧ hypercubeTypeR1 3 3 = 19 ∧
    geomSpan 4 3 = 21 ∧ hypercubePeakCount 3 4 = 16 ∧ hypercubeTypeR1 3 4 = 37 ∧
    geomSpan 5 3 = 31 ∧ hypercubePeakCount 3 5 = 30 ∧ hypercubeTypeR1 3 5 = 61 ∧
    hypercubeTypeR1 3 5 > 2 * geomSpan 5 3 - 3 ∧
    geomSpan 6 3 = 43 ∧ hypercubePeakCount 3 6 = 48 ∧ hypercubeTypeR1 3 6 = 91 ∧
    hypercubeTypeR1 3 6 > 2 * geomSpan 6 3 ∧
    geomSpan 3 4 = 40 ∧ hypercubePeakCount 4 3 = 25 ∧ hypercubeTypeR1 4 3 = 65 ∧
    geomSpan 5 5 = 781 ∧ hypercubePeakCount 5 5 = 1320 ∧ hypercubeTypeR1 5 5 = 2101 := by
  decide
