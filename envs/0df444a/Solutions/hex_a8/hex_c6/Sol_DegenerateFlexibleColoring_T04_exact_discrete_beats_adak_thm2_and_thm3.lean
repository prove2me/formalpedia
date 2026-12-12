-- Prove2me | solution 1 for DegenerateFlexibleColoring.T04_exact_discrete_beats_adak_thm2_and_thm3
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:47:03.450224+00:00
-- url     : https://prove2.me/submissions/bb1046a8-8fa2-4ee5-9738-cca64cc165b9

import Definitions.hex_27.hex_d0.Def_DegenerateFlexibleColoringCert_90NT7R

open DegenerateFlexibleColoring

theorem solution :
    sharpMinCutAllS 8 15 3 = true ∧
    sharpMinCutAllS 10 18 5 = true ∧
    sharpMinCutAllS 11 20 4 = true ∧
    sharpMinCutAllS 13 23 5 = true ∧
    sharpMinCutAllS 14 25 5 = true ∧
    sharpMinCutAllS 16 28 6 = true ∧
    sharpMinCutAllS 17 30 5 = true ∧
    sharpMinCutAllS 19 33 7 = true := by
  decide
