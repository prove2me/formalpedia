-- Prove2me | solution 1 for NonAbelianFourierCoxeterRicci.rank2_plane_contributions_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T00:58:07.136094+00:00
-- url     : https://prove2.me/submissions/e407822c-1b4b-4986-88a6-871702da80ee

import Definitions.hex_d6.hex_b3.Def_NonAbelianFourierCoxeterRicci_8W0991

open NonAbelianFourierCoxeterRicci

theorem solution :
    (planeNum 3 2 = 2) ∧
    (planeNum 4 2 = 4 ∧ planeNum 4 3 = 4) ∧
    (planeNum 6 2 * 3 = 4 * 6 ∧ planeNum 6 3 = 2 * 6) := by
  decide
