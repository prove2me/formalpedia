-- Prove2me | solution 1 for NonAbelianFourierCoxeterRicci.antipodal_row_sum_and_orth_vanishing
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T00:57:04.679122+00:00
-- url     : https://prove2.me/submissions/d6d898d4-1589-4b48-9483-5b8b36a429de

import Definitions.hex_d6.hex_b3.Def_NonAbelianFourierCoxeterRicci_8W0991

open NonAbelianFourierCoxeterRicci

theorem solution (qaa R s qgg qag : Int)
    (h1 : qaa + 2 * s = 0) (h2 : qaa + 2 * (R - s) = 0) :
    (qaa + R = 0) ∧
    ((qaa + qgg + 2 * qag) - qaa - qgg = 2 * qag) := by
  constructor <;> omega
