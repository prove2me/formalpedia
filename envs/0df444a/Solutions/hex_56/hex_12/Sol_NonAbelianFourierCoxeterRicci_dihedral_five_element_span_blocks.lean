-- Prove2me | solution 1 for NonAbelianFourierCoxeterRicci.dihedral_five_element_span_blocks
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T00:56:31.239623+00:00
-- url     : https://prove2.me/submissions/202e4337-cded-4ceb-9b67-a409c904ec1b

import Definitions.hex_d6.hex_b3.Def_NonAbelianFourierCoxeterRicci_8W0991

open NonAbelianFourierCoxeterRicci

theorem solution (m k : Int) :
    ((m - k + 1) - (m - k) - 1 = 0) ∧
    (k - (k - 1) - 1 = 0) ∧
    ((m - k + 1) + k - 1 = m) ∧
    ((m - k + 1) - 1 = m - k) ∧
    (k - 1 = k - 1) ∧
    ((-1 : Int) = -1) := by
  grind
