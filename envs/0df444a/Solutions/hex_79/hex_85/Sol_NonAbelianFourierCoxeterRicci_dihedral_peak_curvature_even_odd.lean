-- Prove2me | solution 1 for NonAbelianFourierCoxeterRicci.dihedral_peak_curvature_even_odd
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T00:57:38.535026+00:00
-- url     : https://prove2.me/submissions/8a5effc4-6746-4db1-b208-143092a8a309

import Definitions.hex_d6.hex_b3.Def_NonAbelianFourierCoxeterRicci_8W0991

open NonAbelianFourierCoxeterRicci

theorem solution (q : Int) :
    ((2 * q) + 2 * (q - 1) * q = (2 * q) * q) ∧
    (2 * ((2 * q + 1) + 2 * q * q) = (2 * q + 1) * (2 * q + 1) + 1) := by
  constructor <;> grind
