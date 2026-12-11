-- Prove2me | solution 1 for HigherDimSparseRulers.cert2D_m16_mass_check
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T16:42:30.854292+00:00
-- url     : https://prove2.me/submissions/7eba0129-04e6-4f51-8d82-1c3766cf0cb5

import Definitions.hex_ac.hex_59.Def_HigherDimSparseRulers_9NQRY9

set_option maxRecDepth 200000
set_option maxHeartbeats 800000
open HigherDimSparseRulers

theorem solution :
    massNum16 = 6203000 ∧ massDen16 = 2560000 ∧ D16 = 256000000 := by
  decide
