-- Prove2me | solution 2 for WignerMomentMagic.T20_noisy_strange_half_exact_separation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:46:01.304737+00:00
-- url     : https://prove2.me/submissions/1e0ecadd-abbb-41cb-b902-a40aa36bfa32

import Definitions.hex_88.hex_46.Def_WignerMomentMagicCert_8DTR6V

open WignerMomentMagic

theorem solution :
    sumRaw rho1_half = 36 ∧
    sumNeg rho1_half = 4 ∧
    sumPow 2 rho1_half * sumPow 2 rho1_half > sumPow 1 rho1_half * sumPow 3 rho1_half ∧
    sumPow 4 rho1_half * sumPow 4 rho1_half < sumPow 2 rho1_half * sumPow 6 rho1_half := by
  decide
