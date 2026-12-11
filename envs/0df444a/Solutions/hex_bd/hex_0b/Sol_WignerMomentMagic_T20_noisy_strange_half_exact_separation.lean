-- Prove2me | solution 1 for WignerMomentMagic.T20_noisy_strange_half_exact_separation
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-12-11T17:17:30.67319+00:00
-- url     : https://prove2.me/submissions/1fb2cdab-ce4c-4ab9-8435-b5cba7bd7fa1

import Definitions.hex_88.hex_46.Def_WignerMomentMagicCert_8DTR6V
import Mathlib.Tactic

open WignerMomentMagic


theorem solution :
    sumRaw rho1_half = 36 ∧
    sumNeg rho1_half = 4 ∧
    sumPow 2 rho1_half * sumPow 2 rho1_half > sumPow 1 rho1_half * sumPow 3 rho1_half ∧
    sumPow 4 rho1_half * sumPow 4 rho1_half < sumPow 2 rho1_half * sumPow 6 rho1_half := by decide
