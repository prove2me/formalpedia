-- Prove2me | solution 1 for Conway99Terwilliger.involution_f1_spectral_unique
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:23:44.350602+00:00
-- url     : https://prove2.me/submissions/90a1eaa6-f617-4e6c-ac3d-f35310d3a0b8

import Definitions.hex_d6.hex_57.Def_Conway99Terwilliger_93MBNW

open Conway99Terwilliger

theorem solution :
    invSpecTwoEFlipList 1 = [98, 84, 70, 56, 42, 28, 14, 0] ∧
    2 * 1 * invP1 1 0 = 14 ∧
    (99 - 1 : Nat) / 2 = 49 ∧
    2 * (4 * 22 - 3 * 27 : Int) = 14 := by decide
