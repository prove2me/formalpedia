-- Prove2me | solution 1 for StabilizerChromaticChasm.complex_flat_steeper_than_real
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T08:51:07.010853+00:00
-- url     : https://prove2.me/submissions/e14fb328-1ec9-4928-abfd-8a129afb10c6

import Definitions.hex_a5.hex_3a.Def_StabilizerChromaticChasm_9W7RZK

open StabilizerChromaticChasm

theorem solution :
    (16 ^ 3 * 9 ^ 4 : Nat) < 16 ^ 4 * 9 ^ 3 := by
  decide
