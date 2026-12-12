-- Prove2me | solution 2 for Airr_86VV0F.OV97.equicorr_perm_upper_small
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:47:21.132636+00:00
-- url     : https://prove2.me/submissions/11041488-003f-4dd8-9b2b-144a35d9940b

import Definitions.hex_29.hex_3a.Def_OV97HermiteBiehlerPluckerAsymptotics_86VV0F

open Airr_86VV0F.OV97 Airr_86VV0F.OV97.GInt Airr_86VV0F OV97 GInt

theorem solution :
    (8 * 2 * scaledI 3 1 < (4 * 3 - 1) * 3 ^ 1) ∧
    (8 * 3 * scaledI 4 2 = (4 * 4 - 1) * 4 ^ 2) ∧
    (8 * 4 * scaledI 5 3 < (4 * 5 - 1) * 5 ^ 3) ∧
    (8 * 5 * scaledI 6 4 < (4 * 6 - 1) * 6 ^ 4) ∧
    (8 * 6 * scaledI 7 5 < (4 * 7 - 1) * 7 ^ 5) ∧
    (8 * 7 * scaledI 8 6 < (4 * 8 - 1) * 8 ^ 6) ∧
    (8 * 8 * scaledI 9 7 < (4 * 9 - 1) * 9 ^ 7) ∧
    (8 * 9 * scaledI 10 8 < (4 * 10 - 1) * 10 ^ 8) := by
  decide
