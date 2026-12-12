-- Prove2me | solution 2 for Airr_86VV0F.OV97.equicorr_perm_exact_certs
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:48:05.517678+00:00
-- url     : https://prove2.me/submissions/11456b70-6ed9-4a9a-a037-dd25e9bc87b4

import Definitions.hex_29.hex_3a.Def_OV97HermiteBiehlerPluckerAsymptotics_86VV0F

open Airr_86VV0F.OV97 Airr_86VV0F.OV97.GInt Airr_86VV0F OV97 GInt

theorem solution :
    (2 * scaledI 3 1 * 3 = 4 * 3 ^ 1) ∧
    (3 * scaledI 4 2 * 8 = 15 * 4 ^ 2) ∧
    (4 * scaledI 5 3 * 125 = 296 * 5 ^ 3) ∧
    (5 * scaledI 6 4 * 54 = 155 * 6 ^ 4) ∧
    (6 * scaledI 7 5 * 16807 = 56652 * 7 ^ 5) := by
  decide
