-- Prove2me | solution 2 for CernyMarkovCore.deterministic_reset_threshold_identity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T23:40:13.784049+00:00
-- url     : https://prove2.me/submissions/308496b8-3280-459a-a7cc-ee3c6ed27613

import Mathlib.Tactic
import Definitions.hex_60.hex_d5.Def_CernyMarkovCore_93YRKE

open CernyMarkovCore

theorem solution (n d : Int) :
    1 + (n - 2) * (n - d) = (n - 1) * (n - 1) - d * (n - 2)
    ∧ (n - 1) * (n - 1) - (n - 2) * (n - 2) = 2 * n - 3 := by
  constructor <;> ring
