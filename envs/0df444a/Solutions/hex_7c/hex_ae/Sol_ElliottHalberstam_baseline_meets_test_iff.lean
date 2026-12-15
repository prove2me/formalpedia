-- Prove2me | solution 1 for ElliottHalberstam.baseline_meets_test_iff
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:25:08.535079+00:00
-- url     : https://prove2.me/submissions/a261635e-010d-4ec5-b07e-c382cd707a73

import Mathlib
import Definitions.hex_f1.hex_a6.Def_EH_Level05005

open Finset
open scoped Classical
open ElliottHalberstam
theorem solution (σ θ : ℝ) :
    4 - 3 * σ < 4 - 3 * θ ↔ θ < σ := by constructor <;> intro h <;> linarith
