-- Prove2me | solution 1 for SphericalTomaszewskiAll24.sum_list_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T09:46:07.108263+00:00
-- url     : https://prove2.me/submissions/90f89e3b-2c01-4c02-9d7c-35a2deca63f8

import Mathlib
import Definitions.hex_cc.hex_d6.Def_SphericalTomaszewskiAll24_8BN9RJ
open SphericalTomaszewskiAll24
theorem solution : ∀ (xs : List Int), (∀ x ∈ xs, 0 ≤ x) → 0 ≤ xs.sum := by
  intro xs h
  exact List.sum_nonneg h
