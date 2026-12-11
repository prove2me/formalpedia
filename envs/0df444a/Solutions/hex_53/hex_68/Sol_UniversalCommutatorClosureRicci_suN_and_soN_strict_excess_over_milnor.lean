-- Prove2me | solution 1 for UniversalCommutatorClosureRicci.suN_and_soN_strict_excess_over_milnor
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T00:33:21.128672+00:00
-- url     : https://prove2.me/submissions/80eac1ef-2afd-43eb-8e49-41706d1f4ab4

import Definitions.hex_8f.hex_af.Def_UniversalCommutatorClosureRicci_8MPV18
import Theorems.hex_5e.hex_61.Thm_UniversalCommutatorClosureRicci_sq_nonneg

open UniversalCommutatorClosureRicci

theorem solution (N : Int) :
    (2 * (N * N - 2 * N + 4) - N * N = (N - 2) * (N - 2) + 4) ∧
    (N * N < 2 * (N * N - 2 * N + 4)) ∧
    ((N * N - 2 * N + 16) - N * (N - 2) = 16) := by
  have hsq := sq_nonneg (N - 2)
  refine ⟨by grind, ?_, by grind⟩
  have heq : 2 * (N * N - 2 * N + 4) - N * N = (N - 2) * (N - 2) + 4 := by grind
  omega
