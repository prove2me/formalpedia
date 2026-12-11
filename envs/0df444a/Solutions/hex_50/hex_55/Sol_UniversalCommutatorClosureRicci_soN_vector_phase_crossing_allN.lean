-- Prove2me | solution 1 for UniversalCommutatorClosureRicci.soN_vector_phase_crossing_allN
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T00:32:48.089026+00:00
-- url     : https://prove2.me/submissions/15cc0070-89bc-42ac-b8ab-1048720e8a95

import Definitions.hex_8f.hex_af.Def_UniversalCommutatorClosureRicci_8MPV18

open UniversalCommutatorClosureRicci

theorem solution (N : Int) (hN : 5 ≤ N) :
    -- N = 3: 1/4 = 1/4 < 19/12
    ((5 * 3 - 14) * (3 - 2) = 5 * 3 * 3 - 12 * 3 - 8) ∧
    ((5 * 3 - 14) * 3 < 3 * 3 - 2 * 3 + 16) ∧
    -- N = 4: 3/2 = 3/2 < 3
    (4 * 4 - 2 * 4 + 16 = 4 * (5 * 4 - 14)) ∧
    ((5 * 4 - 14) * (4 - 2) < 5 * 4 * 4 - 12 * 4 - 8) ∧
    -- All N >= 5: V_1 < Anti3 < Hook
    (N * N - 2 * N + 16 < N * (5 * N - 14)) ∧
    ((5 * N - 14) * (N - 2) < 5 * N * N - 12 * N - 8) := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_⟩
  · have hdiff : N * (5 * N - 14) - (N * N - 2 * N + 16) = 4 * ((N - 4) * (N + 1)) := by grind
    have hpos : 0 < (N - 4) * (N + 1) := Int.mul_pos (by omega) (by omega)
    omega
  · have hdiff : (5 * N * N - 12 * N - 8) - (5 * N - 14) * (N - 2) = 12 * (N - 3) := by grind
    omega
