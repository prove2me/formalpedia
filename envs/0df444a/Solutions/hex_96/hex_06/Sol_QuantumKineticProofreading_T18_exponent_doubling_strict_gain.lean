-- Prove2me | solution 1 for QuantumKineticProofreading.T18_exponent_doubling_strict_gain
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T08:40:17.496638+00:00
-- url     : https://prove2.me/submissions/546a2a23-a9ee-44b0-ae82-1ab8d4663f66

import Definitions.hex_0e.hex_4a.Def_QuantumKineticProofreading_9X98SA

open QuantumKineticProofreading

theorem solution (N : Nat) (hN : 1 ≤ N) :
    N + 1 < 2 * N + 1 ∧ (2 * N + 1) - (N + 1) = N := by
  exact ⟨by omega, by omega⟩
