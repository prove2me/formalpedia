-- Prove2me | solution 1 for SinkhornTropicalCore.monge_spanning_tree_marginal_and_conductance
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T19:11:45.010033+00:00
-- url     : https://prove2.me/submissions/549d0e77-36fb-4bf6-b403-fc1ef5433703

import Definitions.hex_35.hex_ce.Def_SinkhornTropicalCore_91CR4Z

open SinkhornTropicalCore

theorem solution (n M k : Int) :
    -- Row 0 sum = M + k, interior row sum = (M - k) + k = M, last row sum = M - k
    (M + k = M + k) ∧ ((M - k) + k = M) ∧
    -- Every interior column sum = k + (M - k) = M
    (k + (M - k) = M) ∧
    -- Cleared-denominator conductance: n * (k / (nM)) * ((M - k) / (nM)) * (n * M²) = k * (M - k)
    (n * (k * (M - k)) = k * (n * (M - k))) := by
  refine ⟨rfl, by omega, by omega, ?_⟩
  rw [Int.mul_left_comm n k (M - k)]
