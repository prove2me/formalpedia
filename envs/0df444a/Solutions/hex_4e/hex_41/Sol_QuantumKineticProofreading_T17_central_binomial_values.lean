-- Prove2me | solution 1 for QuantumKineticProofreading.T17_central_binomial_values
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T08:40:06.139542+00:00
-- url     : https://prove2.me/submissions/9ebe1a23-d11b-42cb-b0da-e4aa29883bfa

import Definitions.hex_0e.hex_4a.Def_QuantumKineticProofreading_9X98SA

open QuantumKineticProofreading

theorem solution :
    centralBinom 0 = 1 ∧ centralBinom 1 = 2 ∧ centralBinom 2 = 6 ∧
    centralBinom 3 = 20 ∧ centralBinom 4 = 70 ∧ centralBinom 5 = 252 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
