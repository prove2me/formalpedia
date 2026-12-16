-- Prove2me | solution 1 for QACTC0.claim_28
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-16T04:40:02.696302+00:00
-- url     : https://prove2.me/submissions/4904430d-69d7-4a7f-a229-d0a457f6f696
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_39.hex_fc.Def_QACTC0_QACProb
import Definitions.hex_67.hex_ed.Def_QACTC0_WStates
import Theorems.hex_b2.hex_ac.Thm_QACTC0Aux_claim28_circuit
import Theorems.hex_35.hex_c0.Thm_QACTC0Aux_bernoulli_block_bound

set_option autoImplicit false
open GeoQAC GeoQAC.Supplement QACTC0 Matrix
open DHRUniq (IsUnitVec)

/-- Structural decomposition of `QACTC0.claim_28` into its circuit half and
its already-proved numerical half. -/
theorem solution :
    (∃ D K : ℕ, ∀ n m : ℕ, 1 ≤ n → 1 ≤ m →
      ∃ (a : ℕ) (C : QACCircuit ((Fin n ⊕ (Fin m × Fin n)) ⊕ Fin a) D)
        (out : (Fin n ⊕ (Fin m × Fin n)) ⊕ Fin a),
        a ≤ K * ((n + 1) * m) ^ K ∧ ∀ x : Fin n → Bool,
          (2 * hammingWeight x = n →
            probOut C.matrix out (padZeros (phiState n m x)) true = 1) ∧
          (2 * hammingWeight x ≠ n →
            1 - (1 - 1 / (n : ℝ) ^ 2) ^ m ≤
              probOut C.matrix out (padZeros (phiState n m x)) false)) ∧
    (∀ n m : ℕ, 1 ≤ n → m ≤ n ^ 2 →
      (m : ℝ) / (2 * (n : ℝ) ^ 2) ≤ 1 - (1 - 1 / (n : ℝ) ^ 2) ^ m ∧
        1 - (1 - 1 / (n : ℝ) ^ 2) ^ m ≤ (m : ℝ) / (n : ℝ) ^ 2) := by
  exact ⟨QACTC0Aux.claim28_circuit, QACTC0Aux.bernoulli_block_bound⟩
