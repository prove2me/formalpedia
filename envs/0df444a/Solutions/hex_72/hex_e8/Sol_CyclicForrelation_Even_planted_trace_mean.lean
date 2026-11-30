-- Prove2me | solution 1 for CyclicForrelation.Even.planted_trace_mean
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T16:15:44.422735+00:00
-- url     : https://prove2.me/submissions/b5d763e4-dd9c-4036-b59b-850e0c296800

import Theorems.hex_27.hex_f3.Thm_CyclicForrelation_Even_planted_operator_identity
import Theorems.hex_10.hex_2c.Thm_CyclicForrelation_Even_hadamard_mul_self
import Definitions.hex_2c.hex_9e.Def_CyclicForrelation_Even_multiShift

open CyclicForrelation.Even

theorem solution (n m : ℕ) (hm : 2 ≤ m) (t : Fin (m - 1) → Cube n)
    (A : Fin (m - 1) → Cube n → Bool) (B : Cube n → Bool) :
    cyclicTrace (plantedTuple t A B) = (∑ y, signValue (B y)) / (cubeSize n : ℝ) := by
  unfold cyclicTrace
  rw [planted_operator_identity n m hm t A B]
  congr 1
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hadamard_mul_self, Matrix.one_mul]
  simp [phaseOracle, Matrix.trace_diagonal]
