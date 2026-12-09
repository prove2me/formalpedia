-- Prove2me | solution 1 for Projective2DesignKyFan.isotropic_tensor_norms
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T16:29:28.399742+00:00
-- url     : https://prove2.me/submissions/4db246a7-5657-4c2f-ba33-3cedd9c21405

import Definitions.hex_8c.hex_4e.Def_Projective2DesignKyFanCore_96ZRHP

open Projective2DesignKyFan

theorem solution (k : Int) :
    (k * k + k * k + k * k + 2 * k + 2 * k + 2 * k = 3 * k * (k + 2)) ∧
    (k * k + k * k + 2 * k = 2 * k * (k + 1)) ∧
    (4 * (4 * (k * k)) + 4 * (k * k) + 4 * (k * k) + 4 * (2 * k) + 4 * (2 * k) + 2 * (-(2 * k))
      = 12 * k * (2 * k + 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · have h1 := Int.mul_add (3 * k) k 2
    have h2 : 3 * k * k = 3 * (k * k) := Int.mul_assoc 3 k k
    omega
  · have h1 := Int.mul_add (2 * k) k 1
    have h2 : 2 * k * k = 2 * (k * k) := Int.mul_assoc 2 k k
    omega
  · have h1 := Int.mul_add (12 * k) (2 * k) 1
    have h2 : 12 * k * (2 * k) = 24 * (k * k) := by
      rw [Int.mul_assoc 12 k (2 * k), Int.mul_left_comm k 2 k, ← Int.mul_assoc 12 2 (k * k)]
      omega
    omega
