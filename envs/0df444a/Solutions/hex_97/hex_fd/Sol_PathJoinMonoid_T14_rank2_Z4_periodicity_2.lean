-- Prove2me | solution 2 for PathJoinMonoid.T14_rank2_Z4_periodicity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:31:43.489737+00:00
-- url     : https://prove2.me/submissions/382d4ae9-0eb4-4b5b-80fe-750aa35592d0

import Definitions.hex_96.hex_d3.Def_PathJoinMonoidCert_8Z6TNR
import Theorems.hex_be.hex_10.Thm_PathJoinMonoid_T01_mat_mul_assoc
import Theorems.hex_94.hex_2e.Thm_PathJoinMonoid_T02_mat_mul_identity

open PathJoinMonoid

theorem solution (k : Nat) :
    mpow ⟨0, -1, 1, 0⟩ (k + 4) = mpow ⟨0, -1, 1, 0⟩ k := by
  have h4 : mul ⟨0, -1, 1, 0⟩ (mul ⟨0, -1, 1, 0⟩ (mul ⟨0, -1, 1, 0⟩ ⟨0, -1, 1, 0⟩)) = ⟨1, 0, 0, 1⟩ := rfl
  simp only [mpow]
  rw [T01_mat_mul_assoc, T01_mat_mul_assoc, T01_mat_mul_assoc, h4]
  exact (T02_mat_mul_identity _).2
