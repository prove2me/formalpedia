-- Prove2me | solution 1 for PathJoinMonoid.T16_nilpotent_cells_and_ex51_count
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T15:30:33.960809+00:00
-- url     : https://prove2.me/submissions/9aff126b-cba7-40e1-837a-2ced00003a6d

import Definitions.hex_96.hex_d3.Def_PathJoinMonoidCert_8Z6TNR

open PathJoinMonoid

theorem solution :
    mul ⟨0, 1, 0, 0⟩ ⟨0, 1, 0, 0⟩ = ⟨0, 0, 0, 0⟩ ∧
    mul ⟨0, 0, 1, 0⟩ ⟨0, 0, 1, 0⟩ = ⟨0, 0, 0, 0⟩ ∧
    mul ⟨0, 0, -1, 0⟩ ⟨0, 0, 1, 0⟩ = ⟨0, 0, 0, 0⟩ ∧
    2 * 2025 = 4050 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> first | rfl | decide
