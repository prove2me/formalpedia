-- Prove2me | solution 2 for PathJoinMonoid.T16_nilpotent_cells_and_ex51_count
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:32:16.65985+00:00
-- url     : https://prove2.me/submissions/390c98e2-1221-43c8-8b22-ed6845f0a2cd

import Definitions.hex_96.hex_d3.Def_PathJoinMonoidCert_8Z6TNR

open PathJoinMonoid

theorem solution :
    mul ⟨0, 1, 0, 0⟩ ⟨0, 1, 0, 0⟩ = ⟨0, 0, 0, 0⟩ ∧
    mul ⟨0, 0, 1, 0⟩ ⟨0, 0, 1, 0⟩ = ⟨0, 0, 0, 0⟩ ∧
    mul ⟨0, 0, -1, 0⟩ ⟨0, 0, 1, 0⟩ = ⟨0, 0, 0, 0⟩ ∧
    2 * 2025 = 4050 := by
  decide
