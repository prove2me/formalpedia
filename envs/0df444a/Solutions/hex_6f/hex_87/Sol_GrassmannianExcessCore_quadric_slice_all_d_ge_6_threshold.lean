-- Prove2me | solution 1 for GrassmannianExcessCore.quadric_slice_all_d_ge_6_threshold
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T01:33:07.712165+00:00
-- url     : https://prove2.me/submissions/8cc69227-a952-497d-9270-dca35f8a3f9a

import Definitions.hex_49.hex_8a.Def_GrassmannianExcessCore_82ARKK

open GrassmannianExcessCore

theorem solution (d : Int) :
    (1 ≤ d → twoDeltaQuadric d 1 < 0) ∧
    (0 ≤ d → twoDeltaQuadric d 2 < 0) ∧
    (twoDeltaQuadric d 3 = d * d - 3 * d - 16) ∧
    (1 ≤ d → d ≤ 5 → twoDeltaQuadric d 3 < 0) ∧
    (6 ≤ d → twoDeltaQuadric d 3 ≥ 2) := by
  have h1 : twoDeltaQuadric d 1 = -(d * (d + 1)) := by unfold twoDeltaQuadric; grind
  have h2 : twoDeltaQuadric d 2 = -2 * (d + 3) := by unfold twoDeltaQuadric; grind
  have h3 : twoDeltaQuadric d 3 = d * d - 3 * d - 16 := by unfold twoDeltaQuadric; grind
  have h3_shift : twoDeltaQuadric d 3 = (d - 6) * (d - 6) + 9 * (d - 6) + 2 := by
    unfold twoDeltaQuadric; grind
  refine ⟨?_, ?_, h3, ?_, ?_⟩
  · intro hd
    have hpos : 0 < d * (d + 1) := Int.mul_pos (by omega) (by omega)
    omega
  · intro hd; omega
  · intro hd1 hd5
    -- Check finite integer range 1 <= d <= 5 cleanly via case split
    have hcases : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl <;> (rw [h3]; decide)
  · intro hd6
    have hsq : 0 ≤ (d - 6) * (d - 6) := Int.mul_nonneg (by omega) (by omega)
    omega
