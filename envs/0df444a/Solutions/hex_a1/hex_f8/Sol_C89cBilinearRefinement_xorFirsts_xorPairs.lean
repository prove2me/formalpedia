-- Prove2me | solution 1 for C89cBilinearRefinement.xorFirsts_xorPairs
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T05:23:09.236118+00:00
-- url     : https://prove2.me/submissions/e90765ef-f6a2-4b23-b38e-f65d6c325736

import Definitions.hex_96.hex_f9.Def_C89cBilinearRefinement_9YM9BG

open C89cBilinearRefinement

theorem solution :
    ∀ (ps1 ps2 : List (Bool × Bool)),
      ps1.length = ps2.length →
      xorFirsts (xorPairs ps1 ps2) = xor (xorFirsts ps1) (xorFirsts ps2) := by
  intro ps1
  induction ps1 with
  | nil =>
    intro ps2 h
    cases ps2 with
    | nil => simp [xorFirsts, xorPairs]
    | cons _ _ => simp at h
  | cons p r ih =>
    intro ps2 h
    cases ps2 with
    | nil => simp at h
    | cons q s =>
      obtain ⟨a1, b1⟩ := p
      obtain ⟨a2, b2⟩ := q
      have := ih s (by simpa using h)
      simp only [xorFirsts, xorPairs, this]
      cases a1 <;> cases a2 <;> cases xorFirsts r <;> cases xorFirsts s <;> rfl
