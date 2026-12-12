-- Prove2me | solution 1 for C89cBilinearRefinement.n2Parity_eq_xorFirsts_of_allEqual
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T05:23:04.487153+00:00
-- url     : https://prove2.me/submissions/ee909782-3328-47c0-9710-f2693e3a5596

import Definitions.hex_96.hex_f9.Def_C89cBilinearRefinement_9YM9BG

open C89cBilinearRefinement

theorem solution :
    ∀ ps : List (Bool × Bool), allEqual ps = true → n2Parity ps = xorFirsts ps := by
  intro ps
  induction ps with
  | nil => intro _; rfl
  | cons p r ih =>
    obtain ⟨a, b⟩ := p
    intro h
    simp only [allEqual, Bool.and_eq_true, beq_iff_eq] at h
    simp only [n2Parity, xorFirsts, ih h.2, h.1]
    cases b <;> cases xorFirsts r <;> rfl
