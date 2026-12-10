-- Prove2me | solution 1 for BiasedGraphLorentzianWall.canonical_wall_exact_values
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T02:00:07.564758+00:00
-- url     : https://prove2.me/submissions/eb56e23f-2820-427f-bfa7-9e323ff7f4f1

theorem solution (a d : Int) :
    (a * (2 - 1) - 2 * 2 * d = a - 4 * d) ∧
    (a * (3 - 1) - 2 * 3 * d = 2 * (a - 3 * d)) ∧
    (a * (4 - 1) - 2 * 4 * d = 3 * a - 8 * d) ∧
    (a * (5 - 1) - 2 * 5 * d = 2 * (2 * a - 5 * d)) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
