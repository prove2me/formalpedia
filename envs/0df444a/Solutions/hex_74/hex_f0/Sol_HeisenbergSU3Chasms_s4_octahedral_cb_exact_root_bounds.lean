-- Prove2me | solution 1 for HeisenbergSU3Chasms.s4_octahedral_cb_exact_root_bounds
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-11T09:06:56.916677+00:00
-- url     : https://prove2.me/submissions/7f835397-6ab1-4ea6-9b6d-9c9f75d8654b

import Definitions.hex_5c.hex_b4.Def_HeisenbergSU3Chasms_96MVZ6

open HeisenbergSU3Chasms
theorem solution :
    let f1 : Rat → Rat := fun x => 2 * x * x - 9 * x + 2
    let f2 : Rat → Rat := fun x => 2 * x - 1
    let f3 : Rat → Rat := fun x => 2 * x * x - 17 * x + 18
    let f4 : Rat → Rat := fun x => 2 * x * x * x - 21 * x * x + 54 * x - 32
    0 < f1 (23 / 100) ∧ f1 (1 / 4) < 0 ∧
    (∀ x : Rat, x ≤ 1 / 4 → f2 x < 0 ∧ 0 < f3 x ∧ 0 < 6 * x * x - 42 * x + 54) ∧
    f4 (1 / 4) < 0 ∧
    (23 / 100 : Rat) < 1 / 4 ∧ (1 / 4 : Rat) < 9 / 10 := by
  have sq : ∀ a : Rat, 0 ≤ a * a := by
    intro a
    rcases (Rat.le_total : (0:Rat) ≤ a ∨ a ≤ 0) with h | h
    · exact Rat.mul_nonneg h h
    · have h' : 0 ≤ -a := by grind
      have := Rat.mul_nonneg h' h'
      grind
  intro f1 f2 f3 f4
  refine ⟨by simp only [f1]; grind, by simp only [f1]; grind, ?_, by simp only [f4]; grind, by grind, by grind⟩
  intro x hx
  have := sq x
  simp only [f2, f3]
  refine ⟨by grind, by grind, by grind⟩
