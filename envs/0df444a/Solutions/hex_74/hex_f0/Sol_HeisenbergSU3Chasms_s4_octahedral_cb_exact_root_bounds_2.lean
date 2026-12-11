-- Prove2me | solution 2 for HeisenbergSU3Chasms.s4_octahedral_cb_exact_root_bounds
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:09:23.419409+00:00
-- url     : https://prove2.me/submissions/bd9bf2a4-d5bf-49b3-965b-eb1e6ff688d1

import Definitions.hex_5c.hex_b4.Def_HeisenbergSU3Chasms_96MVZ6
import Theorems.hex_29.hex_18.Thm_HeisenbergSU3Chasms_rat_sq_nonneg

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
  refine ⟨by grind, by grind, ?_, by grind, by grind, by grind⟩
  intro x hx
  have hsq : 0 ≤ (x - 1 / 4) * (x - 1 / 4) := rat_sq_nonneg (x - 1 / 4)
  refine ⟨by grind, ?_, ?_⟩
  · have h3 : 2 * x * x - 17 * x + 18 = 2 * ((x - 1 / 4) * (x - 1 / 4)) + 16 * (1 / 4 - x) + 111 / 8 := by grind
    grind
  · have h4 : 6 * x * x - 42 * x + 54 = 6 * ((x - 1 / 4) * (x - 1 / 4)) + 39 * (1 / 4 - x) + 351 / 8 := by grind
    grind
