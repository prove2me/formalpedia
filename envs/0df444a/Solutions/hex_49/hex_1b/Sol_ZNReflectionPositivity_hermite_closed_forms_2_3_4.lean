-- Prove2me | solution 1 for ZNReflectionPositivity.hermite_closed_forms_2_3_4
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T02:25:03.277388+00:00
-- url     : https://prove2.me/submissions/e2a9e12f-3c5b-4f0b-92fd-83e4d0e4c993

import Definitions.hex_01.hex_2b.Def_ZNReflectionPositivity_87VTQH

open ZNReflectionPositivity

theorem solution (x : Int) :
    hermiteHe 2 x = x ^ 2 - 1 ∧
    hermiteHe 3 x = x ^ 3 - 3 * x ∧
    hermiteHe 4 x = x ^ 4 - 6 * x ^ 2 + 3 := by
  refine ⟨?_, ?_, ?_⟩ <;> (simp [hermiteHe]; grind)
