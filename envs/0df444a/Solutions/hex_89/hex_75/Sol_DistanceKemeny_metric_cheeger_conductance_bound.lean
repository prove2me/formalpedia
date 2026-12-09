-- Prove2me | solution 1 for DistanceKemeny.metric_cheeger_conductance_bound
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T03:10:45.224138+00:00
-- url     : https://prove2.me/submissions/e5ba4844-b369-494e-887c-9770fa1261dc

import Definitions.hex_1f.hex_35.Def_DistanceKemenyConstantCore_8HWTCX

open DistanceKemeny
theorem solution (a b I E : Int)
    (_ha : 1 ≤ a) (hab : a ≤ b) (hE : 0 < E)
    (htri : b * I ≤ 2 * (a - 1) * E) :
    b * (I + E) ≤ (3 * b - 2) * E ∧ b * (I + E) < 3 * b * E := by
  have h1 : (a - 1) * E ≤ (b - 1) * E := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
  constructor
  · grind
  · grind
#print axioms solution
