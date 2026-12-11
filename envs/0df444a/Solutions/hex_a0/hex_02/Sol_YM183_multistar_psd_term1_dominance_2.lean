-- Prove2me | solution 2 for YM183.multistar_psd_term1_dominance
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T02:44:19.28219+00:00
-- url     : https://prove2.me/submissions/62b3718d-643a-43e4-a741-e8e9ae2fbdd3

import Mathlib.Tactic

theorem solution
    (D x y mu1 mu11 : Nat)
    (h1 : mu1 ≤ D)
    (h11 : mu11 ≤ D) :
    (D * (x * x + 2 * (y * y)) + 4 * mu1 * (x * y) + 2 * mu11 * (y * y) ≤ D * ((x + 2 * y) * (x + 2 * y))) ∧
    (D * (2 * (y * y)) + 2 * mu11 * (y * y) ≤ D * ((2 * y) * (2 * y))) ∧
    (D * (x * x + y * y) + 2 * mu1 * (x * y) ≤ D * ((x + y) * (x + y))) := by
  have a : mu1 * (x * y) ≤ D * (x * y) := Nat.mul_le_mul_right _ h1
  have b : mu11 * (y * y) ≤ D * (y * y) := Nat.mul_le_mul_right _ h11
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith [a, b]
