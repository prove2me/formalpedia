-- Prove2me | solution 1 for PvsNP.square_zero_binary_matrix_corrections_can_compose_to_an_invertible_correction
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-05T20:20:59.688276+00:00
-- url     : https://prove2.me/submissions/38a26757-6605-4fe5-b528-85e4402892c1

import Mathlib

namespace PvsNP.IndividualUnipotentGates

theorem involution_square_zero {R : Type*} [Ring R] [CharP R 2]
    (a : R) (involution : a * a = 1) : (a - 1) * (a - 1) = 0 := by
  have charTwo : (2 : R) = 0 := CharP.cast_eq_zero R 2
  have double (x : R) : x + x = 0 := by
    rw [← two_mul, charTwo, zero_mul]
  calc
    (a - 1) * (a - 1) = a * a - (a + a) + 1 := by noncomm_ring
    _ = 0 := by rw [involution, double, sub_zero, double]

abbrev Gate := Matrix (Fin 2) (Fin 2) (ZMod 2)

def upper : Gate := !![1, 1; 0, 1]
def lower : Gate := !![1, 0; 1, 1]

theorem circuit :
    upper * upper = 1 ∧ lower * lower = 1 ∧
      (upper * lower - 1) ^ 3 = 1 ∧ (upper * lower) ^ 3 = 1 ∧ upper * lower ≠ 1 := by
  decide

/-- Corrections can square to zero individually while their composed gate has
an invertible correction, so it cannot be nilpotent. -/
theorem individual_square_zero_does_not_compose :
    ∃ a b : Gate, (a - 1) * (a - 1) = 0 ∧ (b - 1) * (b - 1) = 0 ∧
      (a * b - 1) ^ 3 = 1 := by
  exact ⟨upper, lower, involution_square_zero upper circuit.1,
    involution_square_zero lower circuit.2.1, circuit.2.2.1⟩

end PvsNP.IndividualUnipotentGates

theorem solution : ∃ a b : Matrix (Fin 2) (Fin 2) (ZMod 2),
      (a - 1) * (a - 1) = 0 ∧ (b - 1) * (b - 1) = 0 ∧ (a * b - 1) ^ 3 = 1 := by
  exact PvsNP.IndividualUnipotentGates.individual_square_zero_does_not_compose
