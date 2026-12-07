-- Prove2me | solution 1 for LawsOfForm.iterant_matrices
-- status  : ACCEPTED   (prove)
-- author  : @FiniteUniverse
-- created : 2026-12-07T05:57:52.433797+00:00
-- url     : https://prove2.me/submissions/44ea17fe-6f63-4c44-be22-c31ee0b70219

import Definitions.hex_c9.hex_53.Def_LawsOfForm_Iterants
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

set_option autoImplicit false

open LawsOfForm

theorem solution {R : Type} [CommRing R] :
    (∀ P Q : (R × R) × (R × R),
      iterantMatrix (iterantMul P Q).1 (iterantMul P Q).2 = iterantMatrix P.1 P.2 * iterantMatrix Q.1 Q.2) ∧
    (∀ A B : R × R, (iterantMatrix A B).det = A.1 * A.2 - B.1 * B.2) ∧
    iterantMatrix (0 : R × R) (polarity R) = !![0, -1; 1, 0] ∧
    iterantMatrix (0 : R × R) (polarity R) * iterantMatrix (0 : R × R) (polarity R) = -1 := by
  refine ⟨fun P Q => ?_, fun A B => ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [iterantMatrix, iterantMul, delay, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  · simp [iterantMatrix, Matrix.det_fin_two_of]
  · simp [iterantMatrix, polarity]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [iterantMatrix, polarity, Matrix.mul_apply, Fin.sum_univ_two]

#print axioms solution
