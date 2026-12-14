-- Prove2me | solution 1 for QCloneFan.eq_153
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T11:34:29.448905+00:00
-- url     : https://prove2.me/submissions/34c3a6ba-e11d-4b7f-8f5b-865bc58dc894

import Mathlib
import Definitions.hex_2e.hex_0e.Def_QCloneFan_Basic

noncomputable section

open QCloneFan Matrix MeasureTheory
open scoped ComplexConjugate Kronecker ComplexOrder

theorem solution (s : EuclideanSpace ℝ (Fin 3)) (hs : ‖s‖ = 1) (r : EuclideanSpace ℝ (Fin 3)) (η : ℝ) :
    (blochState r * blochState s).trace = (((1 + ∑ i, r i * s i) / 2 : ℝ) : ℂ) ∧
    (blochState (η • s) * blochState s).trace = (((1 + η) / 2 : ℝ) : ℂ) := by
  have overlap (v : EuclideanSpace ℝ (Fin 3)) :
      (blochState v * blochState s).trace = (((1 + ∑ i, v i * s i) / 2 : ℝ) : ℂ) := by
    simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three,
      blochState, pauliX, pauliY, pauliZ, Matrix.one_apply]
    linear_combination -((v 1 : ℂ) * (s 1 : ℂ) / 2) * Complex.I_sq
  refine ⟨overlap r, ?_⟩
  rw [overlap]
  simp [PiLp.smul_apply, smul_eq_mul, mul_assoc, ← sq, ← Finset.mul_sum,
    ← EuclideanSpace.real_norm_sq_eq, hs]
