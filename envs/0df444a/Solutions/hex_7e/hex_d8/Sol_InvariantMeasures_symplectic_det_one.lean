-- Prove2me | solution 1 for InvariantMeasures.symplectic_det_one
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-18T03:14:33.413111+00:00
-- url     : https://prove2.me/submissions/e7c9573d-e79a-48c8-a6dc-97c4eedaab35

import Mathlib
import Definitions.hex_68.hex_54.Def_InvariantMeasures_Defs

open InvariantMeasures Matrix

theorem form_eq_neg_J (n : ℕ) :
    symplecticForm n = -(Matrix.J (Fin n) ℝ) := by
  ext i j
  rcases i with a | a <;> rcases j with b | b <;>
    simp [symplecticForm, Matrix.J, Matrix.fromBlocks, Matrix.one_apply] <;>
    split_ifs <;> simp

theorem solution (n : ℕ) (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (hS : IsSymplectic n S) : S.det = 1 := by
  have h : Sᵀ * Matrix.J (Fin n) ℝ * S = Matrix.J (Fin n) ℝ := by
    have := hS
    unfold IsSymplectic at this
    rw [form_eq_neg_J] at this
    simpa [Matrix.mul_neg, Matrix.neg_mul] using this
  exact SymplecticGroup.det_eq_one (SymplecticGroup.mem_iff'.2 h)
