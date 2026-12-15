-- Prove2me | solution 1 for MayersUSQC.formula_12
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-15T05:21:21.037375+00:00
-- url     : https://prove2.me/submissions/4f2a2192-80e2-4e93-abc8-ba61417c10b3

import Theorems.hex_f2.hex_83.Thm_MayersUSQC_proposition_3
import Mathlib
import Definitions.hex_b4.hex_be.Def_MayersUSQC_GeneralModel

open scoped Kronecker

open MayersUSQC

theorem solution {Ch Qh Q C dQ : Type*} [Fintype Ch] [Fintype Qh] [Fintype dQ]
    [DecidableEq dQ] [DecidableEq Q] [DecidableEq C] [DecidableEq Ch]
    (M : GeneralModel Ch Qh Q C dQ) (E' : C → Q → Matrix dQ dQ ℂ) (hC2 : M.IsC2 E')
    (c : C) (q : Q) (Pi1 Pi2 : Matrix dQ dQ ℂ) :
    Matrix.trace (M.povmExt c q * ((1 : Matrix Ch Ch ℂ) ⊗ₖ Pi1) * M.rhoExt *
        ((1 : Matrix Ch Ch ℂ) ⊗ₖ Pi2)) =
      Matrix.trace ((M.projCQ c q ⊗ₖ E' c q) * ((1 : Matrix Ch Ch ℂ) ⊗ₖ Pi1) * M.rhoExt *
        ((1 : Matrix Ch Ch ℂ) ⊗ₖ Pi2)) ∧
    (0 < M.pcq c q →
      Matrix.trace ((M.projCQ c q ⊗ₖ E' c q) * ((1 : Matrix Ch Ch ℂ) ⊗ₖ Pi1) * M.rhoExt *
          ((1 : Matrix Ch Ch ℂ) ⊗ₖ Pi2)) =
        (M.pcq c q : ℂ) * Matrix.trace (E' c q * Pi1 * M.rhoCQ c q * Pi2)) := by
  constructor
  · rw [proposition_3 M E' hC2 c q]
  intro hp
  have htr (t : Ch) :
      Matrix.trace (M.projCQ c q * GeneralModel.projC t) =
        if M.cv t q = c then (1 : ℂ) else 0 := by
    unfold GeneralModel.projCQ GeneralModel.projC
    rw [Matrix.trace_mul_single, Matrix.sum_apply]
    simp [Matrix.single_apply]
  have hn : (M.pcq c q : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  unfold GeneralModel.rhoExt GeneralModel.rhoCQ
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
    mul_inv_cancel_left₀ hn]
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.trace_smul, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one, Matrix.trace_kronecker, htr]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro t _
  by_cases ht : M.cv t q = c <;> simp [ht]
