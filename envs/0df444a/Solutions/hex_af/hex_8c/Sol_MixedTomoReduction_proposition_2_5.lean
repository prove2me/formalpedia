-- Prove2me | solution 1 for MixedTomoReduction.proposition_2_5
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T17:41:03.784483+00:00
-- url     : https://prove2.me/submissions/184e7468-94a6-4324-ad3d-4fc56ba8a0ae

import Mathlib
import Definitions.hex_a6.hex_cd.Def_MixedTomoReduction_Tensor

open Matrix MeasureTheory MixedCloning.Optimal
open scoped Matrix ComplexConjugate ComplexOrder

noncomputable section
namespace MixedTomoReduction
open Matrix MeasureTheory MixedCloning.Optimal

lemma mul_permMatrix {a : Type} [Fintype a] (n : ℕ) (p : Equiv.Perm (Fin n)) (X : Op (Word a n))
    (i j : Word a n) : (X * permMatrix (a := a) n p) i j = X i (j ∘ p.symm) := by
  classical
  rw [Matrix.mul_apply]
  simp only [permMatrix, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  simp

end MixedTomoReduction

open MixedTomoReduction Matrix MeasureTheory MixedCloning.Optimal

theorem solution (d r : ℕ) (M : Op (Fin d × Fin r)) :
    partialTrace 2 (tensor2 M 1 * swapOp (Fin d × Fin r)) = tensor2 (traceB1 M) 1 * swapOp (Fin d) := by
  ext i j
  simp only [partialTrace, swapOp, mul_permMatrix]
  simp only [tensor2, traceB1, Function.comp_apply, Equiv.symm_swap, Equiv.swap_apply_left,
    Equiv.swap_apply_right, Matrix.one_apply, Prod.mk.injEq]
  by_cases h : i 1 = j 0
  · simp only [h, true_and]
    rw [← (piFinTwoEquiv fun _ => Fin r).symm.sum_comp, Fintype.sum_prod_type]
    simp only [piFinTwoEquiv_symm_apply, mul_ite, mul_one, mul_zero]
    simp
  · simp [h]
