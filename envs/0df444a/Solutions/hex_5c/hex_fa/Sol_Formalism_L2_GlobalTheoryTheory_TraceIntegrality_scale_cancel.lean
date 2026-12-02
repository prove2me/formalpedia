-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.scale_cancel
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:43:36.136299+00:00
-- url     : https://prove2.me/submissions/6e115f51-d5d6-4ed8-96d1-7f796d804a97

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_fc.hex_64.Def_Formalism_BranchSandwichDivisors_StatementW
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic
set_option autoImplicit false
noncomputable section
open MvPolynomial Formalism.GradedWeylDivisibility Formalism.MainNotions.flipTwoThree

theorem solution (n d T : ℕ) (hT : 0 < T) (x : MvPolynomial (Fin (n + 1) × Fin n) ℂ)
    (hx : ∀ m ∈ x.support, rowDeg m (Fin.last n) = d) :
    rowAct ℂ (scaleMat n T) (rowAct ℂ (Formalism.BranchingDeterminantCap.zScale n (1 / Real.sqrt T)) x) = x := by
  have hs : (Real.sqrt (T : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hT : (0 : ℝ) < T))
  have hdiag (u : Fin (n + 1) → ℂ) (a : Fin (n + 1) × Fin n) :
      rowAct ℂ (Matrix.diagonal u) (X a) = C (u a.1) * X a := by
    simp [rowAct, Matrix.diagonal_apply, apply_ite]
  have hC (u : Fin (n + 1) → ℂ) (c : ℂ) :
      rowAct ℂ (Matrix.diagonal u) (C c : MvPolynomial (Fin (n + 1) × Fin n) ℂ) = C c := by
    exact AlgHom.commutes _ _
  have heq : (rowAct ℂ (scaleMat n T) : MvPolynomial (Fin (n + 1) × Fin n) ℂ →ₐ[ℂ] _).comp
      (rowAct ℂ (Formalism.BranchingDeterminantCap.zScale n (1 / Real.sqrt T))) = AlgHom.id ℂ _ := by
    apply MvPolynomial.algHom_ext
    intro a
    change rowAct ℂ (scaleMat n T)
      (rowAct ℂ (Formalism.BranchingDeterminantCap.zScale n (1 / Real.sqrt T)) (X a)) = X a
    simp only [scaleMat, Formalism.BranchingDeterminantCap.zScale, hdiag, map_mul, hC]
    by_cases ha : a.1 = Fin.last n
    · simp [ha, hs, ← mul_assoc, ← map_mul]
    · simp [ha]
  exact AlgHom.congr_fun heq x

#check solution
#print axioms solution
