-- Prove2me | solution 1 for OlevskiiGram.realBlock_one_sub_quadraticForm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:04:13.973127+00:00
-- url     : https://prove2.me/submissions/0f628fa5-f92c-43b1-9af2-834f2aad0632

import Definitions.hex_1a.hex_02.Def_Lean_Code_RealConvex
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Definitions.hex_df.hex_83.Def_Lean_Code_ComplexReduction
section
noncomputable section
open scoped BigOperators ComplexConjugate ComplexOrder
namespace OlevskiiGram
private lemma complexRe_ite_one_zero (p : Prop) [Decidable p] :
    Complex.re (if p then (1 : ℂ) else 0) = (if p then (1 : ℝ) else 0) := by
  by_cases hp : p <;> simp [hp]
private lemma complexIm_ite_one_zero (p : Prop) [Decidable p] :
    Complex.im (if p then (1 : ℂ) else 0) = 0 := by
  by_cases hp : p <;> simp [hp]
end OlevskiiGram
end
end

set_option autoImplicit true
noncomputable section
open scoped BigOperators ComplexConjugate ComplexOrder
open OlevskiiGram
namespace OlevskiiGram
theorem _root_.solution
    {n : Type*} [Fintype n] [DecidableEq n]
    (G : Matrix n n ℂ) (x : Sum n n → ℝ) :
    realQuadraticForm (1 - realBlockMatrix (complexReMatrix G) (complexImMatrix G)) x =
      complexQuadraticFormRe (1 - G)
        (fun i : n => (x (Sum.inl i) : ℂ) + Complex.I * (x (Sum.inr i) : ℂ)) := by
  simp [realQuadraticForm, complexQuadraticFormRe, realBlockMatrix,
    complexReMatrix, complexImMatrix, Matrix.one_apply, Finset.sum_add_distrib,
    add_comm, sub_eq_add_neg, complexRe_ite_one_zero, complexIm_ite_one_zero]
end OlevskiiGram
