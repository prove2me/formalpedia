-- Prove2me | solution 1 for OlevskiiGram.realBlock_quadraticForm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:03:08.791829+00:00
-- url     : https://prove2.me/submissions/9e9ee94f-2a55-4f78-ac5a-39b1f613e449

import Definitions.hex_1a.hex_02.Def_Lean_Code_RealConvex
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Definitions.hex_df.hex_83.Def_Lean_Code_ComplexReduction

set_option autoImplicit true
noncomputable section
open scoped BigOperators ComplexConjugate ComplexOrder
open OlevskiiGram
namespace OlevskiiGram
theorem _root_.solution
    {n : Type*} [Fintype n]
    (G : Matrix n n ℂ) (x : Sum n n → ℝ) :
    realQuadraticForm (realBlockMatrix (complexReMatrix G) (complexImMatrix G)) x =
      complexQuadraticFormRe G
        (fun i : n => (x (Sum.inl i) : ℂ) + Complex.I * (x (Sum.inr i) : ℂ)) := by
  simp [realQuadraticForm, complexQuadraticFormRe, realBlockMatrix,
    complexReMatrix, complexImMatrix, Finset.sum_add_distrib, add_comm]
  ring_nf
end OlevskiiGram
