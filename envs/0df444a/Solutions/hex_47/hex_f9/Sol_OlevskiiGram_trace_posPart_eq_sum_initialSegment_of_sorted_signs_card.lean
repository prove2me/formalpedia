-- Prove2me | solution 1 for OlevskiiGram.trace_posPart_eq_sum_initialSegment_of_sorted_signs_card
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:58:20.372132+00:00
-- url     : https://prove2.me/submissions/1e4d6ecb-cfaf-4bc8-93a8-0e76399f1e4f

import Definitions.hex_1a.hex_02.Def_Lean_Code_RealConvex
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Analysis.Matrix.PosDef
import Definitions.hex_7f.hex_58.Def_Lean_Code_BallProdromou
import Theorems.hex_4f.hex_eb.Thm_OlevskiiGram_sum_posPart_eq_sum_initialSegment_of_signs
import Theorems.hex_56.hex_b3.Thm_P2M_OlevskiiGram_trace_posPart_eq_sum_eigenvalues__7745c51eb1df


set_option autoImplicit true
noncomputable section
open scoped BigOperators
open Set
open OlevskiiGram
namespace OlevskiiGram
theorem _root_.solution
    {d : Type*} [Fintype d] [DecidableEq d] {m : ℕ}
    (hN : m + 1 ≤ Fintype.card d)
    (A : Matrix d d ℝ) (hSym : RealSymmetric A)
    (hpos :
      let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr
        (realSymmetric_isHermitian A hSym)
      let hn : Module.finrank ℝ (EuclideanSpace ℝ d) = Fintype.card d :=
        finrank_euclideanSpace
      ∀ r : Fin (m + 1), 0 ≤ hT.eigenvalues hn (Fin.castLE hN r))
    (hnonpos :
      let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr
        (realSymmetric_isHermitian A hSym)
      let hn : Module.finrank ℝ (EuclideanSpace ℝ d) = Fintype.card d :=
        finrank_euclideanSpace
      ∀ i : Fin (Fintype.card d), m + 1 ≤ (i : ℕ) →
        hT.eigenvalues hn i ≤ 0) :
    let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr
      (realSymmetric_isHermitian A hSym)
    let hn : Module.finrank ℝ (EuclideanSpace ℝ d) = Fintype.card d :=
      finrank_euclideanSpace
    (A⁺).trace = ∑ r : Fin (m + 1), hT.eigenvalues hn (Fin.castLE hN r) := by
  intro hT hn
  rw [trace_posPart_eq_sum_eigenvalues₀ A hSym]
  exact sum_posPart_eq_sum_initialSegment_of_signs hN
    (fun i : Fin (Fintype.card d) => hT.eigenvalues hn i) hpos hnonpos
end OlevskiiGram
