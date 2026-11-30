-- Prove2me | solution 1 for OlevskiiGram.bp_induction_lhs_identity_fin
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:37:04.964635+00:00
-- url     : https://prove2.me/submissions/3efe0b6b-e7b8-4b4d-a700-71b3cceadcea

import Definitions.hex_1a.hex_02.Def_Lean_Code_RealConvex
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Analysis.Matrix.PosDef
import Definitions.hex_7f.hex_58.Def_Lean_Code_BallProdromou
import Theorems.hex_72.hex_be.Thm_OlevskiiGram_extendByZero_castSucc
import Theorems.hex_1a.hex_86.Thm_OlevskiiGram_extendByZero_last
attribute [local simp] OlevskiiGram.extendByZero_castSucc
attribute [local simp] OlevskiiGram.extendByZero_last

set_option autoImplicit true
noncomputable section
open scoped BigOperators
open Set
open OlevskiiGram
namespace OlevskiiGram
theorem _root_.solution
    (s : ℕ → ℝ) {m : ℕ} (x : Fin (m + 1) → ℝ) :
    (∑ i : Fin (m + 1), (s i - s (m + 1)) * x i ^ 2) =
      (∑ i : Fin m, (s i - s m) * x i.castSucc ^ 2) +
        (s m - s (m + 1)) *
          (∑ i : Fin (m + 1), x i ^ 2) := by
  rw [Fin.sum_univ_castSucc]
  rw [show (∑ i : Fin (m + 1), x i ^ 2) =
      (∑ i : Fin m, x i.castSucc ^ 2) + x (Fin.last m) ^ 2 by
        rw [Fin.sum_univ_castSucc]]
  rw [mul_add, Finset.mul_sum]
  rw [← add_assoc]
  congr 1
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _hi
  simp [Fin.val_castSucc]
  ring
end OlevskiiGram
