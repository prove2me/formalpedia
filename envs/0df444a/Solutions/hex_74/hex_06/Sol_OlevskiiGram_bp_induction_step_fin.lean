-- Prove2me | solution 1 for OlevskiiGram.bp_induction_step_fin
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:44:02.434223+00:00
-- url     : https://prove2.me/submissions/d1d8c618-ace6-482b-a423-98b2661da390

import Definitions.hex_1a.hex_02.Def_Lean_Code_RealConvex
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Analysis.Matrix.PosDef
import Definitions.hex_7f.hex_58.Def_Lean_Code_BallProdromou
import Theorems.hex_44.hex_a1.Thm_OlevskiiGram_bp_induction_lhs_identity_fin
import Theorems.hex_03.hex_66.Thm_OlevskiiGram_bp_induction_rhs_identity_fin

set_option autoImplicit true
noncomputable section
open scoped BigOperators
open Set
open OlevskiiGram
namespace OlevskiiGram
theorem _root_.solution
    (s : ℕ → ℝ) {m : ℕ}
    (xPrev : Fin m → ℝ) (xCur : Fin (m + 1) → ℝ)
    (hmax :
      (∑ i : Fin m, (s i - s m) * xPrev i ^ 2) ≤
        ∑ i : Fin m, (s i - s m) * xCur i.castSucc ^ 2)
    (hprev :
      (∑ i : Fin m, (s i - s m)) ≤
        ∑ i : Fin m, (s i - s m) * xPrev i ^ 2)
    (hnorm :
      (m + 1 : ℝ) ≤ ∑ i : Fin (m + 1), xCur i ^ 2)
    (hgap : 0 ≤ s m - s (m + 1)) :
    (∑ i : Fin (m + 1), (s i - s (m + 1)) * xCur i ^ 2) ≥
      ∑ i : Fin (m + 1), (s i - s (m + 1)) := by
  rw [bp_induction_lhs_identity_fin s xCur]
  rw [bp_induction_rhs_identity_fin s m]
  exact add_le_add (hprev.trans hmax)
    (mul_le_mul_of_nonneg_left hnorm hgap)
end OlevskiiGram
