-- Prove2me | solution 1 for BN.IsTotallyNonneg.det_principal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:38:56.047644+00:00
-- url     : https://prove2.me/submissions/00af531c-2dd4-47b5-8607-4574c8a6f850

import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Definitions.hex_d9.hex_3a.Def_BN_TN_Basic
import Definitions.hex_dc.hex_be.Def_BN_TN_Convex
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.Slope
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Definitions.hex_0f.hex_c1.Def_BN_Kernel_N
import Theorems.hex_20.hex_ba.Thm_BN_cVec_zero
import Theorems.hex_7b.hex_a8.Thm_BN_cVec_one
import Theorems.hex_c6.hex_db.Thm_BN_cVec_two
import Theorems.hex_7e.hex_4f.Thm_BN_row3_one
import Theorems.hex_d4.hex_d7.Thm_BN_row3_two
import Theorems.hex_fe.hex_48.Thm_BN_row3_zero
import Theorems.hex_e6.hex_7a.Thm_BN_v_one
import Theorems.hex_1f.hex_cc.Thm_BN_v_two
import Theorems.hex_f1.hex_1b.Thm_BN_v_zero
attribute [local simp] BN.row3_one
attribute [local simp] BN.row3_two
attribute [local simp] BN.row3_zero
attribute [local simp] BN.v_one
attribute [local simp] BN.v_two
attribute [local simp] BN.v_zero


attribute [local simp] BN.cVec_zero
attribute [local simp] BN.cVec_one
attribute [local simp] BN.cVec_two

set_option autoImplicit true
open BN
open Function Matrix Set
open scoped Matrix
noncomputable section
variable {k : ℕ} (t : Fin k → ℝ) (q : Fin k → ℝ)
namespace BN
namespace IsTotallyNonneg
theorem _root_.solution {n : Type*} [LinearOrder n] [Fintype n]
    {A : Matrix n n ℝ} (hA : IsTotallyNonneg A) (s : Finset n) :
    0 ≤ (A.submatrix (↑) (↑) : Matrix s s ℝ).det := by
  classical
  let e := s.orderIsoOfFin rfl
  have hmono : StrictMono (Subtype.val ∘ e) :=
    (Subtype.strictMono_coe _).comp e.strictMono
  have hmat :
      ((A.submatrix (↑) (↑) : Matrix s s ℝ).submatrix e.toEquiv e.toEquiv) =
        A.submatrix (Subtype.val ∘ e) (Subtype.val ∘ e) := by
    ext
    simp [submatrix_apply]
  rw [← det_submatrix_equiv_self e.toEquiv]
  rw [hmat]
  exact hA _ _ _ hmono hmono
end IsTotallyNonneg
end BN
