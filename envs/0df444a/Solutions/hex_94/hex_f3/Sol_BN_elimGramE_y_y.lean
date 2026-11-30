-- Prove2me | solution 1 for BN.elimGramE_y_y
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:12:17.016674+00:00
-- url     : https://prove2.me/submissions/c7d385c3-4ed5-42f9-982b-27e368158b2d

import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Definitions.hex_c5.hex_eb.Def_BN_TN_Truncated
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Logic.Equiv.Fin.Basic
import Definitions.hex_f0.hex_9d.Def_BN_M_Elim
import Theorems.hex_92.hex_26.Thm_BN_MX_isSymm
import Theorems.hex_9a.hex_0f.Thm_BN_mul_mul_col_apply
import Theorems.hex_ab.hex_8c.Thm_BN_IsTotallyNonneg_apply
import Theorems.hex_41.hex_6d.Thm_BN_posPart_apply
import Theorems.hex_f9.hex_e5.Thm_BN_yVec_one
import Theorems.hex_00.hex_60.Thm_BN_yVec_zero
import Theorems.hex_1f.hex_54.Thm_BN_z0_one
import Theorems.hex_b0.hex_45.Thm_BN_z0_zero
import Theorems.hex_19.hex_4c.Thm_BN_zVec_one
import Theorems.hex_34.hex_bc.Thm_BN_zVec_zero
attribute [local simp] BN.posPart_apply
attribute [local simp] BN.yVec_one
attribute [local simp] BN.yVec_zero
attribute [local simp] BN.z0_one
attribute [local simp] BN.z0_zero
attribute [local simp] BN.zVec_one
attribute [local simp] BN.zVec_zero



set_option autoImplicit true
open Matrix Function
open BN
variable {ι : Type*} {r : ℕ}
set_option linter.unusedSectionVars false
noncomputable section
variable {k p : ℕ}
open Finset
namespace BN
theorem _root_.solution (s t : Fin k → ℝ) (ρ x : Fin p → ℝ)
    (hs : ∀ i, 0 < s i) (ht : ∀ i, 0 < t i) (hρ : ∀ j, 0 < ρ j)
    (hx : ∀ j, 0 ≤ x j) (j ℓ : Fin p) :
    elimGramE s t ρ x (idxY j) (idxY ℓ) =
      (elimTE s t ρ x * (elimEE s t ρ x)⁻¹ * elimET s t ρ x) j ℓ := by
  have hL : elimColE s t ρ x (idxY j) = fun i => elimTE s t ρ x j i := rfl
  have hR : elimColE s t ρ x (idxY ℓ) = fun i => elimET s t ρ x i ℓ := by
    funext i
    exact (MX_isSymm s t ρ x).apply _ _
  simp only [elimGramE]
  rw [hL, hR]
  exact (mul_mul_col_apply (elimTE s t ρ x) (elimEE s t ρ x)⁻¹
    (elimET s t ρ x) j ℓ).symm
end BN
