-- Prove2me | solution 1 for BN.elimC0_eq_sum_scaled
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:15:30.650457+00:00
-- url     : https://prove2.me/submissions/cc6bc7e0-46d3-474d-bcf6-c5f0a2bacc5c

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
import Theorems.hex_ec.hex_e7.Thm_BN_elimPivot_pos
import Theorems.hex_f8.hex_0c.Thm_BN_vecMulVec_div_sqrt
import Theorems.hex_7d.hex_25.Thm_BN_MX_z0_z0_pos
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
    (hx : ∀ j, 0 ≤ x j) :
    elimC0 s t ρ x =
      (M (Xconfig s t ρ x) idxZ0 idxZ0)⁻¹ •
          vecMulVec (fun α => M (Xconfig s t ρ x) α idxZ0)
            (fun α => M (Xconfig s t ρ x) α idxZ0) +
        ∑ j : Fin k,
          (elimPivot s t ρ x j)⁻¹ •
            vecMulVec (elimRes s t ρ x j) (elimRes s t ρ x j) := by
  have h00 := MX_z0_z0_pos s t ρ x hs hx
  unfold elimC0
  rw [Fin.sum_univ_succ]
  simp [elimC0Factor, elimVec0, elimVec]
  congr 1
  · exact vecMulVec_div_sqrt (fun α => M (Xconfig s t ρ x) α idxZ0) h00
  · refine Fintype.sum_congr _ _ fun j => ?_
    exact vecMulVec_div_sqrt (elimRes s t ρ x j)
      (elimPivot_pos s t ρ x hs ht hρ j)
end BN
