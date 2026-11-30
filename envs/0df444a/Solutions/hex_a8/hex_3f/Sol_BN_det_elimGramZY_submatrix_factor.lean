-- Prove2me | solution 1 for BN.det_elimGramZY_submatrix_factor
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T08:42:30.415431+00:00
-- url     : https://prove2.me/submissions/089c50a1-5900-417e-9edf-8007e10ba7ef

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
import Theorems.hex_40.hex_f2.Thm_BN_det_smul_row_col
import Theorems.hex_b3.hex_5d.Thm_BN_IsCompletelyPositive_submatrix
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
theorem _root_.solution (s t : Fin k → ℝ) (ρval xval : ℝ)
    {m : ℕ} (e : Fin m → Fin k) (jidx : Fin k) (S : Finset (Fin m.succ)) :
    ((elimGramZY s t ρval xval e jidx).submatrix
        (Subtype.val : {x // x ∈ Sᶜ} → Fin m.succ) Subtype.val).det =
      (∏ i : {x // x ∈ Sᶜ},
          if i.val = Fin.last m then ρval else s (elimSnoc e jidx i.val)) *
        (∏ i : {x // x ∈ Sᶜ}, s (elimSnoc e jidx i.val)) *
          ((elimKernelMinorZY t xval e jidx).submatrix
            (Subtype.val : {x // x ∈ Sᶜ} → Fin m.succ) Subtype.val).det := by
  let u : {x // x ∈ Sᶜ} → ℝ :=
    fun i ↦ if i.val = Fin.last m then ρval else s (elimSnoc e jidx i.val)
  let v : {x // x ∈ Sᶜ} → ℝ := fun i ↦ s (elimSnoc e jidx i.val)
  let K : Matrix {x // x ∈ Sᶜ} {x // x ∈ Sᶜ} ℝ :=
    (elimKernelMinorZY t xval e jidx).submatrix Subtype.val Subtype.val
  have hfun :
      (elimGramZY s t ρval xval e jidx).submatrix
          (Subtype.val : {x // x ∈ Sᶜ} → Fin m.succ) Subtype.val =
        of fun i j ↦ u i * v j * K i j := by
    ext i j
    simp only [submatrix_apply, elimGramZY, elimKernelMinorZY, elimKernelZZ, elimKernelZY,
      of_apply, u, v, K]
    split_ifs <;> ring
  rw [hfun]
  exact det_smul_row_col (n := {x // x ∈ Sᶜ}) u v K
end BN
