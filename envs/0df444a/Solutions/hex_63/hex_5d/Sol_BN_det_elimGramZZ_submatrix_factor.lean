-- Prove2me | solution 1 for BN.det_elimGramZZ_submatrix_factor
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T08:35:02.261406+00:00
-- url     : https://prove2.me/submissions/d747052c-8c75-454b-96f8-4219089366bd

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
theorem _root_.solution (s t : Fin k → ℝ) {m : ℕ}
    (e : Fin m → Fin k) (αidx jidx : Fin k) (S : Finset (Fin m.succ)) :
    ((elimGramZZ s t e αidx jidx).submatrix
        (Subtype.val : {x // x ∈ Sᶜ} → Fin m.succ) Subtype.val).det =
      (∏ i : {x // x ∈ Sᶜ}, s (elimSnoc e αidx i.val)) *
        (∏ i : {x // x ∈ Sᶜ}, s (elimSnoc e jidx i.val)) *
          ((elimKernelZZ t).submatrix
            (elimSnoc e αidx ∘ (Subtype.val : {x // x ∈ Sᶜ} → Fin m.succ))
            (elimSnoc e jidx ∘ (Subtype.val : {x // x ∈ Sᶜ} → Fin m.succ))).det := by
  let u : {x // x ∈ Sᶜ} → ℝ := fun i ↦ s (elimSnoc e αidx i.val)
  let v : {x // x ∈ Sᶜ} → ℝ := fun i ↦ s (elimSnoc e jidx i.val)
  let K : Matrix {x // x ∈ Sᶜ} {x // x ∈ Sᶜ} ℝ :=
    (elimKernelZZ t).submatrix
      (elimSnoc e αidx ∘ (Subtype.val : {x // x ∈ Sᶜ} → Fin m.succ))
      (elimSnoc e jidx ∘ (Subtype.val : {x // x ∈ Sᶜ} → Fin m.succ))
  have hfun :
      (elimGramZZ s t e αidx jidx).submatrix
          (Subtype.val : {x // x ∈ Sᶜ} → Fin m.succ) Subtype.val =
        of fun i j ↦ u i * v j * K i j := by
    ext i j
    simp [elimGramZZ, elimKernelZZ, submatrix_apply, u, v, K]
  rw [hfun]
  exact det_smul_row_col (n := {x // x ∈ Sᶜ}) u v K
end BN
