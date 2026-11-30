-- Prove2me | solution 1 for BN.det_MX_snoc_z_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T08:49:41.946929+00:00
-- url     : https://prove2.me/submissions/21bc5739-6d56-41f2-863f-c75b68299fcb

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
import Theorems.hex_17.hex_2e.Thm_BN_det_MX_snoc_z_eq_sum
import Theorems.hex_63.hex_5d.Thm_BN_det_elimGramZZ_submatrix_factor
import Theorems.hex_ce.hex_55.Thm_BN_det_elimKernelZZ_compl_nonneg
import Theorems.hex_d2.hex_4c.Thm_BN_elimIDiag_nonneg
import Theorems.hex_b3.hex_5d.Thm_BN_IsCompletelyPositive_submatrix
import Theorems.hex_85.hex_b5.Thm_BN_configD_pos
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
    (hs : ∀ i, 0 < s i) (ht : ∀ i, 0 < t i) (hmono : Monotone t)
    (hρ : ∀ j, 0 < ρ j)
    {m : ℕ} {e : Fin m → Fin k} (he : StrictMono e) {αidx jidx : Fin k}
    (hα : αidx ∉ Set.range e) (hj : jidx ∉ Set.range e)
    (hαlt : ∀ i, e i < αidx) (hjlt : ∀ i, e i < jidx) (hαj : αidx ≠ jidx) :
    0 ≤ ((M (Xconfig s t ρ x)).submatrix
        (idxZ (p := p) ∘ elimSnoc e αidx) (idxZ (p := p) ∘ elimSnoc e jidx)).det := by
  have hlast :
      elimLastDiag (m := m) s (configD t ρ x) αidx jidx = 0 := by
    funext a
    simp [elimLastDiag, hαj]
  rw [det_MX_snoc_z_eq_sum s t ρ x hs ht hρ e he.injective hα hj]
  refine sum_nonneg fun S _ ↦ mul_nonneg
      (prod_nonneg fun i _ ↦
        elimIDiag_nonneg s (configD t ρ x) hs
          (fun i ↦ (configD_pos t hρ x i).le) e i) ?_
  have hG :
      elimGramZZ s t e αidx jidx +
          diagonal (elimLastDiag (m := m) s (configD t ρ x) αidx jidx) =
        elimGramZZ s t e αidx jidx := by
    ext a b
    simp [hlast, Matrix.add_apply, diagonal_apply]
  simp_rw [hG]
  have hf := det_elimGramZZ_submatrix_factor s t e αidx jidx S
  rw [hf]
  refine mul_nonneg (mul_nonneg
      (prod_nonneg fun _ _ ↦ (hs _).le)
      (prod_nonneg fun _ _ ↦ (hs _).le))
    (det_elimKernelZZ_compl_nonneg t ht hmono he hαlt hjlt S)
end BN
