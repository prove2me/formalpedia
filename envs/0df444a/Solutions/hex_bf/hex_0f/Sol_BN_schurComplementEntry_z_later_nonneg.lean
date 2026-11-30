-- Prove2me | solution 1 for BN.schurComplementEntry_z_later_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T08:56:08.373962+00:00
-- url     : https://prove2.me/submissions/3c448b70-85ce-4bb6-8340-ceee17afd20c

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
import Theorems.hex_90.hex_0e.Thm_BN_schurComplementEntry_eq_minor_div_det
import Theorems.hex_40.hex_53.Thm_BN_MX_zBlock_leading_det_pos
import Theorems.hex_6a.hex_ed.Thm_BN_elimSnoc_eq_finSnoc
import Theorems.hex_39.hex_78.Thm_BN_castLE_lt
import Theorems.hex_ae.hex_2f.Thm_BN_det_MX_snoc_z_nonneg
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
theorem _root_.solution (s t : Fin k → ℝ) (ρ x : Fin p → ℝ)
    (hs : ∀ i, 0 < s i) (ht : ∀ i, 0 < t i) (hmono : Monotone t)
    (hρ : ∀ j, 0 < ρ j)
    {m : ℕ} (hm : m ≤ k) {j α : Fin k} (hj : m ≤ j.val) (hα : m ≤ α.val)
    (hαj : α ≠ j) :
    0 ≤ schurComplementEntry
      ((M (Xconfig s t ρ x)).submatrix (idxZ (p := p)) (idxZ (p := p)))
      (Fin.castLE hm) α j := by
  have he : StrictMono (Fin.castLE hm) := Fin.strictMono_castLE hm
  have hjn : j ∉ Set.range (Fin.castLE hm) := by
    rintro ⟨i, hi⟩
    have : (i : ℕ) = j.val := by
      simpa [Fin.ext_iff] using hi
    exact (i.isLt.trans_le hj).ne this
  have hαn : α ∉ Set.range (Fin.castLE hm) := by
    rintro ⟨i, hi⟩
    have : (i : ℕ) = α.val := by
      simpa [Fin.ext_iff] using hi
    exact (i.isLt.trans_le hα).ne this
  have hdet := MX_zBlock_leading_det_pos s t ρ x hs ht hρ hm
  have hnum := det_MX_snoc_z_nonneg s t ρ x hs ht hmono hρ he hαn hjn
    (fun i ↦ castLE_lt hm hα i) (fun i ↦ castLE_lt hm hj i) hαj
  rw [schurComplementEntry_eq_minor_div_det
      ((M (Xconfig s t ρ x)).submatrix (idxZ (p := p)) (idxZ (p := p)))
      (Fin.castLE hm) he.injective hαn hjn hdet.ne']
  refine div_nonneg ?_ hdet.le
  simpa [submatrix_submatrix, Function.comp_assoc, elimSnoc_eq_finSnoc] using hnum
end BN
