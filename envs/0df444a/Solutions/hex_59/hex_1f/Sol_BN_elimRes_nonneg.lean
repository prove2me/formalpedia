-- Prove2me | solution 1 for BN.elimRes_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:09:13.807648+00:00
-- url     : https://prove2.me/submissions/dabef7b7-bfa7-4e58-a04d-1d97ebe6d487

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
import Theorems.hex_4a.hex_82.Thm_BN_MX_zBlock_leading_posDef
import Theorems.hex_bf.hex_0f.Thm_BN_schurComplementEntry_z_later_nonneg
import Theorems.hex_e5.hex_b6.Thm_BN_schurComplementEntry_y_later_nonneg
import Theorems.hex_4b.hex_0b.Thm_BN_elim_configIdx_cases
import Theorems.hex_ff.hex_89.Thm_BN_schurComplementEntry_eq_zero_of_mem
import Theorems.hex_ec.hex_e7.Thm_BN_elimPivot_pos
import Theorems.hex_66.hex_fe.Thm_BN_elimRes_idxZ
import Theorems.hex_38.hex_01.Thm_BN_elimRes_eq_pivot
import Theorems.hex_b3.hex_5d.Thm_BN_IsCompletelyPositive_submatrix
import Theorems.hex_05.hex_de.Thm_BN_MX_z0_z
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
    (hρ : ∀ j, 0 < ρ j) (hx : ∀ j, 0 ≤ x j) (j : Fin k)
    (α : ConfigIdx k p) :
    0 ≤ elimRes s t ρ x j α := by
  refine elim_configIdx_cases (P := fun α => 0 ≤ elimRes s t ρ x j α) α ?_ ?_ ?_
  · simp [elimRes, schurComplementEntry, MX_z0_z]
  · intro β
    have hm : (j : ℕ) ≤ k := Nat.le_of_lt j.isLt
    rcases lt_trichotomy β.val j.val with hlt | heq | hgt
    · have hi : idxZ (p := p) β =
          (idxZ (p := p) ∘ Fin.castLE (Nat.le_of_lt j.isLt)) ⟨β.val, hlt⟩ := by
        simp [Fin.ext_iff]
      rw [elimRes, hi]
      have hU : IsUnit
          ((M (Xconfig s t ρ x)).submatrix
            (idxZ (p := p) ∘ Fin.castLE (Nat.le_of_lt j.isLt))
            (idxZ (p := p) ∘ Fin.castLE (Nat.le_of_lt j.isLt))) := by
        simpa [submatrix_submatrix] using
          (MX_zBlock_leading_posDef s t ρ x hs ht hρ hm).isUnit
      exact ge_of_eq (schurComplementEntry_eq_zero_of_mem (M (Xconfig s t ρ x))
        (idxZ (p := p) ∘ Fin.castLE (Nat.le_of_lt j.isLt)) hU ⟨β.val, hlt⟩
        (idxZ j))
    · have hβ : β = j := Fin.ext heq
      rw [hβ, elimRes_eq_pivot]
      exact (elimPivot_pos s t ρ x hs ht hρ j).le
    · rw [elimRes_idxZ]
      exact schurComplementEntry_z_later_nonneg s t ρ x hs ht hmono hρ hm
        (j := j) (α := β) le_rfl hgt.le fun h => hgt.ne' (congrArg Fin.val h)
  · intro ℓ
    exact schurComplementEntry_y_later_nonneg s t ρ x hs ht hmono hρ hx
      (Nat.le_of_lt j.isLt) le_rfl ℓ
end BN
