-- Prove2me | solution 1 for BN.MX_z0_z0
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T08:10:18.596555+00:00
-- url     : https://prove2.me/submissions/609135af-849c-4fc4-8294-f2cd63ef1295

import Definitions.hex_32.hex_95.Def_BN_M_Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Fin.Basic
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Theorems.hex_cb.hex_69.Thm_BN_idxZ0_lt_idxZ
import Theorems.hex_72.hex_aa.Thm_BN_not_lt_idxZ0
import Theorems.hex_e9.hex_4d.Thm_BN_sum_configIdx
import Theorems.hex_b0.hex_45.Thm_BN_z0_zero
import Theorems.hex_1f.hex_54.Thm_BN_z0_one
import Theorems.hex_34.hex_bc.Thm_BN_zVec_zero
import Theorems.hex_19.hex_4c.Thm_BN_zVec_one
import Theorems.hex_00.hex_60.Thm_BN_yVec_zero
import Theorems.hex_f9.hex_e5.Thm_BN_yVec_one
import Theorems.hex_02.hex_dd.Thm_BN_Xconfig_z0_z0
import Theorems.hex_bb.hex_70.Thm_BN_Xconfig_z0_z
import Theorems.hex_d9.hex_33.Thm_BN_M_diag
import Theorems.hex_5a.hex_d5.Thm_BN_Xconfig_z0_z_neg
import Theorems.hex_b2.hex_4c.Thm_BN_Xconfig_z0_y_nonneg
import Theorems.hex_41.hex_6d.Thm_BN_posPart_apply
attribute [local simp] BN.posPart_apply


attribute [local simp] BN.z0_zero
attribute [local simp] BN.z0_one
attribute [local simp] BN.zVec_zero
attribute [local simp] BN.zVec_one
attribute [local simp] BN.yVec_zero
attribute [local simp] BN.yVec_one

set_option autoImplicit true
open BN
open Matrix Finset Function
open scoped Matrix
noncomputable section
variable {k p : ℕ}
variable (s t : Fin k → ℝ) (ρ x : Fin p → ℝ)
namespace BN
theorem _root_.solution (hs : ∀ i, 0 < s i) (hx : ∀ j, 0 ≤ x j) :
    M (Xconfig s t ρ x) idxZ0 idxZ0 = 1 + configσ s := by
  rw [M_diag, Xconfig_z0_z0]
  have hlt :
      ∑ β : ConfigIdx k p,
        (if β < idxZ0 ∧ Xconfig s t ρ x β idxZ0 < 0 then
          Xconfig s t ρ x β idxZ0 ^ 2 else 0) = 0 := by
    refine Fintype.sum_eq_zero _ fun β => ?_
    simp [not_lt_idxZ0 β]
  rw [hlt, add_zero]
  have hsum :
      ∑ γ : ConfigIdx k p,
        (if idxZ0 < γ ∧ Xconfig s t ρ x idxZ0 γ < 0 then
          Xconfig s t ρ x idxZ0 γ ^ 2 else 0) =
        configσ s := by
    rw [sum_configIdx]
    simp only [lt_irrefl (idxZ0 : ConfigIdx k p), false_and, ite_false, zero_add]
    have hz : ∑ i : Fin k,
        (if (idxZ0 : ConfigIdx k p) < idxZ (p := p) i ∧
            Xconfig s t ρ x idxZ0 (idxZ (p := p) i) < 0 then
          Xconfig s t ρ x idxZ0 (idxZ (p := p) i) ^ 2 else 0) =
        ∑ i, s i := by
      refine Fintype.sum_congr _ _ fun i => ?_
      have hlt' : (idxZ0 : ConfigIdx k p) < idxZ (p := p) i :=
        idxZ0_lt_idxZ (p := p) i
      have hneg : Xconfig s t ρ x idxZ0 (idxZ (p := p) i) < 0 :=
        Xconfig_z0_z_neg s t ρ x hs i
      rw [if_pos (And.intro hlt' hneg), Xconfig_z0_z, neg_sq, Real.sq_sqrt (hs i).le]
    have hy : ∑ j : Fin p,
        (if (idxZ0 : ConfigIdx k p) < idxY (k := k) j ∧
            Xconfig s t ρ x idxZ0 (idxY (k := k) j) < 0 then
          Xconfig s t ρ x idxZ0 (idxY (k := k) j) ^ 2 else 0) = 0 := by
      refine Fintype.sum_eq_zero _ fun j => ?_
      simp [not_lt.mpr (Xconfig_z0_y_nonneg s t ρ x hx j)]
    rw [hz, hy, add_zero]
    rfl
  rw [hsum]
  ring
end BN
