-- Prove2me | solution 1 for BN.MX_z_y
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T08:04:28.533875+00:00
-- url     : https://prove2.me/submissions/9749ea1d-3b3a-4428-adda-ec1617cb1701

import Definitions.hex_32.hex_95.Def_BN_M_Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Fin.Basic
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Theorems.hex_5e.hex_3a.Thm_BN_idxZ_ne_idxY
import Theorems.hex_b0.hex_45.Thm_BN_z0_zero
import Theorems.hex_1f.hex_54.Thm_BN_z0_one
import Theorems.hex_34.hex_bc.Thm_BN_zVec_zero
import Theorems.hex_19.hex_4c.Thm_BN_zVec_one
import Theorems.hex_00.hex_60.Thm_BN_yVec_zero
import Theorems.hex_f9.hex_e5.Thm_BN_yVec_one
import Theorems.hex_ab.hex_83.Thm_BN_Xconfig_isSymm
import Theorems.hex_8f.hex_42.Thm_BN_Xconfig_z_y
import Theorems.hex_5b.hex_7c.Thm_BN_M_apply_of_ne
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
theorem _root_.solution (hs : ∀ i, 0 < s i) (hρ : ∀ j, 0 < ρ j) (i : Fin k) (j : Fin p) :
    M (Xconfig s t ρ x) (idxZ i) (idxY j) =
      s i * ρ j * (max (t i - x j) 0) ^ 2 := by
  rw [M_apply_of_ne _ (Xconfig_isSymm s t ρ x) (idxZ_ne_idxY (p := p) i j)]
  rw [posPart_apply, Xconfig_z_y]
  set c := Real.sqrt (s i) * Real.sqrt (ρ j)
  have hc : 0 < c :=
    mul_pos (Real.sqrt_pos.mpr (hs i)) (Real.sqrt_pos.mpr (hρ j))
  have hfac : max (c * (t i - x j)) 0 = c * max (t i - x j) 0 := by
    rcases le_total 0 (t i - x j) with htx | htx
    · rw [max_eq_left (mul_nonneg hc.le htx), max_eq_left htx]
    · have : c * (t i - x j) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc.le htx
      rw [max_eq_right this, max_eq_right htx, mul_zero]
  rw [hfac, mul_pow]
  have hc2 : c ^ 2 = s i * ρ j := by
    simp [c, mul_pow, Real.sq_sqrt (hs i).le, Real.sq_sqrt (hρ j).le]
  rw [hc2]
end BN
