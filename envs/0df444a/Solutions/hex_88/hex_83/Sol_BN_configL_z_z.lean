-- Prove2me | solution 1 for BN.configL_z_z
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:45:25.611617+00:00
-- url     : https://prove2.me/submissions/e7daf757-0647-40c7-bb9e-0d1ebbf8b8c1

import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Definitions.hex_e9.hex_b1.Def_BN_Kernel_Main
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Definitions.hex_f0.hex_9d.Def_BN_M_Elim
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Definitions.hex_d1.hex_4c.Def_BN_M_Schur
import Theorems.hex_18.hex_78.Thm_BN_configL_apply
import Theorems.hex_e2.hex_23.Thm_BN_idxZ_injective
import Theorems.hex_aa.hex_92.Thm_BN_idxZ_eq_iff
import Theorems.hex_b4.hex_c1.Thm_BN_idxY_eq_iff
import Theorems.hex_a8.hex_56.Thm_BN_idxZ_ne_idxZ0
import Theorems.hex_7b.hex_2f.Thm_BN_idxY_ne_idxZ0
import Theorems.hex_cd.hex_10.Thm_BN_idxY_ne_idxZ
import Theorems.hex_a6.hex_b2.Thm_BN_edge_z0
import Theorems.hex_7d.hex_47.Thm_BN_edge_zy
import Theorems.hex_7b.hex_a8.Thm_BN_cVec_one
import Theorems.hex_c6.hex_db.Thm_BN_cVec_two
import Theorems.hex_20.hex_ba.Thm_BN_cVec_zero
import Theorems.hex_5e.hex_3a.Thm_BN_idxZ_ne_idxY
import Theorems.hex_41.hex_6d.Thm_BN_posPart_apply
import Theorems.hex_7e.hex_4f.Thm_BN_row3_one
import Theorems.hex_d4.hex_d7.Thm_BN_row3_two
import Theorems.hex_fe.hex_48.Thm_BN_row3_zero
import Theorems.hex_e6.hex_7a.Thm_BN_v_one
import Theorems.hex_1f.hex_cc.Thm_BN_v_two
import Theorems.hex_f1.hex_1b.Thm_BN_v_zero
import Theorems.hex_f9.hex_e5.Thm_BN_yVec_one
import Theorems.hex_00.hex_60.Thm_BN_yVec_zero
import Theorems.hex_1f.hex_54.Thm_BN_z0_one
import Theorems.hex_b0.hex_45.Thm_BN_z0_zero
import Theorems.hex_19.hex_4c.Thm_BN_zVec_one
import Theorems.hex_34.hex_bc.Thm_BN_zVec_zero
attribute [local simp] BN.cVec_one
attribute [local simp] BN.cVec_two
attribute [local simp] BN.cVec_zero
attribute [local simp] BN.posPart_apply
attribute [local simp] BN.row3_one
attribute [local simp] BN.row3_two
attribute [local simp] BN.row3_zero
attribute [local simp] BN.v_one
attribute [local simp] BN.v_two
attribute [local simp] BN.v_zero
attribute [local simp] BN.yVec_one
attribute [local simp] BN.yVec_zero
attribute [local simp] BN.z0_one
attribute [local simp] BN.z0_zero
attribute [local simp] BN.zVec_one
attribute [local simp] BN.zVec_zero


attribute [local simp] BN.idxZ_eq_iff
attribute [local simp] BN.idxY_eq_iff
attribute [local simp] BN.idxZ_ne_idxZ0
attribute [local simp] BN.idxY_ne_idxZ0
attribute [local simp] BN.idxY_ne_idxZ

set_option autoImplicit true
open Matrix
open scoped Matrix
open BN
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {R : Type*} [CommRing R]
set_option linter.unusedSectionVars false
noncomputable section
open Finset
variable {k p : ℕ}
variable (s t : Fin k → ℝ) (ρ x : Fin p → ℝ)
namespace BN
theorem _root_.solution (i h : Fin k) :
    configL s t ρ x (idxZ i) (idxZ h) =
      if i = h then s i * configD t ρ x i else 0 := by
  rw [configL_apply]
  have h1 : ∑ i', s i' *
      vecMulVec (e (idxZ0 : ConfigIdx k p) - e (idxZ (p := p) i'))
        (e (idxZ0 : ConfigIdx k p) - e (idxZ (p := p) i')) (idxZ i) (idxZ h) =
      if i = h then s i else 0 := by
    by_cases hih : i = h
    · subst hih
      rw [if_pos rfl, Fintype.sum_eq_single i]
      · rw [edge_z0]; simp
      · intro i' hi'
        have hne : idxZ (p := p) i ≠ idxZ i' := fun eq => hi' (idxZ_injective eq.symm)
        rw [edge_z0]; simp [hne]
    · rw [if_neg hih]
      refine Fintype.sum_eq_zero _ fun i' => ?_
      have hne : idxZ (p := p) i ≠ idxZ h := fun eq => hih (idxZ_injective eq)
      rw [edge_z0]
      simp [hne]
      exact fun h1 h2 => (hih (h2.trans h1.symm)).elim
  have h2 : ∑ i', ∑ j, (s i' * ρ j * truncSq (t i') (x j)) *
      vecMulVec (e (idxZ (p := p) i') - e (idxY (k := k) j))
        (e (idxZ (p := p) i') - e (idxY (k := k) j)) (idxZ i) (idxZ h) =
      if i = h then s i * configH t ρ x i else 0 := by
    by_cases hih : i = h
    · subst hih
      rw [if_pos rfl, Fintype.sum_eq_single i]
      · have : ∑ j, s i * ρ j * truncSq (t i) (x j) = s i * configH t ρ x i := by
          simp only [configH, truncSq, Finset.mul_sum, mul_assoc]
        convert this using 1
        refine Fintype.sum_congr _ _ fun j => ?_
        rw [edge_zy]; simp
      · intro i' hi'
        refine Fintype.sum_eq_zero _ fun j => ?_
        have hne : idxZ (p := p) i ≠ idxZ i' := fun eq => hi' (idxZ_injective eq.symm)
        rw [edge_zy]
        simp [hne, idxZ_ne_idxY (p := p) i j]
    · rw [if_neg hih]
      refine Fintype.sum_eq_zero _ fun i' => Fintype.sum_eq_zero _ fun j => ?_
      have hne : idxZ (p := p) i ≠ idxZ h := fun eq => hih (idxZ_injective eq)
      rw [edge_zy]
      simp [hne, idxZ_ne_idxY (p := p) i j, idxZ_ne_idxY (p := p) h j]
      exact fun h1 h2 => (hih (h2.trans h1.symm)).elim
  rw [h1, h2]
  split_ifs with hih
  · subst hih; simp [configD]; ring
  · ring
end BN
