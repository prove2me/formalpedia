-- Prove2me | solution 1 for BN.extend_configLred_offDiag
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:47:06.234782+00:00
-- url     : https://prove2.me/submissions/bd3912ea-23a5-45c4-9f30-44a4e8f676d7

import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Definitions.hex_e9.hex_b1.Def_BN_Kernel_Main
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Definitions.hex_f0.hex_9d.Def_BN_M_Elim
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Definitions.hex_d1.hex_4c.Def_BN_M_Schur
import Theorems.hex_82.hex_dc.Thm_BN_configIdx_cases
import Theorems.hex_aa.hex_92.Thm_BN_idxZ_eq_iff
import Theorems.hex_b4.hex_c1.Thm_BN_idxY_eq_iff
import Theorems.hex_a8.hex_56.Thm_BN_idxZ_ne_idxZ0
import Theorems.hex_7b.hex_2f.Thm_BN_idxY_ne_idxZ0
import Theorems.hex_cd.hex_10.Thm_BN_idxY_ne_idxZ
import Theorems.hex_03.hex_c5.Thm_BN_idxY_lt_idxY_iff
import Theorems.hex_58.hex_01.Thm_BN_configLredWeights_y_y
import Theorems.hex_7b.hex_a8.Thm_BN_cVec_one
import Theorems.hex_c6.hex_db.Thm_BN_cVec_two
import Theorems.hex_20.hex_ba.Thm_BN_cVec_zero
import Theorems.hex_74.hex_21.Thm_BN_configIdxEquiv_idxZ
import Theorems.hex_f9.hex_53.Thm_BN_configIdxEquiv_idxZ0
import Theorems.hex_54.hex_20.Thm_BN_extendByZeroT_y_y
import Theorems.hex_d9.hex_86.Thm_BN_extendByZeroT_z0_left
import Theorems.hex_a5.hex_97.Thm_BN_extendByZeroT_z_left
import Theorems.hex_bd.hex_d5.Thm_BN_idxZ_lt_idxY
import Theorems.hex_72.hex_aa.Thm_BN_not_lt_idxZ0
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
theorem _root_.solution (hs : ∀ i, 0 < s i) (hρ : ∀ j, 0 < ρ j)
    (hγ : 0 < configγ s t ρ x) {α β : ConfigIdx k p} (hlt : α < β) :
    extendByZeroT (k := k) (configLred s t ρ x hs hρ hγ) α β =
      -configLredWeights s t ρ x hs hρ hγ α β := by
  refine configIdx_cases (p := p) (P := fun α =>
      α < β →
        extendByZeroT (k := k) (configLred s t ρ x hs hρ hγ) α β =
          -configLredWeights s t ρ x hs hρ hγ α β) α ?_ ?_ ?_ hlt
  · intro _
    simp [extendByZeroT_z0_left, configLredWeights, configIdxEquiv_idxZ0]
  · intro i _
    simp [extendByZeroT_z_left, configLredWeights, configIdxEquiv_idxZ]
  · intro j hj
    refine configIdx_cases (p := p) (P := fun β =>
        idxY (k := k) j < β →
          extendByZeroT (k := k) (configLred s t ρ x hs hρ hγ) (idxY j) β =
            -configLredWeights s t ρ x hs hρ hγ (idxY j) β) β ?_ ?_ ?_ hj
    · intro h
      exact (not_lt_idxZ0 _ h).elim
    · intro i h
      exact (not_lt.mpr (idxZ_lt_idxY i j).le h).elim
    · intro ℓ h
      have hjℓ : j < ℓ := (idxY_lt_idxY_iff (k := k)).1 h
      simp [extendByZeroT_y_y, configLredWeights_y_y, hjℓ]
end BN
