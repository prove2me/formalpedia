-- Prove2me | solution 1 for BN.configLred_mulVec_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:33:13.412138+00:00
-- url     : https://prove2.me/submissions/0218f66a-38c1-4a08-81a9-d31c1116a64c

import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Definitions.hex_e9.hex_b1.Def_BN_Kernel_Main
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Definitions.hex_f0.hex_9d.Def_BN_M_Elim
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Definitions.hex_d1.hex_4c.Def_BN_M_Schur
import Theorems.hex_aa.hex_92.Thm_BN_idxZ_eq_iff
import Theorems.hex_b4.hex_c1.Thm_BN_idxY_eq_iff
import Theorems.hex_a8.hex_56.Thm_BN_idxZ_ne_idxZ0
import Theorems.hex_7b.hex_2f.Thm_BN_idxY_ne_idxZ0
import Theorems.hex_cd.hex_10.Thm_BN_idxY_ne_idxZ
import Theorems.hex_17.hex_3c.Thm_BN_configLEE_isUnit
import Theorems.hex_ac.hex_6c.Thm_BN_configL_mulVec_one
import Theorems.hex_e6.hex_ba.Thm_BN_configLEE_mulVec_one_add
import Theorems.hex_50.hex_be.Thm_BN_configLTT_mulVec_one_add
import Theorems.hex_7b.hex_a8.Thm_BN_cVec_one
import Theorems.hex_c6.hex_db.Thm_BN_cVec_two
import Theorems.hex_20.hex_ba.Thm_BN_cVec_zero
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
    (hγ : 0 < configγ s t ρ x) :
    configLred s t ρ x hs hρ hγ *ᵥ (1 : Fin p → ℝ) = 0 := by
  haveI := (configLEE_isUnit s t ρ x hs hρ hγ).invertible
  have hz : configL s t ρ x *ᵥ (1 : ConfigIdx k p → ℝ) = 0 :=
    configL_mulVec_one s t ρ x
  have hE : configLEE s t ρ x *ᵥ (1 : Option (Fin k) → ℝ) =
      -(configLET s t ρ x *ᵥ (1 : Fin p → ℝ)) := by
    ext a
    have := configLEE_mulVec_one_add s t ρ x a
    simp only [hz, Pi.zero_apply] at this
    simpa [Pi.neg_apply] using add_eq_zero_iff_eq_neg.mp this
  have hT : configLTT s t ρ x *ᵥ (1 : Fin p → ℝ) =
      -(configLTE s t ρ x *ᵥ (1 : Option (Fin k) → ℝ)) := by
    ext j
    have := configLTT_mulVec_one_add s t ρ x j
    simp only [hz, Pi.zero_apply] at this
    simpa [Pi.neg_apply] using add_eq_zero_iff_eq_neg.mp this
  have hcancel :
      (configLEE s t ρ x)⁻¹ *ᵥ configLET s t ρ x *ᵥ (1 : Fin p → ℝ) =
        -(1 : Option (Fin k) → ℝ) := by
    have hI : (configLEE s t ρ x)⁻¹ *ᵥ configLEE s t ρ x *ᵥ
        (1 : Option (Fin k) → ℝ) = 1 := by
      rw [mulVec_mulVec, inv_mul_of_invertible, one_mulVec]
    have := congrArg ((configLEE s t ρ x)⁻¹ *ᵥ ·) hE
    rw [hI, mulVec_neg] at this
    exact neg_eq_iff_eq_neg.mp this.symm
  simp only [configLred, sub_mulVec]
  rw [hT]
  have hassoc :
      (configLTE s t ρ x * (configLEE s t ρ x)⁻¹ * configLET s t ρ x) *ᵥ
          (1 : Fin p → ℝ) =
        configLTE s t ρ x *ᵥ (configLEE s t ρ x)⁻¹ *ᵥ
          configLET s t ρ x *ᵥ (1 : Fin p → ℝ) := by
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]
  rw [hassoc, hcancel]
  simp [mulVec_neg]
end BN
