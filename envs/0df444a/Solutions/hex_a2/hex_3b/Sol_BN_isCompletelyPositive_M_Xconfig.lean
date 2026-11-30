-- Prove2me | solution 1 for BN.isCompletelyPositive_M_Xconfig
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T11:13:36.899134+00:00
-- url     : https://prove2.me/submissions/65c129b2-6d99-40aa-b41d-ad7b388ce922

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
import Theorems.hex_68.hex_9c.Thm_BN_isCompletelyPositive_extend_configC1
import Theorems.hex_7a.hex_2c.Thm_BN_M_eq_elimC0_add_C1_add_Lred
import Theorems.hex_e5.hex_ae.Thm_BN_configLredWeights_nonneg
import Theorems.hex_b5.hex_2d.Thm_BN_IsCompletelyPositive_add_weightedLaplacian
import Theorems.hex_33.hex_0d.Thm_BN_extend_configLred_eq_weightedLaplacian
import Theorems.hex_14.hex_a0.Thm_BN_IsCompletelyPositive_add
import Theorems.hex_cf.hex_ad.Thm_BN_M_nonneg
import Theorems.hex_c1.hex_04.Thm_BN_Xconfig_posSemidef
import Theorems.hex_7b.hex_a8.Thm_BN_cVec_one
import Theorems.hex_c6.hex_db.Thm_BN_cVec_two
import Theorems.hex_20.hex_ba.Thm_BN_cVec_zero
import Theorems.hex_79.hex_f5.Thm_BN_isCompletelyPositive_elimC0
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
theorem _root_.solution (hs : ∀ i, 0 < s i) (ht : ∀ i, 0 < t i)
    (hmono : Monotone t) (hρ : ∀ j, 0 < ρ j) (hx : ∀ j, 0 ≤ x j)
    (hγ : 0 < configγ s t ρ x) :
    IsCompletelyPositive (M (Xconfig s t ρ x)) := by
  have hC0 : IsCompletelyPositive (elimC0 s t ρ x) :=
    isCompletelyPositive_elimC0 s t ρ x hs ht hmono hρ hx
  have hC1 : IsCompletelyPositive (extendByZeroT (k := k) (configC1 s t ρ x)) :=
    isCompletelyPositive_extend_configC1 s t ρ x hs ht hmono hρ hx hγ
  have hC : IsCompletelyPositive
      (elimC0 s t ρ x + extendByZeroT (k := k) (configC1 s t ρ x)) :=
    hC0.add hC1
  have hM := M_eq_elimC0_add_C1_add_Lred s t ρ x hs ht hρ hx hγ
  have hL := extend_configLred_eq_weightedLaplacian s t ρ x hs hρ hγ
  have hnn : ∀ α β,
      0 ≤
        (elimC0 s t ρ x + extendByZeroT (k := k) (configC1 s t ρ x) +
            weightedLaplacian (configLredWeights s t ρ x hs hρ hγ)) α β := by
    intro α β
    have : 0 ≤ M (Xconfig s t ρ x) α β :=
      M_nonneg (Xconfig_posSemidef s t ρ x) α β
    simpa [hM, hL, Matrix.add_apply] using this
  have hCP := hC.add_weightedLaplacian
    (fun α β hαβ => configLredWeights_nonneg s t ρ x hs hρ hγ α β hαβ) hnn
  rw [hM, hL]
  exact hCP
end BN
