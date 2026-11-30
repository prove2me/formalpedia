-- Prove2me | solution 1 for BN.extendByZeroT_vecMulVec_sub
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:18:45.912974+00:00
-- url     : https://prove2.me/submissions/dc6e144c-f82e-45ce-abfb-1cb456179a4b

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
import Theorems.hex_7b.hex_a8.Thm_BN_cVec_one
import Theorems.hex_c6.hex_db.Thm_BN_cVec_two
import Theorems.hex_20.hex_ba.Thm_BN_cVec_zero
import Theorems.hex_54.hex_20.Thm_BN_extendByZeroT_y_y
import Theorems.hex_d9.hex_86.Thm_BN_extendByZeroT_z0_left
import Theorems.hex_93.hex_53.Thm_BN_extendByZeroT_z0_right
import Theorems.hex_a5.hex_97.Thm_BN_extendByZeroT_z_left
import Theorems.hex_ab.hex_02.Thm_BN_extendByZeroT_z_right
import Theorems.hex_75.hex_39.Thm_BN_idxZ0_ne_idxY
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
theorem _root_.solution (j ℓ : Fin p) :
    extendByZeroT (k := k) (vecMulVec (e j - e ℓ) (e j - e ℓ)) =
      vecMulVec (e (idxY (k := k) j) - e (idxY ℓ))
        (e (idxY (k := k) j) - e (idxY ℓ)) := by
  ext α β
  refine configIdx_cases (p := p) (P := fun α =>
      extendByZeroT (k := k) (vecMulVec (e j - e ℓ) (e j - e ℓ)) α β =
        vecMulVec (e (idxY (k := k) j) - e (idxY ℓ))
          (e (idxY (k := k) j) - e (idxY ℓ)) α β) α ?_ ?_ ?_
  · simp [extendByZeroT_z0_left, vecMulVec_apply, Pi.sub_apply, e,
      Pi.single_apply, idxZ0_ne_idxY]
  · intro i
    simp [extendByZeroT_z_left, vecMulVec_apply, Pi.sub_apply, e,
      Pi.single_apply, idxZ_ne_idxY]
  · intro a
    refine configIdx_cases (p := p) (P := fun β =>
        extendByZeroT (k := k) (vecMulVec (e j - e ℓ) (e j - e ℓ)) (idxY a) β =
          vecMulVec (e (idxY (k := k) j) - e (idxY ℓ))
            (e (idxY (k := k) j) - e (idxY ℓ)) (idxY a) β) β ?_ ?_ ?_
    · simp [extendByZeroT_z0_right, vecMulVec_apply, Pi.sub_apply, e,
        Pi.single_apply, idxZ0_ne_idxY]
    · intro i
      simp [extendByZeroT_z_right, vecMulVec_apply, Pi.sub_apply, e,
        Pi.single_apply, idxZ_ne_idxY]
    · intro b
      simp [extendByZeroT_y_y, vecMulVec_apply, Pi.sub_apply, e, Pi.single_apply,
        idxY_eq_iff]
end BN
