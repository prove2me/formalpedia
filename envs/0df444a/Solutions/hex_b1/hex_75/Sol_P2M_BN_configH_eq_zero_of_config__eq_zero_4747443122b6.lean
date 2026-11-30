-- Prove2me | solution 1 for P2M_BN_configH_eq_zero_of_config__eq_zero_4747443122b6
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T14:42:42.485757+00:00
-- url     : https://prove2.me/submissions/b81f6c05-79b5-4d3a-9b8c-209bbbd088d5

import Definitions.hex_ef.hex_98.Def_BN_CP_Closed
import Definitions.hex_d1.hex_4c.Def_BN_M_Schur
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Topology.Order.Basic
import Definitions.hex_d5.hex_24.Def_BN_M_GammaZero
import Theorems.hex_7b.hex_a8.Thm_BN_cVec_one
import Theorems.hex_c6.hex_db.Thm_BN_cVec_two
import Theorems.hex_20.hex_ba.Thm_BN_cVec_zero
import Theorems.hex_85.hex_b5.Thm_BN_configD_pos
import Theorems.hex_ac.hex_de.Thm_BN_configH_nonneg
import Theorems.hex_b4.hex_c1.Thm_BN_idxY_eq_iff
import Theorems.hex_cd.hex_10.Thm_BN_idxY_ne_idxZ
import Theorems.hex_7b.hex_2f.Thm_BN_idxY_ne_idxZ0
import Theorems.hex_aa.hex_92.Thm_BN_idxZ_eq_iff
import Theorems.hex_a8.hex_56.Thm_BN_idxZ_ne_idxZ0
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
import Theorems.hex_0c.hex_7f.Thm_P2M_BN_config__eq_sum_b7d7c419412f
attribute [local simp] BN.cVec_one
attribute [local simp] BN.cVec_two
attribute [local simp] BN.cVec_zero
attribute [local simp] BN.idxY_eq_iff
attribute [local simp] BN.idxY_ne_idxZ
attribute [local simp] BN.idxY_ne_idxZ0
attribute [local simp] BN.idxZ_eq_iff
attribute [local simp] BN.idxZ_ne_idxZ0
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



set_option autoImplicit true
open BN
open Matrix Finset Function Filter
open scoped Matrix Topology
variable {k p : ℕ}
set_option linter.unusedSectionVars false
noncomputable section
namespace BN
theorem _root_.solution {s t : Fin k → ℝ} {ρ x : Fin p → ℝ}
    (hs : ∀ i, 0 < s i) (hρ : ∀ j, 0 < ρ j)
    (hγ : configγ s t ρ x = 0) (i : Fin k) :
    configH t ρ x i = 0 := by
  have hsum : ∑ i, s i * configH t ρ x i / configD t ρ x i = 0 := by
    simpa [configγ_eq_sum s t hρ x] using hγ
  have hterm : s i * configH t ρ x i / configD t ρ x i = 0 :=
    (sum_eq_zero_iff_of_nonneg fun j _ =>
      div_nonneg (mul_nonneg (hs j).le (configH_nonneg t hρ x j))
        (configD_pos t hρ x j).le).1 hsum _ (mem_univ i)
  have hd : configD t ρ x i ≠ 0 := (configD_pos t hρ x i).ne'
  have hprod : s i * configH t ρ x i = 0 :=
    (div_eq_zero_iff.mp hterm).resolve_right hd
  exact (mul_eq_zero.mp hprod).resolve_left (hs i).ne'
end BN
