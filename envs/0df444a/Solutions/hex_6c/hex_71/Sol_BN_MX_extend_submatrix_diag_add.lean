-- Prove2me | solution 1 for BN.MX_extend_submatrix_diag_add
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T11:12:42.640163+00:00
-- url     : https://prove2.me/submissions/19c216f1-9346-4f43-94e5-5e6463351d1a

import Definitions.hex_ef.hex_98.Def_BN_CP_Closed
import Definitions.hex_d1.hex_4c.Def_BN_M_Schur
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Topology.Order.Basic
import Definitions.hex_d5.hex_24.Def_BN_M_GammaZero
import Theorems.hex_5c.hex_37.Thm_P2M_BN_configExtend__castSucc_089b21209123
import Theorems.hex_e6.hex_b4.Thm_P2M_BN_configExtend__last_25fc774a4db8
import Theorems.hex_7d.hex_48.Thm_BN_configExtendx_castSucc
import Theorems.hex_ec.hex_be.Thm_BN_configExtendx_last
import Theorems.hex_ad.hex_eb.Thm_BN_configIdxEmbed_lt_iff
import Theorems.hex_f6.hex_e1.Thm_BN_configIdxEmbed_lt_idxY_last
import Theorems.hex_d1.hex_20.Thm_BN_configVec_extend_embed
import Theorems.hex_ee.hex_c5.Thm_BN_sum_configIdx_extend
import Theorems.hex_d9.hex_33.Thm_BN_M_diag
import Theorems.hex_a9.hex_fc.Thm_BN_Xconfig_apply
import Theorems.hex_7b.hex_a8.Thm_BN_cVec_one
import Theorems.hex_c6.hex_db.Thm_BN_cVec_two
import Theorems.hex_20.hex_ba.Thm_BN_cVec_zero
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


attribute [local simp] BN.configExtendρ_castSucc
attribute [local simp] BN.configExtendρ_last
attribute [local simp] BN.configExtendx_castSucc
attribute [local simp] BN.configExtendx_last

set_option autoImplicit true
open BN
open Matrix Finset Function Filter
open scoped Matrix Topology
variable {k p : ℕ}
set_option linter.unusedSectionVars false
noncomputable section
namespace BN
theorem _root_.solution (s t : Fin k → ℝ) (ρ x : Fin p → ℝ)
    (ε xstar : ℝ) (α : ConfigIdx k p) :
    M (Xconfig s t (configExtendρ ρ ε) (configExtendx x xstar))
        (configIdxEmbed α) (configIdxEmbed α) =
      M (Xconfig s t ρ x) α α +
        if Xconfig s t (configExtendρ ρ ε) (configExtendx x xstar)
            (configIdxEmbed α) (idxY (Fin.last p)) < 0 then
          Xconfig s t (configExtendρ ρ ε) (configExtendx x xstar)
            (configIdxEmbed α) (idxY (Fin.last p)) ^ 2
        else 0 := by
  set Xe := Xconfig s t (configExtendρ ρ ε) (configExtendx x xstar)
  set X0 := Xconfig s t ρ x
  set e := configIdxEmbed (k := k) (p := p)
  set ystar := idxY (k := k) (Fin.last p)
  have hX : ∀ β, Xe (e α) (e β) = X0 α β := fun β => by
    simp [Xe, X0, e, Xconfig_apply, configVec_extend_embed]
  have hXt : ∀ β, Xe (e β) (e α) = X0 β α := fun β => by
    simp [Xe, X0, e, Xconfig_apply, configVec_extend_embed]
  rw [M_diag, M_diag, hX α]
  have hUp :
      ∑ q : ConfigIdx k (p + 1),
          (if e α < q ∧ Xe (e α) q < 0 then Xe (e α) q ^ 2 else 0) =
        ∑ β : ConfigIdx k p,
            (if α < β ∧ X0 α β < 0 then X0 α β ^ 2 else 0) +
          (if Xe (e α) ystar < 0 then Xe (e α) ystar ^ 2 else 0) := by
    rw [sum_configIdx_extend]
    congr 1
    · refine Fintype.sum_congr _ _ fun β => ?_
      simp only [e, configIdxEmbed_lt_iff, hX]
    · simp only [ystar, e, configIdxEmbed_lt_idxY_last, true_and]
  have hLow :
      ∑ u : ConfigIdx k (p + 1),
          (if u < e α ∧ Xe u (e α) < 0 then Xe u (e α) ^ 2 else 0) =
        ∑ β : ConfigIdx k p,
            (if β < α ∧ X0 β α < 0 then X0 β α ^ 2 else 0) := by
    rw [sum_configIdx_extend]
    have hlast :
        (if idxY (k := k) (Fin.last p) < e α ∧
            Xe (idxY (Fin.last p)) (e α) < 0 then
          Xe (idxY (Fin.last p)) (e α) ^ 2 else 0) = 0 := by
      simp [e, not_lt.mpr (configIdxEmbed_lt_idxY_last α).le]
    rw [hlast, add_zero]
    refine Fintype.sum_congr _ _ fun β => ?_
    simp only [e, configIdxEmbed_lt_iff, hXt]
  rw [hUp, hLow]
  ac_rfl
end BN
