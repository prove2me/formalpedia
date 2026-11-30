-- Prove2me | solution 1 for BN.isCompletelyPositive_M_of_closed_halfplane
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:19:12.843974+00:00
-- url     : https://prove2.me/submissions/4e49520e-5252-46d9-a588-1bd47e83cd04

import Definitions.hex_32.hex_95.Def_BN_M_Basic
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Definitions.hex_d1.hex_4c.Def_BN_M_Schur
import Definitions.hex_d5.hex_24.Def_BN_M_GammaZero
import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_ef.hex_98.Def_BN_CP_Closed
import Mathlib.Data.Fin.Tuple.Sort
import Definitions.hex_98.hex_5d.Def_BN_M_HalfPlane
import Theorems.hex_8f.hex_78.Thm_BN_euclid_inner_nonneg
import Theorems.hex_c7.hex_64.Thm_BN_isCompletelyPositive_M_of_nonneg_inners
import Theorems.hex_02.hex_aa.Thm_BN_isCompletelyPositive_M_of_open_halfplane
import Theorems.hex_74.hex_41.Thm_BN_continuous_gram_shiftBy
import Theorems.hex_8a.hex_f0.Thm_BN_shiftBy_ne_zero
import Theorems.hex_7b.hex_a8.Thm_BN_cVec_one
import Theorems.hex_c6.hex_db.Thm_BN_cVec_two
import Theorems.hex_20.hex_ba.Thm_BN_cVec_zero
import Theorems.hex_7d.hex_48.Thm_BN_configExtendx_castSucc
import Theorems.hex_ec.hex_be.Thm_BN_configExtendx_last
import Theorems.hex_18.hex_24.Thm_BN_continuous_M
import Theorems.hex_b4.hex_c1.Thm_BN_idxY_eq_iff
import Theorems.hex_cd.hex_10.Thm_BN_idxY_ne_idxZ
import Theorems.hex_7b.hex_2f.Thm_BN_idxY_ne_idxZ0
import Theorems.hex_aa.hex_92.Thm_BN_idxZ_eq_iff
import Theorems.hex_a8.hex_56.Thm_BN_idxZ_ne_idxZ0
import Theorems.hex_5a.hex_74.Thm_BN_isClosed_isCompletelyPositive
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
import Theorems.hex_5c.hex_37.Thm_P2M_BN_configExtend__castSucc_089b21209123
import Theorems.hex_e6.hex_b4.Thm_P2M_BN_configExtend__last_25fc774a4db8
attribute [local simp] BN.cVec_one
attribute [local simp] BN.cVec_two
attribute [local simp] BN.cVec_zero
attribute [local simp] BN.configExtendx_castSucc
attribute [local simp] BN.configExtendx_last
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
attribute [local simp] P2M_BN_configExtend__castSucc_089b21209123
attribute [local simp] P2M_BN_configExtend__last_25fc774a4db8



set_option autoImplicit true
open Matrix Filter
open scoped Matrix Topology
open BN
variable {n : Type*} [Fintype n] [DecidableEq n] [LinearOrder n]
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 400000
namespace BN
theorem _root_.solution (z : n → Fin 2 → ℝ)
    {w : Fin 2 → ℝ} (hw : w ≠ 0) (hwz : ∀ i, 0 ≤ w ⬝ᵥ z i) :
    IsCompletelyPositive (M (gram z)) := by
  by_cases hnn : ∀ i j, 0 ≤ z i ⬝ᵥ z j
  · exact isCompletelyPositive_M_of_nonneg_inners z hnn
  · let zε : ℝ → n → Fin 2 → ℝ := fun ε i => z i + ε • w
    have hnzε : ∀ ε, 0 < ε → ∀ i, zε ε i ≠ 0 :=
      fun ε hε i => shiftBy_ne_zero z hw hwz hε i
    have hopenε : ∀ ε, 0 < ε →
        ∃ w' : Fin 2 → ℝ, w' ≠ 0 ∧ ∀ i, 0 < w' ⬝ᵥ zε ε i := by
      intro ε hε
      refine ⟨w, hw, fun i => ?_⟩
      have : w ⬝ᵥ zε ε i = w ⬝ᵥ z i + ε * (w ⬝ᵥ w) := by
        simp [zε, smul_eq_mul]
      rw [this]
      have hw2 : 0 < w ⬝ᵥ w :=
        lt_of_le_of_ne (euclid_inner_nonneg w) fun h0 =>
          hw (dotProduct_self_eq_zero.mp h0.symm)
      nlinarith [hwz i]
    have hmem : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        IsCompletelyPositive (M (gram (zε ε))) :=
      eventually_of_mem self_mem_nhdsWithin fun ε hε =>
        isCompletelyPositive_M_of_open_halfplane (zε ε) (hnzε ε hε) (hopenε ε hε)
    have hlim : Tendsto (fun ε => M (gram (zε ε))) (𝓝[>] 0) (𝓝 (M (gram z))) := by
      have hgram : Tendsto (fun ε => gram (zε ε)) (𝓝[>] 0) (𝓝 (gram z)) := by
        have hz0 : (fun i => z i + (0 : ℝ) • w) = z := by
          ext i; simp
        simpa [zε, hz0] using
          tendsto_nhdsWithin_of_tendsto_nhds
            ((continuous_gram_shiftBy z w).tendsto 0)
      exact (continuous_M.tendsto (gram z)).comp hgram
    exact isClosed_isCompletelyPositive.mem_of_tendsto hlim hmem
end BN
