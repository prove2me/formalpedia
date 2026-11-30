-- Prove2me | solution 1 for BN.isCompletelyPositive_M_of_tied_minimizers
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:06:42.255726+00:00
-- url     : https://prove2.me/submissions/46c27771-87cf-4eb3-80db-9b996b41b63e

import Definitions.hex_32.hex_95.Def_BN_M_Basic
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Definitions.hex_d1.hex_4c.Def_BN_M_Schur
import Definitions.hex_d5.hex_24.Def_BN_M_GammaZero
import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_ef.hex_98.Def_BN_CP_Closed
import Mathlib.Data.Fin.Tuple.Sort
import Definitions.hex_98.hex_5d.Def_BN_M_HalfPlane
import Theorems.hex_25.hex_55.Thm_BN_euclid_pos
import Theorems.hex_16.hex_90.Thm_BN_normalize_inner
import Theorems.hex_11.hex_54.Thm_BN_isCompletelyPositive_M_of_unique_minimizer
import Theorems.hex_02.hex_60.Thm_BN_det2_rotate90_of_unit
import Theorems.hex_2f.hex_fb.Thm_BN_euclid_rotate90_of_unit
import Theorems.hex_87.hex_02.Thm_BN_perturbTied_zero
import Theorems.hex_b6.hex_68.Thm_BN_continuous_gram_perturbTied
import Theorems.hex_9a.hex_52.Thm_BN_perturbTied_ne_zero
import Theorems.hex_63.hex_a6.Thm_BN_det2_perturbTied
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
    (hnz : ∀ i, z i ≠ 0)
    (hopen : ∃ w : Fin 2 → ℝ, w ≠ 0 ∧ ∀ i, 0 < w ⬝ᵥ z i)
    (hneg : ∃ i j, z i ⬝ᵥ z j < 0) (i0 : n)
    (hside : ∀ i, 0 ≤ det2 (normalize (z i0)) (z i))
    (_htied : ¬ ∀ i, det2 (normalize (z i0)) (z i) = 0 → i = i0) :
    IsCompletelyPositive (M (gram z)) := by
  obtain ⟨w, hw0, hw⟩ := hopen
  haveI : Nonempty n := ⟨i0⟩
  set u := normalize (z i0)
  have hu : u ⬝ᵥ u = 1 := normalize_inner (hnz i0)
  set v := rotate90 u
  have hv : euclid v = 1 := euclid_rotate90_of_unit hu
  have hvdet : det2 u v = 1 := det2_rotate90_of_unit hu
  let mlen := Finset.univ.inf' Finset.univ_nonempty fun i => euclid (z i)
  have hmlen : 0 < mlen := by
    obtain ⟨imin, _, himin⟩ :=
      Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i => euclid (z i))
    dsimp [mlen]
    rw [himin]
    exact euclid_pos (hnz imin)
  obtain ⟨a, b, hab⟩ := hneg
  let zε := perturbTied z i0 v
  have hgram0 : gram (zε 0) = gram z := by
    simp [zε, perturbTied_zero]
  have hf : Continuous fun ε : ℝ => gram (zε ε) a b :=
    (continuous_apply_apply a b).comp (continuous_gram_perturbTied z i0 v)
  have hneg_ev : ∀ᶠ ε in 𝓝 (0 : ℝ), gram (zε ε) a b < 0 :=
    (isOpen_lt hf continuous_const).mem_nhds (by
      simpa [zε, perturbTied_zero, gram_apply] using hab)
  let δw : ℝ :=
    if 0 ≤ w ⬝ᵥ v then 1
    else Finset.univ.inf' Finset.univ_nonempty fun i => w ⬝ᵥ z i / -(w ⬝ᵥ v)
  have hδw : 0 < δw := by
    by_cases hc : 0 ≤ w ⬝ᵥ v
    · dsimp [δw]
      rw [if_pos hc]
      norm_num
    · have hcneg : w ⬝ᵥ v < 0 := lt_of_not_ge hc
      dsimp [δw]
      rw [if_neg hc]
      obtain ⟨imin, _, himin⟩ :=
        Finset.exists_mem_eq_inf' Finset.univ_nonempty
          (fun i => w ⬝ᵥ z i / -(w ⬝ᵥ v))
      rw [himin]
      exact div_pos (hw imin) (neg_pos.mpr hcneg)
  let δ := min mlen δw
  have hδ : 0 < δ := lt_min hmlen hδw
  have hmem : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsCompletelyPositive (M (gram (zε ε))) := by
    filter_upwards [Ioo_mem_nhdsGT hδ,
      eventually_nhdsWithin_of_eventually_nhds hneg_ev] with ε hε habε
    have hε0 : 0 < ε := hε.1
    have hεδ : ε < δ := hε.2
    have hεlen : ε < mlen := hεδ.trans_le (min_le_left _ _)
    have hεδw : ε < δw := hεδ.trans_le (min_le_right _ _)
    have hnzε : ∀ i, zε ε i ≠ 0 :=
      perturbTied_ne_zero hnz hv hε0 hεlen
    have hopenε : ∃ w' : Fin 2 → ℝ, w' ≠ 0 ∧ ∀ i, 0 < w' ⬝ᵥ zε ε i := by
      refine ⟨w, hw0, fun i => ?_⟩
      by_cases hi : i = i0
      · simpa [zε, perturbTied, hi] using hw i
      · have hdot : w ⬝ᵥ zε ε i = w ⬝ᵥ z i + ε * (w ⬝ᵥ v) := by
          simp [zε, perturbTied, hi, smul_eq_mul]
        rw [hdot]
        by_cases hc : 0 ≤ w ⬝ᵥ v
        · nlinarith [hw i, hε0]
        · have hcneg : w ⬝ᵥ v < 0 := lt_of_not_ge hc
          have hle : δw ≤ w ⬝ᵥ z i / -(w ⬝ᵥ v) := by
            dsimp [δw]
            rw [if_neg hc]
            exact Finset.inf'_le _ (Finset.mem_univ i)
          have hbound : ε < w ⬝ᵥ z i / -(w ⬝ᵥ v) := hεδw.trans_le hle
          have hden : 0 < -(w ⬝ᵥ v) := neg_pos.mpr hcneg
          rw [← sub_neg_eq_add, sub_pos]
          calc
            -(ε * (w ⬝ᵥ v)) = ε * -(w ⬝ᵥ v) := by ring
            _ < (w ⬝ᵥ z i / -(w ⬝ᵥ v)) * -(w ⬝ᵥ v) :=
                  mul_lt_mul_of_pos_right hbound hden
            _ = w ⬝ᵥ z i := div_mul_cancel₀ _ hden.ne'
    have hnegε : ∃ i j, zε ε i ⬝ᵥ zε ε j < 0 := ⟨a, b, habε⟩
    have hsu := det2_perturbTied (hnz i0) hside hvdet hε0
    exact isCompletelyPositive_M_of_unique_minimizer (zε ε) hnzε hopenε hnegε i0
      hsu.1 hsu.2
  have hlim : Tendsto (fun ε => M (gram (zε ε))) (𝓝[>] 0) (𝓝 (M (gram z))) := by
    have hgram : Tendsto (fun ε => gram (zε ε)) (𝓝[>] 0) (𝓝 (gram z)) := by
      simpa [zε, perturbTied_zero] using
        tendsto_nhdsWithin_of_tendsto_nhds
          ((continuous_gram_perturbTied z i0 v).tendsto 0)
    exact (continuous_M.tendsto (gram z)).comp hgram
  exact isClosed_isCompletelyPositive.mem_of_tendsto hlim hmem
end BN
