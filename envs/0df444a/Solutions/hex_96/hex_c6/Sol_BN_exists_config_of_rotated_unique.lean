-- Prove2me | solution 1 for BN.exists_config_of_rotated_unique
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T11:37:32.512083+00:00
-- url     : https://prove2.me/submissions/fb0d7681-b76d-4a33-a149-b36ff29d568f

import Definitions.hex_32.hex_95.Def_BN_M_Basic
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Definitions.hex_d1.hex_4c.Def_BN_M_Schur
import Definitions.hex_d5.hex_24.Def_BN_M_GammaZero
import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_ef.hex_98.Def_BN_CP_Closed
import Mathlib.Data.Fin.Tuple.Sort
import Definitions.hex_98.hex_5d.Def_BN_M_HalfPlane
import Theorems.hex_56.hex_90.Thm_BN_eq_zVec_coords
import Theorems.hex_24.hex_26.Thm_BN_eq_yVec_coords
import Theorems.hex_88.hex_cd.Thm_BN_not_mem_configLeft_of_z0
import Theorems.hex_22.hex_8a.Thm_BN_mem_configLeft_iff
import Theorems.hex_ba.hex_6b.Thm_BN_mem_configRight_iff
import Theorems.hex_e8.hex_f4.Thm_BN_mem_configRight_of_not_left
import Theorems.hex_7b.hex_a8.Thm_BN_cVec_one
import Theorems.hex_c6.hex_db.Thm_BN_cVec_two
import Theorems.hex_20.hex_ba.Thm_BN_cVec_zero
import Theorems.hex_7d.hex_48.Thm_BN_configExtendx_castSucc
import Theorems.hex_ec.hex_be.Thm_BN_configExtendx_last
import Theorems.hex_72.hex_85.Thm_BN_configVec_y
import Theorems.hex_d6.hex_c5.Thm_BN_configVec_z
import Theorems.hex_50.hex_22.Thm_BN_configVec_z0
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
theorem _root_.solution (z : n → Fin 2 → ℝ) (i0 : n)
    (hz0 : z i0 = z0) (hup : ∀ i, i ≠ i0 → 0 < z i 1)
    (hleft : ∃ i, z i 0 < 0) :
    ∃ (k p : ℕ) (_ : 0 < k) (s t : Fin k → ℝ) (ρ x : Fin p → ℝ)
      (e : n ≃ ConfigIdx k p),
      (∀ i, 0 < s i) ∧ (∀ i, 0 < t i) ∧ (∀ j, 0 < ρ j) ∧ (∀ j, 0 ≤ x j) ∧
        ∀ i, z i = configVec s t ρ x (e i) := by
  let left := configLeft z
  let right := configRight z i0
  let k := left.card
  let p := right.card
  have hleftNE : left.Nonempty := by
    obtain ⟨i, hi⟩ := hleft
    exact ⟨i, mem_configLeft_iff.mpr hi⟩
  have hk : 0 < k := Finset.card_pos.mpr hleftNE
  have hi0L : i0 ∉ left := not_mem_configLeft_of_z0 hz0
  let eL : {i // i ∈ left} ≃ Fin k := (left.orderIsoOfFin rfl).toEquiv.symm
  let eR : {j // j ∈ right} ≃ Fin p := (right.orderIsoOfFin rfl).toEquiv.symm
  let s : Fin k → ℝ := fun i => z (eL.symm i) 0 ^ 2
  let t : Fin k → ℝ := fun i => z (eL.symm i) 1 / -z (eL.symm i) 0
  let ρ : Fin p → ℝ := fun j => z (eR.symm j) 1 ^ 2
  let x : Fin p → ℝ := fun j => z (eR.symm j) 0 / z (eR.symm j) 1
  have hs : ∀ i, 0 < s i := by
    intro i
    exact sq_pos_of_ne_zero (mem_configLeft_iff.mp (eL.symm i).property).ne
  have ht : ∀ i, 0 < t i := by
    intro i
    have hmem := (eL.symm i).property
    have hneg := mem_configLeft_iff.mp hmem
    have hne : (eL.symm i : n) ≠ i0 := fun h => hi0L (h ▸ hmem)
    exact div_pos (hup _ hne) (neg_pos.mpr hneg)
  have hρ : ∀ j, 0 < ρ j := by
    intro j
    exact sq_pos_of_pos (hup _ (mem_configRight_iff.mp (eR.symm j).property).1)
  have hx : ∀ j, 0 ≤ x j := by
    intro j
    have hr := mem_configRight_iff.mp (eR.symm j).property
    exact div_nonneg hr.2 (hup _ hr.1).le
  let fromIdx : ConfigIdx k p → n := fun α =>
    match configIdxEquiv k p α with
    | Sum.inl none => i0
    | Sum.inl (some i) => (eL.symm i : n)
    | Sum.inr j => (eR.symm j : n)
  let toIdx : n → ConfigIdx k p := fun i =>
    if hi0 : i = i0 then idxZ0
    else if hl : i ∈ left then idxZ (eL ⟨i, hl⟩)
    else idxY (eR ⟨i, mem_configRight_of_not_left hi0 hl⟩)
  have hleft_inv : ∀ i, fromIdx (toIdx i) = i := by
    intro i
    by_cases hi0 : i = i0
    · subst hi0
      simp [toIdx, fromIdx, idxZ0]
    · by_cases hl : i ∈ left
      · simp [toIdx, fromIdx, idxZ, hi0, hl]
      · simp [toIdx, fromIdx, idxY, hi0, hl]
  have hright_inv : ∀ α, toIdx (fromIdx α) = α := by
    intro α
    rw [← (configIdxEquiv k p).symm_apply_apply α]
    rcases hα : configIdxEquiv k p α with o | j
    · rcases o with _ | i
      · simp [fromIdx, toIdx, idxZ0]
      · have hl : (eL.symm i : n) ∈ left := (eL.symm i).property
        have hi0 : (eL.symm i : n) ≠ i0 := fun h => hi0L (h ▸ hl)
        simp [fromIdx, toIdx, idxZ, hi0, hl]
    · have hr : (eR.symm j : n) ∈ right := (eR.symm j).property
      have hi0 : (eR.symm j : n) ≠ i0 := (mem_configRight_iff.mp hr).1
      have hl : (eR.symm j : n) ∉ left := fun hL =>
        not_lt.mpr (mem_configRight_iff.mp hr).2 (mem_configLeft_iff.mp hL)
      simp [fromIdx, toIdx, idxY, hi0, hl]
  let e : n ≃ ConfigIdx k p := ⟨toIdx, fromIdx, hleft_inv, hright_inv⟩
  refine ⟨k, p, hk, s, t, ρ, x, e, hs, ht, hρ, hx, ?_⟩
  intro i
  by_cases hi0 : i = i0
  · rw [hi0]
    change z i0 = configVec s t ρ x (toIdx i0)
    simp [toIdx, configVec_z0]
    exact hz0
  · by_cases hl : i ∈ left
    · change z i = configVec s t ρ x (toIdx i)
      simp [toIdx, hi0, hl, configVec_z]
      refine eq_zVec_coords s t (eL ⟨i, hl⟩) (mem_configLeft_iff.mp hl) ?_ ?_
      · simp [s]
      · simp [t]
    · have hr : i ∈ right := mem_configRight_of_not_left hi0 hl
      change z i = configVec s t ρ x (toIdx i)
      simp [toIdx, hi0, hl, configVec_y]
      refine eq_yVec_coords ρ x (eR ⟨i, hr⟩) (hup i hi0) ?_ ?_
      · simp [ρ]
      · simp [x]
end BN
