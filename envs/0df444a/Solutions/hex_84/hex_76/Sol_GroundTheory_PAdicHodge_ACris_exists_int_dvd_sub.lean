-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ACris.exists_int_dvd_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T15:52:09.901696+00:00
-- url     : https://prove2.me/submissions/31a8a80e-dc12-48ff-bf8f-43adedd14059

import Mathlib
import Definitions.hex_1b.hex_e5.Def_GroundTheory_PAdicHodge_FundamentalSeqSurj
import Definitions.hex_49.hex_3c.Def_GroundTheory_PAdicHodge_FundamentalSeqFixed
import Theorems.hex_10.hex_61.Thm_P2M_GroundTheory_PAdicHodge_ACris_natCast_p_ne_zero__c3333374eb57
import Theorems.hex_e7.hex_a5.Thm_GroundTheory_PAdicHodge_ACris_exists_natCast_dvd_sub_of_dvd_pow_sub
import Theorems.hex_fe.hex_e8.Thm_GroundTheory_PAdicHodge_IsRegular_coe_basisOfIsAdmissible
import Theorems.hex_b9.hex_be.Thm_GroundTheory_PAdicHodge_coe_toInvariantRing
import Theorems.hex_42.hex_12.Thm_GroundTheory_PAdicHodge_normTrace_zero
import Theorems.hex_74.hex_4e.Thm_GroundTheory_PAdicHodge_seriesEval_X
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
import Theorems.hex_3a.hex_ed.Thm_P2M_GroundTheory_PAdicHodge_normTraceF__apply_b99e2e848285
import Theorems.hex_ad.hex_46.Thm_P2M_GroundTheory_PAdicHodge_normTrace__apply_81a03c79b867
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.IsRegular.coe_basisOfIsAdmissible
attribute [local simp] GroundTheory.PAdicHodge.coe_toInvariantRing
attribute [local simp] GroundTheory.PAdicHodge.normTrace_zero
attribute [local simp] GroundTheory.PAdicHodge.seriesEval_X
attribute [local simp] GroundTheory.PAdicHodge.tiltMap_algebraMap
attribute [local simp] P2M_GroundTheory_PAdicHodge_normTraceF__apply_b99e2e848285
attribute [local simp] P2M_GroundTheory_PAdicHodge_normTrace__apply_81a03c79b867



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open _root_.WittVector Polynomial
open GroundTheory.PAdicHodge.ACris
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝒪" => normInteger ℂ_[p]
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔭" => Ideal.span {(p : ACris ℂ_[p] p)}
local notation "θdR" => IsPerfectoidField.thetaBDeRhamPlusField (K := ℂ_[p]) p
set_option maxHeartbeats 1600000
namespace GroundTheory.PAdicHodge.ACris
theorem _root_.solution (m : ℕ) : ∀ v : 𝒪, (∃ c : ℕ → 𝒪, ∀ k : ℕ,
    (p : 𝒪) ^ m ∣ v - ∑ i ∈ Finset.range m, (p : 𝒪) ^ i * c i ^ p ^ k) →
    ∃ z : ℤ, (p : 𝒪) ^ m ∣ v - z := by
  induction m with
  | zero => intro v _; exact ⟨0, by simp⟩
  | succ m ih =>
    rintro v ⟨c, hc⟩
    have h0 : ∀ k, (p : 𝒪) ∣ v - c 0 ^ p ^ k := fun k => by
      have h := (dvd_pow_self (p : 𝒪) m.succ_ne_zero).trans (hc k)
      rw [Finset.sum_range_succ', pow_zero, one_mul] at h
      have hs : (p : 𝒪) ∣ ∑ i ∈ Finset.range m, (p : 𝒪) ^ (i + 1) * c (i + 1) ^ p ^ k :=
        Finset.dvd_sum fun i _ => Dvd.dvd.mul_right (dvd_pow_self _ i.succ_ne_zero) _
      convert dvd_add h hs using 1
      ring
    have hv1 : (p : 𝒪) ∣ v ^ p - v := by
      have e1 : (p : 𝒪) ∣ v ^ p - c 0 ^ p := by
        have h := dvd_sub_pow_of_dvd_sub (by simpa using h0 0) 1
        rw [pow_one] at h
        exact (dvd_pow_self (p : 𝒪) two_ne_zero).trans h
      have e2 := h0 1
      rw [pow_one] at e2
      convert dvd_sub e1 e2 using 1
      ring
    obtain ⟨a, hap, ha⟩ := exists_natCast_dvd_sub_of_dvd_pow_sub hv1
    have hca : (p : 𝒪) ∣ c 0 - a := by
      have h := h0 0
      rw [pow_zero, pow_one] at h
      convert dvd_sub ha h using 1
      ring
    have hfa : (p : 𝒪) ∣ (a : 𝒪) ^ p - a := by
      have hz : (p : ℤ) ∣ (a : ℤ) ^ p - a := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        rw [ZMod.pow_card, sub_self]
      have := map_dvd (Int.castRingHom 𝒪) hz
      simpa using this
    have hak : ∀ j, (p : 𝒪) ^ (m + 1) ∣ (a : 𝒪) ^ p ^ (m + j) - (a : 𝒪) ^ p ^ m := by
      intro j
      induction j with
      | zero => simp
      | succ j ihj =>
        have h1 := dvd_sub_pow_of_dvd_sub hfa (m + j)
        have e : ((a : 𝒪) ^ p) ^ p ^ (m + j) = (a : 𝒪) ^ p ^ (m + (j + 1)) := by
          rw [← pow_mul, ← pow_succ']
          rfl
        rw [e] at h1
        have h2 := (pow_dvd_pow (p : 𝒪) (by omega : m + 1 ≤ m + j + 1)).trans h1
        convert dvd_add h2 ihj using 1
        ring
    have hk : ∀ j, (p : 𝒪) ^ (m + 1) ∣ (v - (a : 𝒪) ^ p ^ m) -
        (p : 𝒪) * ∑ i ∈ Finset.range m, (p : 𝒪) ^ i * c (i + 1) ^ p ^ (m + j) := by
      intro j
      have h1 := hc (m + j)
      rw [Finset.sum_range_succ', pow_zero, one_mul] at h1
      have h2 : (p : 𝒪) ^ (m + 1) ∣ c 0 ^ p ^ (m + j) - (a : 𝒪) ^ p ^ (m + j) :=
        (pow_dvd_pow _ (by omega)).trans (dvd_sub_pow_of_dvd_sub hca (m + j))
      convert dvd_add (dvd_add h1 h2) (hak j) using 1
      simp only [Finset.mul_sum, ← mul_assoc, ← pow_succ']
      ring
    have hpz : (p : 𝒪) ∣ v - (a : 𝒪) ^ p ^ m := by
      have h := dvd_add ((dvd_pow_self (p : 𝒪) m.succ_ne_zero).trans (hk 0))
        (dvd_mul_right (p : 𝒪) (∑ i ∈ Finset.range m, (p : 𝒪) ^ i * c (i + 1) ^ p ^ (m + 0)))
      rwa [sub_add_cancel] at h
    obtain ⟨v', hv'⟩ := hpz
    have hv'c : ∀ k, (p : 𝒪) ^ m ∣
        v' - ∑ i ∈ Finset.range m, (p : 𝒪) ^ i * (c (i + 1) ^ p ^ m) ^ p ^ k := by
      intro k
      have h := hk k
      rw [hv', ← mul_sub, pow_succ'] at h
      have h' := (mul_dvd_mul_iff_left natCast_p_ne_zero').1 h
      have e : ∀ i, c (i + 1) ^ p ^ (m + k) = (c (i + 1) ^ p ^ m) ^ p ^ k := fun i => by
        rw [pow_add, pow_mul]
      simp only [e] at h'
      exact h'
    obtain ⟨z', hz'⟩ := ih v' ⟨fun i => c (i + 1) ^ p ^ m, hv'c⟩
    refine ⟨(a : ℤ) ^ p ^ m + p * z', ?_⟩
    have e : v - (((a : ℤ) ^ p ^ m + p * z' : ℤ) : 𝒪) = (p : 𝒪) * (v' - z') := by
      push_cast
      linear_combination hv'
    rw [e, pow_succ']
    exact mul_dvd_mul_left _ hz'
end GroundTheory.PAdicHodge.ACris
