-- Prove2me | solution 1 for GlobalTheory.SubringSeries.exp_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T01:19:47.328797+00:00
-- url     : https://prove2.me/submissions/d45f81c4-2035-4548-919c-e71c1fe9e670

import Mathlib
import Definitions.hex_9f.hex_8d.Def_Formalism_FormalGroupWitt_FormalGroupWittProofs_EqSingleOfDegreeEqOne
import Definitions.hex_b9.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LogSubstExpSubOne
import Theorems.hex_61.hex_77.Thm_GlobalTheory_SubringSeries_constantCoeff_frob
import Theorems.hex_08.hex_46.Thm_GlobalTheory_SubringSeries_frob_psubst
import Theorems.hex_ca.hex_d4.Thm_GlobalTheory_SubringSeries_hasOrd_frob
import Theorems.hex_23.hex_66.Thm_GlobalTheory_SubringSeries_frob_congr
import Theorems.hex_4e.hex_6a.Thm_GlobalTheory_SubringSeries_funEq_mem
import Theorems.hex_a3.hex_ff.Thm_GlobalTheory_SubringSeries_log_subst_exp_sub_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SubringSeries
open MvPowerSeries Formalism.FG.InjVAux
variable {K : Type} [Field K] {κ : Type}
variable {A : Subring K}
namespace GlobalTheory.SubringSeries
theorem _root_.solution [CharZero K] {p : ℕ} [hp : Fact p.Prime] {σ : K →+* K} (hu : ¬ IsUnit (p : A))
    (hσ : ∀ x ∈ A, ∃ y ∈ A, σ x = x ^ p + p * y) (hinv : ∀ n : ℕ, ¬ p ∣ n → (n : K)⁻¹ ∈ A)
    {H : MvPowerSeries κ K} (h0 : constantCoeff H = 0)
    (hH : H - C (p : K)⁻¹ * frob p hp.out.ne_zero σ κ H ∈ intS A κ) :
    (PowerSeries.exp K).subst H ∈ intS A κ := by
  have hp0 := hp.out.ne_zero
  have hpK : (p : K) ≠ 0 := Nat.cast_ne_zero.2 hp0
  have hS := PowerSeries.HasSubst.of_constantCoeff_zero h0
  have hsg : ∀ n : ℕ, (-1 : K) ^ n ∈ A := fun n => A.pow_mem (A.neg_mem A.one_mem) n
  have hc : ∀ n : ℕ, PowerSeries.coeff n (PowerSeries.log K) = (-1) ^ (n + 1) * (n : K)⁻¹ := fun n => by
    rw [PowerSeries.coeff_log]
    split_ifs with h
    · simp [h]
    · simp [div_eq_mul_inv]
  have e : (PowerSeries.log K).subst ((PowerSeries.exp K - 1).subst H) = H := by
    rw [← PowerSeries.subst_comp_subst_apply PowerSeries.HasSubst.exp_sub_one hS, log_subst_exp_sub_one,
      PowerSeries.subst_X hS]
  have key : (PowerSeries.exp K - 1).subst H ∈ intS A κ := by
    refine funEq_mem hp0 hp0 PowerSeries.coeff_one_log (fun n => ?_) (fun n => ?_) (frob p hp0 σ κ)
      (fun P => constantCoeff_frob) (fun P hP => by rw [frob_psubst hP, PowerSeries.map_log])
      (fun P => frob_congr hu hσ) (fun D N => hasOrd_frob hp.out.two_le (by omega))
      (PowerSeries.constantCoeff_subst_eq_zero h0 _ (by simp)) (by rwa [e])
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact ⟨0, by simp, by simp [hc]⟩
      obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' p hp.out.ne_one
      refine ⟨k, dvd_mul_right _ _, ?_⟩
      rw [hc]
      convert A.mul_mem (hsg (p ^ k * m + 1)) (hinv m hm) using 1
      push_cast
      field_simp
    · rw [map_sub, PowerSeries.coeff_smul, PowerSeries.coeff_subst_X_pow hp0, hc]
      split_ifs with h
      · obtain ⟨m, rfl⟩ := h
        rw [Nat.mul_div_cancel_left _ hp.out.pos, hc]
        rcases hp.out.eq_two_or_odd' with rfl | ho
        · rcases Nat.even_or_odd m with hm | hm
          · convert A.zero_mem
            simp [pow_succ, hm.neg_one_pow, pow_mul]
            ring
          · convert A.neg_mem (hinv m (fun h => (Nat.not_even_iff_odd.2 hm) (even_iff_two_dvd.2 h)))
            simp [pow_succ, hm.neg_one_pow, pow_mul]
            ring
        · convert A.zero_mem
          simp [pow_succ, ho.neg_one_pow, pow_mul]
          ring
      · simpa using A.mul_mem (hsg (n + 1)) (hinv n h)
  rw [PowerSeries.subst_sub hS, ← PowerSeries.coe_substAlgHom hS, map_one] at key
  have := (intS A κ).add_mem key (intS A κ).one_mem
  rwa [sub_add_cancel, PowerSeries.coe_substAlgHom] at this
end GlobalTheory.SubringSeries
