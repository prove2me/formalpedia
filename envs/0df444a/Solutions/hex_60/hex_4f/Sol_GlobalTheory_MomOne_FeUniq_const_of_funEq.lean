-- Prove2me | solution 1 for GlobalTheory.MomOne.FeUniq.const_of_funEq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T03:51:47.769378+00:00
-- url     : https://prove2.me/submissions/1584d38e-6052-4a77-be8a-7841e71a5e8f

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_f0.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ConstantCoeffSubstEq
import Theorems.hex_53.hex_84.Thm_GlobalTheory_MomOne_FeUniq_subst_C_eq
import Theorems.hex_0b.hex_d5.Thm_GlobalTheory_MomOne_FeUniq_constantCoeff_subst_eq
import Theorems.hex_a0.hex_d5.Thm_GlobalTheory_MomOne_FeUniq_exists_fac

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.MomOne
open scoped ComplexConjugate BigOperators Topology
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.FeUniq
variable {q : ℕ} [Fact q.Prime]
namespace GlobalTheory.MomOne.FeUniq
theorem _root_.solution (e : ℂ_[q]⟦X⟧) (m : ℕ) (he0 : constantCoeff e = 0) (he1 : ‖coeff 1 e‖ = 1)
    (hm : ‖(m : ℂ_[q])‖ < 1) (h2 : 2 ≤ m) (ρ : ℂ_[q]⟦X⟧) (hρ : ρ ≠ 0) (h : ρ.subst e = ρ ^ m) :
    ∃ c : ℂ_[q], ρ = C c ∧ c ^ (m - 1) = 1 := by
  have hs : HasSubst e := HasSubst.of_constantCoeff_zero' he0
  obtain ⟨e', he'⟩ : (X : ℂ_[q]⟦X⟧) ∣ e := X_dvd_iff.2 he0
  have h'0 : constantCoeff e' = coeff 1 e := by
    rw [he', coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply]
  have ha : coeff 1 e ≠ 0 := by
    intro h0; rw [h0, norm_zero] at he1; exact zero_ne_one he1
  have hsub : ∀ (n : ℕ) (Q : ℂ_[q]⟦X⟧), (PowerSeries.subst e (X ^ n * Q : ℂ_[q]⟦X⟧) : ℂ_[q]⟦X⟧)
      = X ^ n * (e' ^ n * PowerSeries.subst e Q) := by
    intro n Q
    rw [subst_mul hs, subst_pow hs, subst_X hs]
    have : e ^ n = X ^ n * e' ^ n := by rw [he', mul_pow]
    rw [this]; ring
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  have hc : constantCoeff ρ ≠ 0 := by
    obtain ⟨n, Q, rfl, hQ⟩ := exists_fac hρ
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa using hQ
    exfalso
    rw [hsub] at h
    have h3 : e' ^ n * PowerSeries.subst e Q = X ^ n * (Q * Q * (X ^ n * Q) ^ k) := by
      apply mul_left_cancel₀ (pow_ne_zero n (X_ne_zero (R := ℂ_[q])))
      rw [h]; ring
    have h4 := congrArg constantCoeff h3
    rw [map_mul, map_mul, map_pow, map_pow, constantCoeff_X, zero_pow hn.ne', zero_mul, h'0,
      constantCoeff_subst_eq he0] at h4
    exact mul_ne_zero (pow_ne_zero _ ha) hQ h4
  set c := constantCoeff ρ with hcd
  have hc1 : c ^ (k + 1) = 1 := by
    have h4 := congrArg constantCoeff h
    rw [constantCoeff_subst_eq he0, map_pow, ← hcd] at h4
    apply mul_left_cancel₀ hc
    rw [mul_one]
    linear_combination -h4
  refine ⟨c, ?_, hc1⟩
  by_contra hne
  obtain ⟨n, Q, hf, hQ⟩ := exists_fac (sub_ne_zero.2 hne)
  have hn : n ≠ 0 := by
    rintro rfl
    apply hQ
    rw [pow_zero, one_mul] at hf
    rw [← hf, map_sub, constantCoeff_C, ← hcd, sub_self]
  have hL : (PowerSeries.subst e ρ : ℂ_[q]⟦X⟧) = C c + X ^ n * (e' ^ n * PowerSeries.subst e Q) := by
    have : ρ = C c + X ^ n * Q := by rw [← hf]; ring
    conv_lhs => rw [this, subst_add hs, hsub, subst_C_eq hs]
  have hR : ρ ^ (k + 2) = C c +
      X ^ n * (Q * (∑ i ∈ Finset.range (k + 2), ρ ^ i * (C c : ℂ_[q]⟦X⟧) ^ (k + 2 - 1 - i))) := by
    have := geom_sum₂_mul ρ (C c : ℂ_[q]⟦X⟧) (k + 2)
    rw [hf] at this
    have h5 : (C c : ℂ_[q]⟦X⟧) ^ (k + 2) = C c := by
      rw [← map_pow, pow_succ, hc1, one_mul]
    rw [h5] at this
    linear_combination -this
  rw [hL, hR] at h
  have h3 := mul_left_cancel₀ (pow_ne_zero n (X_ne_zero (R := ℂ_[q]))) (add_left_cancel h)
  have h4 := congrArg constantCoeff h3
  rw [map_mul, map_mul, map_pow, h'0, constantCoeff_subst_eq he0, map_sum,
    Finset.sum_congr rfl (g := fun _ => (1 : ℂ_[q])), Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_one, mul_comm] at h4
  · have h5 := congrArg norm (mul_left_cancel₀ hQ h4)
    rw [norm_pow, he1, one_pow] at h5
    exact hm.ne' h5
  · intro i hi
    rw [Finset.mem_range] at hi
    rw [map_mul, map_pow, map_pow, constantCoeff_C, ← hcd, ← pow_add, ← hc1]
    congr 1; omega
end GlobalTheory.MomOne.FeUniq
