-- Prove2me | solution 1 for RecoveryStorage3SUM.PR.out_fits
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T10:48:14.620302+00:00
-- url     : https://prove2.me/submissions/8ccd7afa-2164-495a-bc42-a95d22bfe8ea

import Mathlib
import Definitions.hex_06.hex_02.Def_RecoveryStorage3SUM_PR
import Theorems.hex_a4.hex_24.Thm_RecoveryStorage3SUM_Variant_space

set_option autoImplicit false

namespace RS3_PR2O

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.PR RS3_RR

theorem lg_ge2 (n : ℕ) : 2 ≤ Nat.log 2 (n + 2) + 1 := by
  have : 1 ≤ Nat.log 2 (n + 2) := Nat.le_log_of_pow_le (by norm_num) (by omega)
  omega

theorem lt_pow_lg (n : ℕ) : n + 2 < 2 ^ (Nat.log 2 (n + 2) + 1) :=
  Nat.lt_pow_succ_log_self (by norm_num) _

theorem lg_le (n : ℕ) : Nat.log 2 (n + 2) + 1 ≤ n + 2 := by
  have h1 := Nat.pow_log_le_self 2 (show n + 2 ≠ 0 by omega)
  have h2 : Nat.log 2 (n + 2) < 2 ^ Nat.log 2 (n + 2) := Nat.lt_two_pow_self
  omega

/-- `M * b * (n+2)^d < 2^(b lg - k)` for large `b`. -/
theorem keyb (M d k b : ℕ) (hb : M + 2 * d + k + 1 ≤ b) (n : ℕ) :
    M * b * (n + 2) ^ d < 2 ^ (wordWidth b n - k) := by
  set l := Nat.log 2 (n + 2) + 1 with hl
  have hl2 : 2 ≤ l := lg_ge2 n
  have hx : (n + 2) ^ d ≤ 2 ^ (l * d) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left (lt_pow_lg n).le d
  have hM : M < 2 ^ M := Nat.lt_two_pow_self
  have hB : b < 2 ^ b := Nat.lt_two_pow_self
  have hw : wordWidth b n = b * l := rfl
  clear_value l
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
  have hex : M + b + (m + 1) * d ≤ b * (m + 1) - k := by
    have h1 : (M + 2 * d + k + 1) * m ≤ b * m := Nat.mul_le_mul_right _ hb
    have hm : 1 ≤ m := by omega
    have h2 : M ≤ M * m := Nat.le_mul_of_pos_right M hm
    have h3 : k ≤ k * m := Nat.le_mul_of_pos_right k hm
    have h5 : d ≤ d * m := Nat.le_mul_of_pos_right d hm
    have h4 : (M + 2 * d + k + 1) * m = M * m + d * m + d * m + k * m + m := by ring
    have h6 : b * (m + 1) = b * m + b := by ring
    have h7 : (m + 1) * d = d * m + d := by ring
    omega
  rw [hw]
  calc M * b * (n + 2) ^ d ≤ M * b * 2 ^ ((m + 1) * d) := by gcongr
    _ < 2 ^ M * 2 ^ b * 2 ^ ((m + 1) * d) := by
        apply Nat.mul_lt_mul_of_pos_right _ (by positivity)
        calc M * b ≤ M * 2 ^ b := Nat.mul_le_mul_left _ hB.le
          _ < 2 ^ M * 2 ^ b := Nat.mul_lt_mul_of_pos_right hM (by positivity)
    _ = 2 ^ (M + b + (m + 1) * d) := by rw [pow_add, pow_add]
    _ ≤ 2 ^ (b * (m + 1) - k) := Nat.pow_le_pow_right (by norm_num) hex

theorem len_le (C : ℝ) (hC : 0 < C) (a c e n len : ℕ)
    (h : (len : ℝ) * ((1 * (Nat.log 2 (n + 2) + 1) : ℕ) : ℝ) ≤
      softBound C (2 - (a : ℝ) / c) e n) :
    len ≤ ⌈C⌉₊ * (n + 2) ^ (e + 2) := by
  have hx1 : (1 : ℝ) ≤ (n : ℝ) + 2 := by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
  have hx0 : (0 : ℝ) < (n : ℝ) + 2 := by linarith
  have hl : (1 : ℝ) ≤ ((1 * (Nat.log 2 (n + 2) + 1) : ℕ) : ℝ) := by
    exact_mod_cast (show 1 ≤ 1 * (Nat.log 2 (n + 2) + 1) by omega)
  have h1 : (len : ℝ) ≤ softBound C (2 - (a : ℝ) / c) e n := by
    have : (len : ℝ) ≤ (len : ℝ) * ((1 * (Nat.log 2 (n + 2) + 1) : ℕ) : ℝ) :=
      le_mul_of_one_le_right (Nat.cast_nonneg _) hl
    linarith
  have hac : 0 ≤ (a : ℝ) / c := by positivity
  have h2 : ((n : ℝ) + 2) ^ (2 - (a : ℝ) / c) ≤ ((n : ℝ) + 2) ^ 2 := by
    have := Real.rpow_le_rpow_of_exponent_le hx1 (show 2 - (a : ℝ) / c ≤ (2 : ℝ) by linarith)
    simpa using this
  have hlg0 : 0 ≤ Real.log ((n : ℝ) + 2) := Real.log_nonneg hx1
  have h3 : Real.log ((n : ℝ) + 2) ^ e ≤ ((n : ℝ) + 2) ^ e := by
    apply pow_le_pow_left₀ hlg0
    have := Real.log_le_sub_one_of_pos hx0; linarith
  have h4 : softBound C (2 - (a : ℝ) / c) e n ≤ C * ((n : ℝ) + 2) ^ (e + 2) := by
    unfold softBound
    rw [pow_add, mul_assoc, mul_comm (((n : ℝ) + 2) ^ e)]
    apply mul_le_mul_of_nonneg_left _ hC.le
    apply mul_le_mul h2 h3 (by positivity) (by positivity)
  have h5 : C * ((n : ℝ) + 2) ^ (e + 2) ≤ (⌈C⌉₊ : ℝ) * ((n : ℝ) + 2) ^ (e + 2) :=
    mul_le_mul_of_nonneg_right (Nat.le_ceil C) (by positivity)
  have h6 : (len : ℝ) ≤ ((⌈C⌉₊ * (n + 2) ^ (e + 2) : ℕ) : ℝ) := by
    push_cast; linarith
  exact_mod_cast h6

end RS3_PR2O

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.PR RS3_RR RS3_PR2O in
open RecoveryStorage3SUM.Variant (WFStored) in
theorem solution (cfg : VCfg) (hc : 0 < cfg.c) (hac : 2 * cfg.a ≤ cfg.c) (hD : 1 ≤ cfg.D)
    (H kp : ℕ) : ∃ b₂, ∀ b, b₂ ≤ b → ∀ (as bs : List ℤ), LegalInput H kp as.length as bs →
      ∀ st, WFStored cfg as bs st →
        ((RecoveryStorage3SUM.Variant.storedWords cfg as bs st).length + 2) * wordWidth b as.length <
          2 ^ (wordWidth b as.length - 2) := by
  obtain ⟨e, C, hC, hsp⟩ := RecoveryStorage3SUM.Variant.space cfg hc hac hD 1
  refine ⟨(⌈C⌉₊ + 2) + 2 * (e + 3) + 2 + 1, fun b hb as bs hL st hst => ?_⟩
  have h1 := hsp as bs hL.as_nodup hL.bs_nodup (hL.bs_length.trans hL.as_length.symm) st hst
  generalize (RecoveryStorage3SUM.Variant.storedWords cfg as bs st).length = len at h1 ⊢
  generalize as.length = n at h1 ⊢
  have h2 : len ≤ ⌈C⌉₊ * (n + 2) ^ (e + 2) := len_le C hC cfg.a cfg.c e n len h1
  have h3 := keyb (⌈C⌉₊ + 2) (e + 3) 2 b hb n
  have hl := lg_le n
  have hw : wordWidth b n = b * (Nat.log 2 (n + 2) + 1) := rfl
  have hP : 1 ≤ (n + 2) ^ (e + 2) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h4 : (len + 2) * wordWidth b n ≤ (⌈C⌉₊ + 2) * b * (n + 2) ^ (e + 3) := by
    rw [hw, pow_succ]
    have h5 : len + 2 ≤ (⌈C⌉₊ + 2) * (n + 2) ^ (e + 2) := by nlinarith
    calc (len + 2) * (b * (Nat.log 2 (n + 2) + 1))
        ≤ ((⌈C⌉₊ + 2) * (n + 2) ^ (e + 2)) * (b * (n + 2)) := Nat.mul_le_mul h5 (by gcongr)
      _ = _ := by ring
  omega
