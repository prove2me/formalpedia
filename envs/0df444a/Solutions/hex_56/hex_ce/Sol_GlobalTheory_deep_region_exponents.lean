-- Prove2me | solution 1 for GlobalTheory.deep_region_exponents
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:06:26.186109+00:00
-- url     : https://prove2.me/submissions/7bbc63bb-52c8-43de-9091-33617b1b4443

import Mathlib
import Definitions.hex_16.hex_59.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DeepRegionExponents
import Theorems.hex_7d.hex_37.Thm_GlobalTheory_deep_exponent_core

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset Real
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ (n f q : ℕ) (rd g b : ℝ) (τ : ℝ), 8 ≤ n → 1 ≤ f → 1 ≤ q → q ^ 2 ≤ n → 1 ≤ rd → 2 ≤ b → 1 ≤ g → 0 < τ → τ ≤ ((n : ℝ) * f * rd * g * b)⁻¹ ^ (11 * q) → let N : ℕ := n ^ 2 * f; let rh : ℝ := (n : ℝ) ^ 2 * Real.sqrt f * g * rd * (2 * τ) ^ ((1 : ℝ) / q) / 4; let be : ℝ := Real.sqrt n * b ^ 2 + 1.5 * (n : ℝ) ^ ((3 : ℝ) / 2) + 3 * ((8 * q * N + N : ℕ) : ℝ); rh ≤ Real.log 2 ∧ (2 * rh * Real.sqrt f * be) ^ (2 * (8 * q * N)) * ((6 * be) ^ N * Real.exp f * (17 * Real.sqrt n / τ ^ 2) ^ (2 * N)) * g ^ (2 * N) * ((n : ℝ) * f * rd * g * b) ^ N ≤ Real.exp (-(N : ℝ)) := by
  intro n f q rd g b τ hn hf hq hqn hrd hb hg hτ hτP N rh be
  have hN : N = n ^ 2 * f := rfl
  have hrh : rh = (n : ℝ) ^ 2 * Real.sqrt f * g * rd * (2 * τ) ^ ((1 : ℝ) / q) / 4 := rfl
  have hbe : be = Real.sqrt n * b ^ 2 + 1.5 * (n : ℝ) ^ ((3 : ℝ) / 2)
      + 3 * ((8 * q * N + N : ℕ) : ℝ) := rfl
  clear_value N rh be
  generalize hPdef : ((n : ℝ) * f * rd * g * b) = P at hτP ⊢
  have hn8 : (8 : ℝ) ≤ n := by exact_mod_cast hn
  have hf1 : (1 : ℝ) ≤ f := by exact_mod_cast hf
  have hqn' : (q : ℝ) ≤ n := by
    have h : q ≤ n := le_trans (by nlinarith) hqn
    exact_mod_cast h
  have hq0 : q ≠ 0 := by omega
  have hNr : (N : ℝ) = (n : ℝ) ^ 2 * f := by rw [hN]; push_cast; ring
  have hn0 : (0 : ℝ) ≤ n := by linarith
  have hf0 : (0 : ℝ) ≤ f := by linarith
  have hrd0 : 0 ≤ rd := by linarith
  have hg0 : 0 ≤ g := by linarith
  have hb0 : 0 ≤ b := by linarith
  have hnf : (n : ℝ) ≤ n * f := le_mul_of_one_le_right hn0 hf1
  have hnfr : (n : ℝ) * f ≤ n * f * rd := le_mul_of_one_le_right (by positivity) hrd
  have hnfrg : (n : ℝ) * f * rd ≤ n * f * rd * g := le_mul_of_one_le_right (by positivity) hg
  have hmP : (n : ℝ) * f * rd * g ≤ P := by
    rw [← hPdef]; exact le_mul_of_one_le_right (by positivity) (by linarith)
  have hP16 : (16 : ℝ) ≤ P := by
    rw [← hPdef]
    linarith [mul_le_mul (by linarith : (8 : ℝ) ≤ n * f * rd * g) hb (by norm_num) (by positivity)]
  have hP0 : 0 ≤ P := by linarith
  have hnP : (n : ℝ) ≤ P := by linarith
  have hnfP : (n : ℝ) * f ≤ P := by linarith
  have hgP : g ≤ P := by
    have h : g ≤ n * f * rd * g := le_mul_of_one_le_left hg0 (by linarith)
    linarith
  have hbP : b ≤ P := by
    rw [← hPdef]; exact le_mul_of_one_le_left hb0 (by linarith)
  have hnbP : (n : ℝ) * b ≤ P := by
    rw [← hPdef]; exact mul_le_mul_of_nonneg_right (by linarith) hb0
  have hnmP : (n : ℝ) * (n * f * rd * g) ≤ P ^ 2 := by
    rw [sq]; exact mul_le_mul hnP hmP (by positivity) hP0
  have hs2 : Real.sqrt n ^ 2 = n := Real.sq_sqrt hn0
  have hs1 : 1 ≤ Real.sqrt n := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by linarith)
  have hsn : Real.sqrt n ≤ n :=
    calc Real.sqrt n = Real.sqrt n * 1 := by ring
      _ ≤ Real.sqrt n * Real.sqrt n := mul_le_mul_of_nonneg_left hs1 (Real.sqrt_nonneg n)
      _ = n := Real.mul_self_sqrt hn0
  have hfs : Real.sqrt f * Real.sqrt f = f := Real.mul_self_sqrt hf0
  have hf1s : 1 ≤ Real.sqrt f := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hf1
  have hsf : Real.sqrt f ≤ f :=
    calc Real.sqrt f = Real.sqrt f * 1 := by ring
      _ ≤ Real.sqrt f * Real.sqrt f := mul_le_mul_of_nonneg_left hf1s (Real.sqrt_nonneg f)
      _ = f := hfs
  have h32 : (n : ℝ) ^ ((3 : ℝ) / 2) ≤ (n : ℝ) ^ 2 := by
    rw [← Real.rpow_two]; exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hcast : ((8 * q * N + N : ℕ) : ℝ) ≤ 9 * (n : ℝ) ^ 3 * f := by
    push_cast
    rw [hNr]
    linarith [mul_nonneg (sub_nonneg.2 hqn') (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 2 * f),
      mul_nonneg (by linarith : (0 : ℝ) ≤ n - 1) (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 2 * f)]
  have t1 : Real.sqrt n * b ^ 2 ≤ P ^ 2 :=
    calc Real.sqrt n * b ^ 2 ≤ n * b ^ 2 := by gcongr
      _ = (n * b) * b := by ring
      _ ≤ P * P := mul_le_mul hnbP hbP hb0 hP0
      _ = P ^ 2 := by ring
  have t2 : (n : ℝ) ^ 2 ≤ P ^ 2 := pow_le_pow_left₀ hn0 hnP 2
  have t3 : (n : ℝ) ^ 3 * f ≤ P ^ 3 :=
    calc (n : ℝ) ^ 3 * f = n * n * (n * f) := by ring
      _ ≤ P * P * P := by gcongr
      _ = P ^ 3 := by ring
  have hP23 : P ^ 2 ≤ P ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hbe0 : 0 ≤ be := by rw [hbe]; positivity
  have hbeP : be ≤ 30 * P ^ 3 := by rw [hbe]; linarith
  have hP3 : (30 : ℝ) ≤ P ^ 3 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 16) hP16 3
    norm_num at h; linarith
  have hbe6 : be ≤ P ^ 6 := by linarith [mul_le_mul_of_nonneg_right hP3 (by positivity : (0 : ℝ) ≤ P ^ 3)]
  have hK : (n : ℝ) ^ 2 * f * g * rd * be / 2 ≤ P ^ 6 := by
    have e : (n : ℝ) ^ 2 * f * g * rd * be / 2 = (n * (n * f * rd * g)) * be / 2 := by ring
    rw [e]
    have h : (n * (n * f * rd * g)) * be ≤ P ^ 2 * (30 * P ^ 3) :=
      mul_le_mul hnmP hbeP hbe0 (by positivity)
    linarith [mul_nonneg (pow_nonneg hP0 5) (by linarith : (0 : ℝ) ≤ P - 15)]
  have hsq : ((2 * τ) ^ ((1 : ℝ) / q)) ^ q = 2 * τ := by
    rw [one_div]; exact Real.rpow_inv_natCast_pow (by positivity) hq0
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = (2 * τ) ^ ((1 : ℝ) / q) := ⟨_, rfl⟩
  rw [← hsdef] at hsq hrh
  have hs0 : 0 ≤ s := by rw [hsdef]; positivity
  have hτP' : τ * P ^ (11 * q) ≤ 1 := by
    have h1 : P⁻¹ ^ (11 * q) * P ^ (11 * q) = 1 := by
      rw [inv_pow]; exact inv_mul_cancel₀ (by positivity)
    calc τ * P ^ (11 * q) ≤ P⁻¹ ^ (11 * q) * P ^ (11 * q) := by gcongr
      _ = 1 := h1
  have hu : (s * P ^ 11) ^ q ≤ 2 ^ q :=
    calc (s * P ^ 11) ^ q = s ^ q * P ^ (11 * q) := by rw [mul_pow, ← pow_mul]
      _ = 2 * (τ * P ^ (11 * q)) := by rw [hsq]; ring
      _ ≤ 2 * 1 := by gcongr
      _ = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ q := pow_le_pow_right₀ (by norm_num) hq
  have hsP : s * P ^ 11 ≤ 2 := (pow_le_pow_iff_left₀ (by positivity) (by norm_num) hq0).1 hu
  have hrh0 : 0 ≤ rh := by rw [hrh]; positivity
  constructor
  · have hP211 : P ^ 2 ≤ P ^ 11 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have hA1 : (n : ℝ) ^ 2 * Real.sqrt f * g * rd ≤ P ^ 2 :=
      calc (n : ℝ) ^ 2 * Real.sqrt f * g * rd ≤ (n : ℝ) ^ 2 * f * g * rd := by gcongr
        _ = n * (n * f * rd * g) := by ring
        _ ≤ P ^ 2 := hnmP
    have h : (n : ℝ) ^ 2 * Real.sqrt f * g * rd * s ≤ P ^ 11 * s :=
      calc (n : ℝ) ^ 2 * Real.sqrt f * g * rd * s ≤ P ^ 2 * s := mul_le_mul_of_nonneg_right hA1 hs0
        _ ≤ P ^ 11 * s := mul_le_mul_of_nonneg_right hP211 hs0
    have hl := Real.log_two_gt_d9
    rw [hrh]
    linarith
  · have hAeq : 2 * rh * Real.sqrt f * be = ((n : ℝ) ^ 2 * f * g * rd * be / 2) * s := by
      rw [hrh]; linear_combination ((n : ℝ) ^ 2 * g * rd * s * be / 2) * hfs
    have hA16 : (2 * rh * Real.sqrt f * be) ^ (16 * q) ≤ P ^ (96 * q) * (2 * τ) ^ 16 := by
      rw [hAeq]
      calc (((n : ℝ) ^ 2 * f * g * rd * be / 2) * s) ^ (16 * q) ≤ (P ^ 6 * s) ^ (16 * q) :=
            pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hK hs0) _
        _ = P ^ (96 * q) * (2 * τ) ^ 16 := by
          rw [mul_pow, ← pow_mul, show 6 * (16 * q) = 96 * q by ring,
            show 16 * q = q * 16 by ring, pow_mul s q 16, hsq]
    have hW := deep_exponent_core P τ be n g q hP16 hq hτ hτP hbe0 hbe6 hn0 hnP hg0 hgP
    have hsq17 : (17 * Real.sqrt n / τ ^ 2) ^ 2 = 289 * (n : ℝ) / τ ^ 4 := by
      rw [div_pow, mul_pow, hs2, ← pow_mul]; norm_num
    have hexp : Real.exp f ≤ Real.exp 1 ^ N := by
      rw [← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      rw [hNr]
      have h1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 :=
        le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) (by linarith : (1 : ℝ) ≤ n) 2)
      linarith [mul_le_mul_of_nonneg_right h1 hf0]
    have e1 : (2 * rh * Real.sqrt f * be) ^ (2 * (8 * q * N))
        = ((2 * rh * Real.sqrt f * be) ^ (16 * q)) ^ N := by
      rw [← pow_mul]; congr 1; ring
    have e2 : (17 * Real.sqrt n / τ ^ 2) ^ (2 * N) = (289 * (n : ℝ) / τ ^ 4) ^ N := by
      rw [pow_mul, hsq17]
    have e3 : g ^ (2 * N) = (g ^ 2) ^ N := pow_mul g 2 N
    rw [e1, e2, e3]
    calc ((2 * rh * Real.sqrt f * be) ^ (16 * q)) ^ N
          * ((6 * be) ^ N * Real.exp f * (289 * (n : ℝ) / τ ^ 4) ^ N) * (g ^ 2) ^ N * P ^ N
        ≤ (P ^ (96 * q) * (2 * τ) ^ 16) ^ N
          * ((6 * be) ^ N * Real.exp 1 ^ N * (289 * (n : ℝ) / τ ^ 4) ^ N) * (g ^ 2) ^ N * P ^ N := by
          gcongr
      _ = ((P ^ (96 * q) * (2 * τ) ^ 16) * ((6 * be) * Real.exp 1 * (289 * (n : ℝ) / τ ^ 4))
            * g ^ 2 * P) ^ N := by
          simp only [mul_pow]
      _ ≤ Real.exp (-1) ^ N := pow_le_pow_left₀ (by positivity) hW N
      _ = Real.exp (-(N : ℝ)) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
end GlobalTheory
