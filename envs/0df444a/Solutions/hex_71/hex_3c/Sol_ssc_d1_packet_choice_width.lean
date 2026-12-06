-- Prove2me | solution 1 for ssc_d1_packet_choice_width
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:41.240528+00:00
-- url     : https://prove2.me/submissions/6f3ce61c-6ea5-42e7-875a-2b73fca9c4dd

import Definitions.hex_c4.hex_69.Def_SscPacketWords
import Mathlib.Data.Nat.Sqrt
private theorem rootBound {x s : ℕ} (j : ℕ) (pos : 0<j) (h : x^j≤s) :
    (x:ℝ)≤(s:ℝ)^((j:ℝ)⁻¹) := by
  have posR : (0:ℝ)<j := by exact_mod_cast pos
  calc
    (x:ℝ) = ((x:ℝ)^j)^((j:ℝ)⁻¹) := by
      rw [←Real.rpow_natCast,←Real.rpow_mul (by positivity : (0:ℝ)≤x)]
      simp [ne_of_gt posR]
    _ ≤ _ := Real.rpow_le_rpow (by positivity) (by exact_mod_cast h) (by positivity)

/-- Bit width of the physical packet counter under the placement and precision bounds. -/
theorem solution (C s r m : ℕ) (hs : 1≤s) (rowCap : r^1000≤s)
    (modeCap : m≤s*(C*s+64*(C*s)*s)) :
    (Ssc.D1.choiceBits r m:ℝ)≤(65*(C:ℝ)+13)*(s:ℝ)^(9/10:ℝ) := by
  let W := Ssc.D1.choiceBits r m
  let h := s.sqrt+1
  have positive : (0:ℝ)≤s := by positivity
  have big : (1:ℝ)≤s := by exact_mod_cast hs
  have smaller : r^3≤s := by
    by_cases zero : r=0
    · simp [zero]
    · exact (Nat.pow_le_pow_right (by omega) (by decide : 3≤1000)).trans rowCap
  have rowReal : (r:ℝ)≤(s:ℝ)^(1/3:ℝ) := by simpa using rootBound 3 (by decide) smaller
  have sr : (s.sqrt:ℝ)≤(s:ℝ)^(1/2:ℝ) := by simpa using rootBound 2 (by decide) (Nat.sqrt_le' s)
  have sr1 : (1:ℝ)≤(s:ℝ)^(1/2:ℝ) := Real.one_le_rpow big (by norm_num)
  have cubic : m+1≤(65*C+1)*s^3 := by
    have p := Nat.mul_le_mul_left C (Nat.pow_le_pow_right hs (by decide : 2≤3))
    have q : 0<s^3 := by positivity
    nlinarith only [modeCap,p,q]
  have hs2 : s≤((2:ℕ)^h)^2 := (Nat.lt_succ_sqrt' s).le.trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
  have words : m+1≤2^(65*C+1+6*h) := by
    calc
      m+1 ≤ _ := cubic
      _ ≤ 2^(65*C+1)*(((2:ℕ)^h)^2)^3 := Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.pow_le_pow_left hs2 _)
      _ = _ := by rw [←pow_mul,←pow_mul,←pow_add]; congr 1; ring
  have bitLimit := Nat.clog_le_of_le_pow words
  have bitReal : (Nat.clog 2 (m+1):ℝ)≤(65*(C:ℝ)+13)*(s:ℝ)^(1/2:ℝ) := by
    have log : (Nat.clog 2 (m+1):ℝ)≤65*(C:ℝ)+1+6*((s.sqrt:ℝ)+1) := by exact_mod_cast bitLimit
    have cm := mul_le_mul_of_nonneg_left sr1 (by positivity : (0:ℝ)≤65*C)
    nlinarith only [log,cm,sr,sr1]
  change ((r*Nat.clog 2 (m+1):ℕ):ℝ)≤_
  push_cast
  calc
    _ ≤ (s:ℝ)^(1/3:ℝ)*((65*(C:ℝ)+13)*(s:ℝ)^(1/2:ℝ)) := mul_le_mul rowReal bitReal (by positivity) (by positivity)
    _ = (65*(C:ℝ)+13)*(s:ℝ)^((1/3:ℝ)+1/2) := by rw [Real.rpow_add (by linarith : (0:ℝ)<s)]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le big (by norm_num)) (by positivity)
