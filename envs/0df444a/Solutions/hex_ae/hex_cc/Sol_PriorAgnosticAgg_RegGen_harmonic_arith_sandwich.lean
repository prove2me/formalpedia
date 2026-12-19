-- Prove2me | solution 1 for PriorAgnosticAgg.RegGen_harmonic_arith_sandwich
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T07:45:57.168467+00:00
-- url     : https://prove2.me/submissions/e3fdc15d-2628-4b92-bba3-ee6f56ee7e7c

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Theorems.hex_71.hex_d4.Thm_PriorAgnosticAgg_RegGen_multiplier_certificate
import Theorems.hex_ef.hex_60.Thm_PriorAgnosticAgg_RegGen_ge_diag

universe u
namespace PriorAgnosticAgg

namespace HarmSand

set_option maxHeartbeats 1000000 in
lemma polyA_lo (s d : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ 1) (hd : 0 ≤ d) (hL : d ≤ s ^ 2 / 4) :
    0 ≤ -8*d^3 + d^2*s^2 - 6*d^2*s + 5*d^2 + d*s^4 - 2*d*s^3 + 27*d*s^2/2 - 16*d*s + 8*d - 3*s^6/16 + 7*s^5/8 - 19*s^4/16 + s^3/2 + s^2/4 - s/2 + 1/4 := by
  have hA : 0 ≤ s := h0
  have hB : 0 ≤ 1 - s := by linarith
  have hb0 : 0 ≤ -3*s^6/16 + 7*s^5/8 - 19*s^4/16 + s^3/2 + s^2/4 - s/2 + 1/4 := by
    have hf0 : 0 ≤ (s - 1) ^ 2 := by positivity
    have hg1 : 0 < -s^2 + 2*s + 2 := by nlinarith [mul_nonneg hA hB, mul_nonneg (mul_nonneg hA hB) hA, mul_nonneg (mul_nonneg hA hB) hB, mul_nonneg (mul_nonneg hA hA) hA, mul_nonneg (mul_nonneg hB hB) hB, sq_nonneg (s - 1/2), mul_nonneg (mul_nonneg hA hB) (mul_nonneg hA hB), mul_nonneg (mul_nonneg (mul_nonneg hA hB) (mul_nonneg hA hB)) hA, mul_nonneg (mul_nonneg (mul_nonneg hA hB) (mul_nonneg hA hB)) hB]
    have hf1 : 0 ≤ (-s^2 + 2*s + 2) := hg1.le
    have hg2 : 0 < 3*s^2 - 2*s + 2 := by nlinarith [mul_nonneg hA hB, mul_nonneg (mul_nonneg hA hB) hA, mul_nonneg (mul_nonneg hA hB) hB, mul_nonneg (mul_nonneg hA hA) hA, mul_nonneg (mul_nonneg hB hB) hB, sq_nonneg (s - 1/2), mul_nonneg (mul_nonneg hA hB) (mul_nonneg hA hB), mul_nonneg (mul_nonneg (mul_nonneg hA hB) (mul_nonneg hA hB)) hA, mul_nonneg (mul_nonneg (mul_nonneg hA hB) (mul_nonneg hA hB)) hB]
    have hf2 : 0 ≤ (3*s^2 - 2*s + 2) := hg2.le
    have e : -3*s^6/16 + 7*s^5/8 - 19*s^4/16 + s^3/2 + s^2/4 - s/2 + 1/4 = (1/16) * ((s - 1) ^ 2) * (-s^2 + 2*s + 2) * (3*s^2 - 2*s + 2) := by ring
    rw [e]; exact (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 1/16) hf0) hf1) hf2)
  have hb1 : 0 ≤ -5*s^6/48 + 17*s^5/24 - s^4/16 - 5*s^3/6 + 11*s^2/12 - s/2 + 1/4 := by
    have hg0 : 0 < -5*s^6 + 34*s^5 - 3*s^4 - 40*s^3 + 44*s^2 - 24*s + 12 := by nlinarith [mul_nonneg hA hB, mul_nonneg (mul_nonneg hA hB) hA, mul_nonneg (mul_nonneg hA hB) hB, mul_nonneg (mul_nonneg hA hA) hA, mul_nonneg (mul_nonneg hB hB) hB, sq_nonneg (s - 1/2), mul_nonneg (mul_nonneg hA hB) (mul_nonneg hA hB), mul_nonneg (mul_nonneg (mul_nonneg hA hB) (mul_nonneg hA hB)) hA, mul_nonneg (mul_nonneg (mul_nonneg hA hB) (mul_nonneg hA hB)) hB]
    have hf0 : 0 ≤ (-5*s^6 + 34*s^5 - 3*s^4 - 40*s^3 + 44*s^2 - 24*s + 12) := hg0.le
    have e : -5*s^6/48 + 17*s^5/24 - s^4/16 - 5*s^3/6 + 11*s^2/12 - s/2 + 1/4 = (1/48) * (-5*s^6 + 34*s^5 - 3*s^4 - 40*s^3 + 44*s^2 - 24*s + 12) := by ring
    rw [e]; exact (mul_nonneg (by norm_num : (0:ℝ) ≤ 1/48) hf0)
  have hb2 : 0 ≤ 5*s^5/12 + 7*s^4/6 - 13*s^3/6 + 19*s^2/12 - s/2 + 1/4 := by
    have hg0 : 0 < 5*s^5 + 14*s^4 - 26*s^3 + 19*s^2 - 6*s + 3 := by nlinarith [mul_nonneg hA hB, mul_nonneg (mul_nonneg hA hB) hA, mul_nonneg (mul_nonneg hA hB) hB, mul_nonneg (mul_nonneg hA hA) hA, mul_nonneg (mul_nonneg hB hB) hB, sq_nonneg (s - 1/2), mul_nonneg (mul_nonneg hA hB) (mul_nonneg hA hB), mul_nonneg (mul_nonneg (mul_nonneg hA hB) (mul_nonneg hA hB)) hA, mul_nonneg (mul_nonneg (mul_nonneg hA hB) (mul_nonneg hA hB)) hB]
    have hf0 : 0 ≤ (5*s^5 + 14*s^4 - 26*s^3 + 19*s^2 - 6*s + 3) := hg0.le
    have e : 5*s^5/12 + 7*s^4/6 - 13*s^3/6 + 19*s^2/12 - s/2 + 1/4 = (1/12) * (5*s^5 + 14*s^4 - 26*s^3 + 19*s^2 - 6*s + 3) := by ring
    rw [e]; exact (mul_nonneg (by norm_num : (0:ℝ) ≤ 1/12) hf0)
  have hb3 : 0 ≤ 5*s^4/2 - 7*s^3/2 + 9*s^2/4 - s/2 + 1/4 := by
    have hg0 : 0 < 10*s^4 - 14*s^3 + 9*s^2 - 2*s + 1 := by nlinarith [mul_nonneg hA hB, mul_nonneg (mul_nonneg hA hB) hA, mul_nonneg (mul_nonneg hA hB) hB, mul_nonneg (mul_nonneg hA hA) hA, mul_nonneg (mul_nonneg hB hB) hB, sq_nonneg (s - 1/2), mul_nonneg (mul_nonneg hA hB) (mul_nonneg hA hB), mul_nonneg (mul_nonneg (mul_nonneg hA hB) (mul_nonneg hA hB)) hA, mul_nonneg (mul_nonneg (mul_nonneg hA hB) (mul_nonneg hA hB)) hB]
    have hf0 : 0 ≤ (10*s^4 - 14*s^3 + 9*s^2 - 2*s + 1) := hg0.le
    have e : 5*s^4/2 - 7*s^3/2 + 9*s^2/4 - s/2 + 1/4 = (1/4) * (10*s^4 - 14*s^3 + 9*s^2 - 2*s + 1) := by ring
    rw [e]; exact (mul_nonneg (by norm_num : (0:ℝ) ≤ 1/4) hf0)
  have hLd : 0 ≤ s ^ 2 / 4 - d := by linarith
  have eB : (s ^ 2 / 4) ^ 3 * (-8*d^3 + d^2*s^2 - 6*d^2*s + 5*d^2 + d*s^4 - 2*d*s^3 + 27*d*s^2/2 - 16*d*s + 8*d - 3*s^6/16 + 7*s^5/8 - 19*s^4/16 + s^3/2 + s^2/4 - s/2 + 1/4) = 1 * (-3*s^6/16 + 7*s^5/8 - 19*s^4/16 + s^3/2 + s^2/4 - s/2 + 1/4) * d ^ 0 * (s ^ 2 / 4 - d) ^ 3 + 3 * (-5*s^6/48 + 17*s^5/24 - s^4/16 - 5*s^3/6 + 11*s^2/12 - s/2 + 1/4) * d ^ 1 * (s ^ 2 / 4 - d) ^ 2 + 3 * (5*s^5/12 + 7*s^4/6 - 13*s^3/6 + 19*s^2/12 - s/2 + 1/4) * d ^ 2 * (s ^ 2 / 4 - d) ^ 1 + 1 * (5*s^4/2 - 7*s^3/2 + 9*s^2/4 - s/2 + 1/4) * d ^ 3 * (s ^ 2 / 4 - d) ^ 0 := by ring
  have hR : 0 ≤ 1 * (-3*s^6/16 + 7*s^5/8 - 19*s^4/16 + s^3/2 + s^2/4 - s/2 + 1/4) * d ^ 0 * (s ^ 2 / 4 - d) ^ 3 + 3 * (-5*s^6/48 + 17*s^5/24 - s^4/16 - 5*s^3/6 + 11*s^2/12 - s/2 + 1/4) * d ^ 1 * (s ^ 2 / 4 - d) ^ 2 + 3 * (5*s^5/12 + 7*s^4/6 - 13*s^3/6 + 19*s^2/12 - s/2 + 1/4) * d ^ 2 * (s ^ 2 / 4 - d) ^ 1 + 1 * (5*s^4/2 - 7*s^3/2 + 9*s^2/4 - s/2 + 1/4) * d ^ 3 * (s ^ 2 / 4 - d) ^ 0 := by positivity
  rcases eq_or_lt_of_le (by positivity : (0:ℝ) ≤ s ^ 2 / 4) with hz | hz
  · have hd0 : d = 0 := le_antisymm (by linarith) hd
    have eq0 : -8*d^3 + d^2*s^2 - 6*d^2*s + 5*d^2 + d*s^4 - 2*d*s^3 + 27*d*s^2/2 - 16*d*s + 8*d - 3*s^6/16 + 7*s^5/8 - 19*s^4/16 + s^3/2 + s^2/4 - s/2 + 1/4 = -3*s^6/16 + 7*s^5/8 - 19*s^4/16 + s^3/2 + s^2/4 - s/2 + 1/4 := by rw [hd0]; ring
    rw [eq0]; exact hb0
  · rw [← eB] at hR
    exact (mul_nonneg_iff_of_pos_left (pow_pos hz 3)).1 hR

set_option maxHeartbeats 1000000 in
lemma polyA_hi (s d : ℝ) (h0 : 0 ≤ s) (h1 : 1 ≤ s) (h2 : s ≤ 2) (hd : 0 ≤ d) (hL : d ≤ (2 - s) ^ 2 / 4) :
    0 ≤ -8*d^3 + d^2*s^2 - 6*d^2*s + 5*d^2 + d*s^4 - 2*d*s^3 + 27*d*s^2/2 - 16*d*s + 8*d - 3*s^6/16 + 7*s^5/8 - 19*s^4/16 + s^3/2 + s^2/4 - s/2 + 1/4 := by
  have hA : 0 ≤ s - 1 := by linarith
  have hB : 0 ≤ 2 - s := by linarith
  have hb0 : 0 ≤ -3*s^6/16 + 7*s^5/8 - 19*s^4/16 + s^3/2 + s^2/4 - s/2 + 1/4 := by
    have hf0 : 0 ≤ (s - 1) ^ 2 := by positivity
    have hg1 : 0 < -s^2 + 2*s + 2 := by nlinarith [mul_nonneg hA hB, mul_nonneg (mul_nonneg hA hB) hA, mul_nonneg (mul_nonneg hA hB) hB, mul_nonneg (mul_nonneg hA hA) hA, mul_nonneg (mul_nonneg hB hB) hB, sq_nonneg (s - 3/2), mul_nonneg (mul_nonneg hA hB) (mul_nonneg hA hB), mul_nonneg (mul_nonneg (mul_nonneg hA hB) (mul_nonneg hA hB)) hA, mul_nonneg (mul_nonneg (mul_nonneg hA hB) (mul_nonneg hA hB)) hB]
    have hf1 : 0 ≤ (-s^2 + 2*s + 2) := hg1.le
    have hg2 : 0 < 3*s^2 - 2*s + 2 := by nlinarith [mul_nonneg hA hB, mul_nonneg (mul_nonneg hA hB) hA, mul_nonneg (mul_nonneg hA hB) hB, mul_nonneg (mul_nonneg hA hA) hA, mul_nonneg (mul_nonneg hB hB) hB, sq_nonneg (s - 3/2), mul_nonneg (mul_nonneg hA hB) (mul_nonneg hA hB), mul_nonneg (mul_nonneg (mul_nonneg hA hB) (mul_nonneg hA hB)) hA, mul_nonneg (mul_nonneg (mul_nonneg hA hB) (mul_nonneg hA hB)) hB]
    have hf2 : 0 ≤ (3*s^2 - 2*s + 2) := hg2.le
    have e : -3*s^6/16 + 7*s^5/8 - 19*s^4/16 + s^3/2 + s^2/4 - s/2 + 1/4 = (1/16) * ((s - 1) ^ 2) * (-s^2 + 2*s + 2) * (3*s^2 - 2*s + 2) := by ring
    rw [e]; exact (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 1/16) hf0) hf1) hf2)
  have hb1 : 0 ≤ -5*s^6/48 + 3*s^5/8 + 15*s^4/16 - 6*s^3 + 43*s^2/4 - 17*s/2 + 35/12 := by
    have hg0 : 0 < -5*s^6 + 18*s^5 + 45*s^4 - 288*s^3 + 516*s^2 - 408*s + 140 := by nlinarith [mul_nonneg hA hB, mul_nonneg (mul_nonneg hA hB) hA, mul_nonneg (mul_nonneg hA hB) hB, mul_nonneg (mul_nonneg hA hA) hA, mul_nonneg (mul_nonneg hB hB) hB, sq_nonneg (s - 3/2), mul_nonneg (mul_nonneg hA hB) (mul_nonneg hA hB), mul_nonneg (mul_nonneg (mul_nonneg hA hB) (mul_nonneg hA hB)) hA, mul_nonneg (mul_nonneg (mul_nonneg hA hB) (mul_nonneg hA hB)) hB]
    have hf0 : 0 ≤ (-5*s^6 + 18*s^5 + 45*s^4 - 288*s^3 + 516*s^2 - 408*s + 140) := hg0.le
    have e : -5*s^6/48 + 3*s^5/8 + 15*s^4/16 - 6*s^3 + 43*s^2/4 - 17*s/2 + 35/12 = (1/48) * (-5*s^6 + 18*s^5 + 45*s^4 - 288*s^3 + 516*s^2 - 408*s + 140) := by ring
    rw [e]; exact (mul_nonneg (by norm_num : (0:ℝ) ≤ 1/48) hf0)
  have hb2 : 0 ≤ -5*s^5/12 + 14*s^4/3 - 17*s^3 + 337*s^2/12 - 131*s/6 + 29/4 := by
    have hg0 : 0 < -5*s^5 + 56*s^4 - 204*s^3 + 337*s^2 - 262*s + 87 := by nlinarith [mul_nonneg hA hB, mul_nonneg (mul_nonneg hA hB) hA, mul_nonneg (mul_nonneg hA hB) hB, mul_nonneg (mul_nonneg hA hA) hA, mul_nonneg (mul_nonneg hB hB) hB, sq_nonneg (s - 3/2), mul_nonneg (mul_nonneg hA hB) (mul_nonneg hA hB), mul_nonneg (mul_nonneg (mul_nonneg hA hB) (mul_nonneg hA hB)) hA, mul_nonneg (mul_nonneg (mul_nonneg hA hB) (mul_nonneg hA hB)) hB]
    have hf0 : 0 ≤ (-5*s^5 + 56*s^4 - 204*s^3 + 337*s^2 - 262*s + 87) := hg0.le
    have e : -5*s^5/12 + 14*s^4/3 - 17*s^3 + 337*s^2/12 - 131*s/6 + 29/4 = (1/12) * (-5*s^5 + 56*s^4 - 204*s^3 + 337*s^2 - 262*s + 87) := by ring
    rw [e]; exact (mul_nonneg (by norm_num : (0:ℝ) ≤ 1/12) hf0)
  have hb3 : 0 ≤ 5*s^4/2 - 25*s^3/2 + 89*s^2/4 - 33*s/2 + 21/4 := by
    have hg0 : 0 < 10*s^4 - 50*s^3 + 89*s^2 - 66*s + 21 := by nlinarith [mul_nonneg hA hB, mul_nonneg (mul_nonneg hA hB) hA, mul_nonneg (mul_nonneg hA hB) hB, mul_nonneg (mul_nonneg hA hA) hA, mul_nonneg (mul_nonneg hB hB) hB, sq_nonneg (s - 3/2), mul_nonneg (mul_nonneg hA hB) (mul_nonneg hA hB), mul_nonneg (mul_nonneg (mul_nonneg hA hB) (mul_nonneg hA hB)) hA, mul_nonneg (mul_nonneg (mul_nonneg hA hB) (mul_nonneg hA hB)) hB]
    have hf0 : 0 ≤ (10*s^4 - 50*s^3 + 89*s^2 - 66*s + 21) := hg0.le
    have e : 5*s^4/2 - 25*s^3/2 + 89*s^2/4 - 33*s/2 + 21/4 = (1/4) * (10*s^4 - 50*s^3 + 89*s^2 - 66*s + 21) := by ring
    rw [e]; exact (mul_nonneg (by norm_num : (0:ℝ) ≤ 1/4) hf0)
  have hLd : 0 ≤ (2 - s) ^ 2 / 4 - d := by linarith
  have eB : ((2 - s) ^ 2 / 4) ^ 3 * (-8*d^3 + d^2*s^2 - 6*d^2*s + 5*d^2 + d*s^4 - 2*d*s^3 + 27*d*s^2/2 - 16*d*s + 8*d - 3*s^6/16 + 7*s^5/8 - 19*s^4/16 + s^3/2 + s^2/4 - s/2 + 1/4) = 1 * (-3*s^6/16 + 7*s^5/8 - 19*s^4/16 + s^3/2 + s^2/4 - s/2 + 1/4) * d ^ 0 * ((2 - s) ^ 2 / 4 - d) ^ 3 + 3 * (-5*s^6/48 + 3*s^5/8 + 15*s^4/16 - 6*s^3 + 43*s^2/4 - 17*s/2 + 35/12) * d ^ 1 * ((2 - s) ^ 2 / 4 - d) ^ 2 + 3 * (-5*s^5/12 + 14*s^4/3 - 17*s^3 + 337*s^2/12 - 131*s/6 + 29/4) * d ^ 2 * ((2 - s) ^ 2 / 4 - d) ^ 1 + 1 * (5*s^4/2 - 25*s^3/2 + 89*s^2/4 - 33*s/2 + 21/4) * d ^ 3 * ((2 - s) ^ 2 / 4 - d) ^ 0 := by ring
  have hR : 0 ≤ 1 * (-3*s^6/16 + 7*s^5/8 - 19*s^4/16 + s^3/2 + s^2/4 - s/2 + 1/4) * d ^ 0 * ((2 - s) ^ 2 / 4 - d) ^ 3 + 3 * (-5*s^6/48 + 3*s^5/8 + 15*s^4/16 - 6*s^3 + 43*s^2/4 - 17*s/2 + 35/12) * d ^ 1 * ((2 - s) ^ 2 / 4 - d) ^ 2 + 3 * (-5*s^5/12 + 14*s^4/3 - 17*s^3 + 337*s^2/12 - 131*s/6 + 29/4) * d ^ 2 * ((2 - s) ^ 2 / 4 - d) ^ 1 + 1 * (5*s^4/2 - 25*s^3/2 + 89*s^2/4 - 33*s/2 + 21/4) * d ^ 3 * ((2 - s) ^ 2 / 4 - d) ^ 0 := by positivity
  rcases eq_or_lt_of_le (by positivity : (0:ℝ) ≤ (2 - s) ^ 2 / 4) with hz | hz
  · have hd0 : d = 0 := le_antisymm (by linarith) hd
    have eq0 : -8*d^3 + d^2*s^2 - 6*d^2*s + 5*d^2 + d*s^4 - 2*d*s^3 + 27*d*s^2/2 - 16*d*s + 8*d - 3*s^6/16 + 7*s^5/8 - 19*s^4/16 + s^3/2 + s^2/4 - s/2 + 1/4 = -3*s^6/16 + 7*s^5/8 - 19*s^4/16 + s^3/2 + s^2/4 - s/2 + 1/4 := by rw [hd0]; ring
    rw [eq0]; exact hb0
  · rw [← eB] at hR
    exact (mul_nonneg_iff_of_pos_left (pow_pos hz 3)).1 hR

set_option maxHeartbeats 1000000 in
lemma polyH_lo (s d : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ 1) (hd : 0 ≤ d) (hL : d ≤ s ^ 2 / 4) :
    0 ≤ -16*d^4 + 8*d^3*s^2 - 32*d^3*s + 32*d^3 - 4*d^2*s^4 + 22*d^2*s^3 - 35*d^2*s^2 + 24*d^2*s - 4*d^2 + 3*d*s^6/2 - 9*d*s^5 + 59*d*s^4/2 - 42*d*s^3 + 24*d*s^2 - 4*d*s - 3*s^8/16 + 11*s^7/8 - 59*s^6/16 + 4*s^5 - s^4/4 - 5*s^3/2 + 5*s^2/4 := by
  have hA : 0 ≤ s := h0
  have hB : 0 ≤ 1 - s := by linarith
  have hb0 : 0 ≤ -3*s^8/16 + 11*s^7/8 - 59*s^6/16 + 4*s^5 - s^4/4 - 5*s^3/2 + 5*s^2/4 := by
    have hf0 : 0 ≤ (s - 1) ^ 2 := by positivity
    have hf1 : 0 ≤ s ^ 2 := pow_nonneg h0 2
    have hg2 : 0 < -s^2 + 2*s + 2 := by nlinarith [mul_nonneg hA hB, mul_nonneg (mul_nonneg hA hB) hA, mul_nonneg (mul_nonneg hA hB) hB, mul_nonneg (mul_nonneg hA hA) hA, mul_nonneg (mul_nonneg hB hB) hB, sq_nonneg (s - 1/2), mul_nonneg (mul_nonneg hA hB) (mul_nonneg hA hB), mul_nonneg (mul_nonneg (mul_nonneg hA hB) (mul_nonneg hA hB)) hA, mul_nonneg (mul_nonneg (mul_nonneg hA hB) (mul_nonneg hA hB)) hB]
    have hf2 : 0 ≤ (-s^2 + 2*s + 2) := hg2.le
    have hg3 : 0 < 3*s^2 - 10*s + 10 := by nlinarith [mul_nonneg hA hB, mul_nonneg (mul_nonneg hA hB) hA, mul_nonneg (mul_nonneg hA hB) hB, mul_nonneg (mul_nonneg hA hA) hA, mul_nonneg (mul_nonneg hB hB) hB, sq_nonneg (s - 1/2), mul_nonneg (mul_nonneg hA hB) (mul_nonneg hA hB), mul_nonneg (mul_nonneg (mul_nonneg hA hB) (mul_nonneg hA hB)) hA, mul_nonneg (mul_nonneg (mul_nonneg hA hB) (mul_nonneg hA hB)) hB]
    have hf3 : 0 ≤ (3*s^2 - 10*s + 10) := hg3.le
    have e : -3*s^8/16 + 11*s^7/8 - 59*s^6/16 + 4*s^5 - s^4/4 - 5*s^3/2 + 5*s^2/4 = (1/16) * ((s - 1) ^ 2) * (s ^ 2) * (-s^2 + 2*s + 2) * (3*s^2 - 10*s + 10) := by ring
    rw [e]; exact (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 1/16) hf0) hf1) hf2) hf3)
  have hb1 : 0 ≤ -3*s^8/32 + 13*s^7/16 - 59*s^6/32 + 11*s^5/8 + 5*s^4/4 - 11*s^3/4 + 5*s^2/4 := by
    have hf0 : 0 ≤ (s - 1) ^ 2 := by positivity
    have hf1 : 0 ≤ s ^ 2 := pow_nonneg h0 2
    have hg2 : 0 < -3*s^4 + 20*s^3 - 16*s^2 - 8*s + 40 := by nlinarith [mul_nonneg hA hB, mul_nonneg (mul_nonneg hA hB) hA, mul_nonneg (mul_nonneg hA hB) hB, mul_nonneg (mul_nonneg hA hA) hA, mul_nonneg (mul_nonneg hB hB) hB, sq_nonneg (s - 1/2), mul_nonneg (mul_nonneg hA hB) (mul_nonneg hA hB), mul_nonneg (mul_nonneg (mul_nonneg hA hB) (mul_nonneg hA hB)) hA, mul_nonneg (mul_nonneg (mul_nonneg hA hB) (mul_nonneg hA hB)) hB]
    have hf2 : 0 ≤ (-3*s^4 + 20*s^3 - 16*s^2 - 8*s + 40) := hg2.le
    have e : -3*s^8/32 + 13*s^7/16 - 59*s^6/32 + 11*s^5/8 + 5*s^4/4 - 11*s^3/4 + 5*s^2/4 = (1/32) * ((s - 1) ^ 2) * (s ^ 2) * (-3*s^4 + 20*s^3 - 16*s^2 - 8*s + 40) := by ring
    rw [e]; exact (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 1/32) hf0) hf1) hf2)
  have hb2 : 0 ≤ -s^8/24 + 23*s^7/48 - 35*s^6/96 - s^5 + 65*s^4/24 - 3*s^3 + 5*s^2/4 := by
    have hf0 : 0 ≤ s ^ 2 := pow_nonneg h0 2
    have hg1 : 0 < -4*s^6 + 46*s^5 - 35*s^4 - 96*s^3 + 260*s^2 - 288*s + 120 := by nlinarith [mul_nonneg hA hB, mul_nonneg (mul_nonneg hA hB) hA, mul_nonneg (mul_nonneg hA hB) hB, mul_nonneg (mul_nonneg hA hA) hA, mul_nonneg (mul_nonneg hB hB) hB, sq_nonneg (s - 1/2), mul_nonneg (mul_nonneg hA hB) (mul_nonneg hA hB), mul_nonneg (mul_nonneg (mul_nonneg hA hB) (mul_nonneg hA hB)) hA, mul_nonneg (mul_nonneg (mul_nonneg hA hB) (mul_nonneg hA hB)) hB]
    have hf1 : 0 ≤ (-4*s^6 + 46*s^5 - 35*s^4 - 96*s^3 + 260*s^2 - 288*s + 120) := hg1.le
    have e : -s^8/24 + 23*s^7/48 - 35*s^6/96 - s^5 + 65*s^4/24 - 3*s^3 + 5*s^2/4 = (1/96) * (s ^ 2) * (-4*s^6 + 46*s^5 - 35*s^4 - 96*s^3 + 260*s^2 - 288*s + 120) := by ring
    rw [e]; exact (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 1/96) hf0) hf1)
  have hb3 : 0 ≤ s^7/4 + 7*s^6/8 - 25*s^5/8 + 33*s^4/8 - 13*s^3/4 + 5*s^2/4 := by
    have hf0 : 0 ≤ s ^ 2 := pow_nonneg h0 2
    have hg1 : 0 < 2*s^5 + 7*s^4 - 25*s^3 + 33*s^2 - 26*s + 10 := by nlinarith [mul_nonneg hA hB, mul_nonneg (mul_nonneg hA hB) hA, mul_nonneg (mul_nonneg hA hB) hB, mul_nonneg (mul_nonneg hA hA) hA, mul_nonneg (mul_nonneg hB hB) hB, sq_nonneg (s - 1/2), mul_nonneg (mul_nonneg hA hB) (mul_nonneg hA hB), mul_nonneg (mul_nonneg (mul_nonneg hA hB) (mul_nonneg hA hB)) hA, mul_nonneg (mul_nonneg (mul_nonneg hA hB) (mul_nonneg hA hB)) hB]
    have hf1 : 0 ≤ (2*s^5 + 7*s^4 - 25*s^3 + 33*s^2 - 26*s + 10) := hg1.le
    have e : s^7/4 + 7*s^6/8 - 25*s^5/8 + 33*s^4/8 - 13*s^3/4 + 5*s^2/4 = (1/8) * (s ^ 2) * (2*s^5 + 7*s^4 - 25*s^3 + 33*s^2 - 26*s + 10) := by ring
    rw [e]; exact (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 1/8) hf0) hf1)
  have hb4 : 0 ≤ 2*s^6 - 5*s^5 + 11*s^4/2 - 7*s^3/2 + 5*s^2/4 := by
    have hf0 : 0 ≤ s ^ 2 := pow_nonneg h0 2
    have hg1 : 0 < 8*s^4 - 20*s^3 + 22*s^2 - 14*s + 5 := by nlinarith [mul_nonneg hA hB, mul_nonneg (mul_nonneg hA hB) hA, mul_nonneg (mul_nonneg hA hB) hB, mul_nonneg (mul_nonneg hA hA) hA, mul_nonneg (mul_nonneg hB hB) hB, sq_nonneg (s - 1/2), mul_nonneg (mul_nonneg hA hB) (mul_nonneg hA hB), mul_nonneg (mul_nonneg (mul_nonneg hA hB) (mul_nonneg hA hB)) hA, mul_nonneg (mul_nonneg (mul_nonneg hA hB) (mul_nonneg hA hB)) hB]
    have hf1 : 0 ≤ (8*s^4 - 20*s^3 + 22*s^2 - 14*s + 5) := hg1.le
    have e : 2*s^6 - 5*s^5 + 11*s^4/2 - 7*s^3/2 + 5*s^2/4 = (1/4) * (s ^ 2) * (8*s^4 - 20*s^3 + 22*s^2 - 14*s + 5) := by ring
    rw [e]; exact (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 1/4) hf0) hf1)
  have hLd : 0 ≤ s ^ 2 / 4 - d := by linarith
  have eB : (s ^ 2 / 4) ^ 4 * (-16*d^4 + 8*d^3*s^2 - 32*d^3*s + 32*d^3 - 4*d^2*s^4 + 22*d^2*s^3 - 35*d^2*s^2 + 24*d^2*s - 4*d^2 + 3*d*s^6/2 - 9*d*s^5 + 59*d*s^4/2 - 42*d*s^3 + 24*d*s^2 - 4*d*s - 3*s^8/16 + 11*s^7/8 - 59*s^6/16 + 4*s^5 - s^4/4 - 5*s^3/2 + 5*s^2/4) = 1 * (-3*s^8/16 + 11*s^7/8 - 59*s^6/16 + 4*s^5 - s^4/4 - 5*s^3/2 + 5*s^2/4) * d ^ 0 * (s ^ 2 / 4 - d) ^ 4 + 4 * (-3*s^8/32 + 13*s^7/16 - 59*s^6/32 + 11*s^5/8 + 5*s^4/4 - 11*s^3/4 + 5*s^2/4) * d ^ 1 * (s ^ 2 / 4 - d) ^ 3 + 6 * (-s^8/24 + 23*s^7/48 - 35*s^6/96 - s^5 + 65*s^4/24 - 3*s^3 + 5*s^2/4) * d ^ 2 * (s ^ 2 / 4 - d) ^ 2 + 4 * (s^7/4 + 7*s^6/8 - 25*s^5/8 + 33*s^4/8 - 13*s^3/4 + 5*s^2/4) * d ^ 3 * (s ^ 2 / 4 - d) ^ 1 + 1 * (2*s^6 - 5*s^5 + 11*s^4/2 - 7*s^3/2 + 5*s^2/4) * d ^ 4 * (s ^ 2 / 4 - d) ^ 0 := by ring
  have hR : 0 ≤ 1 * (-3*s^8/16 + 11*s^7/8 - 59*s^6/16 + 4*s^5 - s^4/4 - 5*s^3/2 + 5*s^2/4) * d ^ 0 * (s ^ 2 / 4 - d) ^ 4 + 4 * (-3*s^8/32 + 13*s^7/16 - 59*s^6/32 + 11*s^5/8 + 5*s^4/4 - 11*s^3/4 + 5*s^2/4) * d ^ 1 * (s ^ 2 / 4 - d) ^ 3 + 6 * (-s^8/24 + 23*s^7/48 - 35*s^6/96 - s^5 + 65*s^4/24 - 3*s^3 + 5*s^2/4) * d ^ 2 * (s ^ 2 / 4 - d) ^ 2 + 4 * (s^7/4 + 7*s^6/8 - 25*s^5/8 + 33*s^4/8 - 13*s^3/4 + 5*s^2/4) * d ^ 3 * (s ^ 2 / 4 - d) ^ 1 + 1 * (2*s^6 - 5*s^5 + 11*s^4/2 - 7*s^3/2 + 5*s^2/4) * d ^ 4 * (s ^ 2 / 4 - d) ^ 0 := by positivity
  rcases eq_or_lt_of_le (by positivity : (0:ℝ) ≤ s ^ 2 / 4) with hz | hz
  · have hd0 : d = 0 := le_antisymm (by linarith) hd
    have eq0 : -16*d^4 + 8*d^3*s^2 - 32*d^3*s + 32*d^3 - 4*d^2*s^4 + 22*d^2*s^3 - 35*d^2*s^2 + 24*d^2*s - 4*d^2 + 3*d*s^6/2 - 9*d*s^5 + 59*d*s^4/2 - 42*d*s^3 + 24*d*s^2 - 4*d*s - 3*s^8/16 + 11*s^7/8 - 59*s^6/16 + 4*s^5 - s^4/4 - 5*s^3/2 + 5*s^2/4 = -3*s^8/16 + 11*s^7/8 - 59*s^6/16 + 4*s^5 - s^4/4 - 5*s^3/2 + 5*s^2/4 := by rw [hd0]; ring
    rw [eq0]; exact hb0
  · rw [← eB] at hR
    exact (mul_nonneg_iff_of_pos_left (pow_pos hz 4)).1 hR

set_option maxHeartbeats 1000000 in
lemma polyH_hi (s d : ℝ) (h0 : 0 ≤ s) (h1 : 1 ≤ s) (h2 : s ≤ 2) (hd : 0 ≤ d) (hL : d ≤ (2 - s) ^ 2 / 4) :
    0 ≤ -16*d^4 + 8*d^3*s^2 - 32*d^3*s + 32*d^3 - 4*d^2*s^4 + 22*d^2*s^3 - 35*d^2*s^2 + 24*d^2*s - 4*d^2 + 3*d*s^6/2 - 9*d*s^5 + 59*d*s^4/2 - 42*d*s^3 + 24*d*s^2 - 4*d*s - 3*s^8/16 + 11*s^7/8 - 59*s^6/16 + 4*s^5 - s^4/4 - 5*s^3/2 + 5*s^2/4 := by
  have hA : 0 ≤ s - 1 := by linarith
  have hB : 0 ≤ 2 - s := by linarith
  have hb0 : 0 ≤ -3*s^8/16 + 11*s^7/8 - 59*s^6/16 + 4*s^5 - s^4/4 - 5*s^3/2 + 5*s^2/4 := by
    have hf0 : 0 ≤ (s - 1) ^ 2 := by positivity
    have hf1 : 0 ≤ s ^ 2 := pow_nonneg h0 2
    have hg2 : 0 < -s^2 + 2*s + 2 := by nlinarith [mul_nonneg hA hB, mul_nonneg (mul_nonneg hA hB) hA, mul_nonneg (mul_nonneg hA hB) hB, mul_nonneg (mul_nonneg hA hA) hA, mul_nonneg (mul_nonneg hB hB) hB, sq_nonneg (s - 3/2), mul_nonneg (mul_nonneg hA hB) (mul_nonneg hA hB), mul_nonneg (mul_nonneg (mul_nonneg hA hB) (mul_nonneg hA hB)) hA, mul_nonneg (mul_nonneg (mul_nonneg hA hB) (mul_nonneg hA hB)) hB]
    have hf2 : 0 ≤ (-s^2 + 2*s + 2) := hg2.le
    have hg3 : 0 < 3*s^2 - 10*s + 10 := by nlinarith [mul_nonneg hA hB, mul_nonneg (mul_nonneg hA hB) hA, mul_nonneg (mul_nonneg hA hB) hB, mul_nonneg (mul_nonneg hA hA) hA, mul_nonneg (mul_nonneg hB hB) hB, sq_nonneg (s - 3/2), mul_nonneg (mul_nonneg hA hB) (mul_nonneg hA hB), mul_nonneg (mul_nonneg (mul_nonneg hA hB) (mul_nonneg hA hB)) hA, mul_nonneg (mul_nonneg (mul_nonneg hA hB) (mul_nonneg hA hB)) hB]
    have hf3 : 0 ≤ (3*s^2 - 10*s + 10) := hg3.le
    have e : -3*s^8/16 + 11*s^7/8 - 59*s^6/16 + 4*s^5 - s^4/4 - 5*s^3/2 + 5*s^2/4 = (1/16) * ((s - 1) ^ 2) * (s ^ 2) * (-s^2 + 2*s + 2) * (3*s^2 - 10*s + 10) := by ring
    rw [e]; exact (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 1/16) hf0) hf1) hf2) hf3)
  have hb1 : 0 ≤ -3*s^8/32 + 7*s^7/16 + 25*s^6/32 - 33*s^5/4 + 153*s^4/8 - 77*s^3/4 + 33*s^2/4 - s := by
    have hf0 : 0 ≤ s ^ 1 := pow_nonneg h0 1
    have hf1 : 0 ≤ (s - 1) ^ 2 := by positivity
    have hg2 : 0 < -3*s^5 + 8*s^4 + 44*s^3 - 184*s^2 + 200*s - 32 := by nlinarith [mul_nonneg hA hB, mul_nonneg (mul_nonneg hA hB) hA, mul_nonneg (mul_nonneg hA hB) hB, mul_nonneg (mul_nonneg hA hA) hA, mul_nonneg (mul_nonneg hB hB) hB, sq_nonneg (s - 3/2), mul_nonneg (mul_nonneg hA hB) (mul_nonneg hA hB), mul_nonneg (mul_nonneg (mul_nonneg hA hB) (mul_nonneg hA hB)) hA, mul_nonneg (mul_nonneg (mul_nonneg hA hB) (mul_nonneg hA hB)) hB]
    have hf2 : 0 ≤ (-3*s^5 + 8*s^4 + 44*s^3 - 184*s^2 + 200*s - 32) := hg2.le
    have e : -3*s^8/32 + 7*s^7/16 + 25*s^6/32 - 33*s^5/4 + 153*s^4/8 - 77*s^3/4 + 33*s^2/4 - s = (1/32) * (s ^ 1) * ((s - 1) ^ 2) * (-3*s^5 + 8*s^4 + 44*s^3 - 184*s^2 + 200*s - 32) := by ring
    rw [e]; exact (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 1/32) hf0) hf1) hf2)
  have hb2 : 0 ≤ -s^8/24 + s^7/16 + 197*s^6/96 - 21*s^5/2 + 473*s^4/24 - 43*s^3/3 + 5*s^2/12 + 10*s/3 - 2/3 := by
    have hg0 : 0 < -4*s^8 + 6*s^7 + 197*s^6 - 1008*s^5 + 1892*s^4 - 1376*s^3 + 40*s^2 + 320*s - 64 := by nlinarith [mul_nonneg hA hB, mul_nonneg (mul_nonneg hA hB) hA, mul_nonneg (mul_nonneg hA hB) hB, mul_nonneg (mul_nonneg hA hA) hA, mul_nonneg (mul_nonneg hB hB) hB, sq_nonneg (s - 3/2), mul_nonneg (mul_nonneg hA hB) (mul_nonneg hA hB), mul_nonneg (mul_nonneg (mul_nonneg hA hB) (mul_nonneg hA hB)) hA, mul_nonneg (mul_nonneg (mul_nonneg hA hB) (mul_nonneg hA hB)) hB]
    have hf0 : 0 ≤ (-4*s^8 + 6*s^7 + 197*s^6 - 1008*s^5 + 1892*s^4 - 1376*s^3 + 40*s^2 + 320*s - 64) := hg0.le
    have e : -s^8/24 + s^7/16 + 197*s^6/96 - 21*s^5/2 + 473*s^4/24 - 43*s^3/3 + 5*s^2/12 + 10*s/3 - 2/3 = (1/96) * (-4*s^8 + 6*s^7 + 197*s^6 - 1008*s^5 + 1892*s^4 - 1376*s^3 + 40*s^2 + 320*s - 64) := by ring
    rw [e]; exact (mul_nonneg (by norm_num : (0:ℝ) ≤ 1/96) hf0)
  have hb3 : 0 ≤ -s^7/4 + 29*s^6/8 - 67*s^5/4 + 73*s^4/2 - 175*s^3/4 + 135*s^2/4 - 19*s + 6 := by
    have hg0 : 0 < -2*s^7 + 29*s^6 - 134*s^5 + 292*s^4 - 350*s^3 + 270*s^2 - 152*s + 48 := by nlinarith [mul_nonneg hA hB, mul_nonneg (mul_nonneg hA hB) hA, mul_nonneg (mul_nonneg hA hB) hB, mul_nonneg (mul_nonneg hA hA) hA, mul_nonneg (mul_nonneg hB hB) hB, sq_nonneg (s - 3/2), mul_nonneg (mul_nonneg hA hB) (mul_nonneg hA hB), mul_nonneg (mul_nonneg (mul_nonneg hA hB) (mul_nonneg hA hB)) hA, mul_nonneg (mul_nonneg (mul_nonneg hA hB) (mul_nonneg hA hB)) hB]
    have hf0 : 0 ≤ (-2*s^7 + 29*s^6 - 134*s^5 + 292*s^4 - 350*s^3 + 270*s^2 - 152*s + 48) := hg0.le
    have e : -s^7/4 + 29*s^6/8 - 67*s^5/4 + 73*s^4/2 - 175*s^3/4 + 135*s^2/4 - 19*s + 6 = (1/8) * (-2*s^7 + 29*s^6 - 134*s^5 + 292*s^4 - 350*s^3 + 270*s^2 - 152*s + 48) := by ring
    rw [e]; exact (mul_nonneg (by norm_num : (0:ℝ) ≤ 1/8) hf0)
  have hb4 : 0 ≤ 2*s^6 - 13*s^5 + 69*s^4/2 - 103*s^3/2 + 209*s^2/4 - 36*s + 12 := by
    have hg0 : 0 < 8*s^6 - 52*s^5 + 138*s^4 - 206*s^3 + 209*s^2 - 144*s + 48 := by nlinarith [mul_nonneg hA hB, mul_nonneg (mul_nonneg hA hB) hA, mul_nonneg (mul_nonneg hA hB) hB, mul_nonneg (mul_nonneg hA hA) hA, mul_nonneg (mul_nonneg hB hB) hB, sq_nonneg (s - 3/2), mul_nonneg (mul_nonneg hA hB) (mul_nonneg hA hB), mul_nonneg (mul_nonneg (mul_nonneg hA hB) (mul_nonneg hA hB)) hA, mul_nonneg (mul_nonneg (mul_nonneg hA hB) (mul_nonneg hA hB)) hB]
    have hf0 : 0 ≤ (8*s^6 - 52*s^5 + 138*s^4 - 206*s^3 + 209*s^2 - 144*s + 48) := hg0.le
    have e : 2*s^6 - 13*s^5 + 69*s^4/2 - 103*s^3/2 + 209*s^2/4 - 36*s + 12 = (1/4) * (8*s^6 - 52*s^5 + 138*s^4 - 206*s^3 + 209*s^2 - 144*s + 48) := by ring
    rw [e]; exact (mul_nonneg (by norm_num : (0:ℝ) ≤ 1/4) hf0)
  have hLd : 0 ≤ (2 - s) ^ 2 / 4 - d := by linarith
  have eB : ((2 - s) ^ 2 / 4) ^ 4 * (-16*d^4 + 8*d^3*s^2 - 32*d^3*s + 32*d^3 - 4*d^2*s^4 + 22*d^2*s^3 - 35*d^2*s^2 + 24*d^2*s - 4*d^2 + 3*d*s^6/2 - 9*d*s^5 + 59*d*s^4/2 - 42*d*s^3 + 24*d*s^2 - 4*d*s - 3*s^8/16 + 11*s^7/8 - 59*s^6/16 + 4*s^5 - s^4/4 - 5*s^3/2 + 5*s^2/4) = 1 * (-3*s^8/16 + 11*s^7/8 - 59*s^6/16 + 4*s^5 - s^4/4 - 5*s^3/2 + 5*s^2/4) * d ^ 0 * ((2 - s) ^ 2 / 4 - d) ^ 4 + 4 * (-3*s^8/32 + 7*s^7/16 + 25*s^6/32 - 33*s^5/4 + 153*s^4/8 - 77*s^3/4 + 33*s^2/4 - s) * d ^ 1 * ((2 - s) ^ 2 / 4 - d) ^ 3 + 6 * (-s^8/24 + s^7/16 + 197*s^6/96 - 21*s^5/2 + 473*s^4/24 - 43*s^3/3 + 5*s^2/12 + 10*s/3 - 2/3) * d ^ 2 * ((2 - s) ^ 2 / 4 - d) ^ 2 + 4 * (-s^7/4 + 29*s^6/8 - 67*s^5/4 + 73*s^4/2 - 175*s^3/4 + 135*s^2/4 - 19*s + 6) * d ^ 3 * ((2 - s) ^ 2 / 4 - d) ^ 1 + 1 * (2*s^6 - 13*s^5 + 69*s^4/2 - 103*s^3/2 + 209*s^2/4 - 36*s + 12) * d ^ 4 * ((2 - s) ^ 2 / 4 - d) ^ 0 := by ring
  have hR : 0 ≤ 1 * (-3*s^8/16 + 11*s^7/8 - 59*s^6/16 + 4*s^5 - s^4/4 - 5*s^3/2 + 5*s^2/4) * d ^ 0 * ((2 - s) ^ 2 / 4 - d) ^ 4 + 4 * (-3*s^8/32 + 7*s^7/16 + 25*s^6/32 - 33*s^5/4 + 153*s^4/8 - 77*s^3/4 + 33*s^2/4 - s) * d ^ 1 * ((2 - s) ^ 2 / 4 - d) ^ 3 + 6 * (-s^8/24 + s^7/16 + 197*s^6/96 - 21*s^5/2 + 473*s^4/24 - 43*s^3/3 + 5*s^2/12 + 10*s/3 - 2/3) * d ^ 2 * ((2 - s) ^ 2 / 4 - d) ^ 2 + 4 * (-s^7/4 + 29*s^6/8 - 67*s^5/4 + 73*s^4/2 - 175*s^3/4 + 135*s^2/4 - 19*s + 6) * d ^ 3 * ((2 - s) ^ 2 / 4 - d) ^ 1 + 1 * (2*s^6 - 13*s^5 + 69*s^4/2 - 103*s^3/2 + 209*s^2/4 - 36*s + 12) * d ^ 4 * ((2 - s) ^ 2 / 4 - d) ^ 0 := by positivity
  rcases eq_or_lt_of_le (by positivity : (0:ℝ) ≤ (2 - s) ^ 2 / 4) with hz | hz
  · have hd0 : d = 0 := le_antisymm (by linarith) hd
    have eq0 : -16*d^4 + 8*d^3*s^2 - 32*d^3*s + 32*d^3 - 4*d^2*s^4 + 22*d^2*s^3 - 35*d^2*s^2 + 24*d^2*s - 4*d^2 + 3*d*s^6/2 - 9*d*s^5 + 59*d*s^4/2 - 42*d*s^3 + 24*d*s^2 - 4*d*s - 3*s^8/16 + 11*s^7/8 - 59*s^6/16 + 4*s^5 - s^4/4 - 5*s^3/2 + 5*s^2/4 = -3*s^8/16 + 11*s^7/8 - 59*s^6/16 + 4*s^5 - s^4/4 - 5*s^3/2 + 5*s^2/4 := by rw [hd0]; ring
    rw [eq0]; exact hb0
  · rw [← eB] at hR
    exact (mul_nonneg_iff_of_pos_left (pow_pos hz 4)).1 hR


noncomputable def hphi (x : ℝ) : ℝ := (1 - 2 * x) * (1 - x * (1 - x)) / (1 + 2 * x * (1 - x))

lemma hden_pos {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) : 0 < 1 + 2 * x * (1 - x) := by
  have := mul_nonneg hx.1 (sub_nonneg.2 hx.2); nlinarith

lemma hphi_abs {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) : |hphi x| ≤ 1 := by
  have hd := hden_pos hx
  have hw : 0 ≤ x * (1 - x) := mul_nonneg hx.1 (sub_nonneg.2 hx.2)
  have hw1 : x * (1 - x) ≤ 1 := by nlinarith [hx.1, hx.2]
  unfold hphi; rw [abs_div, abs_of_pos hd, div_le_iff₀ hd, abs_mul, abs_of_nonneg (by linarith : (0:ℝ) ≤ 1 - x * (1 - x))]
  have h12 : |1 - 2 * x| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
  nlinarith [abs_nonneg (1 - 2 * x)]

lemma measurable_hphi : Measurable hphi := by
  unfold hphi; fun_prop

lemma polyA_all (s d : ℝ) (h0 : 0 ≤ s) (h2 : s ≤ 2) (hd : 0 ≤ d) (hL1 : d ≤ s ^ 2 / 4)
    (hL2 : d ≤ (2 - s) ^ 2 / 4) : 0 ≤ -8*d^3 + d^2*s^2 - 6*d^2*s + 5*d^2 + d*s^4 - 2*d*s^3 + 27*d*s^2/2 - 16*d*s + 8*d - 3*s^6/16 + 7*s^5/8 - 19*s^4/16 + s^3/2 + s^2/4 - s/2 + 1/4 := by
  rcases le_total s 1 with h | h
  · exact polyA_lo s d h0 h hd hL1
  · exact polyA_hi s d h0 h h2 hd hL2

lemma polyH_all (s d : ℝ) (h0 : 0 ≤ s) (h2 : s ≤ 2) (hd : 0 ≤ d) (hL1 : d ≤ s ^ 2 / 4)
    (hL2 : d ≤ (2 - s) ^ 2 / 4) : 0 ≤ -16*d^4 + 8*d^3*s^2 - 32*d^3*s + 32*d^3 - 4*d^2*s^4 + 22*d^2*s^3 - 35*d^2*s^2 + 24*d^2*s - 4*d^2 + 3*d*s^6/2 - 9*d*s^5 + 59*d*s^4/2 - 42*d*s^3 + 24*d*s^2 - 4*d*s - 3*s^8/16 + 11*s^7/8 - 59*s^6/16 + 4*s^5 - s^4/4 - 5*s^3/2 + 5*s^2/4 := by
  rcases le_total s 1 with h | h
  · exact polyH_lo s d h0 h hd hL1
  · exact polyH_hi s d h0 h h2 hd hL2

lemma q0A {a b : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1) :
    ((a + b) / 2) ^ 2 ≤ 1 / 4 - hphi a * a - hphi b * b := by
  obtain ⟨a0, a1⟩ := ha; obtain ⟨b0, b1⟩ := hb
  have D1 := hden_pos ⟨a0, a1⟩; have D2 := hden_pos ⟨b0, b1⟩
  have key := polyA_all (a + b) ((a - b) ^ 2 / 4) (by linarith) (by linarith) (by positivity)
    (by nlinarith [mul_nonneg a0 b0]) (by nlinarith [mul_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 b1)])
  have e1 : (1 / 4 - (a + b) ^ 2 / 4) * (1 + 2 * a * (1 - a)) * (1 + 2 * b * (1 - b))
      - ((1 - 2 * a) * (1 - a * (1 - a)) * a * (1 + 2 * b * (1 - b))
        + (1 - 2 * b) * (1 - b * (1 - b)) * b * (1 + 2 * a * (1 - a))) = -8*((a - b) ^ 2 / 4)^3 + ((a - b) ^ 2 / 4)^2*(a + b)^2 - 6*((a - b) ^ 2 / 4)^2*(a + b) + 5*((a - b) ^ 2 / 4)^2 + ((a - b) ^ 2 / 4)*(a + b)^4 - 2*((a - b) ^ 2 / 4)*(a + b)^3 + 27*((a - b) ^ 2 / 4)*(a + b)^2/2 - 16*((a - b) ^ 2 / 4)*(a + b) + 8*((a - b) ^ 2 / 4) - 3*(a + b)^6/16 + 7*(a + b)^5/8 - 19*(a + b)^4/16 + (a + b)^3/2 + (a + b)^2/4 - (a + b)/2 + 1/4 := by ring
  have e2 : 1 / 4 - hphi a * a - hphi b * b - ((a + b) / 2) ^ 2 =
      ((1 / 4 - (a + b) ^ 2 / 4) * (1 + 2 * a * (1 - a)) * (1 + 2 * b * (1 - b))
      - ((1 - 2 * a) * (1 - a * (1 - a)) * a * (1 + 2 * b * (1 - b))
        + (1 - 2 * b) * (1 - b * (1 - b)) * b * (1 + 2 * a * (1 - a)))) /
        ((1 + 2 * a * (1 - a)) * (1 + 2 * b * (1 - b))) := by
    unfold hphi; field_simp; ring
  have : 0 ≤ 1 / 4 - hphi a * a - hphi b * b - ((a + b) / 2) ^ 2 := by
    rw [e2, e1]; positivity
  linarith

lemma q1H {a b : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1) :
    (1 - 2 * a * b / (a + b)) ^ 2 ≤ 1 / 4 + hphi a * (1 - a) + hphi b * (1 - b) := by
  obtain ⟨a0, a1⟩ := ha; obtain ⟨b0, b1⟩ := hb
  have D1 := hden_pos ⟨a0, a1⟩; have D2 := hden_pos ⟨b0, b1⟩
  rcases eq_or_lt_of_le (add_nonneg a0 b0) with hs | hs
  · have ha' : a = 0 := by linarith
    have hb' : b = 0 := by linarith
    subst ha' hb'; norm_num [hphi]
  · have key := polyH_all (a + b) ((a - b) ^ 2 / 4) (by linarith) (by linarith) (by positivity)
      (by nlinarith [mul_nonneg a0 b0]) (by nlinarith [mul_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 b1)])
    have e1 : ((a + b) ^ 2 / 4 - (a + b - 2 * a * b) ^ 2) * (1 + 2 * a * (1 - a)) * (1 + 2 * b * (1 - b))
        + (a + b) ^ 2 * ((1 - 2 * a) * (1 - a * (1 - a)) * (1 - a) * (1 + 2 * b * (1 - b))
          + (1 - 2 * b) * (1 - b * (1 - b)) * (1 - b) * (1 + 2 * a * (1 - a))) = -16*((a - b) ^ 2 / 4)^4 + 8*((a - b) ^ 2 / 4)^3*(a + b)^2 - 32*((a - b) ^ 2 / 4)^3*(a + b) + 32*((a - b) ^ 2 / 4)^3 - 4*((a - b) ^ 2 / 4)^2*(a + b)^4 + 22*((a - b) ^ 2 / 4)^2*(a + b)^3 - 35*((a - b) ^ 2 / 4)^2*(a + b)^2 + 24*((a - b) ^ 2 / 4)^2*(a + b) - 4*((a - b) ^ 2 / 4)^2 + 3*((a - b) ^ 2 / 4)*(a + b)^6/2 - 9*((a - b) ^ 2 / 4)*(a + b)^5 + 59*((a - b) ^ 2 / 4)*(a + b)^4/2 - 42*((a - b) ^ 2 / 4)*(a + b)^3 + 24*((a - b) ^ 2 / 4)*(a + b)^2 - 4*((a - b) ^ 2 / 4)*(a + b) - 3*(a + b)^8/16 + 11*(a + b)^7/8 - 59*(a + b)^6/16 + 4*(a + b)^5 - (a + b)^4/4 - 5*(a + b)^3/2 + 5*(a + b)^2/4 := by ring
    have e2 : 1 / 4 + hphi a * (1 - a) + hphi b * (1 - b) - (1 - 2 * a * b / (a + b)) ^ 2 =
        (((a + b) ^ 2 / 4 - (a + b - 2 * a * b) ^ 2) * (1 + 2 * a * (1 - a)) * (1 + 2 * b * (1 - b))
        + (a + b) ^ 2 * ((1 - 2 * a) * (1 - a * (1 - a)) * (1 - a) * (1 + 2 * b * (1 - b))
          + (1 - 2 * b) * (1 - b * (1 - b)) * (1 - b) * (1 + 2 * a * (1 - a)))) /
          ((a + b) ^ 2 * ((1 + 2 * a * (1 - a)) * (1 + 2 * b * (1 - b)))) := by
      unfold hphi; field_simp; ring
    have : 0 ≤ 1 / 4 + hphi a * (1 - a) + hphi b * (1 - b) - (1 - 2 * a * b / (a + b)) ^ 2 := by
      rw [e2, e1]; positivity
    linarith

lemma harm_mem {a b : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ 2 * a * b / (a + b) ∧ 2 * a * b / (a + b) ≤ (a + b) / 2 := by
  obtain ⟨a0, a1⟩ := ha; obtain ⟨b0, b1⟩ := hb
  refine ⟨by positivity, ?_⟩
  rcases eq_or_lt_of_le (add_nonneg a0 b0) with hs | hs
  · rw [← hs]; simp
  · rw [div_le_div_iff₀ hs (by norm_num)]; nlinarith [sq_nonneg (a - b)]

end HarmSand

theorem RegGen_harmonic_arith_sandwich_aux :
    (∀ f : ℝ → ℝ → ℝ, Measurable (Function.uncurry f) →
      (∀ x₁ ∈ Set.Icc (0:ℝ) 1, ∀ x₂ ∈ Set.Icc (0:ℝ) 1,
        2 * x₁ * x₂ / (x₁ + x₂) ≤ f x₁ x₂ ∧ f x₁ x₂ ≤ (x₁ + x₂) / 2) →
      RegGen.{u} f = ((1 / 4 : ℝ) : EReal)) ∧
    RegGen.{u} (fun x₁ x₂ => 2 * x₁ * x₂ / (x₁ + x₂)) = ((1 / 4 : ℝ) : EReal) := by
  have main : ∀ f : ℝ → ℝ → ℝ, Measurable (Function.uncurry f) →
      (∀ x₁ ∈ Set.Icc (0:ℝ) 1, ∀ x₂ ∈ Set.Icc (0:ℝ) 1,
        2 * x₁ * x₂ / (x₁ + x₂) ≤ f x₁ x₂ ∧ f x₁ x₂ ≤ (x₁ + x₂) / 2) →
      RegGen.{u} f = ((1 / 4 : ℝ) : EReal) := by
    intro f hfm hsand
    have hf : IsAggFn f := by
      intro a ha b hb
      obtain ⟨h1, h2⟩ := hsand a ha b hb
      obtain ⟨h3, -⟩ := HarmSand.harm_mem ha hb
      exact ⟨h3.trans h1, by linarith [ha.2, hb.2]⟩
    refine le_antisymm ((RegGen_multiplier_certificate.{u}).1 f HarmSand.hphi 1 hf hfm
      HarmSand.measurable_hphi (fun x hx => HarmSand.hphi_abs hx) ?_) ?_
    · intro a ha b hb
      obtain ⟨h1, h2⟩ := hsand a ha b hb
      obtain ⟨h3, -⟩ := HarmSand.harm_mem ha hb
      have hf0 : 0 ≤ f a b := h3.trans h1
      have hf1 : f a b ≤ 1 := by linarith [ha.2, hb.2]
      constructor
      · exact (pow_le_pow_left₀ hf0 h2 2).trans (HarmSand.q0A ha hb)
      · have k1 : 0 ≤ 1 - f a b := by linarith
        have k2 : 1 - f a b ≤ 1 - 2 * a * b / (a + b) := by linarith
        exact (pow_le_pow_left₀ k1 k2 2).trans (HarmSand.q1H ha hb)
    · have hm : (1 / 2 : ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨by norm_num, by norm_num⟩
      obtain ⟨h1, h2⟩ := hsand _ hm _ hm
      have e : f (1 / 2) (1 / 2) = 1 / 2 := by norm_num at h1 h2; linarith
      have h := (RegGen_ge_diag.{u} f (1 / 2) ⟨by norm_num, by norm_num⟩).2
      refine le_trans (EReal.coe_le_coe_iff.2 ?_) h
      rw [e]; norm_num
  refine ⟨main, main _ ?_ ?_⟩
  · exact (measurable_fst.const_mul 2 |>.mul measurable_snd).div (measurable_fst.add measurable_snd)
  · intro a ha b hb
    exact ⟨le_refl _, (HarmSand.harm_mem ha hb).2⟩

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution :
    (∀ f : ℝ → ℝ → ℝ, Measurable (Function.uncurry f) →
      (∀ x₁ ∈ Set.Icc (0:ℝ) 1, ∀ x₂ ∈ Set.Icc (0:ℝ) 1,
        2 * x₁ * x₂ / (x₁ + x₂) ≤ f x₁ x₂ ∧ f x₁ x₂ ≤ (x₁ + x₂) / 2) →
      RegGen.{u} f = ((1 / 4 : ℝ) : EReal)) ∧
    RegGen.{u} (fun x₁ x₂ => 2 * x₁ * x₂ / (x₁ + x₂)) = ((1 / 4 : ℝ) : EReal) :=
  RegGen_harmonic_arith_sandwich_aux.{u}
