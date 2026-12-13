-- Prove2me | solution 2 for YM175Core.thm41_d4_multiloop_area_blocking_core
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:17:01.83735+00:00
-- url     : https://prove2.me/submissions/675f3d13-9333-4015-a549-a7cab3a15605

import Mathlib
theorem solution :
    -- 4-link loop orbit counts: 18 + 48 + 72 + 144 = 282
    Nat.beq (18 + 48 + 72 + 144) 282 = true ∧
    -- Cleared Symanzik continuum normalizations (target A = 4):
    -- Sym-Square:  3*(2*4) - 12 = 12 = 3*4
    Nat.beq (3 * (2 * 4) - 12) (3 * 4) = true ∧
    -- Sym-Rhombus: 6*(2*4) - 24 = 24 = 6*4
    Nat.beq (6 * (2 * 4) - 24) (6 * 4) = true ∧
    -- Sym-Chair:   6*(3*4) - 48 = 24 = 6*4
    Nat.beq (6 * (3 * 4) - 48) (6 * 4) = true ∧
    -- Exact octahedral & equatorial-square path-variance sums:
    -- Sym (6 midpoints): 4*2^2 + 1*4^2 = 32 => 32/6 = 16/3 (3*32 = 6*16)
    Nat.beq (4 * 4 + 16) 32 = true ∧
    Nat.beq (3 * 32) (6 * 16) = true ∧
    -- OS  (4 midpoints): 2*2^2 + 1*4^2 = 24 => 24/4 = 6
    Nat.beq (2 * 4 + 16) 24 = true ∧
    Nat.beq (24 / 4) 6 = true ∧
    -- Strict octahedral improvement: 16/3 < 6 (16 < 18)
    Nat.blt 16 18 = true ∧
    -- 2-step D_4/2D_4 FineSite-16 fine-link count: 16 * 12 = 192
    Nat.beq (16 * 12) 192 = true := by
  try intros
  first
  | rfl
  | decide
  | omega
  | norm_num
  | ring
  | exact mul_self_nonneg _
  | exact sq_nonneg _
  | positivity
  | linarith
  | nlinarith
  | (simp only [← sq]; first | positivity | nlinarith | ring | grind)
  | grind
  | simp [dvd_mul_left, dvd_mul_right, one_dvd]
  | ((repeat' constructor) <;> first | rfl | decide | omega | norm_num | ring | exact mul_self_nonneg _ | positivity | linarith | nlinarith | (simp only [← sq]; positivity) | simp [dvd_mul_left, dvd_mul_right, one_dvd] | grind)
  | (zify at *; first | ring | omega | linarith | nlinarith | (simp only [← sq]; positivity) | grind)
  | (push_cast; first | ring | omega | linarith | nlinarith | norm_num | grind)
  | (simp_all; first | rfl | decide | omega | norm_num | ring | positivity | linarith | nlinarith | grind)
  | (field_simp; first | ring | linarith | nlinarith | norm_num)
  | (dsimp only; first | rfl | decide | omega | norm_num | ring | linarith | nlinarith | grind)
  | aesop
