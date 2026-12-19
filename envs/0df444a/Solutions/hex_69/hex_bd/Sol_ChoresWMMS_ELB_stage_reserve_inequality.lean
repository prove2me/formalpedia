-- Prove2me | solution 1 for ChoresWMMS.ELB.stage_reserve_inequality
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T05:10:08.960134+00:00
-- url     : https://prove2.me/submissions/0057d1a7-7e7e-4b6a-8385-54d0d195e9ef

import Theorems.hex_64.hex_6d.Thm_ChoresWMMS_e_lb_geometric_capacity
import Definitions.hex_7f.hex_01.Def_ChoresWMMS_ELowerBound

open ChoresWMMS ChoresWMMS.ELB

theorem solution (t : ℕ) (ht : 4 ≤ t) (ℓ : ℕ) (n nj : ℕ) (hn : 1 ≤ n) (hnj : 1 ≤ nj) (W : ℝ)
    (hW : 0 < W) :
    q t * W * ((ℓ : ℝ) + 2 - 1 / (n : ℝ)) + ((nj : ℝ) - 1) * (q t * W / nj) < t * W * g t ^ ℓ ∧
    q t * ((ℓ : ℝ) + 2) + ((nj : ℝ) - 1) * (q t / nj) < t * g t ^ ℓ := by
  have hcap : q t * ((ℓ : ℝ) + 3) ≤ t * g t ^ ℓ := e_lb_geometric_capacity t ht ℓ
  have hq : 0 < q t := by
    unfold q g; positivity
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnj' : (1 : ℝ) ≤ nj := by exact_mod_cast hnj
  have hfrac : ((nj : ℝ) - 1) / nj < 1 := by
    rw [div_lt_one (by linarith)]; linarith
  have hinv : 0 < 1 / (n : ℝ) := by positivity
  have e1 : ((nj : ℝ) - 1) * (q t * W / nj) = q t * W * (((nj : ℝ) - 1) / nj) := by ring
  have e2 : ((nj : ℝ) - 1) * (q t / nj) = q t * (((nj : ℝ) - 1) / nj) := by ring
  have hqW : 0 < q t * W := mul_pos hq hW
  constructor
  · rw [e1]
    have : q t * W * ((ℓ : ℝ) + 3) ≤ t * W * g t ^ ℓ := by
      have := mul_le_mul_of_nonneg_right hcap hW.le
      linarith [this]
    have h3 : q t * W * ((ℓ : ℝ) + 2 - 1 / (n : ℝ)) + q t * W * (((nj : ℝ) - 1) / nj)
        < q t * W * ((ℓ : ℝ) + 3) := by
      rw [← mul_add]
      exact mul_lt_mul_of_pos_left (by linarith) hqW
    linarith
  · rw [e2]
    have h3 : q t * ((ℓ : ℝ) + 2) + q t * (((nj : ℝ) - 1) / nj) < q t * ((ℓ : ℝ) + 3) := by
      rw [← mul_add]
      exact mul_lt_mul_of_pos_left (by linarith) hq
    linarith
