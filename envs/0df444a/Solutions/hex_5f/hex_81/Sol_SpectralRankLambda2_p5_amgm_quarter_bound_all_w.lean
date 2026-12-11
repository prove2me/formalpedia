-- Prove2me | solution 1 for SpectralRankLambda2.p5_amgm_quarter_bound_all_w
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:13:19.30466+00:00
-- url     : https://prove2.me/submissions/523d845a-6c9e-47dc-b404-2918e9c4f756

import Definitions.hex_46.hex_16.Def_SpectralRankLambda2Sharp_9EFB35
import Theorems.hex_fa.hex_f3.Thm_SpectralRankLambda2_four_mul_le_sq_add

open SpectralRankLambda2

theorem solution (w0 w1 w3 w4 : Nat) :
    16 * (w1 * w3 * (w0 + w4)) ≤ (w1 + w3) * ((w0 + w1 + w3 + w4) * (w0 + w1 + w3 + w4)) := by
  have h1 : 4 * (w1 * w3) ≤ (w1 + w3) * (w1 + w3) := four_mul_le_sq_add w1 w3
  have h2 : 4 * ((w1 + w3) * (w0 + w4)) ≤ (w0 + w1 + w3 + w4) * (w0 + w1 + w3 + w4) := by
    have hsum : w0 + w1 + w3 + w4 = (w1 + w3) + (w0 + w4) := by omega
    rw [hsum]
    exact four_mul_le_sq_add (w1 + w3) (w0 + w4)
  have s1 : 16 * (w1 * w3 * (w0 + w4)) ≤ 4 * ((w1 + w3) * (w1 + w3) * (w0 + w4)) := by
    have hL : 16 * (w1 * w3 * (w0 + w4)) = (4 * (w1 * w3)) * (4 * (w0 + w4)) := by
      have : 4 * 4 = 16 := rfl
      calc
        16 * (w1 * w3 * (w0 + w4)) = (4 * 4) * (w1 * w3 * (w0 + w4)) := by rw [this]
        _ = (4 * (w1 * w3)) * (4 * (w0 + w4)) := by ac_rfl
    have hR : 4 * ((w1 + w3) * (w1 + w3) * (w0 + w4)) = ((w1 + w3) * (w1 + w3)) * (4 * (w0 + w4)) := by ac_rfl
    rw [hL, hR]
    exact Nat.mul_le_mul_right (4 * (w0 + w4)) h1
  have s2 : 4 * ((w1 + w3) * (w1 + w3) * (w0 + w4)) ≤
      (w1 + w3) * ((w0 + w1 + w3 + w4) * (w0 + w1 + w3 + w4)) := by
    have hL : 4 * ((w1 + w3) * (w1 + w3) * (w0 + w4)) = (w1 + w3) * (4 * ((w1 + w3) * (w0 + w4))) := by ac_rfl
    rw [hL]
    exact Nat.mul_le_mul_left (w1 + w3) h2
  exact Nat.le_trans s1 s2
