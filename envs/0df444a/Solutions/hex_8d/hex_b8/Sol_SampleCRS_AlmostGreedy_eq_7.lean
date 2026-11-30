-- Prove2me | solution 1 for SampleCRS.AlmostGreedy.eq_7
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-11-28T15:12:19.982758+00:00
-- url     : https://prove2.me/submissions/f9574957-9cdd-449a-b97b-2637ca2fb5c5

import Mathlib
import Definitions.hex_06.hex_3c.Def_SampleCRS_AlmostGreedy_h

set_option autoImplicit false
open SampleCRS.AlmostGreedy

theorem solution (k : ℕ) (hk : 1 ≤ k) (s : ℕ) :
    h k (s + 1) - h k s =
      if (s : ℤ) ≤ (k : ℤ) - 2 then 1 / (2 * (k : ℝ) + 1)
      else if s = k - 1 then 0
      else -((k : ℝ) * ((k : ℝ) + 1)) /
        ((2 * (k : ℝ) + 1) * ((s : ℝ) + 1) * ((s : ℝ) + 2)) := by
  unfold h StaticProphetSec.AR
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hd : (0 : ℝ) < 2 * k + 1 := by linarith
  push_cast
  have A : ∀ d : ℝ, 0 ≤ d → d + 1 ≤ k → min 1 ((k : ℝ) / (d + 1)) = 1 := by
    intro d hd hdk; apply min_eq_left; rw [le_div_iff₀ (by linarith)]; linarith
  have B : ∀ d : ℝ, 0 ≤ d → (k : ℝ) ≤ d + 1 → min 1 ((k : ℝ) / (d + 1)) = k / (d + 1) := by
    intro d hd hdk; apply min_eq_right; rw [div_le_iff₀ (by linarith)]; linarith
  split_ifs with h1 h2
  · have hs : (s : ℝ) + 2 ≤ k := by
      have : s + 2 ≤ k := by omega
      exact_mod_cast this
    rw [A ((s:ℝ) + 1) (by linarith) (by linarith), A (s:ℝ) hs0 (by linarith),
      min_eq_right (show (s:ℝ) + 1 ≤ k by linarith), min_eq_right (show (s:ℝ) ≤ k by linarith)]
    field_simp; ring
  · have hs : (s : ℝ) + 1 = k := by
      have : s + 1 = k := by omega
      exact_mod_cast this
    rw [B ((s:ℝ) + 1) (by linarith) (by linarith), A (s:ℝ) hs0 (by linarith),
      min_eq_left (show (k:ℝ) ≤ s + 1 by linarith), min_eq_right (show (s:ℝ) ≤ k by linarith)]
    rw [← hs]; field_simp; ring
  · have hs : (k : ℝ) ≤ s := by
      have : k ≤ s := by omega
      exact_mod_cast this
    rw [B ((s:ℝ) + 1) (by linarith) (by linarith), B (s:ℝ) hs0 (by linarith),
      min_eq_left (show (k:ℝ) ≤ s + 1 by linarith), min_eq_left hs]
    field_simp; ring
