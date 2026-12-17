-- Prove2me | solution 1 for AnonPricingLarge.theorem_1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T19:12:18.285349+00:00
-- url     : https://prove2.me/submissions/d5733190-7481-4a7b-82a2-b47940279110
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_a0.hex_4b.Thm_AnonPricingLarge_equation_13
import Theorems.hex_93.hex_d9.Thm_AnonPricingLarge_equation_14
import Theorems.hex_6c.hex_ce.Thm_AnonPricingLarge_lower_bound_A1

open AnonPricingLarge
open scoped ENNReal

theorem solution :
    ∃ C : ℝ,
      (∀ k : ℕ, 1 ≤ k → rho k ≠ ⊤ ∧ |(rho k).toReal - 2| ≤ C / Real.sqrt k) ∧
      (∀ k : ℕ, 1 ≤ k → rho k ≤ rho 1) ∧
      ENNReal.ofReal 2.47 ≤ rho 1 ∧ rho 1 < ENNReal.ofReal 2.48 := by
  obtain ⟨hmax, _, _, _, _, hv, hlo, hhi⟩ := equation_14
  refine ⟨2, ?_, hmax, hv ▸ ENNReal.ofReal_le_ofReal (by linarith),
    hv ▸ (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by linarith)⟩
  intro k hk
  obtain ⟨ha, _, hb, hc⟩ := equation_13 k hk
  have ht := ne_top_of_le_ne_top ENNReal.ofReal_ne_top ha
  refine ⟨ht, ?_⟩
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hs : 1 ≤ Real.sqrt k := by simpa using Real.sqrt_le_sqrt hk'
  have hp : 2 ≤ Real.sqrt (2 * Real.pi) := by
    apply Real.le_sqrt_of_sq_le
    linarith [Real.pi_gt_three]
  let s := Real.sqrt (2 * Real.pi * k)
  have hsk : 2 * Real.sqrt k ≤ s := by
    dsimp [s]
    rw [Real.sqrt_mul (by positivity)]
    exact mul_le_mul_of_nonneg_right hp (by positivity)
  have hs' : 0 < s := by linarith
  have hd : 0 < 1 - 1 / s := sub_pos.mpr ((div_lt_one hs').2 (by linarith))
  have hu : (rho k).toReal ≤ 2 / (1 - 1 / s) := by
    apply (ENNReal.toReal_mono ENNReal.ofReal_ne_top (ha.trans (ENNReal.ofReal_le_ofReal (hb.trans hc)))).trans
    rw [ENNReal.toReal_ofReal (by change 0 ≤ 2 / (1 - 1 / s); positivity)]
  have hl := ENNReal.toReal_mono ht (lower_bound_A1.2.1 k hk)
  norm_num at hl
  rw [abs_of_nonneg (by linarith)]
  have h : 2 / (1 - 1 / s) ≤ 2 + 2 / Real.sqrt k := by
    apply (div_le_iff₀ hd).2
    field_simp [ne_of_gt hs', ne_of_gt (show 0 < Real.sqrt k by linarith)]
    nlinarith
  linarith
