-- Prove2me | solution 1 for MLLangevin.ConvexA1.cost_le_a1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T03:27:18.726172+00:00
-- url     : https://prove2.me/submissions/e70ab8b4-e039-484f-b2f6-fd150a5a0783

import Mathlib
import Definitions.hex_bb.hex_2d.Def_MLLangevin_ConvexA1_Setting

open MeasureTheory ProbabilityTheory EthierKurtz
open scoped ENNReal NNReal

namespace MLLangevin.ConvexA1

theorem cost_eq_a1 (R : ℕ) (γ₀ c : ℝ) (hγ₀ : 0 < γ₀) :
    cost R γ₀ (fun r => c * (2 : ℝ) ^ (-(r : ℝ))) = c / γ₀ * (1 + 3 / 2 * (R : ℝ)) := by
  unfold cost
  have key : ∀ r ∈ Finset.Icc 1 R, c * (2 : ℝ) ^ (-(r : ℝ)) / (γ₀ / 2 ^ r) +
      c * (2 : ℝ) ^ (-(r : ℝ)) / (γ₀ / 2 ^ (r - 1)) = 3 / 2 * (c / γ₀) := by
    intro r hr
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    have e1 : (2 : ℝ) ^ (-(r : ℝ)) = ((2 : ℝ) ^ r)⁻¹ := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
    have e2 : (2 : ℝ) ^ r = 2 * 2 ^ (r - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [e1, e2]
    have h2 : (0 : ℝ) < 2 ^ (r - 1) := by positivity
    field_simp
    ring
  rw [Finset.sum_congr rfl key, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
  simp only [Nat.cast_zero, neg_zero, Real.rpow_zero, mul_one, Nat.add_sub_cancel]
  ring


end MLLangevin.ConvexA1

open MLLangevin.ConvexA1

theorem solution (R : ℕ) (hR : 1 ≤ R) (γ₀ K : ℝ) (hγ₀ : 0 < γ₀) (hK : 0 ≤ K) :
    cost R γ₀ (fun r => K * (R : ℝ) ^ 2 * (2 : ℝ) ^ (-(r : ℝ)))
      ≤ 5 / 2 * K / γ₀ * (R : ℝ) ^ 3 := by
  rw [cost_eq_a1 R γ₀ _ hγ₀]
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have : 0 ≤ K / γ₀ := div_nonneg hK hγ₀.le
  have e : K * (R : ℝ) ^ 2 / γ₀ * (1 + 3 / 2 * (R : ℝ)) = K / γ₀ * ((R : ℝ) ^ 2 * (1 + 3 / 2 * R)) := by
    ring
  rw [e]
  have e2 : 5 / 2 * K / γ₀ * (R : ℝ) ^ 3 = K / γ₀ * (5 / 2 * (R : ℝ) ^ 3) := by ring
  rw [e2]
  apply mul_le_mul_of_nonneg_left _ this
  nlinarith [sq_nonneg (R : ℝ)]


