-- Prove2me | solution 1 for ElliottHalberstam.sum_EPsi_le_primitive
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:24:59.26657+00:00
-- url     : https://prove2.me/submissions/a9b27834-a8a9-450c-a74d-9c20d6deef6b

import Mathlib
import Definitions.hex_02.hex_0f.Def_EH_Conductor
import Theorems.hex_c8.hex_1e.Thm_ElliottHalberstam_sum_ne_one_le_sum_divisors
import Theorems.hex_ad.hex_4a.Thm_ElliottHalberstam_sum_divisors_weight_le
import Theorems.hex_58.hex_7e.Thm_ElliottHalberstam_EPsi_le_primitive

open Finset ArithmeticFunction
open ElliottHalberstam
open scoped Classical
theorem solution (x : ℝ) (Q : ℕ) :
    ∑ q ∈ Icc 1 Q, EPsi x q ≤
      (∑ k ∈ Icc 1 Q, ((k.totient : ℝ))⁻¹) *
        ∑ d ∈ Icc 2 Q, ((d.totient : ℝ))⁻¹ *
          ∑ χ : DirichletCharacter ℂ d with χ.IsPrimitive, ‖psiChar x χ‖ +
      (Q : ℝ) ^ 2 * Real.log (⌊x⌋₊ : ℝ) := by
  set G : CharPair → ℝ := fun s ↦ ‖psiChar x s.2‖ with hG
  set P : ℕ → ℝ := fun d ↦ ∑ χ : DirichletCharacter ℂ d with χ.IsPrimitive, ‖psiChar x χ‖
    with hP
  have hL0 : 0 ≤ Real.log (⌊x⌋₊ : ℝ) := Real.log_natCast_nonneg _
  have hq : ∀ q ∈ Icc 1 Q, EPsi x q ≤
      ((q.totient : ℝ))⁻¹ * ∑ d ∈ q.divisors with 2 ≤ d, P d + Q * Real.log (⌊x⌋₊ : ℝ) := by
    intro q hq
    have hq' := mem_Icc.1 hq
    have : NeZero q := ⟨by omega⟩
    refine (EPsi_le_primitive x).trans (add_le_add ?_ ?_)
    · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact sum_ne_one_le_sum_divisors G fun s ↦ norm_nonneg _
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hq'.2) hL0
  refine (sum_le_sum hq).trans ?_
  rw [sum_add_distrib, sum_const, Nat.card_Icc, nsmul_eq_mul]
  refine add_le_add (sum_divisors_weight_le Q P fun d ↦ sum_nonneg fun _ _ ↦ norm_nonneg _) ?_
  rw [sq, mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  simp
