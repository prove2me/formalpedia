-- Prove2me | solution 1 for ssc_d1_hermite_precision
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:35.676248+00:00
-- url     : https://prove2.me/submissions/5734f13e-9597-4f56-95dd-cb81c8325b78

import Definitions.hex_c4.hex_60.Def_SscHermite
import Mathlib.NumberTheory.Padics.PadicNorm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
private theorem normPow (x : ℚ) (n : ℕ) : padicNorm 2 (x^n) = (padicNorm 2 x)^n := by
  induction n with
  | zero => simp
  | succ n ih => simp [pow_succ, padicNorm.mul, ih]

theorem solution {ι : Type} (nodes : Finset ι) (order D : ι → ℕ) (p h M a : ℕ)
    (weight argument : ι → ℚ) (exact approx : ι → ℕ → ℚ)
    (taper : ∀ t ∈ nodes, order t ≤ 4*M)
    (weightBound : ∀ t ∈ nodes, padicNorm 2 (weight t) ≤ (2:ℚ)^(6*h*D t))
    (argumentBound : ∀ t ∈ nodes, padicNorm 2 (argument t) ≤ (2:ℚ)^(a+1))
    (jetPrecision : ∀ t ∈ nodes, ∀ j < order t, padicNorm 2 (approx t j - exact t j) ≤
      1/(2:ℚ)^(p + 8*h*D t + 8*M*(a+1))) :
    padicNorm 2 (Ssc.D1.combineJets nodes order weight argument approx -
      Ssc.D1.combineJets nodes order weight argument exact) ≤ 1/(2:ℚ)^p := by
  unfold Ssc.D1.combineJets
  have targetNonneg : 0 ≤ 1/(2:ℚ)^p := div_nonneg zero_le_one (pow_nonneg (by norm_num) _)
  rw [← Finset.sum_sub_distrib]
  apply padicNorm.sum_le' _ targetNonneg
  intro t ht
  rw [← Finset.sum_sub_distrib]
  apply padicNorm.sum_le' _ targetNonneg
  intro j hj
  have degree := (Finset.mem_range.mp hj).le.trans (taper t ht)
  have evaluationLoss := Nat.mul_le_mul_left (a+1) degree
  have budget : 6*h*D t + (a+1)*j + p ≤ p+8*h*D t+8*M*(a+1) := by nlinarith
  rw [← sub_mul, ← mul_sub, padicNorm.mul, padicNorm.mul, normPow]
  calc
    _ ≤ ((2:ℚ)^(6*h*D t) * (1/(2:ℚ)^(p+8*h*D t+8*M*(a+1)))) * ((2:ℚ)^(a+1))^j :=
      mul_le_mul (mul_le_mul (weightBound t ht) (jetPrecision t ht j (Finset.mem_range.mp hj))
        (padicNorm.nonneg _) (by positivity))
        (pow_le_pow_left₀ (padicNorm.nonneg _) (argumentBound t ht) _)
        (pow_nonneg (padicNorm.nonneg _) _)
        (mul_nonneg (pow_nonneg (by norm_num) _) (div_nonneg zero_le_one (pow_nonneg (by norm_num) _)))
    _ = (2:ℚ)^(6*h*D t+(a+1)*j) / (2:ℚ)^(p+8*h*D t+8*M*(a+1)) := by
      rw [pow_add, pow_mul]; ring
    _ ≤ _ := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      rw [← pow_add, one_mul]
      exact pow_le_pow_right₀ (by norm_num) budget
