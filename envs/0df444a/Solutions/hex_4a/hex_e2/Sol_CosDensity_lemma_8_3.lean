-- Prove2me | solution 1 for CosDensity.lemma_8_3
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-02T22:32:26.619599+00:00
-- url     : https://prove2.me/submissions/fc3af3a5-ae5e-4ddd-a4ac-a62b074c841c

import Mathlib
import Definitions.hex_28.hex_dd.Def_CosDensity_Stream
import Definitions.hex_fc.hex_84.Def_CosDensity_HardInstance

open Polynomial CosDensity

theorem cosdensity_sum_eq_fwdDiff (p r : ℕ) (B Z : ℝ) :
    ∑ j ∈ Finset.range (p + 1), coef p j * (B + level p j * Z) ^ r =
      (fwdDiff 1)^[p] (((C (hstep p * Z) * X + C (B + t0 * Z)) ^ r).eval) 0 := by
  rw [fwdDiff_iter_eq_sum_shift]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [coef, level, eval_pow, eval_add, eval_mul, eval_C, eval_X, zsmul_eq_mul,
    nsmul_eq_mul, mul_one, zero_add]
  push_cast
  ring

theorem solution (p : ℕ) (hp : 2 < p) (B Z : ℝ) :
    (∀ r : ℕ, r < p →
      ∑ j ∈ Finset.range (p + 1), coef p j * (B + level p j * Z) ^ r = 0) ∧
    ∑ j ∈ Finset.range (p + 1), coef p j * (B + level p j * Z) ^ p =
      (p.factorial : ℝ) * hstep p ^ p * Z ^ p := by
  have hlt : ∀ r : ℕ, r < p →
      ∑ j ∈ Finset.range (p + 1), coef p j * (B + level p j * Z) ^ r = 0 := by
    intro r hr
    rw [cosdensity_sum_eq_fwdDiff, Polynomial.fwdDiff_iter_eq_zero_of_degree_lt]
    · rfl
    · refine lt_of_le_of_lt (natDegree_pow_le.trans ?_) hr
      calc r * (C (hstep p * Z) * X + C (B + t0 * Z)).natDegree ≤ r * 1 :=
            Nat.mul_le_mul_left _ (natDegree_linear_le)
        _ = r := mul_one r
  refine ⟨hlt, ?_⟩
  by_cases hZ : Z = 0
  · subst hZ
    have h0 := hlt 0 (by omega)
    simp only [pow_zero, mul_one] at h0
    simp only [mul_zero, add_zero, ← Finset.sum_mul, h0, zero_mul]
    rw [zero_pow (by omega), mul_zero]
  · have hd : hstep p * Z ≠ 0 := mul_ne_zero (by unfold hstep; positivity) hZ
    set P := (C (hstep p * Z) * X + C (B + t0 * Z)) ^ p with hP
    have hdeg : P.natDegree = p := by
      rw [hP, natDegree_pow, natDegree_linear hd, mul_one]
    have hlc : P.leadingCoeff = (hstep p * Z) ^ p := by
      rw [hP, leadingCoeff_pow, leadingCoeff_linear hd]
    rw [cosdensity_sum_eq_fwdDiff, ← hP]
    have := P.fwdDiff_iter_degree_eq_factorial
    rw [hdeg] at this
    rw [this, hlc]
    simp [mul_pow]
    ring
