-- Prove2me | solution 1 for MarkovScattering.ChebyshevChamber.neighborNumerator_eq_spectralNumerator
-- status  : ACCEPTED   (prove)
-- author  : @jleeg
-- created : 2026-11-30T04:28:37.492019+00:00
-- url     : https://prove2.me/submissions/3e56316d-d185-4a53-b9cb-9111a97c09d1

import Theorems.hex_db.hex_89.Thm_MarkovScattering_ChebyshevChamber_sum_interiorNeighbors_sineMode
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_4c.hex_c8.Def_MarkovScattering_ChebyshevChamberCoefficients

open scoped BigOperators
open Real Polynomial.Chebyshev MarkovScattering.ChebyshevChamber

private theorem sin_grid_ne_zero {d j : ℤ} (hj : 0 < j) (hjd : j < d) :
    sin (gridAngle d j) ≠ 0 := by
  have hpos : 0 < (d : ℝ) := by exact_mod_cast (hj.trans hjd)
  have hjpos : 0 < (j : ℝ) := by exact_mod_cast hj
  have hjlt : (j : ℝ) < d := by exact_mod_cast hjd
  apply (sin_pos_of_pos_of_lt_pi (mul_pos hjpos (div_pos pi_pos hpos)) _).ne'
  rw [← mul_div_assoc]
  exact (div_lt_iff₀ hpos).2 (by nlinarith [Real.pi_pos])

private theorem weighted_node_mode (d : ℤ) (z : ℤ × ℤ) (x y : ℝ)
    (h₁ : 0 < z.1) (h₂ : z.1 < d) (h₃ : 0 < z.2) (h₄ : z.2 < d - 1) :
    ((d : ℝ) * ((d - 1 : ℤ) : ℝ)) *
        (nodeCardinal d z x y / (sin (gridAngle d z.1) * sin (gridAngle (d - 1) z.2))) =
      8 * ∑ k ∈ triangleModes d, sineMode d (d - 1) k z * modePolynomial k x y := by
  have hsin := sin_grid_ne_zero h₁ h₂
  have hsin' := sin_grid_ne_zero h₃ h₄
  have hd : (d : ℝ) ≠ 0 := by exact_mod_cast (h₁.trans h₂).ne'
  have hd' : ((d - 1 : ℤ) : ℝ) ≠ 0 := by exact_mod_cast (h₃.trans h₄).ne'
  unfold nodeCardinal
  calc
    _ = 8 * (sin (gridAngle d z.1) * sin (gridAngle (d - 1) z.2) *
        ∑ k ∈ triangleModes d,
          modePolynomial k (cos (gridAngle d z.1)) (cos (gridAngle (d - 1) z.2)) *
            modePolynomial k x y) := by
      field_simp
    _ = _ := by
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      have hs (s : ℝ) (r : ℤ) : (U ℝ (r - 1)).eval (cos s) * sin s = sin ((r : ℝ) * s) := by
        convert U_real_cos s (r - 1) using 2
        push_cast
        ring
      unfold modePolynomial sineMode
      rw [show sin (gridAngle d z.1) * sin (gridAngle (d - 1) z.2) *
          ((U ℝ (k.1 - 1)).eval (cos (gridAngle d z.1)) *
            (U ℝ (k.2 - 1)).eval (cos (gridAngle (d - 1) z.2)) *
            ((U ℝ (k.1 - 1)).eval x * (U ℝ (k.2 - 1)).eval y)) =
          ((U ℝ (k.1 - 1)).eval (cos (gridAngle d z.1)) * sin (gridAngle d z.1)) *
          ((U ℝ (k.2 - 1)).eval (cos (gridAngle (d - 1) z.2)) * sin (gridAngle (d - 1) z.2)) *
          ((U ℝ (k.1 - 1)).eval x * (U ℝ (k.2 - 1)).eval y) by ring]
      rw [hs, hs]

theorem solution (d a b : ℤ)
    (ha : 0 < a) (ha' : a < d) (hb : 0 < b) (hb' : b < d - 1)
    (hodd : (a + b) % 2 = 1) (x y : ℝ) :
    neighborNumerator d a b x y = spectralNumerator d a b x y := by
  unfold neighborNumerator spectralNumerator
  rw [mul_assoc, Finset.mul_sum]
  have expand :
      (∑ z ∈ interiorNeighbors d (d - 1) a b,
        ((d : ℝ) * ((d - 1 : ℤ) : ℝ)) *
          (nodeCardinal d z x y / (sin (gridAngle d z.1) * sin (gridAngle (d - 1) z.2)))) =
      ∑ z ∈ interiorNeighbors d (d - 1) a b,
        8 * ∑ k ∈ triangleModes d, sineMode d (d - 1) k z * modePolynomial k x y := by
    apply Finset.sum_congr rfl
    intro z hz
    have hi := (Finset.mem_filter.mp hz).2
    exact weighted_node_mode d z x y hi.1 hi.2.1 hi.2.2.1 hi.2.2.2.1
  rw [expand, ← Finset.mul_sum, ← mul_assoc, mul_comm ((-1 : ℝ) ^ a) 8]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [← Finset.sum_mul, sum_interiorNeighbors_sineMode d (d - 1) a b k ha ha' hb hb' hodd]
