-- Prove2me | solution 1 for Kyprianou.Ch05.densityInfinityClampedDyadicBound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T23:49:00.702618+00:00
-- url     : https://prove2.me/submissions/61ac897d-ae44-44a9-a9e6-069164fbb762

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Theorems.hex_3b.hex_9d.Thm_Kyprianou_Ch05_dyadicIncreasingPowerBound
open MeasureTheory Filter Set Kyprianou.Ch05
open scoped ENNReal
set_option autoImplicit false

/-- An eventually decreasing density with a half-scale power bound admits reciprocal dyadic domination after clamping. -/
theorem solution (u : Real → Real) (A q x y : Real)
    (hA : 0 < A) (hq : 0 ≤ q) (hx : A ≤ x)
    (hy : 0 < y) (hy1 : y ≤ 1)
    (hn : ∀ z : Real, A ≤ z → 0 ≤ u z)
    (hm : AntitoneOn u (Ici A))
    (hh : ∀ z : Real, 2*A ≤ z → u (z/2) ≤ (2:Real)^q*u z) :
    u (max A (x*y)) ≤ (2/y)^q*u x := by
  let v : Real → Real := fun t => u (max A (1/t))
  have hx0 := hA.trans_le hx
  have hbase : 0 < 1/x := one_div_pos.mpr hx0
  have hmono : MonotoneOn v (Ici (1/x)) := by
    intro a ha b hb hab
    exact hm (show max A (1/b) ∈ Ici A from by exact le_max_left A (1/b))
      (show max A (1/a) ∈ Ici A from by exact le_max_left A (1/a))
      (max_le_max le_rfl (one_div_le_one_div_of_le (hbase.trans_le ha) hab))
  have hnon (t : Real) (_ : 1/x ≤ t) : 0 ≤ v t := hn _ (le_max_left _ _)
  have hdouble (t : Real) (ht : 1/x ≤ t) : v (2*t) ≤ (2:Real)^q*v t := by
    have ht0 := hbase.trans_le ht
    dsimp [v]
    rw [show 1/(2*t) = (1/t)/2 by field_simp]
    by_cases h : 2*A ≤ 1/t
    · rw [max_eq_right (by linarith : A ≤ (1/t)/2),max_eq_right (by linarith : A ≤ 1/t)]
      exact hh _ h
    · have h1 : max A ((1/t)/2) = A := max_eq_left (by linarith)
      rw [h1]
      have h2 : max A (1/t) ≤ 2*A := max_le (by linarith) (le_of_not_ge h)
      have h3 := hm (show max A (1/t) ∈ Ici A from by exact le_max_left A (1/t))
        (show 2*A ∈ Ici A from by simp only [mem_Ici]; linarith) h2
      have h4 := hh (2*A) le_rfl
      rw [show 2*A/2 = A by ring] at h4
      exact h4.trans (mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg (by norm_num) _))
  have hz : 1 ≤ 1/y := (le_div_iff₀ hy).2 (by simpa using hy1)
  have h := dyadicIncreasingPowerBound v (1/x) q (1/x) (1/y)
    hbase hq le_rfl hz hnon hmono hdouble
  dsimp [v] at h
  rw [show 1/((1/y)*(1/x)) = x*y by field_simp [hx0.ne',hy.ne'],
      one_div_one_div, max_eq_right hx] at h
  simpa [div_eq_mul_inv] using h
