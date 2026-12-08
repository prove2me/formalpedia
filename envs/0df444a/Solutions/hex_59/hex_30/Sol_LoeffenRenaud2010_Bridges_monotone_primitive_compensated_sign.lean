-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.monotone_primitive_compensated_sign
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T12:54:58.190982+00:00
-- url     : https://prove2.me/submissions/e3096b6c-9345-4b0d-803a-613a6af6aef3

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open MeasureTheory Set
set_option autoImplicit false

theorem solution (W : ℝ → ℝ) (hWi : ∀ a b, IntervalIntegrable W volume a b)
    (hW0 : ∀ u, 0 ≤ W u) (hWm : Monotone W) (x y : ℝ) (hy : y < 0) :
    let I := fun z => ∫ t in (0 : ℝ)..z, W t
    let K := I (x+y)-I x-W x*y*((Ioo (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ)) y)
    (y ≤ -1 → K ≤ 0) ∧ (-1 < y → 0 ≤ K) := by
  let I := fun z => ∫ t in (0 : ℝ)..z, W t
  let K := I (x+y)-I x-W x*y*((Ioo (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ)) y)
  have he : I (x+y)+(∫ t in x+y..x, W t) = I x :=
    intervalIntegral.integral_add_adjacent_intervals (hWi 0 (x+y)) (hWi (x+y) x)
  have hxy : x+y ≤ x := add_le_of_nonpos_right hy.le
  refine ⟨?_,?_⟩
  · intro hm
    have H := intervalIntegral.integral_nonneg (μ := volume) hxy (fun z _ => hW0 z)
    change I (x+y)-I x-W x*y*((Ioo (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ)) y) ≤ 0
    rw [Set.indicator_of_notMem (fun h => (not_lt_of_ge hm) h.1),mul_zero,sub_zero]
    linarith
  · intro hm
    have H := intervalIntegral.integral_mono_on hxy (hWi (x+y) x) intervalIntegrable_const
      (fun z hz => hWm hz.2)
    rw [intervalIntegral.integral_const,smul_eq_mul] at H
    change 0 ≤ I (x+y)-I x-W x*y*((Ioo (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ)) y)
    simp only [Set.indicator_of_mem (show y ∈ Ioo (-1 : ℝ) 1 from ⟨hm,hy.trans zero_lt_one⟩),mul_one]
    nlinarith
