-- Prove2me | solution 2 for MindUploadingTheory.finite_randomized_two_point_bound
-- status  : ACCEPTED   (prove)
-- author  : @entmoot
-- created : 2026-12-13T06:06:53.626118+00:00
-- url     : https://prove2.me/submissions/d625540f-154b-489c-b0ac-a690288cc965

import Definitions.hex_3e.hex_b9.Def_MUT_HistoryLaws
import Mathlib.Topology.MetricSpace.Basic

open scoped BigOperators
open MindUploadingTheory

theorem solution
    {D A Z : Type} [Fintype D] [Fintype A] [MetricSpace Z]
    (p q : D → ℝ) (K : D → A → ℝ) (f : A → Z) (z₀ z₁ : Z)
    (hp : IsFiniteLaw p) (hq : IsFiniteLaw q)
    (hK : ∀ d, IsFiniteLaw (K d)) :
    dist z₀ z₁ / 2 * (1 - finiteTV p q) ≤
      max (∑ d, ∑ a, p d * K d a * dist (f a) z₀)
          (∑ d, ∑ a, q d * K d a * dist (f a) z₁) := by
  classical
  have hp0 : ∀ d, 0 ≤ p d := hp.1
  have hq0 : ∀ d, 0 ≤ q d := hq.1
  have hp1 : ∑ d, p d = 1 := hp.2
  have hq1 : ∑ d, q d = 1 := hq.2
  have hK0 : ∀ d a, 0 ≤ K d a := fun d a => (hK d).1 a
  have hK1 : ∀ d, ∑ a, K d a = 1 := fun d => (hK d).2
  -- sum of pointwise minima equals 1 - TV
  have hmsum : ∑ d, min (p d) (q d) = 1 - finiteTV p q := by
    have h1 : ∀ d, min (p d) (q d) = (p d + q d - |p d - q d|) / 2 := by
      intro d
      rcases le_total (p d) (q d) with h | h
      · rw [min_eq_left h, abs_of_nonpos (by linarith)]
        ring
      · rw [min_eq_right h, abs_of_nonneg (by linarith)]
        ring
    have h2 : 2 * ∑ d, min (p d) (q d) = ∑ d, (p d + q d - |p d - q d|) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun d _ => by rw [h1 d]; ring)
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hp1, hq1] at h2
    unfold finiteTV
    linarith
  -- pointwise inequality
  have hkey : ∀ d a, min (p d) (q d) * K d a * dist z₀ z₁ ≤
      p d * K d a * dist (f a) z₀ + q d * K d a * dist (f a) z₁ := by
    intro d a
    have hk := hK0 d a
    have ht : dist z₀ z₁ ≤ dist (f a) z₀ + dist (f a) z₁ := by
      calc dist z₀ z₁ ≤ dist z₀ (f a) + dist (f a) z₁ := dist_triangle _ _ _
        _ = dist (f a) z₀ + dist (f a) z₁ := by rw [dist_comm]
    have hu : 0 ≤ dist (f a) z₀ := dist_nonneg
    have hv : 0 ≤ dist (f a) z₁ := dist_nonneg
    have hmp : min (p d) (q d) ≤ p d := min_le_left _ _
    have hmq : min (p d) (q d) ≤ q d := min_le_right _ _
    have hm0 : 0 ≤ min (p d) (q d) := le_min (hp0 d) (hq0 d)
    have h1 : min (p d) (q d) * K d a * dist z₀ z₁ ≤
        min (p d) (q d) * K d a * (dist (f a) z₀ + dist (f a) z₁) :=
      mul_le_mul_of_nonneg_left ht (mul_nonneg hm0 hk)
    have h2 : min (p d) (q d) * K d a * (dist (f a) z₀ + dist (f a) z₁) =
        min (p d) (q d) * K d a * dist (f a) z₀ + min (p d) (q d) * K d a * dist (f a) z₁ := by
      ring
    have h3 : min (p d) (q d) * K d a * dist (f a) z₀ ≤ p d * K d a * dist (f a) z₀ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmp hk) hu
    have h4 : min (p d) (q d) * K d a * dist (f a) z₁ ≤ q d * K d a * dist (f a) z₁ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmq hk) hv
    linarith
  -- left side: sum of min weights times distance
  have e1 : ∑ d, ∑ a, min (p d) (q d) * K d a * dist z₀ z₁ =
      dist z₀ z₁ * ∑ d, min (p d) (q d) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    have : ∑ a, min (p d) (q d) * K d a * dist z₀ z₁ =
        (∑ a, K d a) * (min (p d) (q d) * dist z₀ z₁) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun a _ => by ring)
    rw [this, hK1 d]
    ring
  have e2 : ∑ d, ∑ a, p d * K d a * dist (f a) z₀ + ∑ d, ∑ a, q d * K d a * dist (f a) z₁ =
      ∑ d, ∑ a, (p d * K d a * dist (f a) z₀ + q d * K d a * dist (f a) z₁) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    rw [← Finset.sum_add_distrib]
  have e3 : ∑ d, ∑ a, min (p d) (q d) * K d a * dist z₀ z₁ ≤
      ∑ d, ∑ a, (p d * K d a * dist (f a) z₀ + q d * K d a * dist (f a) z₁) :=
    Finset.sum_le_sum (fun d _ => Finset.sum_le_sum (fun a _ => hkey d a))
  have hS : dist z₀ z₁ * (1 - finiteTV p q) ≤
      ∑ d, ∑ a, p d * K d a * dist (f a) z₀ + ∑ d, ∑ a, q d * K d a * dist (f a) z₁ := by
    rw [e2]
    have : dist z₀ z₁ * (1 - finiteTV p q) = dist z₀ z₁ * ∑ d, min (p d) (q d) := by
      rw [hmsum]
    rw [this, ← e1]
    exact e3
  have hM1 := le_max_left (∑ d, ∑ a, p d * K d a * dist (f a) z₀)
    (∑ d, ∑ a, q d * K d a * dist (f a) z₁)
  have hM2 := le_max_right (∑ d, ∑ a, p d * K d a * dist (f a) z₀)
    (∑ d, ∑ a, q d * K d a * dist (f a) z₁)
  have hX : dist z₀ z₁ / 2 * (1 - finiteTV p q) = dist z₀ z₁ * (1 - finiteTV p q) / 2 := by
    ring
  rw [hX]
  linarith
