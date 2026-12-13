-- Prove2me | solution 1 for MindUploadingTheory.finite_randomized_two_point_bound
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-13T05:23:52.485081+00:00
-- url     : https://prove2.me/submissions/52351cef-4f34-44d0-81b8-b5c777ca191d

import Definitions.hex_3e.hex_b9.Def_MUT_HistoryLaws
import Mathlib.Topology.MetricSpace.Basic

open scoped BigOperators

theorem solution
    {D A Z : Type} [Fintype D] [Fintype A] [MetricSpace Z]
    (p q : D → ℝ) (K : D → A → ℝ) (f : A → Z) (z₀ z₁ : Z)
    (hp : MindUploadingTheory.IsFiniteLaw p) (hq : MindUploadingTheory.IsFiniteLaw q)
    (hK : ∀ d, MindUploadingTheory.IsFiniteLaw (K d)) :
    dist z₀ z₁ / 2 * (1 - MindUploadingTheory.finiteTV p q) ≤
      max (∑ d, ∑ a, p d * K d a * dist (f a) z₀)
          (∑ d, ∑ a, q d * K d a * dist (f a) z₁) := by
  obtain ⟨hp0, hp1⟩ := hp
  obtain ⟨hq0, hq1⟩ := hq
  have hmin : ∑ d, min (p d) (q d) = 1 - MindUploadingTheory.finiteTV p q := by
    unfold MindUploadingTheory.finiteTV
    rw [div_eq_mul_one_div]
    have : ∀ d, min (p d) (q d) = (p d + q d - |p d - q d|) * (1/2) := by
      intro d
      rcases le_total (p d) (q d) with h | h
      · rw [min_eq_left h, abs_of_nonpos (by linarith)]; ring
      · rw [min_eq_right h, abs_of_nonneg (by linarith)]; ring
    simp only [this]
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, hp1, hq1]
    ring
  have key : dist z₀ z₁ * (1 - MindUploadingTheory.finiteTV p q) ≤
      (∑ d, ∑ a, p d * K d a * dist (f a) z₀) + (∑ d, ∑ a, q d * K d a * dist (f a) z₁) := by
    rw [← hmin, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro d _
    obtain ⟨hk0, hk1⟩ := hK d
    rw [← Finset.sum_add_distrib]
    calc dist z₀ z₁ * min (p d) (q d)
        = dist z₀ z₁ * min (p d) (q d) * ∑ a, K d a := by rw [hk1]; ring
      _ = ∑ a, dist z₀ z₁ * min (p d) (q d) * K d a := by rw [Finset.mul_sum]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro a _
        have h1 : dist z₀ z₁ ≤ dist (f a) z₀ + dist (f a) z₁ := by
          have := dist_triangle z₀ (f a) z₁
          rw [dist_comm z₀ (f a)] at this; exact this
        have m1 := min_le_left (p d) (q d)
        have m2 := min_le_right (p d) (q d)
        have m0 : 0 ≤ min (p d) (q d) := le_min (hp0 d) (hq0 d)
        have d0 := dist_nonneg (x := f a) (y := z₀)
        have d1 := dist_nonneg (x := f a) (y := z₁)
        have k := hk0 a
        have : min (p d) (q d) * K d a * dist z₀ z₁ ≤ min (p d) (q d) * K d a * (dist (f a) z₀ + dist (f a) z₁) :=
          mul_le_mul_of_nonneg_left h1 (mul_nonneg m0 k)
        nlinarith [mul_le_mul_of_nonneg_right m1 (mul_nonneg k d0),
          mul_le_mul_of_nonneg_right m2 (mul_nonneg k d1)]
  have := le_max_left (∑ d, ∑ a, p d * K d a * dist (f a) z₀) (∑ d, ∑ a, q d * K d a * dist (f a) z₁)
  have := le_max_right (∑ d, ∑ a, p d * K d a * dist (f a) z₀) (∑ d, ∑ a, q d * K d a * dist (f a) z₁)
  linarith
