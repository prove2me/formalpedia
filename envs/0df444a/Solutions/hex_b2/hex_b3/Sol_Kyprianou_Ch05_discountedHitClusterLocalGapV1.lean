-- Prove2me | solution 1 for Kyprianou.Ch05.discountedHitClusterLocalGapV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T21:07:39.972638+00:00
-- url     : https://prove2.me/submissions/689e6c2f-5106-42ab-a4f2-bddd2eb1b599

import Mathlib
open MeasureTheory Filter Set Function Topology
open scoped ENNReal
set_option autoImplicit false
theorem solution
    (h : ℝ → ℝ) (a : ℝ) (ha : 0 < a)
    (ha0 : a < h 0) (ha1 : a < 1)
    (hcluster : ∀ (y : ℕ → ℝ) (c : ℝ),
      (∀ n, y n ≠ 0) → Tendsto y atTop (nhds 0) →
      Tendsto (h ∘ y) atTop (nhds c) → c = 0 ∨ c = h 0 ∨ c = 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : ℝ, x ≠ 0 → |x| < δ →
      a^2 ≤ h x → h x < a → False := by
  classical
  by_contra hn
  push_neg at hn
  choose y hy0 hys hyl hyu using
    fun n : ℕ => hn (1 / ((n : ℝ) + 1)) (by positivity)
  have hy : Tendsto y atTop (nhds 0) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    simp only [Real.dist_eq, sub_zero]
    exact squeeze_zero (fun n => abs_nonneg _) (fun n => (hys n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨c, hc, φ, hφ, hlim⟩ :=
    (isCompact_Icc : IsCompact (Icc (a^2) a)).tendsto_subseq
      (x := h ∘ y) (fun n => ⟨hyl n, (hyu n).1.le⟩)
  have hcl := hcluster (y ∘ φ) c (fun n => hy0 (φ n))
    (hy.comp hφ.tendsto_atTop) hlim
  have hcpos : 0 < c := (pow_pos ha 2).trans_le hc.1
  rcases hcl with hz | hz | hz
  · linarith
  · linarith [hc.2]
  · linarith [hc.2]

