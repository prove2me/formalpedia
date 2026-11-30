-- Prove2me | solution 1 for LefebvreVariations.clarke_min_norm_minimax_dim_one
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-30T00:16:03.651132+00:00
-- url     : https://prove2.me/submissions/2d9583f9-7ed5-4682-a9df-86358cfe00c4

import Mathlib

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace ClarkeW

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma proj_ineq (G : Set E) (hGcv : Convex ℝ G) (gbar : E) (hg : gbar ∈ G)
    (hmin : ∀ g ∈ G, ‖gbar‖ ≤ ‖g‖) : ∀ g ∈ G, ‖gbar‖ ^ 2 ≤ inner ℝ g gbar := by
  intro g hgG
  -- along the segment the squared norm stays ≥ ‖gbar‖²
  have key : ∀ t : ℝ, 0 < t → t ≤ 1 → 0 ≤ 2 * inner ℝ gbar (g - gbar) + t * ‖g - gbar‖ ^ 2 := by
    intro t ht ht1
    have hmem : gbar + t • (g - gbar) ∈ G := by
      have := hGcv hg hgG (by linarith : (0:ℝ) ≤ 1 - t) ht.le (by ring)
      convert this using 1
      simp only [smul_sub, sub_smul, one_smul]; abel
    have h1 := hmin _ hmem
    have h2 : ‖gbar‖ ^ 2 ≤ ‖gbar + t • (g - gbar)‖ ^ 2 := by
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos ht, mul_pow] at h2
    nlinarith
  have hlim : 0 ≤ 2 * inner ℝ gbar (g - gbar) := by
    by_contra hneg
    push_neg at hneg
    set c := ‖g - gbar‖ ^ 2 with hc
    have hc0 : 0 ≤ c := sq_nonneg _
    set t := min 1 ((-(2 * inner ℝ gbar (g - gbar))) / (2 * (c + 1))) with ht
    have htpos : 0 < t := lt_min one_pos (div_pos (by linarith) (by positivity))
    have h := key t htpos (min_le_left _ _)
    have htle : t ≤ (-(2 * inner ℝ gbar (g - gbar))) / (2 * (c + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at htle
    nlinarith
  rw [inner_sub_right, real_inner_self_eq_norm_sq] at hlim
  rw [real_inner_comm]
  linarith

end ClarkeW

open ClarkeW in
theorem solution (G : Set (EuclideanSpace ℝ (Fin 1))) (hGc : IsCompact G)
    (hGcv : Convex ℝ G) (hGne : G.Nonempty) :
    IsLeast {s : ℝ | ∃ d : EuclideanSpace ℝ (Fin 1), ‖d‖ ≤ 1 ∧
        IsGreatest ((fun g => inner ℝ g d) '' G) s}
        (-Metric.infDist 0 G) ∧
      ∀ gbar ∈ G, ‖gbar‖ = Metric.infDist 0 G →
        ‖-(‖gbar‖⁻¹ • gbar)‖ ≤ 1 ∧
          IsGreatest ((fun g => inner ℝ g (-(‖gbar‖⁻¹ • gbar))) '' G) (-Metric.infDist 0 G) := by
  have part2 : ∀ gbar ∈ G, ‖gbar‖ = Metric.infDist 0 G →
      ‖-(‖gbar‖⁻¹ • gbar)‖ ≤ 1 ∧
        IsGreatest ((fun g => inner ℝ g (-(‖gbar‖⁻¹ • gbar))) '' G) (-Metric.infDist 0 G) := by
    intro gbar hg hnorm
    have hmin : ∀ g ∈ G, ‖gbar‖ ≤ ‖g‖ := by
      intro g hgG
      rw [hnorm]
      have := Metric.infDist_le_dist_of_mem (x := (0 : EuclideanSpace ℝ (Fin 1))) hgG
      simpa [dist_eq_norm] using this
    have hp := proj_ineq G hGcv gbar hg hmin
    refine ⟨?_, ?_, ?_⟩
    · rw [norm_neg, norm_smul, norm_inv, norm_norm]
      by_cases h0 : ‖gbar‖ = 0
      · simp [h0]
      · rw [inv_mul_cancel₀ h0]
    · refine ⟨gbar, hg, ?_⟩
      simp only
      rw [inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq, ← hnorm]
      by_cases h0 : ‖gbar‖ = 0
      · simp [h0]
      · field_simp
    · rintro s ⟨g, hgG, rfl⟩
      simp only
      rw [inner_neg_right, inner_smul_right, ← hnorm]
      by_cases h0 : ‖gbar‖ = 0
      · simp [h0]
      · have hpos : 0 < ‖gbar‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
        have := hp g hgG
        rw [neg_le_neg_iff, le_inv_mul_iff₀ hpos]
        nlinarith
  refine ⟨?_, part2⟩
  obtain ⟨gbar, hg, hd⟩ := hGc.exists_infDist_eq_dist hGne 0
  have hnorm : ‖gbar‖ = Metric.infDist 0 G := by rw [hd, dist_comm, dist_zero_right]
  obtain ⟨h1, h2⟩ := part2 gbar hg hnorm
  refine ⟨⟨_, h1, h2⟩, ?_⟩
  rintro s ⟨d, hd1, hdg⟩
  have hge := hdg.2 ⟨gbar, hg, rfl⟩
  simp only at hge
  have hcs : -(‖gbar‖ * ‖d‖) ≤ inner ℝ gbar d := by
    have := abs_real_inner_le_norm gbar d
    linarith [neg_abs_le (inner ℝ gbar d)]
  have : ‖gbar‖ * ‖d‖ ≤ ‖gbar‖ := by
    have := mul_le_mul_of_nonneg_left hd1 (norm_nonneg gbar); linarith
  rw [← hnorm]
  linarith
