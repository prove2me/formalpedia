-- Prove2me | solution 1 for denseRange_shift_of_dissipativity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T23:34:06.481783+00:00
-- url     : https://prove2.me/submissions/38059d10-8621-4df6-bc0f-91554deab9b1

import Mathlib

theorem solution
    {D L : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L]
    (e j : D →ₗ[ℝ] L) (hd : DenseRange e)
    (a r : ℝ) (ha : 0 < a)
    (hdiss : ∀ x, a * ‖j x‖ ≤ ‖e x‖)
    (hr : ‖r‖ < a) :
    DenseRange (fun x => e x + r • j x) := by
  set θ : ℝ := ‖r‖ / a with hθdef
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ < 1 := by rw [hθdef, div_lt_one ha]; exact hr
  have key : ∀ (w : L) (ε : ℝ), 0 < ε → ∃ x, ‖w - (e x + r • j x)‖ ≤ θ * ‖w‖ + 2 * ε := by
    intro w ε hε
    obtain ⟨x, hx⟩ := hd.exists_dist_lt w hε
    refine ⟨x, ?_⟩
    rw [dist_eq_norm] at hx
    have h1 : ‖e x‖ ≤ ‖w‖ + ε := by
      have := norm_sub_norm_le (e x) w
      rw [norm_sub_rev] at hx
      linarith [norm_sub_norm_le (e x) w, norm_sub_rev w (e x)]
    have h2 : ‖j x‖ ≤ (‖w‖ + ε) / a := by
      rw [le_div_iff₀ ha]; linarith [hdiss x]
    have h3 : ‖r • j x‖ ≤ θ * (‖w‖ + ε) := by
      rw [norm_smul, hθdef, div_mul_eq_mul_div]
      calc ‖r‖ * ‖j x‖ ≤ ‖r‖ * ((‖w‖ + ε) / a) := by gcongr
        _ = ‖r‖ * (‖w‖ + ε) / a := by ring
    have h4 : w - (e x + r • j x) = (w - e x) - r • j x := by abel
    rw [h4]
    calc ‖(w - e x) - r • j x‖ ≤ ‖w - e x‖ + ‖r • j x‖ := norm_sub_le _ _
      _ ≤ ε + θ * (‖w‖ + ε) := by linarith
      _ ≤ θ * ‖w‖ + 2 * ε := by nlinarith
  set T : D →ₗ[ℝ] L := e + r • j with hT
  have hTapp : ∀ x, T x = e x + r • j x := fun x => rfl
  have hrange : Set.range (fun x => e x + r • j x) = (LinearMap.range T : Set L) := by
    ext y; simp [hTapp]
  unfold DenseRange
  rw [hrange]
  intro y
  rw [Metric.mem_closure_iff_infDist_zero ⟨0, (LinearMap.range T).zero_mem⟩]
  set δ := Metric.infDist y (LinearMap.range T : Set L) with hδ
  have hδ0 : 0 ≤ δ := Metric.infDist_nonneg
  have hall : ∀ t : ℝ, 0 < t → δ * (1 - θ) ≤ t := by
    intro t ht
    set s := t / 4 with hs
    have hs0 : 0 < s := by positivity
    obtain ⟨z, hz, hzd⟩ := (Metric.infDist_lt_iff ⟨0, (LinearMap.range T).zero_mem⟩).1
      (show δ < δ + s by linarith)
    obtain ⟨x, hx⟩ := key (y - z) s hs0
    have hmem : z + T x ∈ (LinearMap.range T : Set L) :=
      (LinearMap.range T).add_mem hz ⟨x, rfl⟩
    have h5 : δ ≤ dist y (z + T x) := Metric.infDist_le_dist_of_mem hmem
    have h6 : dist y (z + T x) = ‖(y - z) - (e x + r • j x)‖ := by
      rw [dist_eq_norm, hTapp]; congr 1; abel
    rw [dist_eq_norm] at hzd
    rw [h6] at h5
    nlinarith
  have : δ * (1 - θ) ≤ 0 := by
    by_contra h
    push_neg at h
    have := hall (δ * (1 - θ) / 2) (by positivity)
    linarith
  have h1θ : 0 < 1 - θ := by linarith
  nlinarith
