-- Prove2me | solution 1 for RefractedLevy2010.Bridges.spatialMonotoneScaleLocalUniform
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T10:49:49.256723+00:00
-- url     : https://prove2.me/submissions/d278aaae-c5f1-4983-89c3-0f475ece40c6

import Mathlib

open Set Filter
open scoped Topology

theorem solution (F : ℕ → ℝ → ℝ) (W : ℝ → ℝ)
    (hc : ContinuousOn W (Ici 0))
    (hm : ∀ n, MonotoneOn (F n) (Ici 0))
    (hp : ∀ x ≥ 0, Tendsto (fun n => F n x) atTop (𝓝 (W x))) :
    ∀ K : Set ℝ, K ⊆ Ici 0 → IsCompact K → TendstoUniformlyOn F W atTop K := by
  have H : TendstoLocallyUniformlyOn F W atTop (Ici 0) := by
    apply Metric.tendstoLocallyUniformlyOn_iff.mpr
    intro ε hε x hx
    have hx0 : 0 ≤ x := hx
    obtain ⟨r,hr,hc'⟩ := Metric.continuousWithinAt_iff.mp (hc x hx) (ε/3) (by positivity)
    let η := r/2
    have hη : 0 < η := half_pos hr
    let l := max 0 (x-η)
    let u := x+η
    have hl0 : 0 ≤ l := le_max_left _ _
    have hu0 : 0 ≤ u := by dsimp [u]; linarith
    have hclose (y : ℝ) (hy : dist y x ≤ η) (hy0 : 0 ≤ y) : |W y-W x| < ε/3 := by
      have hne : dist y x < r := hy.trans_lt (half_lt_self hr)
      simpa only [Real.dist_eq] using hc' hy0 hne
    have hL : dist l x ≤ η := by
      rw [Real.dist_eq]
      have hlow : x-η ≤ l := le_max_right _ _
      have hhi : l ≤ x := max_le hx0 (by linarith)
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    have hR : dist u x ≤ η := by
      rw [Real.dist_eq]
      dsimp [u]
      rw [add_sub_cancel_left,abs_of_pos hη]
    refine ⟨Metric.ball x η ∩ Ici 0, inter_mem
      (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hη)) self_mem_nhdsWithin,?_⟩
    filter_upwards [Metric.tendsto_nhds.mp (hp l hl0) (ε/3) (by positivity),
      Metric.tendsto_nhds.mp (hp u hu0) (ε/3) (by positivity)] with n hnL hnR y hy
    have hyD : |y-x| < η := by simpa only [Metric.mem_ball,Real.dist_eq] using hy.1
    have hy0 : 0 ≤ y := hy.2
    have hly : l ≤ y := max_le hy0 (by linarith [(abs_lt.mp hyD).1])
    have hyu : y ≤ u := by dsimp [u]; linarith [(abs_lt.mp hyD).2]
    have hW := abs_lt.mp (hclose y ((Metric.mem_ball.mp hy.1).le) hy0)
    have hWL := abs_lt.mp (hclose l hL hl0)
    have hWR := abs_lt.mp (hclose u hR hu0)
    have hFL := abs_lt.mp (by simpa only [Real.dist_eq] using hnL : |F n l-W l| < ε/3)
    have hFR := abs_lt.mp (by simpa only [Real.dist_eq] using hnR : |F n u-W u| < ε/3)
    have h1 := hm n hl0 hy0 hly
    have h2 := hm n hy0 hu0 hyu
    rw [Real.dist_eq,abs_lt]
    exact ⟨by linarith [hFR.2,hWR.2,hW.1],by linarith [hFL.1,hWL.1,hW.2]⟩
  intro K hK hcompact
  exact (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hcompact).mp (H.mono hK)
