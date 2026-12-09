-- Prove2me | solution 1 for Noba2021.Bridges.cadlagCountableDiscontinuitiesReal
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T18:30:30.338154+00:00
-- url     : https://prove2.me/submissions/22c78d4d-7591-4c07-821f-fe07607f1e3d

import Mathlib
open MeasureTheory Set Filter Topology
set_option autoImplicit false

theorem solution (f : ℝ → ℝ)
    (hr : ∀ x, ContinuousWithinAt f (Ici x) x)
    (hl : ∀ x, ∃ l : ℝ, Tendsto f (𝓝[<] x) (𝓝 l)) :
    {x : ℝ | ¬ ContinuousAt f x}.Countable := by
  classical
  choose L hL using hl
  have B (ε : ℝ) (hε : 0<ε) : {x : ℝ | ε≤dist (f x) (L x)}.Countable := by
    let s : Set ℝ := {x : ℝ | ε≤dist (f x) (L x)}
    refine (countable_setOfPred_isolated_right_within (s:=s)).mono ?_
    intro x hx
    refine ⟨hx,?_⟩
    have hR : Tendsto f (𝓝[>] x) (𝓝 (f x)) :=
      (hr x).tendsto.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
    have hE := (Metric.tendsto_nhds.mp hR) (ε/4) (by linarith)
    obtain ⟨U,hU,hUH⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hE
    obtain ⟨δ,hδ,hBall⟩ := Metric.mem_nhds_iff.mp hU
    have hNear (y : ℝ) (hy : y∈Ioo x (x+δ)) : dist (f y) (f x)<ε/4 := by
      apply hUH
      refine ⟨hBall ?_,hy.1⟩
      rw [Metric.mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hy.1.le)]
      linarith [hy.2]
    have hFar (y : ℝ) (hy : y∈Ioo x (x+δ)) : y∉s := by
      have hyN : ∀ᶠ z : ℝ in 𝓝[<] y, z∈Ioo x (x+δ) :=
        mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hy)
      have hClosed : ∀ᶠ z in 𝓝[<] y, f z ∈ Metric.closedBall (f x) (ε/4) :=
        hyN.mono (fun z hz => (hNear z hz).le)
      have hL' := Metric.isClosed_closedBall.mem_of_tendsto (hL y) hClosed
      have hdist := dist_triangle (f y) (f x) (L y)
      have hl' : dist (f x) (L y)≤ε/4 := by simpa [dist_comm] using hL'
      exact fun h => by
        change ε≤dist (f y) (L y) at h
        linarith [hNear y hy,hl']
    rw [← empty_mem_iff_bot,mem_nhdsWithin_iff_exists_mem_nhds_inter]
    refine ⟨Metric.ball x δ,Metric.ball_mem_nhds _ hδ,?_⟩
    rintro y ⟨hy,hs,hyx⟩
    have H' : y∈Ioo x (x+δ) := by
      rw [Metric.mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hyx.le)] at hy
      exact ⟨hyx,by linarith⟩
    exact hFar y H' hs
  have hCount : (⋃ n : ℕ, {x : ℝ | 1/((n:ℝ)+1)≤dist (f x) (L x)}).Countable :=
    countable_iUnion (fun n => B _ (by positivity))
  apply hCount.mono
  intro x hx
  have hd : 0<dist (f x) (L x) := by
    by_contra! h
    have he := dist_le_zero.mp h
    apply hx
    apply continuousAt_iff_continuous_left_right.mpr
    refine ⟨?_, hr x⟩
    apply continuousWithinAt_Iio_iff_Iic.mp
    change Tendsto f (𝓝[<] x) (𝓝 (f x))
    rw [he]
    exact hL x
  have hδ := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hd)
  obtain ⟨n,hn⟩ := hδ.exists
  exact mem_iUnion.mpr ⟨n,hn.le⟩
