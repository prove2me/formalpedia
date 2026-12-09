-- Prove2me | solution 1 for Noba2021.Bridges.rightContinuousTriplePositiveAverage
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T20:42:53.446971+00:00
-- url     : https://prove2.me/submissions/0c8d12e2-abc1-4e9d-a3e7-e8054c87503a

import Theorems.hex_84.hex_35.Thm_Noba2021_Bridges_triplePositiveAverageLocalBound
import Mathlib
open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false

theorem solution (g : ℝ → ℝ) (x : ℝ) (hR : ContinuousWithinAt g (Ici x) x)
    (hI : ∀ ε > (0:ℝ),
      let A (f : ℝ → ℝ) (y : ℝ) := (∫ s in ε..2*ε, f (y+s))/ε
      (∀ y∈Icc x (x+4*ε), IntervalIntegrable (fun s => g (y+s)) volume ε (2*ε)) ∧
      (∀ y∈Icc x (x+2*ε), IntervalIntegrable (fun s => A g (y+s)) volume ε (2*ε)) ∧
      IntervalIntegrable (fun s => A (A g) (x+s)) volume ε (2*ε)) :
    Tendsto (fun ε : ℝ =>
      let A (f : ℝ → ℝ) (y : ℝ) := (∫ s in ε..2*ε, f (y+s))/ε
      A (A (A g)) x) (𝓝[>] (0:ℝ)) (𝓝 (g x)) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  have h := (Metric.tendsto_nhds.mp hR.tendsto) (η/2) (by linarith)
  obtain ⟨S,hS,hG⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp h
  obtain ⟨δ,hδ,hBall⟩ := Metric.mem_nhds_iff.mp hS
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ), ε<δ/7 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by linarith))
  filter_upwards [hsmall,self_mem_nhdsWithin] with ε hε hε₀
  have hP : (0:ℝ)<ε := hε₀
  have hb (y : ℝ) (hy : y∈Icc x (x+6*ε)) : |g y-g x|≤η/2 := by
    have H : y∈S := hBall (by
      rw [Metric.mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hy.1)]
      linarith [hy.2])
    have H' := hG ⟨H,hy.1⟩
    change dist (g y) (g x)<η/2 at H'
    exact (by simpa only [Real.dist_eq] using H'.le)
  have hs := Noba2021.Bridges.triplePositiveAverageLocalBound g x ε (g x) (η/2) hP (by linarith) hb
    (hI ε hP).1 (hI ε hP).2.1 (hI ε hP).2.2
  rw [Real.dist_eq]
  exact hs.trans_lt (by linarith)
