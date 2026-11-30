-- Prove2me | solution 1 for Kyprianou.Ch05.creepingNearHighPointsFromSupV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:06:25.066802+00:00
-- url     : https://prove2.me/submissions/90dff8cb-3618-4df8-894b-7850580c1b7a

import Mathlib
open MeasureTheory Set Filter ProbabilityTheory Topology
open scoped ENNReal NNReal Topology Classical
set_option autoImplicit false
/-- Use the right limit of the local supremum and extract a point above any fixed threshold below one. -/
theorem solution
    (p : ℝ → ℝ)
    (hlim : Tendsto (fun ε : ℝ => sSup (p '' Ioo (0 : ℝ) ε))
      (nhdsWithin (0 : ℝ) (Ioi 0)) (nhds 1)) :
    ∀ δ : ℝ, 0 < δ → ∀ c : ℝ, c < 1 →
      ∃ h ∈ Ioo (0 : ℝ) δ, c < p h := by
  intro δ hδ c hc
  obtain ⟨d,hd,hclose⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim
    (1-c) (sub_pos.mpr hc)
  let e := min δ d / 2
  have he : 0 < e := by dsimp [e]; positivity
  have heδ : e < δ := by
    dsimp [e]
    linarith [min_le_left δ d]
  have hed : e < d := by
    dsimp [e]
    linarith [min_le_right δ d]
  have hdist := hclose (show e ∈ Ioi (0 : ℝ) from he)
    (show dist e 0 < d by simpa [Real.dist_eq,abs_of_pos he] using hed)
  rw [Real.dist_eq, abs_lt] at hdist
  have hs : c < sSup (p '' Ioo (0 : ℝ) e) := by linarith [hdist.1]
  have hne : (p '' Ioo (0 : ℝ) e).Nonempty :=
    ⟨p (e/2),⟨e/2,⟨by linarith,by linarith⟩,rfl⟩⟩
  obtain ⟨z,⟨h,hh,rfl⟩,hz⟩ := exists_lt_of_lt_csSup hne hs
  exact ⟨h,⟨hh.1,hh.2.trans heδ⟩,hz⟩

