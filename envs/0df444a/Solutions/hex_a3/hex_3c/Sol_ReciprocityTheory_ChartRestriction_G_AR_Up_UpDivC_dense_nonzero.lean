-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.UpDivC.dense_nonzero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:25:36.997682+00:00
-- url     : https://prove2.me/submissions/3611b6cc-dfa5-4905-ad82-3c9c3121e280

import Definitions.hex_03.hex_13.Def_ReciprocityTheory_L2DbarEstimates_WeakHolomorphy_ExtNull
import Definitions.hex_4f.hex_a9.Def_ReciprocityTheory_L2DbarEstimates_WeakHolomorphy_ImportsAlt
import Definitions.hex_ae.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_UpDivStatementPfB
import Definitions.hex_a1.hex_82.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_UpDivStatementPfC
import Theorems.hex_c7.hex_28.Thm_ReciprocityTheory_L2DbarEstimates_C_ident
import Theorems.hex_27.hex_8f.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up
open ReciprocityTheory.ChartRestriction.G.AR.Up.UpDivC
open ReciprocityTheory.L2DbarEstimates MeasureTheory Topology Metric Set Filter
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.G.AR.Up.UpDivC
theorem _root_.solution {U : Set (V n)} (hU : IsOpen U) (hUc : IsPreconnected U) {g : V n → ℂ}
    (hg : DifferentiableOn ℂ g U) (hg0 : ∃ z ∈ U, g z ≠ 0) {z : V n} (hz : z ∈ U) :
    ∃ᶠ y in 𝓝 z, y ∈ U ∧ g y ≠ 0 := by
  by_contra hcon
  rw [Filter.not_frequently] at hcon
  have hz0 : ∀ᶠ y in 𝓝 z, g y = 0 := by
    filter_upwards [hcon, hU.mem_nhds hz] with y hy hyU
    by_contra h
    exact hy ⟨hyU, h⟩
  have hsub : U ⊆ {y | ∀ᶠ x in 𝓝 y, g x = 0} := by
    refine hUc.subset_of_closure_inter_subset isOpen_setOf_eventually_nhds ⟨z, hz, hz0⟩ ?_
    rintro y ⟨hycl, hyU⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU y hyU
    obtain ⟨b, hb, hdist⟩ := Metric.mem_closure_iff.mp hycl ε hε
    have hbb : b ∈ ball y ε := by
      rw [mem_ball, dist_comm]
      exact hdist
    have hEq := ReciprocityTheory.L2DbarEstimates.C.ident n (ball y ε) g b isOpen_ball (convex_ball y ε)
      (hg.mono hball) hbb hb
    exact Filter.eventually_of_mem (ball_mem_nhds y hε) (fun w hw => by simpa using hEq hw)
  obtain ⟨w, hwU, hw⟩ := hg0
  exact hw (hsub hwU).self_of_nhds
end ReciprocityTheory.ChartRestriction.G.AR.Up.UpDivC
