-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_AnalyticLimit_regChartData_continuousOn_r_dd95a88779f0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T10:39:20.900271+00:00
-- url     : https://prove2.me/submissions/b4223018-1bfd-42e8-b3e6-437c89eb4301

import Mathlib
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_bc.hex_79.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StListTailLog
import Definitions.hex_b8.hex_9b.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StListTailLogSmooth
import Definitions.hex_a0.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_SystemIndependence
import Definitions.hex_95.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PListTailLogSmooth

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open MeasureTheory Filter Topology Set
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential mInt MIntegrable)
open ReciprocityTheory.AnForm.A (coordDiv)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular (RegChartData)
noncomputable section
variable {D : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas D X}
namespace GroundTheory.Heights₂.Heights.AnalyticLimit
theorem _root_.solution (R : RegChartData A) : ContinuousOn R.r R.Yo := by
  intro x hx
  obtain ⟨j, hxs, hxW⟩ := R.cover x
  have hW : R.ψ j x ∈ R.W j :=
    R.closure_W'_subset j (subset_closure (R.closure_W''_subset j (subset_closure hxW)))
  have hnd : R.ψ j x ∉ coordDiv (R.S j) :=
    (R.mem_Yo_iff j _ hW).1 (by rw [(R.ψ j).left_inv hxs]; exact hx)
  have hne : ∀ i ∈ R.S j, R.ψ j x i ≠ 0 := fun i hi h0 => hnd ⟨i, hi, h0⟩
  let g : (Fin D → ℂ) → ℝ := fun z => Real.exp 1 + R.f j z - ∑ i ∈ R.S j, Real.log (‖z i‖ ^ 2)
  have hg : ContinuousAt g (R.ψ j x) := by
    refine (continuousAt_const.add ((R.f_cont j).continuousAt ((R.isOpen_kappaOpenNeighbourhood j).mem_nhds hW))).sub
      (tendsto_finsetSum (R.S j) fun i hi => ?_)
    exact ((continuous_apply i).continuousAt.norm.pow 2).log (pow_pos (norm_pos_iff.2 (hne i hi)) 2).ne'
  have hz : ∀ᶠ z in 𝓝 (R.ψ j x), z ∈ R.W j ∧ z ∉ coordDiv (R.S j) := by
    refine (show ∀ᶠ z in 𝓝 (R.ψ j x), z ∈ R.W j from (R.isOpen_kappaOpenNeighbourhood j).mem_nhds hW).and ?_
    have : ∀ᶠ z in 𝓝 (R.ψ j x), ∀ i ∈ R.S j, z i ≠ 0 := (eventually_all_finset _).2 fun i hi =>
      (continuous_apply i).continuousAt.eventually_ne (hne i hi)
    exact this.mono fun z hz ⟨i, hi, h0⟩ => hz i hi h0
  have hev : R.r =ᶠ[𝓝 x] g ∘ R.ψ j := by
    filter_upwards [((R.ψ j).continuousAt hxs).eventually hz, (R.ψ j).open_source.mem_nhds hxs]
      with y hy hys
    have := R.r_chart j (R.ψ j y) ⟨hy.1, hy.2⟩
    rw [(R.ψ j).left_inv hys] at this
    exact this
  exact ((hg.comp ((R.ψ j).continuousAt hxs)).congr hev.symm).continuousWithinAt
end GroundTheory.Heights₂.Heights.AnalyticLimit
