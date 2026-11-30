-- Prove2me | solution 1 for GlobalTheory.BoundarySmooth.sec_continuousAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:31:58.192375+00:00
-- url     : https://prove2.me/submissions/282bef95-c174-488d-be8e-167a7d068fac

import Mathlib
import Definitions.hex_ba.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnalyticLogResolution
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_1a.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialBoundarySmooth

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions GlobalTheory.LogResInt
open scoped ENNReal ContDiff Topology
open GlobalTheory GlobalTheory.BoundarySmooth
variable {d : ℕ} {X : Type} [TopologicalSpace X]
namespace GlobalTheory.BoundarySmooth
theorem _root_.solution (A : FinHolAtlas d X) (L : LocPot X) (s : X → X → ℂ)
    (hs : IsSection A L s) (y0 : X) : ContinuousAt (s y0) y0 := by
  obtain ⟨j, hj⟩ := A.cover y0
  have h1 : AnalyticAt ℂ (s y0 ∘ (A.chart j).symm) (A.chart j y0) := by
    refine hs.1 y0 j _ ⟨(A.chart j).map_source hj, ?_⟩
    simp only [Set.mem_preimage, (A.chart j).left_inv hj]
    exact L.mem_U y0
  have h2 : ContinuousAt ((s y0 ∘ (A.chart j).symm) ∘ A.chart j) y0 :=
    ContinuousAt.comp (f := A.chart j) h1.continuousAt ((A.chart j).continuousAt hj)
  refine h2.congr ?_
  filter_upwards [(A.chart j).open_source.mem_nhds hj] with y hy
  simp [Function.comp_apply, (A.chart j).left_inv hy]
end GlobalTheory.BoundarySmooth
