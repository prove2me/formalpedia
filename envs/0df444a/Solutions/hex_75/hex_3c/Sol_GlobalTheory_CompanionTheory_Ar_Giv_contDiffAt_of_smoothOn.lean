-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.contDiffAt_of_smoothOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:34:44.169129+00:00
-- url     : https://prove2.me/submissions/7c257f61-f3f9-442e-9574-d1cceb88493b

import Mathlib
import Definitions.hex_52.hex_50.Def_ReciprocityTheory_AnalyticForms_LeviForms_PullDominateStatement
import Definitions.hex_a8.hex_90.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CompChartEventuallyEq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Metric Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.AnForm.M.FinHolAtlas
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
variable {e e' : ℕ} {X X' : Type} [TopologicalSpace X] [TopologicalSpace X']
namespace GlobalTheory.CompanionTheory.Ar.Giv
theorem _root_.solution {A : FinHolAtlas e X} {U : Set X} (hU : IsOpen U) {f : X → ℝ}
    (hf : A.SmoothOn U f) (k : Fin A.n) {z : Fin e → ℂ} (hz : z ∈ (A.chart k).target)
    (hzU : (A.chart k).symm z ∈ U) : ContDiffAt ℝ ∞ (f ∘ (A.chart k).symm) z := by
  have ho : IsOpen ((A.chart k).target ∩ (A.chart k).symm ⁻¹' U) :=
    (A.chart k).continuousOn_symm.isOpen_inter_preimage (A.chart k).open_target hU
  exact (hf k).contDiffAt (ho.mem_nhds ⟨hz, hzU⟩)
end GlobalTheory.CompanionTheory.Ar.Giv
