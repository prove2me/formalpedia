-- Prove2me | solution 1 for PositivityTheory.Xgp.plurisubharmonic_charts.holoOn_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:38:17.818628+00:00
-- url     : https://prove2.me/submissions/d81bb02c-8ad0-4b2a-b49f-85a2282c9e4c

import Mathlib
import Definitions.hex_3a.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HasStepCharts
import Definitions.hex_8e.hex_70.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SelM
import Definitions.hex_d9.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagPotentialBlockDecompositionStatement
import Definitions.hex_b5.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BlockDiagonalMinorVanishingStatement
import Definitions.hex_8b.hex_98.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsClosedSectionBoundaryStatement
import Definitions.hex_8b.hex_69.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_LeviDiagonalOfIsPeriodChart
import Definitions.hex_68.hex_76.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MinorIJOneSelf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.plurisubharmonic_charts
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.StepW GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
variable {e : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas e X}
namespace PositivityTheory.Xgp.plurisubharmonic_charts
theorem _root_.solution {σ : Type} (s : Finset σ) {V : Set X} {f : σ → X → ℂ} (h : ∀ a, A.HoloOn V (f a)) :
    A.HoloOn V fun y => ∏ a ∈ s, f a y := fun k z hz =>
  Finset.analyticAt_fun_prod s fun a _ => h a k z hz
end PositivityTheory.Xgp.plurisubharmonic_charts
