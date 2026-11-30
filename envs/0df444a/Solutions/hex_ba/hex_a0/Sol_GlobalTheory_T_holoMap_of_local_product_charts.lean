-- Prove2me | solution 1 for GlobalTheory.T.holoMap_of_local_product_charts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:24:42.221014+00:00
-- url     : https://prove2.me/submissions/aeed4c6f-d821-44f6-8324-95b0d73e7ad3

import Mathlib
import Definitions.hex_18.hex_12.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HoloMapOfLocalProductCharts
import Definitions.hex_35.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsBaseChart
import Definitions.hex_54.hex_79.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HoloMapOfLocalProductChartsStatement
import Theorems.hex_6b.hex_a8.Thm_GlobalTheory_CompanionTheory_Ar_PB_WMan_Coord_holoMap_of_coord


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WMan
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (e n : ℕ) (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] (A : FinHolAtlas e X) (B : FinHolAtlas n Y) (pr : X → Y), (∀ x, ∃ (ψ : OpenPartialHomeomorph X (Fin e → ℂ)) (kb : Fin B.n) (σ : Fin n → Fin e), IsCompatChart A ψ ∧ x ∈ ψ.source ∧ ∀ x' ∈ ψ.source, pr x' ∈ (B.chart kb).source ∧ ∀ i, B.chart kb (pr x') i = ψ x' (σ i)) → HoloMap A B pr := by
  first | exact @GlobalTheory.CompanionTheory.Ar.PB.WMan.Coord.holoMap_of_coord | exact GlobalTheory.CompanionTheory.Ar.PB.WMan.Coord.holoMap_of_coord | (intros; apply GlobalTheory.CompanionTheory.Ar.PB.WMan.Coord.holoMap_of_coord <;> assumption)
end _root_.GlobalTheory.T
