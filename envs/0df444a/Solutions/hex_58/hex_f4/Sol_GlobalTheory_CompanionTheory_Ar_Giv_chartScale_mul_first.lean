-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.chartScale_mul_first
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T09:57:46.466537+00:00
-- url     : https://prove2.me/submissions/0435383d-9ed1-4197-89dd-399d3e57707b

import Mathlib
import Definitions.hex_df.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcChartParts
import Definitions.hex_48.hex_55.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcChart
import Definitions.hex_ea.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcGeoFirst
import Definitions.hex_9a.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DualStackedExceptionalChart

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
open GroundTheory.Heights₂.Heights ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I4 MvPolynomial NumberField Matrix
open GroundTheory.Heights₂.Heights.StackedExceptionalChart GroundTheory.Heights₂.Heights.StackedExceptionalFirstGeometric
noncomputable section
variable {K : Type} [Field K] [NumberField K] {i : ℕ} {T : Type} [Fintype T] [DecidableEq T]
  {F' : HermLattice K i} (b' : Module.Basis T ℤ (dualLattice F')) (a : T → ℤ) (v u : T)
namespace GlobalTheory.CompanionTheory.Ar.Giv
theorem _root_.solution (ω : 𝓞 K) {c : T → ℤ}
    (hc : latCombo b' c = algebraMap (𝓞 K) K ω • (b' v : Fin i → K)) :
    chartScale b' a v u ω * excChartMap b' a v u (graphFirst v) = excChartMap b' a v u (graphFirstForm c) := by
  have h : scaleCoord b' v ω = c := latCombo_injective b' (by rw [latCombo_scaleCoord, hc])
  show excChartMap b' a v u (graphFirstForm (scaleCoord b' v ω)) * chartInv b' a v u * _ = _
  rw [h, mul_assoc, mul_comm (chartInv b' a v u), first_mul_chartInv, mul_one]
end GlobalTheory.CompanionTheory.Ar.Giv
