-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.WSq.FC.Cell.orbit_basePart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T04:03:13.120626+00:00
-- url     : https://prove2.me/submissions/421cfe3b-7551-4d5c-a0e0-9d28449005c9

import Mathlib
import Definitions.hex_cb.hex_60.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BasePartFlagPt
import Definitions.hex_2b.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BlockDiagonalMinorVanishing
import Definitions.hex_0f.hex_56.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LowerUnipotentFamilyAnalytic
import Definitions.hex_e5.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAnalyticProjectionBijective
import Definitions.hex_37.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BaseVectorProperties
import Definitions.hex_76.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsUpperOfMinors
import Definitions.hex_35.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsParabolicTransvection
import Definitions.hex_05.hex_39.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentPluckerOrbit
import Definitions.hex_ef.hex_28.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PluckerNonvanishingOrbitInvariant
import Definitions.hex_69.hex_47.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PlkFlagPt
import Definitions.hex_fa.hex_72.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagPointTriangularChangeOrbit
import Definitions.hex_27.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentArithVarietySecondStatement
import Definitions.hex_00.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentTwistedResolutionFourth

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
open GlobalTheory.CompanionTheory.Ar.PB.WSq
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WSq.FC GlobalTheory.CompanionTheory.Ar.PB.WSq.FC.Cell
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GlobalTheory.CompanionTheory.Ar.PB.WSq.FC.Cell
theorem _root_.solution {σ : Type} (blk : σ → Option K) {z z' : (Σ k, ι k) → ℂ} (h : SameOrbit z z') :
    SameOrbit (basePart blk z) (basePart blk z') := by
  obtain ⟨c, hc, rfl⟩ := h
  exact ⟨fun k => c k.1, fun k => hc k.1, rfl⟩
end GlobalTheory.CompanionTheory.Ar.PB.WSq.FC.Cell
