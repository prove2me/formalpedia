-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.WSq.Pts.same_summand
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T23:10:52.760875+00:00
-- url     : https://prove2.me/submissions/735828d9-3c0b-468a-9227-359d77b3b2b9

import Mathlib
import Definitions.hex_74.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PullbackPullback
import Definitions.hex_32.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagModelBaseProjectionPoints
import Definitions.hex_e9.hex_42.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentSwapVarietiesArithmeticStatement
import Definitions.hex_b5.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BlockDiagonalMinorVanishingStatement
import Definitions.hex_5a.hex_63.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MinorSumIdentityBaseChangeStatement
import Definitions.hex_6f.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ProportionalMinorsBlockTriangularStatement
import Definitions.hex_f9.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ElementaryFactorizationOfNearTriangularStatement
import Definitions.hex_f1.hex_18.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_NearTriangularOfStepConditionsStatement
import Definitions.hex_2c.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ElementaryFactorCommutationStatement
import Definitions.hex_7a.hex_14.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GenericFlagElementaryTwistStatement
import Definitions.hex_50.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogPeriodStatement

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WSq.Pts
open GlobalTheory.CompanionTheory.Ar.PB.CPts GlobalTheory.CompanionTheory.Ar.PB.ValRing
variable {N j : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.PB.WSq.Pts
theorem _root_.solution {a b ca cb : Fin N} (hb : (b : ℕ) = a + 1) (hab : (b : ℕ) < j ∨ j ≤ (a : ℕ))
    (hca : (ca : ℕ) = lastCol N j a) (hcb : (cb : ℕ) = ca + 1) : ((ca : ℕ) < N - j ↔ (cb : ℕ) < N - j) := by
  have := a.2
  have := b.2
  have := cb.2
  unfold lastCol at hca
  split_ifs at hca <;> omega
end GlobalTheory.CompanionTheory.Ar.PB.WSq.Pts
