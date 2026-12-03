-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.WSq.Pts.snd_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T23:10:39.076006+00:00
-- url     : https://prove2.me/submissions/b4a3d7af-1bb7-4546-acfd-0598c33f00a6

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
import Theorems.hex_fd.hex_c7.Thm_P2M_GlobalTheory_CompanionTheory_Ar_PB_WSq_v__self_3dfec9f712a6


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
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GlobalTheory.CompanionTheory.Ar.PB.WSq.Pts
theorem _root_.solution {k₀ : K} (z : (Σ o : Option K, ι (o.getD k₀)) → ℂ) (m : ι k₀) :
    sndPt k₀ z ⟨k₀, m⟩ = z ⟨none, m⟩ := by
  show z (v₁ k₀ ⟨k₀, m⟩) = _
  rw [v₁_self]
end GlobalTheory.CompanionTheory.Ar.PB.WSq.Pts
