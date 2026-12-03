-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.WSq.Pts.basePart_snd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T23:29:55.304161+00:00
-- url     : https://prove2.me/submissions/837a767a-9b7c-43cb-8d49-acb500e86ba3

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
import Theorems.hex_35.hex_54.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_Pts_snd_fst_ne
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_e5.hex_19.Thm_GroundTheory_Automorphic_HermitianForm_Isometric_trans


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
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ] {y : (Σ k, ι k) → Φ}
  {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N j : ℕ} (M : FlagModel y Ψ N j)
namespace GlobalTheory.CompanionTheory.Ar.PB.WSq.Pts
theorem _root_.solution {k₀ : K} {τ : Ψ} {a : Fin N} (hk : M.blk (τ, a) = some k₀)
    (z : (Σ o : Option K, ι (o.getD k₀)) → ℂ) : basePart M.blk (sndPt k₀ z) = basePart M.blk (fstPt k₀ z) := by
  funext q
  obtain ⟨⟨k, hb⟩, i⟩ := q
  exact snd_fst_ne (fun e => hb (τ, a) (hk.trans (congrArg some e.symm))) z i
end GlobalTheory.CompanionTheory.Ar.PB.WSq.Pts
