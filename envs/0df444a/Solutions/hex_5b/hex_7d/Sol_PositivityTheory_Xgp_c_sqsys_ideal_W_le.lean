-- Prove2me | solution 1 for PositivityTheory.Xgp.c_sqsys.ideal_W_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T01:00:43.282805+00:00
-- url     : https://prove2.me/submissions/0f856540-245b-4e10-be03-b461792f9048

import Mathlib
import Definitions.hex_50.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogPeriodStatement
import Definitions.hex_55.hex_11.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverArithmeticFifth
import Definitions.hex_52.hex_36.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverArithmeticFirst
import Definitions.hex_54.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverFramesAtPointStatement
import Definitions.hex_6c.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverArithmeticEighthStatement
import Definitions.hex_ad.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverArithmeticSecondStatement
import Definitions.hex_e5.hex_0d.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_PullDegSome
import Definitions.hex_1e.hex_55.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_LocalAnalyticSectionCoords
import Theorems.hex_85.hex_3e.Thm_PositivityTheory_Xgp_c_sqsys_Sw_arith
import Theorems.hex_0c.hex_a5.Thm_PositivityTheory_Xgp_c_sqsys_fst_mem
import Theorems.hex_90.hex_66.Thm_PositivityTheory_Xgp_c_sqsys_Sw_snd_mem
import Theorems.hex_3b.hex_4a.Thm_PositivityTheory_Xgp_c_sqsys_Sw_mem
import Theorems.hex_8d.hex_b2.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_Pts_snd_mem
import Theorems.hex_02.hex_6e.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_exists_mcPts_not_mem_mcPts_dd9f6b21ff26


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
open GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.CovMap PositivityTheory.Xgp.c_algsq
noncomputable section
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.c_sqsys
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ] {y : (Σ k, ι k) → Φ}
  {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N j : ℕ}
variable {M : FlagModel y Ψ N j} {τ : Ψ} {a b : Fin N} {k₀ : K} {ca cb : Fin N} {d : ℕ}
namespace PositivityTheory.Xgp.c_sqsys
theorem _root_.solution {Φ₂ : Type} [Field Φ₂] {y₂ : (Σ k, ι k) → Φ₂} {M₂ : FlagModel y₂ Ψ N j}
    (S : Sw M τ a b k₀ ca cb) (S₂ : Sw M₂ τ a b k₀ ca cb) (hy : IsArithVar (mCoordIdeal y) (d + 2))
    (e : mCoordIdeal y₂ = mCoordIdeal y) :
    mCoordIdeal (M₂.wCo (τ, a) k₀ ca cb RatFunc.X) ≤ mCoordIdeal (M.wCo (τ, a) k₀ ca cb RatFunc.X) := by
  by_contra hn
  obtain ⟨z, hz, hz'⟩ := HilbertSamuel.exists_mcPts_not_mem_mcPts (S.arith hy) hn
  exact hz' (S₂.mem (e ▸ fst_mem hz) (e ▸ S.snd_mem hy hz))
end PositivityTheory.Xgp.c_sqsys
