-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.CovGraph.transPt_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T09:50:01.963806+00:00
-- url     : https://prove2.me/submissions/42cf0fd2-3a42-4d06-aa40-5899366550aa

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_15.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsImg
import Definitions.hex_4a.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PtsOverPt
import Definitions.hex_a3.hex_df.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AevalNeZeroOfNotMem
import Definitions.hex_5b.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsValueAtOfTorus
import Definitions.hex_40.hex_85.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PCoordArithOfFnField
import Definitions.hex_b5.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BlockDiagonalMinorVanishingStatement
import Definitions.hex_a5.hex_16.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagModelBaseProjectionPointsStatement
import Definitions.hex_f7.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TransPtBase
import Theorems.hex_a3.hex_7f.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovGraph_blk_stepOf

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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.CovGraph
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ] {y : (Σ k, ι k) → Φ}
  {Ψ : Type} {N j : ℕ} {K' : Type} [Fintype K'] {ι' : K' → Type} [∀ k, Fintype (ι' k)] {Φ' : Type} [Field Φ']
  {y' : (Σ k, ι' k) → Φ'}
namespace GlobalTheory.CompanionTheory.Ar.PB.CovGraph
theorem _root_.solution {M : FlagModel y Ψ N j} {M' : FlagModel y' Ψ N j} (Cv : FlagCover M' M)
    (p : Ψ × Fin N) (k : K) (hp : M.blk p = some k) (m : ι k) :
    transPt Cv ⟨k, m⟩ = ∑ I, algebraMap M'.Ω Φ' (Cv.φ (M.coef ⟨k, m⟩ I)) * minorIJ (M'.g p.1) I (stepCols N j p.2) := by
  have h : ¬ ∀ p, M.blk p ≠ some k := fun H => H p hp
  have e : stepOf M k h = p := M.blk_inj _ _ k (blk_stepOf M k h) hp
  rw [transPt, dif_neg h, e]
end GlobalTheory.CompanionTheory.Ar.PB.CovGraph
