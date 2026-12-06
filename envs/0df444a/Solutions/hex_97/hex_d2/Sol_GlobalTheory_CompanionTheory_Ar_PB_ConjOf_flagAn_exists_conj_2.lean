-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.Ar.PB.ConjOf.flagAn_exists_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:39:29.042481+00:00
-- url     : https://prove2.me/submissions/8a257704-f825-445b-b5a2-1c1ef12137b3

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_0a.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SmoothContinuous
import Definitions.hex_63.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagModelAnalyticDataExistsStatement
import Definitions.hex_bf.hex_da.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagModelArithDimensionBoundary
import Theorems.hex_56.hex_ac.Thm_GlobalTheory_CompanionTheory_Ar_PB_flagAn_conj
import Theorems.hex_96.hex_09.Thm_GlobalTheory_T_flag_model_analytic_data_exists


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.ConjOf
namespace GlobalTheory.CompanionTheory.Ar.PB.ConjOf
theorem _root_.solution : Inputs → ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Φ : Type) [Field Φ] (y : (Σ k, ι k) → Φ) (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N j : ℕ) (M : FlagModel y Ψ N j) (n d : ℕ) (BM : BaseMetric M n), IsArithVar (mCoordIdeal y) (d + 2) → d + 1 = n + Fintype.card Ψ * (j.choose 2 + (N - j).choose 2) → (∀ x x', SameOrbit (BM.Rb.lift x' x') (fun q => starRingEnd ℂ (BM.Rb.lift x x q)) → (x' ∈ bdry BM.s ↔ x ∈ bdry BM.s) ∧ rW BM.L BM.s x' = rW BM.L BM.s x) → (∀ p, ∀ z ∈ mcPts (mCoordIdeal y), ∀ x, x ∉ bdry BM.s → SameOrbit (basePart M.blk z) (BM.Rb.lift x x) → (BM.hom p).h (fun q => starRingEnd ℂ (z q)) = (BM.hom p).h z) → ∃ FA : FlagAn BM d, ∀ a t, IsConjInvariantH (FA.Re.line a t) :=
  fun hI K _ ι _ Φ _ y Ψ _ _ N j M n d BM hA hd h1 h2 =>
    flagAn_conj K ι Φ y Ψ N j M n d BM (GlobalTheory.T.flag_model_analytic_data_exists hI K ι Φ y Ψ N j M n d BM hA hd) h1 h2
end GlobalTheory.CompanionTheory.Ar.PB.ConjOf
