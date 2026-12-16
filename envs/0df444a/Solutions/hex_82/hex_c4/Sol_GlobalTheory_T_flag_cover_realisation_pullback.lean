-- Prove2me | solution 1 for GlobalTheory.T.flag_cover_realisation_pullback
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T18:09:12.272902+00:00
-- url     : https://prove2.me/submissions/f8b618d3-0d5a-46fd-b20a-1ef58300e666

import Mathlib
import Definitions.hex_6a.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverRealisationPullback
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_49.hex_17.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverRealisationPullbackStatement
import Theorems.hex_8c.hex_e5.Thm_GlobalTheory_CompanionTheory_Relay_flag_cover_realisation_pullback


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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : Inputs → ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Φ : Type) [Field Φ] (y : (Σ k, ι k) → Φ) (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N j : ℕ) (M : FlagModel y Ψ N j) (n d : ℕ) (BM : BaseMetric M n) (FA : FlagAn BM d) (K' : Type) [Fintype K'] (ι' : K' → Type) [∀ k, Fintype (ι' k)] (Φ' : Type) [Field Φ'] (y' : (Σ k, ι' k) → Φ') (M' : FlagModel y' Ψ N j) (Cv : FlagCover M' M) (CR : CovReal FA Cv), IsArithVar (mCoordIdeal y) (d + 2) → ∀ (τ : Ψ) (a b : Fin N), (b : ℕ) = a + 1 → ((b : ℕ) < j ∨ j ≤ (a : ℕ)) → Nonempty (SqSys CR.Re (τ, a) (xiCoef τ a)) := by
  first | exact @GlobalTheory.CompanionTheory.Relay.flag_cover_realisation_pullback | exact GlobalTheory.CompanionTheory.Relay.flag_cover_realisation_pullback | (intros; apply GlobalTheory.CompanionTheory.Relay.flag_cover_realisation_pullback <;> assumption)
end _root_.GlobalTheory.T
