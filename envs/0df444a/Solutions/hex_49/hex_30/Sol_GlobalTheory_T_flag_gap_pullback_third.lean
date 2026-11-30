-- Prove2me | solution 1 for GlobalTheory.T.flag_gap_pullback_third
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:22:32.413128+00:00
-- url     : https://prove2.me/submissions/e5d62deb-5306-4e6e-856d-027591ba31f8

import Mathlib
import Definitions.hex_0c.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagGapPullbackThird
import Definitions.hex_3a.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HasStepCharts
import Definitions.hex_8e.hex_70.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SelM
import Definitions.hex_e1.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagGapPullbackThirdStatement
import Theorems.hex_c5.hex_f7.Thm_GlobalTheory_CompanionTheory_Ar_PB_StepW_ChartEx_hasStepCharts


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.StepW GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Φ : Type) [Field Φ] (y : (Σ k, ι k) → Φ) (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N j : ℕ) (M : FlagModel y Ψ N j) (n : ℕ) (BM : BaseMetric M n) (p : Ψ × Fin N) (Kk : Type) [Fintype Kk] (ιk : Kk → Type) [∀ k, Fintype (ιk k)] (κ : Kk → K) (v : (Σ k, ιk k) → (Σ k, ι k)) (e : ℕ) (R : AnLogRes (mCoordIdeal (y ∘ v)) ⊤ e) (pr : R.X → BM.Rb.X), IsStepHyp M BM p κ v R pr → HasStepCharts M BM p κ v R pr := by
  first | exact @GlobalTheory.CompanionTheory.Ar.PB.StepW.ChartEx.hasStepCharts | exact GlobalTheory.CompanionTheory.Ar.PB.StepW.ChartEx.hasStepCharts | (intros; apply GlobalTheory.CompanionTheory.Ar.PB.StepW.ChartEx.hasStepCharts <;> assumption)
end _root_.GlobalTheory.T
