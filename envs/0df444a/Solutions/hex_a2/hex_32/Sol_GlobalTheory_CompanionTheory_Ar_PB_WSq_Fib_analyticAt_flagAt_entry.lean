-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.WSq.Fib.analyticAt_flagAt_entry
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:49:25.859453+00:00
-- url     : https://prove2.me/submissions/00ae8a76-e2e5-41f7-9a7a-06b9d6b7dca1

import Mathlib
import Definitions.hex_f9.hex_11.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsFibreChartIff
import Definitions.hex_73.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RealisationBijectiveDegreeOne
import Definitions.hex_c0.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularFunctionAnalyticOnChart
import Definitions.hex_0a.hex_23.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AnalyticAtHolomorphicComposition
import Definitions.hex_70.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ValueConstantOnOrbit
import Definitions.hex_6b.hex_97.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TwoPointFibreChartFirst
import Theorems.hex_14.hex_86.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_Fib_analyticAt_finTail
import Theorems.hex_a3.hex_99.Thm_GlobalTheory_CompanionTheory_Ar_PB_IsBlockDiag_mul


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
open GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WSq.Fib
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WSq.Fib
namespace GlobalTheory.CompanionTheory.Ar.PB.WSq.Fib
theorem _root_.solution {Ψ : Type} [DecidableEq Ψ] {N d : ℕ} (H : Ψ → (Fin d → ℂ) → Matrix (Fin N) (Fin N) ℂ)
    (τ : Ψ) (ca cb : Fin N) (τ' : Ψ) (u₀ : Fin (d + 1) → ℂ)
    (hH : ∀ τ'' r s, AnalyticAt ℂ (fun w => H τ'' w r s) (Fin.tail u₀)) (r s : Fin N) :
    AnalyticAt ℂ (fun u : Fin (d + 1) → ℂ => flagAt H τ ca cb (u 0) (Fin.tail u) τ' r s) u₀ := by
  have hHt : ∀ τ'' r s, AnalyticAt ℂ (fun u : Fin (d + 1) → ℂ => H τ'' (Fin.tail u) r s) u₀ :=
    fun τ'' r s => (hH τ'' r s).comp (analyticAt_finTail u₀)
  have h0 : AnalyticAt ℂ (fun u : Fin (d + 1) → ℂ => u 0) u₀ :=
    (ContinuousLinearMap.proj 0 : (Fin (d + 1) → ℂ) →L[ℂ] ℂ).analyticAt _
  unfold flagAt
  by_cases h : τ' = τ
  · simp only [if_pos h, Matrix.mul_apply, Matrix.add_apply]
    refine Finset.analyticAt_fun_sum _ fun t _ => (hHt _ _ _).mul (analyticAt_const.add ?_)
    by_cases e : cb = t ∧ ca = s
    · simpa only [Matrix.single_apply, if_pos e] using h0
    · simpa only [Matrix.single_apply, if_neg e] using analyticAt_const
  · simp only [if_neg h]
    exact hHt _ _ _
end GlobalTheory.CompanionTheory.Ar.PB.WSq.Fib
