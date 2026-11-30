-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.WMan.Holo.analytic_wH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:23:59.021054+00:00
-- url     : https://prove2.me/submissions/441ed46b-7f81-43e1-93cc-61568ed96aa0

import Mathlib
import Definitions.hex_35.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsBaseChart
import Definitions.hex_a8.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentChartFirst
import Theorems.hex_89.hex_f8.Thm_GlobalTheory_CompanionTheory_Ar_PB_WMan_Holo_analytic_mul_entry
import Theorems.hex_71.hex_74.Thm_GlobalTheory_CompanionTheory_Ar_PB_WMan_Holo_analytic_lowMat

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
open GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WMan
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.WMan GlobalTheory.CompanionTheory.Ar.PB.WMan.Holo
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ] {y : (Σ k, ι k) → Φ}
  {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N j : ℕ} {n e : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.PB.WMan.Holo
theorem _root_.solution (s : Set (Fin e → ℂ)) (h : Ψ → Matrix (Fin N) (Fin N) ℂ)
    (ε : Fin n ⊕ LowIdx Ψ N j ⊕ Unit ≃ Fin e) (τ' : Ψ) (a b : Fin N) :
    AnalyticOnNhd ℂ (fun w => wH h ε τ' w a b) s := by
  exact analytic_mul_entry (s := s) (fun _ => h τ') (fun w => lowMat (wL ε w) τ') (fun _ _ => analyticOnNhd_const)
    (fun a b => analytic_lowMat s ε τ' a b) a b
end GlobalTheory.CompanionTheory.Ar.PB.WMan.Holo
