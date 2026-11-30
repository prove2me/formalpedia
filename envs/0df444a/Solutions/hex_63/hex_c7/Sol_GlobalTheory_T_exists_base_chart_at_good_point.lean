-- Prove2me | solution 1 for GlobalTheory.T.exists_base_chart_at_good_point
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:24:41.551209+00:00
-- url     : https://prove2.me/submissions/daf50602-93ec-40d6-9ea0-23ea43a4c5b7

import Mathlib
import Definitions.hex_9d.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsBaseChartAtGoodPoint
import Definitions.hex_35.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsBaseChart
import Definitions.hex_b9.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsBaseChartAtGoodPointStatement
import Theorems.hex_ad.hex_ff.Thm_GlobalTheory_CompanionTheory_Ar_PB_WMan_BaseLift_exists_baseChart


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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Φ : Type) [Field Φ] (y : (Σ k, ι k) → Φ) (Ψ : Type) [Fintype Ψ] (N j : ℕ) (M : FlagModel y Ψ N j) (n : ℕ) (Rb : AnLogRes (mCoordIdeal M.x) ⊤ n) (F : FrameData ι Ψ N M.Ω M.blk) (x₀ : Rb.X), M.GoodAt F (mCoordIdeal (Rb.lift x₀ x₀)) → ∃ (kb : Fin Rb.A.n) (V : Set (Fin n → ℂ)) (bl : (Fin n → ℂ) → (Σ k, baseIdx ι M.blk k) → ℂ), x₀ ∈ (Rb.A.chart kb).source ∧ Rb.A.chart kb x₀ ∈ V ∧ IsBaseChart M Rb F kb V bl := by
  first | exact @GlobalTheory.CompanionTheory.Ar.PB.WMan.BaseLift.exists_baseChart | exact GlobalTheory.CompanionTheory.Ar.PB.WMan.BaseLift.exists_baseChart | (intros; apply GlobalTheory.CompanionTheory.Ar.PB.WMan.BaseLift.exists_baseChart <;> assumption)
end _root_.GlobalTheory.T
