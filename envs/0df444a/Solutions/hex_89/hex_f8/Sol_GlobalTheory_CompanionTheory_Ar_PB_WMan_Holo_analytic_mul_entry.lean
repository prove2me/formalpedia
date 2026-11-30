-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.WMan.Holo.analytic_mul_entry
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T09:07:56.504542+00:00
-- url     : https://prove2.me/submissions/855094a7-3bd5-4d6a-b620-dcdc29a61cd2

import Mathlib
import Definitions.hex_35.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsBaseChart
import Definitions.hex_a8.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentChartFirst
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
open GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WMan
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.WMan GlobalTheory.CompanionTheory.Ar.PB.WMan.Holo
variable {e N : ℕ} {s : Set (Fin e → ℂ)}
namespace GlobalTheory.CompanionTheory.Ar.PB.WMan.Holo
theorem _root_.solution (g g' : (Fin e → ℂ) → Matrix (Fin N) (Fin N) ℂ)
    (hg : ∀ a b, AnalyticOnNhd ℂ (fun w => g w a b) s)
    (hg' : ∀ a b, AnalyticOnNhd ℂ (fun w => g' w a b) s) (a b : Fin N) :
    AnalyticOnNhd ℂ (fun w => (g w * g' w) a b) s := by
  simp only [Matrix.mul_apply]
  have H := Finset.analyticOnNhd_sum (𝕜 := ℂ) (s := s) (Finset.univ : Finset (Fin N))
    (f := fun c w => g w a c * g' w c b) (fun c _ => (hg a c).mul (hg' c b))
  convert H using 1
  funext w
  rw [Finset.sum_apply]
end GlobalTheory.CompanionTheory.Ar.PB.WMan.Holo
