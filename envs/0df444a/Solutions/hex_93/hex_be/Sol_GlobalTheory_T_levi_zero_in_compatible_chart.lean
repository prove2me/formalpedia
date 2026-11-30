-- Prove2me | solution 1 for GlobalTheory.T.levi_zero_in_compatible_chart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:18:13.03194+00:00
-- url     : https://prove2.me/submissions/353cb706-5b74-41fb-9b85-6b06a2c43699

import Mathlib
import Definitions.hex_1e.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LeviZeroInCompatibleChart
import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_23.hex_58.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LeviZeroInCompatibleChartStatement
import Theorems.hex_43.hex_eb.Thm_GlobalTheory_CompanionTheory_LeviChart_levi_eq_zero_of_compatChart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P Filter Topology
open scoped ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (e : ℕ) (X : Type) [TopologicalSpace X] (A : FinHolAtlas e X) (ψ : OpenPartialHomeomorph X (Fin e → ℂ)) (U : Set X) (g : X → ℝ), IsCompatChart A ψ → IsOpen U → A.SmoothOn U g → (∀ j, ∀ y ∈ (A.chart j).target ∩ (A.chart j).symm ⁻¹' U, ∀ w, levi (g ∘ (A.chart j).symm) y w = 0) → ∀ z ∈ ψ.target, ψ.symm z ∈ U → ∀ w, levi (g ∘ ψ.symm) z w = 0 := by
  first | exact @GlobalTheory.CompanionTheory.LeviChart.levi_eq_zero_of_compatChart | exact GlobalTheory.CompanionTheory.LeviChart.levi_eq_zero_of_compatChart | (intros; apply GlobalTheory.CompanionTheory.LeviChart.levi_eq_zero_of_compatChart <;> assumption)
end _root_.GlobalTheory.T
