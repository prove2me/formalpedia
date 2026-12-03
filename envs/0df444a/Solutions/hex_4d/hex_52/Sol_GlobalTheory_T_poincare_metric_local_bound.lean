-- Prove2me | solution 1 for GlobalTheory.T.poincare_metric_local_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T08:08:43.259994+00:00
-- url     : https://prove2.me/submissions/64b636ef-f732-4c71-8225-e5c102ac78ac

import Mathlib
import Definitions.hex_e9.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PoincareMetricLocalBound
import Definitions.hex_56.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ModelDdcForms
import Definitions.hex_d9.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PoincareMetricLocalBoundStatement
import Theorems.hex_8c.hex_a5.Thm_GlobalTheory_poincarePot_comparable_modelAt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms MeasureTheory
open scoped ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {e : ℕ} {X : Type} [TopologicalSpace X] (A : FinHolAtlas e X) (K : LocPot X) {m : ℕ} (L : Fin m → LocPot X) (s : Fin m → X → X → ℂ) (D : Fin m → Set X) (ψ : OpenPartialHomeomorph X (Fin e → ℂ)) (σ : Fin m → Option (Fin e)), IsPotential A K → IsPosPot A K → IsBoundary A L s D → IsAdaptedPolydisc A D ψ σ → ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 / 2 ∧ ∀ c : ℝ, 0 < c → TwoSided A K L s D c → ∃ C : ℝ, 0 < C ∧ ∀ z ∈ Metric.ball (0 : Fin e → ℂ) ρ, ψ.symm z ∉ ⋃ i, D i → ∀ w, C⁻¹ * modelAt σ z w ≤ formAt ψ (poincarePot K L s c) z w ∧ formAt ψ (poincarePot K L s c) z w ≤ C * modelAt σ z w := by
  first | exact @GlobalTheory.poincarePot_comparable_modelAt | exact GlobalTheory.poincarePot_comparable_modelAt | (intros; apply GlobalTheory.poincarePot_comparable_modelAt <;> assumption)
end _root_.GlobalTheory.T
