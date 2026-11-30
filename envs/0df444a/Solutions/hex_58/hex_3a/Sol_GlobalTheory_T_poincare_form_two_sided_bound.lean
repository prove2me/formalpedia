-- Prove2me | solution 1 for GlobalTheory.T.poincare_form_two_sided_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T02:20:39.728083+00:00
-- url     : https://prove2.me/submissions/4e45e405-7316-47d7-b140-038a3ac9089a

import Mathlib
import Definitions.hex_d9.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PoincareFormTwoSidedBound
import Definitions.hex_56.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ModelDdcForms
import Definitions.hex_9d.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PoincareFormTwoSidedBoundStatement
import Theorems.hex_48.hex_04.Thm_GlobalTheory_PoincareGrowth_growthBounds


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
theorem _root_.solution : ∀ {e : ℕ} {X : Type} [TopologicalSpace X] (A : FinHolAtlas e X) (K : LocPot X) {m : ℕ} (L : Fin m → LocPot X) (s : Fin m → X → X → ℂ) (D : Fin m → Set X) (Kc C7 c : ℝ), IsPotential A K → IsBoundary A L s D → IsOpen (⋃ i, D i)ᶜ → ScalarBounds L s D → 0 < Kc → (∀ (i : Fin m) (ψ : OpenPartialHomeomorph X (Fin e → ℂ)), IsCompatChart A ψ → ∀ z ∈ ψ.target, ψ.symm z ∉ ⋃ j, D j → ∀ w, |ddcAt ψ (rComp L s i) z w| ≤ Kc * formAt ψ K z w) → (∀ ψ : OpenPartialHomeomorph X (Fin e → ℂ), IsCompatChart A ψ → ∀ z ∈ ψ.target, ∀ w, 0 ≤ formAt ψ K z w) → 0 < C7 → (∀ (i : Fin m) (ψ : OpenPartialHomeomorph X (Fin e → ℂ)), IsCompatChart A ψ → ∀ z ∈ ψ.target, ψ.symm z ∉ ⋃ j, D j → ∀ w, gradSqAt ψ (rComp L s i) z w ≤ C7 * Real.exp (rComp L s i (ψ.symm z)) * formAt ψ K z w) → 0 < c → TwoSided A K L s D c → ∃ C : ℝ, 0 < C ∧ GrowthBounds A K L s D c C := by
  first | exact @GlobalTheory.PoincareGrowth.growthBounds | exact GlobalTheory.PoincareGrowth.growthBounds | (intros; apply GlobalTheory.PoincareGrowth.growthBounds <;> assumption)
end _root_.GlobalTheory.T
