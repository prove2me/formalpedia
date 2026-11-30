-- Prove2me | solution 1 for GlobalTheory.T.gradient_boundary_potential_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:01:59.943818+00:00
-- url     : https://prove2.me/submissions/cb94126d-76d3-43e3-be93-3c014bd23617

import Mathlib
import Definitions.hex_af.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradientBoundaryPotentialBound
import Definitions.hex_56.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ModelDdcForms
import Definitions.hex_a1.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradientBoundaryPotentialBoundStatement
import Theorems.hex_3d.hex_07.Thm_GlobalTheory_PoincareGrad_gradSq_le_exp_mul_form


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
theorem _root_.solution : ∀ {e : ℕ} {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] (A : FinHolAtlas e X) (K : LocPot X) {m : ℕ} (L : Fin m → LocPot X) (s : Fin m → X → X → ℂ) (D : Fin m → Set X), IsPotential A K → IsPosPot A K → IsBoundary A L s D → ∃ C : ℝ, 0 < C ∧ ∀ (i : Fin m) (ψ : OpenPartialHomeomorph X (Fin e → ℂ)), IsCompatChart A ψ → ∀ z ∈ ψ.target, ψ.symm z ∉ D i → ∀ w, gradSqAt ψ (rComp L s i) z w ≤ C * Real.exp (rComp L s i (ψ.symm z)) * formAt ψ K z w := by
  first | exact @GlobalTheory.PoincareGrad.gradSq_le_exp_mul_form | exact GlobalTheory.PoincareGrad.gradSq_le_exp_mul_form | (intros; apply GlobalTheory.PoincareGrad.gradSq_le_exp_mul_form <;> assumption)
end _root_.GlobalTheory.T
