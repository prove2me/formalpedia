-- Prove2me | solution 1 for GlobalTheory.T.section_norm_local_formula
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T02:20:50.954489+00:00
-- url     : https://prove2.me/submissions/d62e4192-c56e-4e0f-8475-339682649849

import Mathlib
import Definitions.hex_80.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionNormLocalFormula
import Mathlib
import Definitions.hex_56.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ModelDdcForms
import Definitions.hex_f4.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionNormLocalFormulaStatement
import Theorems.hex_7f.hex_6d.Thm_GlobalTheory_boundary_chart_facts


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms MeasureTheory Filter Topology
open scoped ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {e : ℕ} {X : Type} [TopologicalSpace X] (A : FinHolAtlas e X) {m : ℕ} (L : Fin m → LocPot X) (s : Fin m → X → X → ℂ) (D : Fin m → Set X), IsBoundary A L s D → ∀ (i : Fin m) (ψ : OpenPartialHomeomorph X (Fin e → ℂ)), IsCompatChart A ψ → ∀ z ∈ ψ.target, ψ.symm z ∉ D i → AnalyticAt ℂ (s i (ψ.symm z) ∘ ψ.symm) z ∧ s i (ψ.symm z) (ψ.symm z) ≠ 0 ∧ (fun y => normSec (L i) (s i) (ψ.symm y) ^ 2) =ᶠ[nhds z] (fun y => ‖(s i (ψ.symm z) ∘ ψ.symm) y‖ ^ 2 * Real.exp (-2 * ((L i).φ (ψ.symm z) ∘ ψ.symm) y)) := by
  first | exact @GlobalTheory.boundary_chart_facts | exact GlobalTheory.boundary_chart_facts | (intros; apply GlobalTheory.boundary_chart_facts <;> assumption)
end _root_.GlobalTheory.T
