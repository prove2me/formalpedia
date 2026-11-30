-- Prove2me | solution 1 for GlobalTheory.T.potential_extends_across_boundary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:09:13.20685+00:00
-- url     : https://prove2.me/submissions/4a40a73b-489b-46cd-8591-5ea4fdea2321

import Mathlib
import Definitions.hex_a9.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialExtendsAcrossBoundary
import Definitions.hex_56.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ModelDdcForms
import Definitions.hex_ad.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialExtendsAcrossBoundaryStatement
import Theorems.hex_a6.hex_d1.Thm_GlobalTheory_PoincareVolume_maMeasure_compl_lt_top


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
theorem _root_.solution : ∀ {e : ℕ} {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] (A : FinHolAtlas e X) (P : LocPot X) {m : ℕ} (D : Fin m → Set X), IsOpen (⋃ i, D i)ᶜ → IsPotentialOn A (⋃ i, D i)ᶜ P → (∀ x : X, ∃ (ψ : OpenPartialHomeomorph X (Fin e → ℂ)) (σ : Fin m → Option (Fin e)), IsAdaptedPolydisc A D ψ σ ∧ x ∈ ψ.source ∧ ψ x = 0) → (∀ (ψ : OpenPartialHomeomorph X (Fin e → ℂ)) (σ : Fin m → Option (Fin e)), IsAdaptedPolydisc A D ψ σ → ∃ ρ : ℝ, 0 < ρ ∧ ∃ C : ℝ, 0 < C ∧ ∀ z ∈ Metric.ball (0 : Fin e → ℂ) ρ, ψ.symm z ∉ ⋃ i, D i → ∀ w, C⁻¹ * modelAt σ z w ≤ formAt ψ P z w ∧ formAt ψ P z w ≤ C * modelAt σ z w) → maMeasure A (fun _ => P) (⋃ i, D i)ᶜ < ⊤ := by
  first | exact @GlobalTheory.PoincareVolume.maMeasure_compl_lt_top | exact GlobalTheory.PoincareVolume.maMeasure_compl_lt_top | (intros; apply GlobalTheory.PoincareVolume.maMeasure_compl_lt_top <;> assumption)
end _root_.GlobalTheory.T
