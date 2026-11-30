-- Prove2me | solution 1 for GlobalTheory.trace_eq_sum_eigenspaces
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T13:36:30.813239+00:00
-- url     : https://prove2.me/submissions/40198479-0004-4c84-ba92-58f4a264c042

import Mathlib
import Definitions.hex_84.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SandwichMaps
import Definitions.hex_81.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceEqSumEigenMultiplicities

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ (C : Type) [Field C] (O : Type) [CommRing O] [Algebra O C] (Λ : Type) [CommRing Λ] (h : ℕ) (ρ : Λ → Matrix (Fin h) (Fin h) O), iSupIndep (fun σ : Λ →+* O => eig C ρ σ) → (⨆ σ : Λ →+* O, eig C ρ σ) = ⊤ → {σ : Λ →+* O | eig C ρ σ ≠ ⊥}.Finite ∧ ∀ S : Finset (Λ →+* O), (∀ σ, eig C ρ σ ≠ ⊥ → σ ∈ S) → ∀ a : Λ, algebraMap O C (ρ a).trace = ∑ σ ∈ S, (Module.finrank C (eig C ρ σ) : C) * algebraMap O C (σ a) := by
  classical
  intro C _ O _ _ Λ _ h ρ hind htop
  have hfin : {σ : Λ →+* O | eig C ρ σ ≠ ⊥}.Finite :=
    WellFoundedGT.finite_ne_bot_of_iSupIndep hind
  refine ⟨hfin, fun S hS a => ?_⟩
  set f : (Fin h → C) →ₗ[C] (Fin h → C) := Matrix.toLin' ((ρ a).map (algebraMap O C)) with hf
  have hact : ∀ (σ : Λ →+* O) (x : Fin h → C), x ∈ eig C ρ σ → f x = algebraMap O C (σ a) • x := by
    intro σ x hx
    have h1 := (Submodule.mem_iInf _).1 hx a
    exact Module.End.mem_eigenspace_iff.1 h1
  have hmaps : ∀ σ : Λ →+* O, Set.MapsTo f (eig C ρ σ) (eig C ρ σ) := by
    intro σ x hx
    have hx' : x ∈ eig C ρ σ := hx
    show f x ∈ eig C ρ σ
    rw [hact σ x hx']
    exact Submodule.smul_mem _ _ hx'
  have hint : DirectSum.IsInternal (fun σ : Λ →+* O => eig C ρ σ) :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hind htop
  have htr := LinearMap.trace_eq_sum_trace_restrict' hint hfin hmaps
  have hrestrict : ∀ σ : Λ →+* O, LinearMap.trace C (eig C ρ σ) (f.restrict (hmaps σ))
      = (Module.finrank C (eig C ρ σ) : C) * algebraMap O C (σ a) := by
    intro σ
    have : f.restrict (hmaps σ) = algebraMap O C (σ a) • LinearMap.id := by
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      show f x.1 = algebraMap O C (σ a) • x.1
      exact hact σ x.1 x.2
    rw [this, map_smul, LinearMap.trace_id, smul_eq_mul, mul_comm]
  have hleft : algebraMap O C (ρ a).trace = LinearMap.trace C (Fin h → C) f := by
    rw [hf, Matrix.trace_toLin'_eq, Matrix.trace, Matrix.trace, map_sum]
    rfl
  rw [hleft, htr]
  simp only [hrestrict]
  refine Finset.sum_subset (fun σ hσ => hS σ (by simpa using hσ)) ?_
  intro σ _ hσ
  have hbot : eig C ρ σ = ⊥ := by
    by_contra hne
    exact hσ (by simpa using hne)
  rw [hbot]
  simp
end GlobalTheory
