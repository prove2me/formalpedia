-- Prove2me | solution 1 for GlobalTheory.cocycle_vanish_stdLat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:37:52.799523+00:00
-- url     : https://prove2.me/submissions/e04f543e-037e-4450-ac75-7082f1a23dc8

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_20.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChSingle
import Definitions.hex_c0.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeCocycleZeroOfGenerators

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.FamilyFourier
open scoped Real ContDiff
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {U : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ} (D : Fl g → Pt E g → ℂ), (∀ l ∈ stdLat g, ∀ l' ∈ stdLat g, ∀ P ∈ cov U g, D (l + l') P = D l (transl τ l' P) + D l' P) → (∀ i : Fin g ⊕ Fin g, ∀ P ∈ cov U g, D (Pi.single i (1 : ℝ)) P = 0) → ∀ l ∈ stdLat g, ∀ P ∈ cov U g, D l P = 0 := by
  intro g E _ _ U τ D hD h0 l hl
  have hcov : ∀ (x : Fl g) (P : Pt E g), P ∈ cov U g → transl τ x P ∈ cov U g := by
    intro x P hP
    simpa [cov, transl] using hP
  have hz : ∀ P ∈ cov U g, D 0 P = 0 := by
    intro P hP
    have h := hD 0 (zero_mem _) 0 (zero_mem _) P hP
    have ht : transl τ 0 P = P := by
      refine Prod.ext rfl ?_
      funext i
      simp [transl, per, Matrix.vecMul, dotProduct]
    rw [add_zero, ht] at h
    linear_combination -h
  have hl' : l ∈ AddSubgroup.closure (Set.range (Pi.basisFun ℝ (Fin g ⊕ Fin g))) := by
    first
      | (rw [← Submodule.span_int_eq_addSubgroupClosure]; exact hl)
      | (rw [← AddSubgroup.toIntSubmodule_closure] at hl; exact hl)
      | (rw [← Submodule.toAddSubgroup_span_int] at hl; exact hl)
      | exact (AddSubgroup.closure_eq_toAddSubgroup_span _).symm ▸ hl
  have key := AddSubgroup.closure_induction
    (p := fun x _ => x ∈ stdLat g ∧ ∀ P ∈ cov U g, D x P = 0)
    (fun x hx => by
      obtain ⟨i, rfl⟩ := hx
      refine ⟨Submodule.subset_span ⟨i, rfl⟩, fun P hP => ?_⟩
      rw [Pi.basisFun_apply]
      exact h0 i P hP)
    ⟨zero_mem _, hz⟩
    (fun x y _ _ hx hy => ⟨add_mem hx.1 hy.1, fun P hP => by
      rw [hD x hx.1 y hy.1 P hP, hx.2 _ (hcov y P hP), hy.2 P hP, add_zero]⟩)
    (fun x _ hx => ⟨neg_mem hx.1, fun P hP => by
      have h := hD x hx.1 (-x) (neg_mem hx.1) P hP
      rw [add_neg_cancel, hz P hP, hx.2 _ (hcov (-x) P hP), zero_add] at h
      exact h.symm⟩)
    hl'
  exact key.2
end GlobalTheory
