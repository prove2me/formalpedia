-- Prove2me | solution 1 for GlobalTheory.finite_setOf_le_one_intCast_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T13:24:43.853571+00:00
-- url     : https://prove2.me/submissions/b69fa4d4-b930-4289-8561-e55331908e68

import Mathlib
import Definitions.hex_19.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClassGroupTorsionPrincipalPower
import Theorems.hex_4c.hex_c2.Thm_GlobalTheory_finite_quot_span_intCast

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open Submodule
namespace GlobalTheory
theorem _root_.solution (A K : Type) [CommRing A] [Module.Finite ℤ A]
    [Field K] [Algebra A K] (M : ℤ) (hM : M ≠ 0) :
    {N : Submodule A K | N ≤ 1 ∧ (M : K) ∈ N}.Finite := by
  haveI := finite_quot_span_intCast A M hM
  let f : Submodule A K → Set (A ⧸ Ideal.span {(M : A)}) := fun N =>
    Ideal.Quotient.mk _ '' (N.comap (Algebra.linearMap A K) : Set A)
  have key : ∀ N₁ N₂ : Submodule A K, (M : K) ∈ N₂ → f N₁ = f N₂ →
      N₁.comap (Algebra.linearMap A K) ≤ N₂.comap (Algebra.linearMap A K) := by
    intro N₁ N₂ h2 hf x hx
    have : Ideal.Quotient.mk (Ideal.span {(M : A)}) x ∈ f N₂ := hf ▸ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hxy⟩ := this
    rw [Ideal.Quotient.eq] at hxy
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hxy
    have hM2 : ((M : A)) ∈ N₂.comap (Algebra.linearMap A K) := by
      simp [h2]
    have : x = y - c * (M : A) := by rw [hc]; ring
    rw [this]
    exact sub_mem hy (Submodule.smul_mem _ c hM2)
  refine Set.Finite.of_finite_image (f := f) (Set.toFinite _) ?_
  intro N₁ h1 N₂ h2 hf
  have e : N₁.comap (Algebra.linearMap A K) = N₂.comap (Algebra.linearMap A K) :=
    le_antisymm (key _ _ h2.2 hf) (key _ _ h1.2 hf.symm)
  rw [← Submodule.map_comap_eq_self (f := Algebra.linearMap A K) (h1.1.trans (Submodule.one_eq_range).le),
    ← Submodule.map_comap_eq_self (f := Algebra.linearMap A K) (h2.1.trans (Submodule.one_eq_range).le), e]
end GlobalTheory
