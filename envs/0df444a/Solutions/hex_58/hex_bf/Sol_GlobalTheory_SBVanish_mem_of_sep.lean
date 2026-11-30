-- Prove2me | solution 1 for GlobalTheory.SBVanish.mem_of_sep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:38:53.924229+00:00
-- url     : https://prove2.me/submissions/6387d77c-9095-46c4-afe1-03254f6fa96d

import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_0d.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SchwartzBruhatMatrixTranslationModulationIrreduc
import Definitions.hex_f9.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzSupportVanishingIdeal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel
open scoped Matrix Topology
open GlobalTheory GlobalTheory.SBVanish
namespace GlobalTheory.SBVanish
theorem _root_.solution {G β : Type} [AddCommGroup G] (e : β → G → ℂ) (B : Set β)
    (he : ∀ b t u, e b (t + u) = e b t * e b u) (S W : Submodule ℂ (G → ℂ))
    (hS : ∀ f ∈ S, ∀ b, (fun t => e b t * f t) ∈ S)
    (hW : ∀ f ∈ S, ∀ b ∈ B, (fun t => e b t * f t) - f ∈ W) (K : AddSubgroup G) (P : Finset G) :
    (∀ p ∈ P, ∃ b ∈ B, (∀ u ∈ K, e b u = 1) ∧ e b p ≠ 1) →
    ∀ f ∈ S, (∀ t, f t ≠ 0 → ∃ p ∈ P, ∃ u ∈ K, t = p + u) → f ∈ W := by
  classical
  induction P using Finset.induction_on with
  | empty =>
    intro _ f _ h3
    convert W.zero_mem using 1
    funext t
    by_contra ht
    simpa using h3 t ht
  | insert s P _ ih =>
    intro hsep f hf h3
    obtain ⟨b, hbB, hb1, hne⟩ := hsep s (Finset.mem_insert_self _ _)
    have hne' : e b s - 1 ≠ 0 := sub_ne_zero.2 hne
    have h1 : (e b s • f - fun t => e b t * f t) ∈ W := by
      refine ih (fun p hp => hsep p (Finset.mem_insert_of_mem hp)) _
        (sub_mem (S.smul_mem _ hf) (hS f hf b)) fun t ht => ?_
      have hft : f t ≠ 0 := fun h => ht (by simp [h])
      obtain ⟨p, hp, u, hu, rfl⟩ := h3 t hft
      rcases Finset.mem_insert.1 hp with rfl | hp
      · exact absurd (by simp [he, hb1 u hu]) ht
      · exact ⟨p, hp, u, hu, rfl⟩
    have h2 := W.smul_mem (e b s - 1)⁻¹ (add_mem h1 (hW f hf b hbB))
    convert h2 using 1
    funext t
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
    field_simp
    ring
end GlobalTheory.SBVanish
