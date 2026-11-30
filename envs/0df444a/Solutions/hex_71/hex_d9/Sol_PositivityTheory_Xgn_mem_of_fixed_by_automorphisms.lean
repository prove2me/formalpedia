-- Prove2me | solution 1 for PositivityTheory.Xgn.mem_of_fixed_by_automorphisms
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T02:29:31.150871+00:00
-- url     : https://prove2.me/submissions/71f0a158-edd1-422d-ae72-c48834817580

import Mathlib
import Mathlib
import Definitions.hex_11.hex_dd.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_MemOfFixedByAutomorphisms
import Theorems.hex_31.hex_9c.Thm_PositivityTheory_Xgn_FixedFieldAutomorphism_exists_aut

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
namespace PositivityTheory.Xgn
theorem _root_.solution : ∀ (F : IntermediateField ℚ ℂ) (c : ℂ), FiniteDimensional ℚ F → (∀ g : ℂ ≃+* ℂ, (∀ a ∈ F, g a = a) → g c = c) → c ∈ F := by
  intro F c hF h
  have hFc : Cardinal.mk F ≤ Cardinal.aleph0 := by
    have := Algebra.IsAlgebraic.cardinalMk_le_max ℚ F
    simpa using this
  by_cases hc : IsAlgebraic F c
  · have hint : IsIntegral F c := hc.isIntegral
    haveI : FiniteDimensional F (IntermediateField.adjoin F {c}) :=
      IntermediateField.adjoin.finiteDimensional hint
    have hE : Cardinal.mk (IntermediateField.adjoin F {c}) ≤ Cardinal.aleph0 := by
      refine (Algebra.IsAlgebraic.cardinalMk_le_max F _).trans (max_le hFc le_rfl)
    have key : ∀ φ : IntermediateField.adjoin F {c} →ₐ[F] ℂ,
        φ = (IntermediateField.adjoin F {c}).val := by
      intro φ
      obtain ⟨g, hg⟩ := PositivityTheory.Xgn.FixedFieldAutomorphism.exists_aut hE
        (IntermediateField.adjoin F {c}).val.toRingHom φ.toRingHom
        (RingHom.injective _) (RingHom.injective _)
      have h1 : g c = c := h g fun a ha => by
        have := hg (algebraMap F _ ⟨a, ha⟩)
        simpa using this
      have h2 := hg (IntermediateField.AdjoinSimple.gen F c)
      refine (IntermediateField.adjoin.powerBasis hint).algHom_ext ?_
      rw [IntermediateField.adjoin.powerBasis_gen]
      exact h2.symm.trans h1
    have hcard := AlgHom.card F (IntermediateField.adjoin F {c}) ℂ
    have h1 : Module.finrank F (IntermediateField.adjoin F {c}) = 1 := by
      rw [← hcard, Fintype.card_eq_one_iff]
      exact ⟨_, key⟩
    have h2 : c ∈ (⊥ : IntermediateField F ℂ) :=
      IntermediateField.finrank_adjoin_simple_eq_one_iff.1 h1
    obtain ⟨a, rfl⟩ := IntermediateField.mem_bot.1 h2
    exact a.2
  · exfalso
    have hc' : ¬ IsAlgebraic F (c + 1) := fun h' => hc (by
      have := h'.isIntegral.sub (isIntegral_one (R := F))
      simpa using this.isAlgebraic)
    have hP : Cardinal.mk (Polynomial F) ≤ Cardinal.aleph0 :=
      Polynomial.cardinalMk_le_max.trans (max_le hFc le_rfl)
    obtain ⟨g, hg⟩ := PositivityTheory.Xgn.FixedFieldAutomorphism.exists_aut hP
      (Polynomial.aeval (R := F) c).toRingHom (Polynomial.aeval (R := F) (c + 1)).toRingHom
      (transcendental_iff_injective.1 hc) (transcendental_iff_injective.1 hc')
    have h1 : g c = c := h g fun a ha => by
      have := hg (Polynomial.C ⟨a, ha⟩)
      simpa using this
    have h2 := hg Polynomial.X
    simp [h1] at h2
end PositivityTheory.Xgn
