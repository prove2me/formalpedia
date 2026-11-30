-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Basis.finrank_ideal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T09:44:38.655602+00:00
-- url     : https://prove2.me/submissions/2334782e-73ca-4fe5-84e2-2cd7804fc124

import Mathlib
import Definitions.hex_b4.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_IdealNormPrincipalInExtension
import Definitions.hex_d3.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrincipalExtensionProjectiveModule

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Basis
namespace GlobalTheory.CompanionTheory.Ar.Basis
theorem _root_.solution {R : Type} [CommRing R] [IsDomain R] (I : Ideal R) (hI : I ≠ ⊥) :
    Module.finrank R I = 1 := by
  have h := Submodule.finrank_quotient_add_finrank I
  have h0 : Module.finrank R (R ⧸ I) = 0 := by
    rw [Module.finrank_eq_zero_iff]
    obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
    intro x
    refine ⟨a, ha0, ?_⟩
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective I x
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    exact I.mul_mem_right y ha
  rw [h0, zero_add, Module.finrank_self] at h
  exact h
end GlobalTheory.CompanionTheory.Ar.Basis
