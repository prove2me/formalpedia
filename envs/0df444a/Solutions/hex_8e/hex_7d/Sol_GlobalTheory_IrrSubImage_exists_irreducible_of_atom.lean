-- Prove2me | solution 1 for GlobalTheory.IrrSubImage.exists_irreducible_of_atom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:29:35.697329+00:00
-- url     : https://prove2.me/submissions/6aed5d0e-65b1-4cb1-9232-07ef35f7f90e

import Mathlib
import Definitions.hex_84.hex_06.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsUnitarisableOfCharIff
import Definitions.hex_03.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubquotientSemisimpleRestriction
import Theorems.hex_45.hex_92.Thm_GlobalTheory_IrrSubImage_isIrreducible_of_minimal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL
open GlobalTheory GlobalTheory.IrrSubImage
variable {k H V Y Q : Type} [Field k] [Group H] [AddCommGroup V] [Module k V] [AddCommGroup Y]
  [Module k Y] [AddCommGroup Q] [Module k Q]
namespace GlobalTheory.IrrSubImage
theorem _root_.solution {ρ : Representation k H V} {η : Representation k H Y}
    {τ : Representation k H Q} (F : ρ.IntertwiningMap η) (q : ρ.IntertwiningMap τ)
    (hker : ∀ x, q x = 0 → F x = 0) (A : Subrepresentation τ) (hA : IsAtom A)
    (x₀ : V) (hx₀ : q x₀ ∈ A.toSubmodule) (hF : F x₀ ≠ 0) :
    ∃ R : Subrepresentation η, R.toRepresentation.IsIrreducible ∧
      R.toSubmodule ≤ LinearMap.range F.toLinearMap := by
  let T : Submodule k V := A.toSubmodule.comap q.toLinearMap
  have hT : ∀ g, ∀ x ∈ T, ρ g x ∈ T := fun g x hx => by
    show q (ρ g x) ∈ A.toSubmodule
    rw [q.isIntertwining]
    exact A.apply_mem_toSubmodule g hx
  let R : Subrepresentation η := ⟨T.map F.toLinearMap, by
    rintro g _ ⟨x, hx, rfl⟩
    exact ⟨ρ g x, hT g x hx, F.isIntertwining _ _ g x⟩⟩
  refine ⟨R, isIrreducible_of_minimal R ?_ ?_, ?_⟩
  · intro h0
    have : F x₀ ∈ R.toSubmodule := ⟨x₀, hx₀, rfl⟩
    rw [h0] at this
    exact hF ((Submodule.mem_bot k).1 this)
  · intro U hUR

    let T' : Subrepresentation τ := ⟨(T ⊓ U.toSubmodule.comap F.toLinearMap).map q.toLinearMap, by
      rintro g _ ⟨x, ⟨hxT, hxU⟩, rfl⟩
      refine ⟨ρ g x, ⟨hT g x hxT, ?_⟩, q.isIntertwining _ _ g x⟩
      show F (ρ g x) ∈ U.toSubmodule
      rw [F.isIntertwining]
      exact U.apply_mem_toSubmodule g hxU⟩
    have hT'A : T' ≤ A := by
      rintro _ ⟨x, ⟨hxT, -⟩, rfl⟩
      exact hxT
    rcases hA.le_iff.1 hT'A with h0 | h0
    · left
      rw [eq_bot_iff]
      intro y hy
      obtain ⟨x, hxT, rfl⟩ := hUR hy
      have hq : q x = 0 := by
        have : q x ∈ T'.toSubmodule := ⟨x, ⟨hxT, hy⟩, rfl⟩
        rw [h0] at this
        exact (Submodule.mem_bot k).1 this
      exact (Submodule.mem_bot k).2 (hker x hq)
    · right
      rintro _ ⟨x, hxT, rfl⟩
      have : q x ∈ T'.toSubmodule := by rw [h0]; exact hxT
      obtain ⟨t, ⟨htT, htU⟩, hqt⟩ := this
      have hd : F (x - t) = 0 := hker _ (by
        rw [map_sub]; exact sub_eq_zero.2 (by exact hqt.symm))
      rw [map_sub, sub_eq_zero] at hd
      show F x ∈ U.toSubmodule
      rw [hd]; exact htU
  · rintro _ ⟨x, -, rfl⟩
    exact ⟨x, rfl⟩
end GlobalTheory.IrrSubImage
