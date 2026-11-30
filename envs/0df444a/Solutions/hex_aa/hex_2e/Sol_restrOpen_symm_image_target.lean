-- Prove2me | solution 1 for restrOpen_symm_image_target
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T15:30:34.422564+00:00
-- url     : https://prove2.me/submissions/cd9579ce-f8c8-4f1c-9ebb-54322961db59

import Mathlib
import Definitions.hex_76.hex_84.Def_OneMfld_PartialHomeomorphHelpers

set_option autoImplicit true

theorem _root_.solution {X : Type*} {Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  (φ : OpenPartialHomeomorph X Y) {t : Set Y} (ht : t ⊆ φ.target) :
  φ.target ∩ ↑φ.symm ⁻¹' (↑φ.symm '' t) = t := by
  ext z
  apply Iff.intro
  · intro hz
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_image] at hz
    rcases hz with ⟨hz1, ⟨z', hz2, hz3⟩⟩
    have inj : Set.InjOn φ.symm φ.target := OpenPartialHomeomorph.injOn φ.symm
    have : z' = z := inj (ht hz2) hz1 hz3
    rw [←this]
    exact hz2
  · intro hz
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_image]
    exact ⟨ht hz, z, hz, rfl⟩
