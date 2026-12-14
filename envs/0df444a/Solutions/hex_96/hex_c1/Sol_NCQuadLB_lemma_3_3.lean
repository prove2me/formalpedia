-- Prove2me | solution 1 for NCQuadLB.lemma_3_3
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T13:06:00.273263+00:00
-- url     : https://prove2.me/submissions/ee05f581-c4b3-472e-8074-6fb176f88a37

import Mathlib
import Definitions.hex_78.hex_47.Def_NCQuadLB_Circuit_B
import Definitions.hex_9c.hex_ef.Def_NCQuadLB_Circuit_Path

open NCQuadLB

theorem solution {F : Type*} [Field F] {n : ℕ} (C : Circuit F (Fin n ⊕ Fin n))
    (v : Fin C.size) :
    C.B v = Set.range (fun π : C.Path v => π.weight) := by
  apply Set.Subset.antisymm
  · induction v using WellFoundedLT.induction with | ind k ih
    intro x hx
    rw [Circuit.B] at hx
    cases h : C.node k <;> rw [h] at hx
    case const | var =>
      change x = 1 at hx
      subst x
      exact ⟨.leaf (by rw [h]; rfl), rfl⟩
    case add a b α β =>
      rcases hx with ha | hb
      · obtain ⟨π, rfl⟩ := ih (C.child a) a.isLt ha
        exact ⟨.addLeft h π, rfl⟩
      · obtain ⟨π, rfl⟩ := ih (C.child b) b.isLt hb
        exact ⟨.addRight h π, rfl⟩
    case mul a b α β =>
      rcases hx with ha | ⟨y, hb, rfl⟩
      · obtain ⟨π, rfl⟩ := ih (C.child a) a.isLt ha
        exact ⟨.mulLeft h π, rfl⟩
      · obtain ⟨π, rfl⟩ := ih (C.child b) b.isLt hb
        exact ⟨.mulRight h π, rfl⟩
  · rintro _ ⟨π, rfl⟩
    induction π with
    | @leaf k h =>
      rw [Circuit.B]
      cases hk : C.node k <;> simp [hk, Node.isLeaf, Circuit.Path.weight] at h ⊢
    | addLeft h π ih =>
      rw [Circuit.B, h]
      exact Or.inl ih
    | addRight h π ih =>
      rw [Circuit.B, h]
      exact Or.inr ih
    | mulLeft h π ih =>
      rw [Circuit.B, h]
      exact Or.inl ih
    | mulRight h π ih =>
      rw [Circuit.B, h]
      exact Or.inr ⟨π.weight, ih, rfl⟩
