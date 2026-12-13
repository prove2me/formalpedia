-- Prove2me | solution 1 for Dewan2026Eventown.eventown_sharp
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-13T15:10:44.994489+00:00
-- url     : https://prove2.me/submissions/49b3fe91-8cb1-4ecc-99e7-0d08bbe4b1ce

import Definitions.hex_d2.hex_b8.Def_Dewan2026Eventown_Defs
import Mathlib
open Dewan2026Eventown

open Finset

theorem solution (n : ℕ) : ∃ F : Finset (Finset (Fin n)), IsEventown F ∧ F.card = 2 ^ (n / 2) := by
  classical
  have hmem : ∀ (K : Finset (Fin (n / 2))) (x : Fin n), x ∈ pairUnion n K ↔ ∃ i ∈ K, x.val / 2 = i.val := by
    intro K x; simp [pairUnion]
  have hinter : ∀ I J : Finset (Fin (n / 2)), pairUnion n I ∩ pairUnion n J = pairUnion n (I ∩ J) := by
    intro I J; ext x
    rw [Finset.mem_inter, hmem, hmem, hmem]
    constructor
    · rintro ⟨⟨i, hi, h1⟩, ⟨j, hj, h2⟩⟩
      have : i = j := Fin.ext (by omega)
      subst this; exact ⟨i, Finset.mem_inter.mpr ⟨hi, hj⟩, h1⟩
    · rintro ⟨i, hi, h1⟩
      exact ⟨⟨i, (Finset.mem_inter.mp hi).1, h1⟩, ⟨i, (Finset.mem_inter.mp hi).2, h1⟩⟩
  have hcard : ∀ K : Finset (Fin (n / 2)), (pairUnion n K).card = 2 * K.card := by
    intro K
    have he : pairUnion n K = (K ×ˢ (Finset.univ : Finset (Fin 2))).image
        (fun p => (⟨2 * p.1.val + p.2.val, by have := p.1.isLt; have := p.2.isLt; omega⟩ : Fin n)) := by
      ext x
      rw [hmem, Finset.mem_image]
      constructor
      · rintro ⟨i, hi, h1⟩
        refine ⟨(i, ⟨x.val % 2, by omega⟩), Finset.mem_product.mpr ⟨hi, Finset.mem_univ _⟩, ?_⟩
        apply Fin.ext; simp only; omega
      · rintro ⟨⟨i, b⟩, hp, rfl⟩
        refine ⟨i, (Finset.mem_product.mp hp).1, ?_⟩
        simp only; have := b.isLt; omega
    rw [he, Finset.card_image_of_injective, Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]
    rintro ⟨i, b⟩ ⟨i', b'⟩ h
    have h' := congrArg Fin.val h
    simp only at h'
    have := b.isLt; have := b'.isLt
    have e1 : i = i' := Fin.ext (by omega)
    have e2 : b = b' := Fin.ext (by omega)
    rw [e1, e2]
  have hinj : Function.Injective (pairUnion n) := by
    have sub : ∀ I J : Finset (Fin (n / 2)), pairUnion n I = pairUnion n J → I ⊆ J := by
      intro I J h i hi
      have hx : (⟨2 * i.val, by have := i.isLt; omega⟩ : Fin n) ∈ pairUnion n I :=
        (hmem I _).mpr ⟨i, hi, by simp⟩
      rw [h, hmem] at hx
      obtain ⟨j, hj, h1⟩ := hx
      have : i = j := Fin.ext (by simp at h1; omega)
      rw [this]; exact hj
    intro I J h
    exact Finset.Subset.antisymm (sub I J h) (sub J I h.symm)
  refine ⟨pairFamily n, ?_, ?_⟩
  · intro A hA B hB
    simp only [pairFamily, Finset.mem_image] at hA hB
    obtain ⟨I, _, rfl⟩ := hA
    obtain ⟨J, _, rfl⟩ := hB
    rw [hinter, hcard]
    exact even_two_mul _
  · rw [pairFamily, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_finset, Fintype.card_fin]


