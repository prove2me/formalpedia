-- Prove2me | solution 2 for HSElemKernel.phiF_width
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:19:59.441634+00:00
-- url     : https://prove2.me/submissions/4e55ab2f-9270-4e6f-9368-940365d82e49

import Mathlib
import Definitions.hex_34.hex_f3.Def_HSElemKernel_IsDHS
import Definitions.hex_e4.hex_2d.Def_HSElemKernel_phiF

open HSElemKernel

theorem solution (d : ℕ) (hd : 3 ≤ d) (E : CardEncoder) (CE : ℕ) (hE : E.Spec CE)
    (I : HSInstance) (hI : IsDHS d I) (X : Finset (Fin I.n)) (F : TwoLevelHash (Fin I.n))
    {ℓ : ℕ} (γ : Fin I.n → Fin ℓ → Bool) :
    ∀ cl ∈ phiF E I.S I.k X F γ, cl.length ≤ d := by
  intro cl hcl
  have hiff : ∀ {V : Type} (p w : V) (l : V × Bool), ∀ cl ∈ iffNotOrClauses p w l,
      cl.length ≤ 3 := by
    intro V p w l cl hcl
    simp only [iffNotOrClauses, List.mem_cons, List.not_mem_nil, or_false] at hcl
    rcases hcl with rfl | rfl | rfl <;> simp
  unfold phiF at hcl
  simp only [List.mem_append] at hcl
  rcases hcl with (((h5 | h6) | h7) | h8) | hh
  · obtain ⟨c, -, h⟩ := List.mem_flatMap.mp h5
    obtain ⟨cl', hcl', rfl⟩ := List.mem_map.mp h
    rw [List.length_map]
    exact ((hE _ _ _).2.2.2 cl' hcl').trans hd
  · obtain ⟨cl', hcl', rfl⟩ := List.mem_map.mp h6
    rw [List.length_map]
    exact ((hE _ _ _).2.2.2 cl' hcl').trans hd
  · obtain ⟨c, -, h⟩ := List.mem_flatMap.mp h7
    obtain ⟨r, -, h⟩ := List.mem_flatMap.mp h
    obtain ⟨j, -, h⟩ := List.mem_flatMap.mp h
    exact (hiff _ _ _ cl h).trans hd
  · obtain ⟨c, -, h⟩ := List.mem_flatMap.mp h8
    obtain ⟨r, -, h⟩ := List.mem_flatMap.mp h
    obtain ⟨j, -, h⟩ := List.mem_flatMap.mp h
    obtain ⟨β, -, h⟩ := List.mem_flatMap.mp h
    obtain ⟨b, -, h⟩ := List.mem_flatMap.mp h
    exact (hiff _ _ _ cl h).trans hd
  · obtain ⟨A, hA, h⟩ := List.mem_flatMap.mp hh
    obtain ⟨ρ, -, h⟩ := List.mem_flatMap.mp h
    obtain ⟨sec, hsec, rfl⟩ := List.mem_map.mp h
    have hlen := (List.mem_sections.mp hsec).length_eq
    rw [Finset.mem_toList] at hA
    rw [List.length_append, hlen]
    simp only [List.length_map, Finset.length_toList, Finset.card_attach]
    have := Finset.card_inter_add_card_sdiff A X
    have := hI A hA
    omega
