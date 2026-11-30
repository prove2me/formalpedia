-- Prove2me | solution 2 for IsCompactSystem.prod
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-28T14:32:19.264797+00:00
-- url     : https://prove2.me/submissions/268fd133-5f8d-4d0d-a212-0995c12ca063

import Mathlib

open Set
open IsCompactSystem
variable {α : Type*} {S : Set (Set α)}

theorem solution {β : Type*} {T : Set (Set β)}
    (hS : IsCompactSystem S) (hT : IsCompactSystem T) :
    IsCompactSystem (image2 (· ×ˢ ·) S T) := by
  intro C hC hInter
  simp only [mem_image2] at hC
  choose a ha b hb hCab using hC
  have hdis : ∀ n, dissipate C n = dissipate a n ×ˢ dissipate b n := by
    intro n
    ext p
    simp only [dissipate, mem_iInter, mem_prod, ← hCab]
    constructor
    · intro h
      exact ⟨fun i hi => (h i hi).1, fun i hi => (h i hi).2⟩
    · rintro ⟨h1, h2⟩ i hi
      exact ⟨h1 i hi, h2 i hi⟩
  have hInter' : ⋂ i, a i ×ˢ b i = ∅ := by
    rw [← hInter]
    exact iInter_congr (fun i => hCab i)
  have hkey : (⋂ i, a i ×ˢ b i) = (⋂ i, a i) ×ˢ (⋂ i, b i) := by
    ext p
    simp only [mem_iInter, mem_prod]
    exact ⟨fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩,
           fun h i => ⟨h.1 i, h.2 i⟩⟩
  rw [hkey] at hInter'
  rcases prod_eq_empty_iff.mp hInter' with hA | hB
  · obtain ⟨n, hn⟩ := hS a ha hA
    exact ⟨n, by rw [hdis n, hn, empty_prod]⟩
  · obtain ⟨n, hn⟩ := hT b hb hB
    exact ⟨n, by rw [hdis n, hn, prod_empty]⟩

