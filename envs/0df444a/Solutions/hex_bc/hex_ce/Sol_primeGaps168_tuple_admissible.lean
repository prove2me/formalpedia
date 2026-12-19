-- Prove2me | solution 1 for primeGaps168_tuple_admissible
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T13:51:02.489148+00:00
-- url     : https://prove2.me/submissions/1519cb99-77a7-4c9e-b8d7-9f8bf30f2145

import Mathlib
open Finset

/- The explicit admissibility check from Section 2.1 of Li's paper.
   Use the omitted class itself, rather than its additive inverse. -/
theorem solution (p : ℕ) (hp : p.Prime) :
    ∃ r : ℕ, r < p ∧ ∀ h ∈ ({0,6,10,12,16,22,28,30,36,40,48,52,58,66,70,72,78,82,90,96,
        100,106,112,118,120,126,132,136,138,142,148,150,156,160,162,166,168} : Finset ℕ), h % p ≠ r := by
  let H := ({0,6,10,12,16,22,28,30,36,40,48,52,58,66,70,72,78,82,90,96,
        100,106,112,118,120,126,132,136,138,142,148,150,156,160,162,166,168} : Finset ℕ)
  change ∃ r : ℕ, r < p ∧ ∀ h ∈ H, h % p ≠ r
  by_cases hs : p ≤ 37
  · have check : ∀ q : Fin 38, q.val.Prime →
        ∃ r ∈ range q.val, ∀ h ∈ H, h % q.val ≠ r := by
      unfold H
      decide +kernel
    obtain ⟨r, hr, h⟩ := check ⟨p, by omega⟩ hp
    exact ⟨r,mem_range.mp hr,h⟩
  · have hc : H.card = 37 := by unfold H; decide +kernel
    have ht : (H.image (fun h => h % p)).card < (range p).card :=
      card_image_le.trans_lt (by rw [hc,card_range]; omega)
    obtain ⟨r,hr,ho⟩ := exists_mem_notMem_of_card_lt_card ht
    exact ⟨r,mem_range.mp hr,fun h hh he => ho (mem_image.mpr ⟨h,hh,he⟩)⟩
