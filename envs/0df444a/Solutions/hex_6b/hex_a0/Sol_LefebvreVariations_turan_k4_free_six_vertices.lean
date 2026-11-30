-- Prove2me | solution 1 for LefebvreVariations.turan_k4_free_six_vertices
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-28T16:40:57.406652+00:00
-- url     : https://prove2.me/submissions/f51cb5a8-e481-4e57-b81a-4c22dfe70e0b

import Mathlib


/-- Every point `x` misses at least three triples of the complement family `C`. -/
lemma turan6_local (H : Finset (Finset (Fin 6)))
    (hK4 : ¬∃ S : Finset (Fin 6), S.card = 4 ∧ S.powersetCard 3 ⊆ H) (x : Fin 6) :
    3 ≤ (((Finset.univ.powersetCard 3) \ H).filter (fun t => x ∉ t)).card := by
  set D := ((Finset.univ.powersetCard 3) \ H).filter (fun t => x ∉ t) with hD
  have hcov : Finset.univ.erase x ⊆ D.biUnion (fun t => tᶜ.erase x) := by
    intro y hy
    have hyx : y ≠ x := Finset.ne_of_mem_erase hy
    have hS : (({x, y} : Finset (Fin 6))ᶜ).card = 4 := by
      rw [Finset.card_compl, Finset.card_pair hyx.symm]; rfl
    have : ¬ (({x, y} : Finset (Fin 6))ᶜ).powersetCard 3 ⊆ H := fun h => hK4 ⟨_, hS, h⟩
    obtain ⟨t, ht, htH⟩ := Finset.not_subset.mp this
    rw [Finset.mem_powersetCard] at ht
    have hxt : x ∉ t := fun h => by simpa using ht.1 h
    have hyt : y ∉ t := fun h => by simpa using ht.1 h
    rw [Finset.mem_biUnion]
    refine ⟨t, ?_, ?_⟩
    · simp [hD, ht.2, htH, hxt]
    · simp [hyx, hyt]
  have hcard := (Finset.card_le_card hcov).trans Finset.card_biUnion_le
  have h2 : ∀ t ∈ D, (tᶜ.erase x).card = 2 := by
    intro t ht
    simp only [hD, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_powersetCard] at ht
    rw [Finset.card_erase_of_mem (by simpa using ht.2), Finset.card_compl, ht.1.1.2]; rfl
  rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem
    (Finset.mem_univ x)] at hcard
  simp at hcard
  omega

theorem solution (H : Finset (Finset (Fin 6)))
    (h3 : ∀ e ∈ H, e.card = 3)
    (hK4 : ¬∃ S : Finset (Fin 6), S.card = 4 ∧ S.powersetCard 3 ⊆ H) :
    H.card ≤ 14 := by
  set C := (Finset.univ.powersetCard 3) \ H with hC
  have h63 : Nat.choose 6 3 = 20 := rfl
  have hsub : H ⊆ Finset.univ.powersetCard 3 := by
    intro e he; simp [h3 e he]
  have hCcard : C.card = 20 - H.card := by
    rw [hC, Finset.card_sdiff_of_subset hsub, Finset.card_powersetCard]; simp [h63]
  have hHle : H.card ≤ 20 := by
    have := Finset.card_le_card hsub; rw [Finset.card_powersetCard] at this; simpa [h63] using this
  have hsum : ∑ x : Fin 6, (C.filter (fun t => x ∉ t)).card = 3 * C.card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    have : ∀ t ∈ C, (∑ x : Fin 6, if x ∉ t then 1 else 0) = 3 := by
      intro t ht
      simp only [hC, Finset.mem_sdiff, Finset.mem_powersetCard] at ht
      rw [← Finset.card_filter, Finset.filter_not, Finset.filter_mem_eq_inter,
        Finset.univ_inter, Finset.card_sdiff_of_subset (Finset.subset_univ _), ht.1.2]; rfl
    rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_comm]
  have hlow : 6 * 3 ≤ ∑ x : Fin 6, (C.filter (fun t => x ∉ t)).card := by
    have := Finset.card_nsmul_le_sum Finset.univ
      (fun x : Fin 6 => (C.filter (fun t => x ∉ t)).card) 3
      (fun x _ => turan6_local H hK4 x)
    simpa using this
  omega
