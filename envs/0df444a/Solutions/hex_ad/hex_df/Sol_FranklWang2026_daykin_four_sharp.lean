-- Prove2me | solution 1 for FranklWang2026.daykin_four_sharp
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T14:59:53.212206+00:00
-- url     : https://prove2.me/submissions/e2c7dae5-e09b-4069-8600-2a0778cabf08

import Definitions.hex_c7.hex_c7.Def_FranklWang2026_Defs
import Mathlib
namespace FranklWang2026

open Finset

lemma bd_fiber {α : Type*} [Fintype α] [DecidableEq α] (Z T : Finset α) (hT : T ⊆ Z) :
    (univ.filter (fun B : Finset α => B ∩ Z = T)).card = 2 ^ (Fintype.card α - Z.card) := by
  have hc : (univ \ Z).card = Fintype.card α - Z.card := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ]
  rw [← hc, ← card_powerset]
  apply card_nbij' (fun B => B \ Z) (fun Q => Q ∪ T)
  · intro B hB
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq, coe_powerset, Set.mem_preimage,
      Set.mem_powerset_iff, coe_subset] at hB ⊢
    intro a ha; simp only [mem_sdiff, mem_univ, true_and] at ha ⊢; exact ha.2
  · intro Q hQ
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq, coe_powerset,
      Set.mem_powerset_iff, coe_subset] at hQ ⊢
    ext a
    simp only [mem_inter, mem_union]
    constructor
    · rintro ⟨h1 | h1, h2⟩
      · exact absurd h2 (by simpa using hQ h1)
      · exact h1
    · intro h; exact ⟨Or.inr h, hT h⟩
  · intro B hB
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hB
    dsimp only
    ext a
    simp only [mem_union, mem_sdiff]
    rw [← hB]; simp only [mem_inter]; tauto
  · intro Q hQ
    simp only [coe_powerset, Set.mem_powerset_iff, coe_subset] at hQ
    dsimp only
    ext a
    simp only [mem_union, mem_sdiff]
    constructor
    · rintro ⟨h1 | h1, h2⟩
      · exact h1
      · exact absurd (hT h1) h2
    · intro h; exact ⟨Or.inl h, by simpa using hQ h⟩

lemma bd_card_le_one {α : Type*} [DecidableEq α] (Z B : Finset α) (h : (B ∩ Z).card ≤ 1) :
    B ∩ Z ∈ insert ∅ (Z.image (fun z => ({z} : Finset α))) := by
  rcases Nat.lt_or_ge (B ∩ Z).card 1 with h0 | h1
  · have : B ∩ Z = ∅ := card_eq_zero.1 (by omega)
    rw [this]; exact mem_insert_self _ _
  · obtain ⟨a, ha⟩ := card_eq_one.1 (le_antisymm h h1)
    apply mem_insert_of_mem
    rw [mem_image]
    refine ⟨a, ?_, ha.symm⟩
    have : a ∈ B ∩ Z := by rw [ha]; exact mem_singleton_self a
    exact (mem_inter.1 this).2

theorem brace_daykin_sol {α : Type*} [Fintype α] [DecidableEq α] (Z : Finset α) (r : ℕ) (hZ : Z.card = r + 1) :
    IsRUnion r (braceDaykin Z) ∧
      (braceDaykin Z).card = (r + 2) * 2 ^ (Fintype.card α - (r + 1)) ∧
      minDeg (braceDaykin Z) = 2 ^ (Fintype.card α - (r + 1)) := by
  have hcard : (braceDaykin Z).card = (r + 2) * 2 ^ (Fintype.card α - (r + 1)) := by
    rw [card_eq_sum_card_fiberwise (f := fun B => B ∩ Z)
      (t := insert ∅ (Z.image (fun z => ({z} : Finset α))))]
    · have : ∀ T ∈ insert ∅ (Z.image (fun z => ({z} : Finset α))),
          ((braceDaykin Z).filter (fun B => B ∩ Z = T)).card = 2 ^ (Fintype.card α - (r + 1)) := by
        intro T hT
        have hT' : T ⊆ Z ∧ T.card ≤ 1 := by
          rcases mem_insert.1 hT with h | h
          · subst h; simp
          · obtain ⟨z, hz, rfl⟩ := mem_image.1 h; simp [hz]
        rw [← hZ, ← bd_fiber Z T hT'.1]
        congr 1
        ext B
        simp only [braceDaykin, mem_filter, mem_univ, true_and]
        constructor
        · exact fun h => h.2
        · intro h; exact ⟨h ▸ hT'.2, h⟩
      rw [sum_congr rfl this, sum_const, smul_eq_mul]
      congr 1
      rw [card_insert_of_notMem, card_image_of_injective _ (fun a b h => singleton_injective h), hZ]
      simp
    · intro B hB
      have hB' : (B ∩ Z).card ≤ 1 := by simpa [braceDaykin] using hB
      exact bd_card_le_one Z B hB'
  refine ⟨?_, hcard, ?_⟩
  · intro s hs hne hsr hsup
    have hsub : Z ⊆ s.biUnion (fun B => B ∩ Z) := by
      intro z hz
      have : z ∈ s.sup id := by rw [hsup]; exact mem_univ z
      obtain ⟨B, hB, hzB⟩ := mem_sup.1 this
      exact mem_biUnion.2 ⟨B, hB, mem_inter.2 ⟨hzB, hz⟩⟩
    have h1 := (card_le_card hsub).trans card_biUnion_le
    have h2 : ∑ B ∈ s, (B ∩ Z).card ≤ ∑ B ∈ s, 1 := by
      apply sum_le_sum
      intro B hB
      have := hs hB
      simp only [braceDaykin, mem_filter, mem_univ, true_and] at this
      exact this
    simp only [sum_const, smul_eq_mul, mul_one] at h2
    omega
  · obtain ⟨x0, hx0⟩ : Z.Nonempty := card_pos.1 (by omega)
    have : Nonempty α := ⟨x0⟩
    have hdegZ : ∀ x ∈ Z, deg (braceDaykin Z) x = 2 ^ (Fintype.card α - (r + 1)) := by
      intro x hx
      rw [← hZ, ← bd_fiber Z {x} (singleton_subset_iff.2 hx), deg]
      congr 1
      ext B
      simp only [braceDaykin, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨h1, h2⟩
        obtain ⟨a, ha⟩ := card_eq_one.1 (le_antisymm h1 (card_pos.2 ⟨x, mem_inter.2 ⟨h2, hx⟩⟩))
        have : x ∈ B ∩ Z := mem_inter.2 ⟨h2, hx⟩
        rw [ha] at this ⊢; rw [mem_singleton.1 this]
      · intro h
        refine ⟨by rw [h]; simp, ?_⟩
        have : x ∈ B ∩ Z := by rw [h]; exact mem_singleton_self x
        exact (mem_inter.1 this).1
    have hdeg : ∀ x, 2 ^ (Fintype.card α - (r + 1)) ≤ deg (braceDaykin Z) x := by
      intro x
      by_cases hx : x ∈ Z
      · rw [hdegZ x hx]
      · have hsplit : deg (braceDaykin Z) x = ((braceDaykin Z).filter (fun B => x ∉ B)).card := by
          unfold deg
          apply card_nbij' (fun B => B.erase x) (fun B => insert x B)
          · intro B hB
            simp only [coe_filter, Set.mem_setOf_eq, braceDaykin, mem_filter, mem_univ, true_and] at hB ⊢
            refine ⟨?_, notMem_erase _ _⟩
            calc (B.erase x ∩ Z).card ≤ (B ∩ Z).card :=
                  card_le_card (inter_subset_inter_right (erase_subset _ _))
              _ ≤ 1 := hB.1
          · intro B hB
            simp only [coe_filter, Set.mem_setOf_eq, braceDaykin, mem_filter, mem_univ, true_and] at hB ⊢
            refine ⟨?_, mem_insert_self _ _⟩
            rw [insert_inter_of_notMem hx]; exact hB.1
          · intro B hB
            simp only [coe_filter, Set.mem_setOf_eq] at hB
            exact insert_erase hB.2
          · intro B hB
            simp only [coe_filter, Set.mem_setOf_eq] at hB
            exact erase_insert hB.2
        have htot := card_filter_add_card_filter_not (s := braceDaykin Z) (p := fun B => x ∈ B)
        rw [hcard] at htot
        have hd : deg (braceDaykin Z) x = ((braceDaykin Z).filter (fun B => x ∈ B)).card := rfl
        have hm : 2 * 2 ^ (Fintype.card α - (r + 1)) ≤ (r + 2) * 2 ^ (Fintype.card α - (r + 1)) :=
          Nat.mul_le_mul_right _ (by omega)
        omega
    apply le_antisymm
    · rw [← hdegZ x0 hx0]; exact ciInf_le' _ x0
    · exact le_ciInf hdeg

end FranklWang2026

theorem solution {α : Type*} [Fintype α] [DecidableEq α] (hn : 5 ≤ Fintype.card α) :
    ∃ F : Finset (Finset α), FranklWang2026.IsRUnion 4 F ∧
      FranklWang2026.minDeg F = 2 ^ (Fintype.card α - 5) := by
  obtain ⟨Z, -, hZ⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset α)) (n := 5)
    (by rw [Finset.card_univ]; exact hn)
  obtain ⟨h1, -, h3⟩ := FranklWang2026.brace_daykin_sol Z 4 hZ
  exact ⟨_, h1, h3⟩
