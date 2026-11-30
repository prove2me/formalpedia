-- Prove2me | solution 1 for PvsNP.sparse_cover_cardinality
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-27T19:27:42.214787+00:00
-- url     : https://prove2.me/submissions/128c6c62-fca2-4ef0-8dbe-5bf0dbb22e46

import Mathlib

set_option autoImplicit false

theorem solution {I Part : Type*} [DecidableEq I]
    (ground : Finset I) (pieces : Finset Part) (words : Part → Finset (Finset I))
    (coordinates : Part → Finset I) (t capacity : ℕ)
    (covers : ∀ w ∈ ground.powersetCard t, ∃ part ∈ pieces, w ∈ words part)
    (bounded : ∀ part ∈ pieces, (coordinates part).card ≤ capacity)
    (injective : ∀ part ∈ pieces,
      Set.InjOn (fun w : Finset I => w ∩ coordinates part) (words part : Set (Finset I))) :
    ground.card.choose t ≤ pieces.card * (∑ k ∈ Finset.range (t + 1), capacity.choose k) := by
  classical
  let sparse (part : Part) := (words part).filter (fun w => w.card ≤ t)
  let short (part : Part) :=
    (Finset.range (t + 1)).biUnion (fun k => (coordinates part).powersetCard k)
  have covered : ground.powersetCard t ⊆ pieces.biUnion sparse := by
    intro w belongs
    obtain ⟨part, here, filling⟩ := covers w belongs
    exact Finset.mem_biUnion.mpr ⟨part, here,
      Finset.mem_filter.mpr ⟨filling, (Finset.mem_powersetCard.mp belongs).2.le⟩⟩
  have charge (part : Part) (here : part ∈ pieces) :
      (sparse part).card ≤ ∑ k ∈ Finset.range (t + 1), capacity.choose k := by
    calc
      (sparse part).card ≤ (short part).card := by
        apply Finset.card_le_card_of_injOn (fun w => w ∩ coordinates part)
        · intro w hw
          have small := (Finset.mem_filter.mp hw).2
          have subset : w ∩ coordinates part ⊆ coordinates part := Finset.inter_subset_right
          have size := (Finset.card_le_card (Finset.inter_subset_left :
            w ∩ coordinates part ⊆ w)).trans small
          exact Finset.mem_biUnion.mpr ⟨(w ∩ coordinates part).card,
            Finset.mem_range.mpr (Nat.lt_succ_of_le size), Finset.mem_powersetCard.mpr ⟨subset, rfl⟩⟩
        · intro first hf second hs same
          exact injective part here (Finset.mem_filter.mp hf).1 (Finset.mem_filter.mp hs).1 same
      _ ≤ ∑ k ∈ Finset.range (t + 1), ((coordinates part).powersetCard k).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ k ∈ Finset.range (t + 1), capacity.choose k := by
        simp only [Finset.card_powersetCard]
        exact Finset.sum_le_sum (fun k _ => Nat.choose_le_choose k (bounded part here))
  calc
    ground.card.choose t = (ground.powersetCard t).card := (Finset.card_powersetCard _ _).symm
    _ ≤ (pieces.biUnion sparse).card := Finset.card_le_card covered
    _ ≤ ∑ part ∈ pieces, (sparse part).card := Finset.card_biUnion_le
    _ ≤ ∑ _part ∈ pieces, ∑ k ∈ Finset.range (t + 1), capacity.choose k :=
      Finset.sum_le_sum charge
    _ = _ := by simp

#print axioms solution
