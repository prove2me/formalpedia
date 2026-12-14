-- Prove2me | solution 1 for GreedyRegionGrowing.Layouts.lemma_3_2
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T13:06:34.691296+00:00
-- url     : https://prove2.me/submissions/96146f54-c52d-4795-ac8d-c2144a3a674b

import Mathlib

open Finset

theorem solution {n : ℕ} (π : Equiv.Perm (Fin n)) (u : Fin n) (S : Finset (Fin n)) :
  ((S.card : ℚ)^2 - 1)/4 ≤ ∑ v ∈ S, |(π u).val - ((π v).val : ℚ)| := by
  let p : Fin n → ℕ := fun v => (π v).val
  change ((S.card : ℚ)^2 - 1)/4 ≤ ∑ v ∈ S, |(p u : ℚ) - p v|
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : S.card ≤ 1
    · have h' : (S.card : ℚ) ≤ 1 := by exact_mod_cast h
      refine le_trans ?_ (sum_nonneg fun v _ => abs_nonneg _)
      nlinarith [Nat.cast_nonneg (α := ℚ) S.card]
    have hS : S.Nonempty := card_pos.mp (by omega)
    obtain ⟨a, ha, hmin⟩ := S.exists_min_image p hS
    obtain ⟨b, hb, hmax⟩ := S.exists_max_image p hS
    -- All positions fit into the integer interval between the two extremes.
    have hsize : S.card ≤ (Icc (p a) (p b)).card := by
      apply card_le_card_of_injOn p
      · intro v hv
        exact mem_Icc.mpr ⟨hmin v hv, hmax v hv⟩
      · intro v _ w _ hvw
        exact π.injective (Fin.ext hvw)
    rw [Nat.card_Icc] at hsize
    have hba : b ≠ a := by
      intro heq
      rw [heq] at hsize
      omega
    have hb' : b ∈ S.erase a := mem_erase.mpr ⟨hba, hb⟩
    have hrec := ih ((S.erase a).erase b)
      (Finset.ssubset_of_subset_of_ssubset (erase_subset _ _) (erase_ssubset ha))
    have hcard : (((S.erase a).erase b).card : ℚ) = S.card - 2 := by
      rw [card_erase_of_mem hb', card_erase_of_mem ha, Nat.sub_sub,
        Nat.cast_sub (by omega : 1 + 1 ≤ S.card)]
      norm_num
    rw [hcard] at hrec
    have hspan : (S.card : ℚ) + p a ≤ (p b : ℚ) + 1 := by
      exact_mod_cast (show S.card + p a ≤ p b + 1 by omega)
    rw [← sum_erase_add _ _ ha, ← sum_erase_add _ _ hb']
    linarith only [hrec, hspan, le_abs_self ((p u : ℚ) - p a),
      neg_le_abs ((p u : ℚ) - p b)]
