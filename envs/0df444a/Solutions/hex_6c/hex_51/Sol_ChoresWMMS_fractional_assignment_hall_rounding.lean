-- Prove2me | solution 1 for ChoresWMMS.fractional_assignment_hall_rounding
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T01:32:27.977328+00:00
-- url     : https://prove2.me/submissions/2b1e7ac6-beb7-490f-b068-227357ff6d2e

import Mathlib

open Finset

theorem solution {n m : ℕ} (x : Fin n → Fin m → ℝ) (hx0 : ∀ i j, 0 ≤ x i j)
    (hx1 : ∀ j, ∑ i, x i j = 1) :
    ∃ B : Fin m → Fin n, (∀ j, 0 < x (B j) j) ∧
      ∀ i, (univ.filter (fun j => B j = i)).card ≤ ⌈∑ j, x i j⌉₊ := by
  classical
  set r : Fin n → ℕ := fun i => ⌈∑ j, x i j⌉₊ with hr
  let t : Fin m → Finset (Σ i : Fin n, Fin (r i)) := fun j => univ.filter (fun s => 0 < x s.1 j)
  have hall : ∀ S : Finset (Fin m), S.card ≤ (S.biUnion t).card := by
    intro S
    set NS := univ.filter (fun i : Fin n => ∃ j ∈ S, 0 < x i j) with hNS
    have hbu : S.biUnion t = NS.sigma (fun i => (univ : Finset (Fin (r i)))) := by
      ext s
      simp [t, hNS, Finset.mem_sigma]
    rw [hbu, card_sigma]
    simp only [card_univ, Fintype.card_fin]
    have key : (S.card : ℝ) ≤ ∑ i ∈ NS, (r i : ℝ) := by
      have h1 : (S.card : ℝ) = ∑ j ∈ S, ∑ i ∈ NS, x i j := by
        rw [card_eq_sum_ones, Nat.cast_sum]
        apply sum_congr rfl
        intro j hj
        rw [Nat.cast_one, ← hx1 j]
        symm
        apply sum_subset (subset_univ _)
        intro i _ hi
        have : ¬ 0 < x i j := fun h => hi (by simp [hNS]; exact ⟨j, hj, h⟩)
        exact le_antisymm (not_lt.mp this) (hx0 i j)
      rw [h1, sum_comm]
      apply sum_le_sum
      intro i _
      calc ∑ j ∈ S, x i j ≤ ∑ j, x i j := sum_le_sum_of_subset_of_nonneg (subset_univ _)
            (fun j _ _ => hx0 i j)
        _ ≤ (r i : ℝ) := Nat.le_ceil _
    exact_mod_cast key
  obtain ⟨f, hfinj, hft⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hall
  refine ⟨fun j => (f j).1, fun j => ?_, fun i => ?_⟩
  · have := hft j
    simpa [t] using this
  · let T : Finset (Σ i : Fin n, Fin (r i)) := (univ : Finset (Fin (r i))).image (fun s => ⟨i, s⟩)
    have hT : ∀ p : (Σ i : Fin n, Fin (r i)), p.1 = i → p ∈ T := by
      rintro ⟨a, b⟩ h
      simp only at h
      subst h
      simp [T]
    calc (univ.filter (fun j => (f j).1 = i)).card ≤ T.card := by
          apply card_le_card_of_injOn f
          · intro j hj
            simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hj
            exact hT _ hj
          · exact fun a _ b _ h => hfinj h
      _ ≤ (univ : Finset (Fin (r i))).card := card_image_le
      _ = r i := by simp
