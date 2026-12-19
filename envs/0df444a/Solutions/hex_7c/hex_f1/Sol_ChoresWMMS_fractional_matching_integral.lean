-- Prove2me | solution 1 for ChoresWMMS.fractional_matching_integral
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T06:02:41.903825+00:00
-- url     : https://prove2.me/submissions/faa71de8-9db4-4fd9-9eec-3e1937949db5

import Mathlib

open Finset

theorem solution {L R : Type} [Fintype L] [Fintype R] [DecidableEq R] (y : L → R → ℝ)
    (hy0 : ∀ l r, 0 ≤ y l r) (hl : ∀ l, ∑ r, y l r = 1) (hr : ∀ r, ∑ l, y l r ≤ 1) :
    ∃ f : L → R, Function.Injective f ∧ ∀ l, 0 < y l (f l) := by
  classical
  set t : L → Finset R := fun l => univ.filter (fun r => 0 < y l r) with ht
  have hall : ∀ S : Finset L, S.card ≤ (S.biUnion t).card := by
    intro S
    have key : (S.card : ℝ) ≤ ((S.biUnion t).card : ℝ) := by
      calc (S.card : ℝ) = ∑ l ∈ S, ∑ r, y l r := by
              rw [Finset.sum_congr rfl (fun l _ => hl l)]; simp
        _ = ∑ l ∈ S, ∑ r ∈ S.biUnion t, y l r := by
              apply Finset.sum_congr rfl
              intro l hlS
              symm
              apply Finset.sum_subset (Finset.subset_univ _)
              intro r _ hr'
              have : ¬ (0 < y l r) := by
                intro hpos
                apply hr'
                exact Finset.mem_biUnion.mpr ⟨l, hlS, by simp [ht, hpos]⟩
              exact le_antisymm (not_lt.mp this) (hy0 l r)
        _ = ∑ r ∈ S.biUnion t, ∑ l ∈ S, y l r := Finset.sum_comm
        _ ≤ ∑ r ∈ S.biUnion t, ∑ l, y l r := by
              apply Finset.sum_le_sum
              intro r _
              exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                (fun l _ _ => hy0 l r)
        _ ≤ ∑ r ∈ S.biUnion t, (1 : ℝ) := Finset.sum_le_sum (fun r _ => hr r)
        _ = ((S.biUnion t).card : ℝ) := by simp
    exact_mod_cast key
  obtain ⟨f, hfinj, hfmem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hall
  refine ⟨f, hfinj, fun l => ?_⟩
  have := hfmem l
  simpa [ht] using this
