-- Prove2me | solution 1 for FoundationsML.MultiClass.delta_majority_vote_fits_any_sample
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T18:52:41.79696+00:00
-- url     : https://prove2.me/submissions/fd8530cf-9098-4556-8246-9b422fdc8c2f

import Mathlib

open Finset in
theorem solution {X : Type*} [DecidableEq X] (m : ℕ) (x : Fin m → X)
    (hx : Function.Injective x) (y : Fin m → Bool) :
    ∃ v : Fin (2 * m) → X → ℝ,
      (∀ k, v k ∈ ({fun _ => 1, fun _ => -1} ∪
        Set.range (fun a : X => fun z => if z = a then (1 : ℝ) else -1) ∪
        Set.range (fun a : X => fun z => if z = a then (-1 : ℝ) else 1))) ∧
      (∀ j, ∑ k, v k (x j) = 2 * (if y j then (1 : ℝ) else -1)) ∧
      ∀ j, (if y j then (1 : ℝ) else -1) * ((1 / (2 * m : ℝ)) * ∑ k, v k (x j)) = 1 / m := by
  classical
  set s : Fin m → ℝ := fun i => if y i then 1 else -1 with hs
  have hs2 : ∀ i, s i * s i = 1 := by intro i; simp only [hs]; split_ifs <;> norm_num
  let w : Fin m ⊕ Fin m → X → ℝ := fun u => match u with
    | Sum.inl i => fun z => if z = x i then s i else -s i
    | Sum.inr i => fun _ => s i
  let e : Fin (2 * m) ≃ Fin m ⊕ Fin m := (finCongr (two_mul m)).trans finSumFinEquiv.symm
  have hsum : ∀ j, ∑ k, w (e k) (x j) = 2 * s j := by
    intro j
    rw [Equiv.sum_comp e (fun u => w u (x j)), Fintype.sum_sum_type]
    have h1 : ∑ i, w (Sum.inl i) (x j) = ∑ i, (-s i + if i = j then 2 * s i else 0) := by
      refine sum_congr rfl fun i _ => ?_
      simp only [w]
      by_cases hij : i = j
      · subst hij; simp; ring
      · have : x j ≠ x i := fun h => hij (hx h).symm
        simp [this, hij]
    rw [h1, sum_add_distrib, sum_ite_eq' univ j, if_pos (mem_univ _), sum_neg_distrib]
    simp only [w]
    ring
  refine ⟨fun k => w (e k), ?_, fun j => ?_, fun j => ?_⟩
  · intro k
    rcases hk : e k with i | i
    · simp only [hk, w, hs]
      by_cases hy : y i
      · left; right; exact ⟨x i, by funext z; simp [hy]⟩
      · right; exact ⟨x i, by funext z; simp [hy]⟩
    · simp only [hk, w, hs]
      left; left
      by_cases hy : y i
      · simp [hy]
      · simp [hy]
  · exact hsum j
  · have hm : (m : ℝ) ≠ 0 := by
      have : 0 < m := Fin.pos j
      positivity
    change s j * ((1 / (2 * m : ℝ)) * ∑ k, w (e k) (x j)) = 1 / m
    rw [hsum j]
    field_simp
    nlinarith [hs2 j]
