-- Prove2me | solution 1 for BoundedRandDistortion.fact_2_6_tail
-- status  : ACCEPTED   (prove)
-- author  : @Bo Chen
-- created : 2026-12-19T13:03:37.649713+00:00
-- url     : https://prove2.me/submissions/bb19bde1-d3d9-4b43-b78f-43b2f5c99aa0

import Definitions.hex_87.hex_2d.Def_BoundedRandDistortion_BiasedVector

open BoundedRandDistortion

theorem solution {V C : Type*} [Fintype V] [Fintype C] [Nonempty V]
    (E : Election V C) (B : BiasedVector C) (j : C) (t : ℝ) (ht : 0 ≤ t) :
    voterFrac V (fun v => t < dB E B j v - dStar E B v) = sSetCand E (lowerSet B t) j := by
  unfold sSetCand
  congr 1
  funext v
  apply propext
  letI := E.strictTotal v
  simp only [dB, add_sub_cancel_left, minBelow,
    Finset.mem_filter, Finset.mem_univ, true_and, lowerSet]
  erw [Finset.lt_inf'_iff]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h i hi
    by_contra hn
    rcases trichotomous_of (E.prefers v) i j with hij | hij | hij
    · exact hn hij
    · exact (not_lt_of_ge hi) (h i (Or.inl hij.symm))
    · exact (not_lt_of_ge hi) (h i (Or.inr hij))
  · intro h i hw
    by_contra! hi
    have hij := h i hi
    rcases hw with he | he
    · subst i
      exact irrefl _ hij
    · exact asymm hij he
