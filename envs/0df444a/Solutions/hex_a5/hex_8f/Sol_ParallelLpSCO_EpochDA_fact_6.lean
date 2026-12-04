-- Prove2me | solution 1 for ParallelLpSCO.EpochDA.fact_6
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T16:15:31.727419+00:00
-- url     : https://prove2.me/submissions/d42b9a16-7a2c-43f2-8a04-24564d72b2b8

import Mathlib
import Definitions.hex_22.hex_e3.Def_ParallelLpSCO_EpochDA_Basics
import Definitions.hex_5f.hex_ed.Def_ParallelLpSCO_EpochDA_Algorithms

open ParallelLpSCO.EpochDA

lemma fact6_lp_triangle {d : ℕ} (p : ℝ) (hp : 1 ≤ p) (a b : Vec d) :
    lpNorm p (a + b) ≤ lpNorm p a + lpNorm p b := by
  unfold lpNorm
  exact Real.Lp_add_le Finset.univ a b hp

lemma fact6_lp_comm {d : ℕ} (p : ℝ) (a b : Vec d) : lpNorm p (a - b) = lpNorm p (b - a) := by
  unfold lpNorm
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.sub_apply, Pi.sub_apply, abs_sub_comm]

theorem solution (p : ℝ) (hp : 2 ≤ p) (d k : ℕ) (hk : 0 < k) (y : Fin k → Vec d) (R : ℝ)
    (hR : 0 < R) (z : Vec d)
    (hz : (51 / 100 : ℝ) * k ≤ ((Finset.univ.filter fun i => lpNorm p (y i - z) ≤ R / 3).card : ℝ)) :
    aggregateDistances p y R ≤ k ^ 2 ∧
      ∃ i, aggregate p y R = some i ∧ lpNorm p (y i - z) ≤ R := by
  classical
  have hp1 : (1 : ℝ) ≤ p := by linarith
  set G := Finset.univ.filter fun i => lpNorm p (y i - z) ≤ R / 3 with hG
  -- every good index sees all good indices within 2R/3
  have hgood : ∀ i ∈ G, (51 / 100 : ℝ) * k ≤ aggCount p y R i := by
    intro i hi
    refine hz.trans ?_
    unfold aggCount
    exact_mod_cast Finset.card_le_card fun j hj => by
      simp only [hG, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj ⊢
      have h := fact6_lp_triangle p hp1 (y i - z) (z - y j)
      rw [fact6_lp_comm p z (y j)] at h
      have : y i - z + (z - y j) = y i - y j := by abel
      rw [this] at h
      linarith
  have hGne : G.Nonempty := by
    rw [← Finset.card_pos]
    have : (0 : ℝ) < G.card := lt_of_lt_of_le (by positivity) hz
    exact_mod_cast this
  obtain ⟨i0, hi0⟩ := hGne
  have hsome : (aggregate p y R).isSome := by
    unfold aggregate
    rw [List.find?_isSome]
    exact ⟨i0, List.mem_finRange i0, by simpa using hgood i0 hi0⟩
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hsome
  have hcnt : (51 / 100 : ℝ) * k ≤ aggCount p y R i := by
    have := List.find?_some hi
    simpa using this
  refine ⟨?_, i, hi, ?_⟩
  · unfold aggregateDistances
    rw [hi]
    have := i.isLt
    simp only
    rw [sq]
    exact Nat.mul_le_mul_right k this
  · -- the near set of i meets G
    set N := Finset.univ.filter fun j => lpNorm p (y i - y j) ≤ 2 * R / 3 with hN
    have hNc : (51 / 100 : ℝ) * k ≤ N.card := hcnt
    have hcard : (N ∩ G).Nonempty := by
      rw [← Finset.card_pos]
      have h1 := Finset.card_union_add_card_inter N G
      have h2 : (N ∪ G).card ≤ k := by
        simpa using Finset.card_le_univ (N ∪ G)
      have h3 : ((N ∪ G).card : ℝ) + (N ∩ G).card = N.card + G.card := by exact_mod_cast h1
      have h4 : ((N ∪ G).card : ℝ) ≤ k := by exact_mod_cast h2
      have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
      have : (0 : ℝ) < (N ∩ G).card := by nlinarith
      exact_mod_cast this
    obtain ⟨j, hj⟩ := hcard
    rw [Finset.mem_inter] at hj
    obtain ⟨hjN, hjG⟩ := hj
    simp only [hN, hG, Finset.mem_filter, Finset.mem_univ, true_and] at hjN hjG
    have h := fact6_lp_triangle p hp1 (y i - y j) (y j - z)
    have : y i - y j + (y j - z) = y i - z := by abel
    rw [this] at h
    linarith
