-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.m4FiniteGridPaidLevelClock
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T03:08:21.295073+00:00
-- url     : https://prove2.me/submissions/5d92c843-2728-4fe7-b815-0e3003810d31

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Max
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic

open Set Filter
open scoped NNReal ENNReal BigOperators
set_option autoImplicit false

/-- The strict payment-level clock of a finite atomic grid record is the
first eligible node whose cumulative payment exceeds that level. -/
theorem solution (g : ℕ → ℝ≥0) (hg : StrictMono g) (d B : ℕ → ℝ) (N : ℕ)
    (hB : ∀ j, (∑ i ∈ Finset.range (j+1), d i) = B j) (y : ℝ) (hy : 0 ≤ y) :
    let A (t : ℝ≥0) := ∑ j ∈ Finset.range N, if g j ≤ t then d j else 0
    (⨅ (t : ℝ≥0) (_ : y < A t), (t:ℝ≥0∞)) =
      (⨅ (j : ℕ) (_ : j < N ∧ y < B j), (g j:ℝ≥0∞)) := by
  dsimp only
  let A (t : ℝ≥0) := ∑ j ∈ Finset.range N, if g j ≤ t then d j else 0
  have H (t : ℝ≥0) :
      A t = 0 ∨ ∃ j < N, g j ≤ t ∧ A t = B j := by
    let K := (Finset.range N).filter (fun j => g j ≤ t)
    have hK : A t = ∑ j ∈ K, d j := (Finset.sum_filter _ _).symm
    by_cases h : K.Nonempty
    · let j := K.max' h
      have hj : j ∈ K := Finset.max'_mem K h
      have hj' : j < N ∧ g j ≤ t := by simpa [K] using hj
      have he : K = Finset.range (j+1) := by
        ext i
        constructor
        · intro hi
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' K i hi))
        · intro hi
          have hij : i ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hij.trans_lt hj'.1),
            ((hg.monotone hij).trans hj'.2)⟩
      exact Or.inr ⟨j,hj'.1,hj'.2,by rw [hK,he,hB]⟩
    · exact Or.inl (by rw [hK,Finset.not_nonempty_iff_eq_empty.mp h,Finset.sum_empty])
  change (⨅ (t : ℝ≥0) (_ : y < A t), (t:ℝ≥0∞)) = _
  apply le_antisymm
  · apply le_iInf; intro j; apply le_iInf; intro hj
    have hAt : A (g j) = B j := by
      have he : A (g j) = ∑ i ∈ (Finset.range N).filter (fun i => g i ≤ g j), d i :=
        (Finset.sum_filter _ _).symm
      rw [he,←hB]
      congr 1
      ext i
      simp only [Finset.mem_filter,Finset.mem_range,hg.le_iff_le,Nat.lt_succ_iff]
      exact ⟨And.right,fun hi => ⟨hi.trans_lt hj.1,hi⟩⟩
    exact iInf_le_of_le (g j) (iInf_le_of_le (hAt.symm ▸ hj.2) le_rfl)
  · apply le_iInf; intro t; apply le_iInf; intro ht
    rcases H t with h | ⟨j,hj,hjt,h⟩
    · exact (hy.not_gt (h ▸ ht)).elim
    · exact (iInf_le_of_le j (iInf_le_of_le ⟨hj,h ▸ ht⟩ le_rfl)).trans (ENNReal.coe_le_coe.mpr hjt)
