-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.first_history_witness_measure_bounds
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T07:27:17.158152+00:00
-- url     : https://prove2.me/submissions/61d31885-2a5e-48c4-b7e9-e01d1776bc03

import Mathlib.Probability.Process.Filtration
import Mathlib.MeasureTheory.Measure.NullMeasurable
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Data.Finset.Max

open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

theorem solution
    {Ω : Type*} [m : MeasurableSpace Ω] {N : ℕ}
    (P Q : Measure Ω) (F : Filtration (Fin N) m)
    (E : Fin N → Set Ω) (hE : ∀ i, MeasurableSet[F i] (E i))
    (L U : ℝ≥0∞)
    (hBound : ∀ (i : Fin N) (A : Set Ω), MeasurableSet[F i] A → A ⊆ E i →
      L * P A ≤ Q A ∧ Q A ≤ U * P A) :
    L * P (⋃ i, E i) ≤ Q (⋃ i, E i) ∧ Q (⋃ i, E i) ≤ U * P (⋃ i, E i) := by
  classical
  let D (i : Fin N) := E i \ ⋃ j : {j : Fin N // j < i}, E j.1
  have hD (i : Fin N) : MeasurableSet[F i] (D i) := by
    refine (hE i).diff (MeasurableSet.iUnion fun j => ?_)
    exact F.mono j.2.le _ (hE j.1)
  have hSub (i : Fin N) : D i ⊆ E i := sdiff_subset
  have hDisj : Pairwise (fun i j => Disjoint (D i) (D j)) := by
    intro i j hij
    change Disjoint (D i) (D j)
    rw [Set.disjoint_left]
    intro w hi hj
    rcases lt_or_gt_of_ne hij with h | h
    · exact hj.2 (mem_iUnion.mpr ⟨⟨i,h⟩,hi.1⟩)
    · exact hi.2 (mem_iUnion.mpr ⟨⟨j,h⟩,hj.1⟩)
  have hUnion : (⋃ i, D i) = ⋃ i, E i := by
    apply subset_antisymm (iUnion_mono hSub)
    intro w hw
    obtain ⟨i,hi⟩ := mem_iUnion.mp hw
    let S := Finset.univ.filter fun i : Fin N => w ∈ E i
    have hS : S.Nonempty := ⟨i, by simp [S,hi]⟩
    let j := S.min' hS
    have hj : w ∈ E j := (Finset.mem_filter.mp (S.min'_mem hS)).2
    refine mem_iUnion.mpr ⟨j,hj,?_⟩
    intro hw'
    obtain ⟨k,hk⟩ := mem_iUnion.mp hw'
    have hK : k.1 ∈ S := by simp [S,hk]
    exact k.2.not_ge (S.min'_le _ hK)
  rw [← hUnion]
  have hGlobal (i : Fin N) : MeasurableSet (D i) := F.le i _ (hD i)
  rw [measure_iUnion hDisj hGlobal,measure_iUnion (μ := Q) hDisj hGlobal,
    ← ENNReal.tsum_mul_left,← ENNReal.tsum_mul_left]
  exact ⟨ENNReal.tsum_le_tsum (fun i => (hBound i (D i) (hD i) (hSub i)).1),
    ENNReal.tsum_le_tsum (fun i => (hBound i (D i) (hD i) (hSub i)).2)⟩
