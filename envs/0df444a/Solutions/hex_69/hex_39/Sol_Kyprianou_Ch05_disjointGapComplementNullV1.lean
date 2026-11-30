-- Prove2me | solution 1 for Kyprianou.Ch05.disjointGapComplementNullV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T18:45:00.661089+00:00
-- url     : https://prove2.me/submissions/f7f53a83-03a0-4f87-a353-bef6af73dd08

import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Function Topology
open scoped NNReal ENNReal BigOperators
set_option autoImplicit false

/-- Null complement of countably many full-length disjoint gaps. -/
theorem solution
    {ι : Type} [Countable ι] (a b : ι → ℝ) (L : ℝ)
    (hd : Pairwise (Function.onFun Disjoint (fun i => Ioo (a i) (b i))))
    (hs : ∀ i, Ioo (a i) (b i) ⊆ Icc 0 L)
    (ht : (∑' i, ENNReal.ofReal (b i - a i)) = ENNReal.ofReal L) :
    volume (Icc 0 L \ ⋃ i, Ioo (a i) (b i)) = 0 := by
  let U := ⋃ i, Ioo (a i) (b i)
  have hU : MeasurableSet U := MeasurableSet.iUnion fun i => measurableSet_Ioo
  have hsub : U ⊆ Icc 0 L := iUnion_subset hs
  have hm : volume U = ENNReal.ofReal L := by
    rw [show U = ⋃ i, Ioo (a i) (b i) from rfl]
    rw [measure_iUnion hd (fun i => measurableSet_Ioo)]
    simpa only [Real.volume_Ioo] using ht
  have hC : volume (Icc 0 L) = ENNReal.ofReal L := by
    rw [Real.volume_Icc, sub_zero]
  have he : (Icc 0 L \ U) ∪ U = Icc 0 L :=
    Set.diff_union_of_subset hsub
  have hdis : Disjoint (Icc 0 L \ U) U := Set.disjoint_sdiff_left
  have hsum := measure_union (μ := volume) hdis hU
  rw [he, hC, hm] at hsum
  have hfin : ENNReal.ofReal L ≠ ⊤ := ENNReal.ofReal_ne_top
  exact (ENNReal.add_left_inj hfin).mp (by simpa only [zero_add] using hsum.symm)

