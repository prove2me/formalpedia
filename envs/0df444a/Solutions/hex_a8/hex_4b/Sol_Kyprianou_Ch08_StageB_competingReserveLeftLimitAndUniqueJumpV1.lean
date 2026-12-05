-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.competingReserveLeftLimitAndUniqueJumpV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:49:06.397612+00:00
-- url     : https://prove2.me/submissions/bc665312-f5e0-41e6-a334-a05d4498d74f

import Definitions.hex_95.hex_bf.Def_Kyprianou_Ch08_StageCFoundation_C
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.Basic
import Mathlib.Topology.Order.LeftRightLim
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB AvramDividend.Classical
open scoped NNReal ENNReal BigOperators Classical Topology
set_option autoImplicit false

theorem solution
    {Ω : Type} (n : ℕ) (C : CompetingRiskPathData Ω n) (x : ℝ) (w : Ω)
    (hCad : ∀ i : Fin n, ProbabilityTheory.IsCadlag (fun t => C.component i t w))
    (t : ℝ≥0) (ht : 0 < t) (i : Fin n)
    (hOthers : ∀ j : Fin n, j ≠ i →
      C.component j t w - Function.leftLim (fun s => C.component j s w) t = 0) :
    let Y := shifted C.total x
    let L := Function.leftLim (fun s => Y s w) t
    let Z := C.component i t w - Function.leftLim (fun s => C.component i s w) t
    IsLeftLimit Y t w L ∧ Y t w = L + Z := by
  intro Y L Z
  let l := fun j : Fin n => Function.leftLim (fun s => C.component j s w) t
  have hs (j : Fin n) : Tendsto (fun s => C.component j s w) (𝓝[<] t) (𝓝 (l j)) :=
    tendsto_leftLim_of_tendsto (hCad j t).2
  have hSum : Tendsto (fun s => Y s w) (𝓝[<] t)
      (𝓝 (x + ∑ j : Fin n, l j)) := by
    have hxc : Tendsto (fun _ : ℝ≥0 => x) (𝓝[<] t) (𝓝 x) := tendsto_const_nhds
    have hh := hxc.add (tendsto_finsetSum Finset.univ (fun j _ => hs j))
    simpa only [Y, shifted, C.pathSum] using hh
  have hL : IsLeftLimit Y t w L := ⟨ht,tendsto_leftLim_of_tendsto ⟨_,hSum⟩⟩
  let _ : (𝓝[<] t : Filter ℝ≥0).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,ht⟩
  have he : L = x + ∑ j : Fin n, l j := tendsto_nhds_unique hL.2 hSum
  refine ⟨hL,?_⟩
  have hOne : (∑ j : Fin n, (C.component j t w-l j)) = Z := by
    apply Finset.sum_eq_single i
    · intro j _ hj
      exact hOthers j hj
    · simp
  rw [Finset.sum_sub_distrib] at hOne
  change x + C.total t w = L + Z
  rw [C.pathSum,he]
  linarith
