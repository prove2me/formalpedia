-- Prove2me | solution 1 for Kyprianou.Ch07.Bridges.finiteModificationNormalisedSums
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T07:17:43.053269+00:00
-- url     : https://prove2.me/submissions/dce86940-2e23-4a28-97a5-d29e57d7f6ef

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic
open Filter
open scoped BigOperators Topology
set_option autoImplicit false

theorem solution (a f g : Nat → Real) (hat : Tendsto a atTop atTop)
    (hEq : ∀ᶠ n in atTop,f n=g n)
    (hg : Tendsto (fun n => (∑ i ∈ Finset.range n,g i)/a n) atTop (nhds 0)) :
    Tendsto (fun n => (∑ i ∈ Finset.range n,f i)/a n) atTop (nhds 0) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 hEq
  let D := (∑ i ∈ Finset.range N,f i)-(∑ i ∈ Finset.range N,g i)
  have hD : Tendsto (fun n => D/a n) atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hat)
  have h := hg.add hD
  simp only [zero_add] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop N] with n hn
  have hTail : (∑ i ∈ Finset.Ico N n,f i)=(∑ i ∈ Finset.Ico N n,g i) :=
    Finset.sum_congr rfl fun i hi => hN i (Finset.mem_Ico.mp hi).1
  rw [← Finset.sum_range_add_sum_Ico f hn,← Finset.sum_range_add_sum_Ico g hn,hTail]
  dsimp [D]
  rw [← add_div]
  congr 1
  ring
