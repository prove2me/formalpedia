-- Prove2me | solution 1 for Kyprianou.Ch09.Games.russianGamePenaltyThresholdUniqueV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T18:48:30.70012+00:00
-- url     : https://prove2.me/submissions/f96963c1-23f3-4822-b52c-5d6d2fc8a000

import Definitions.hex_7a.hex_3f.Def_Kyprianou_Ch09_SourceCore
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.IntermediateValue

set_option autoImplicit false
open MeasureTheory Set
open Kyprianou.Ch09.B1

/-- The lower exercise-9.2 threshold is the unique point between zero and
the Russian threshold where the scale primitive reaches the penalty. -/
theorem solution (ψ W : ℝ → ℝ) (q a δ : ℝ)
    (hq : 0 < q) (ha : 0 < a) (hδ : 0 < δ) (hW : IsScale ψ q W)
    (hWpos : ∀ x ∈ Icc 0 a, 0 < W x)
    (hδhi : 1 + δ < scaleZ q W a) :
    ∃! z : ℝ, 0 < z ∧ z < a ∧ scaleZ q W z = 1 + δ := by
  have hWc : ContinuousOn W (Icc 0 a) :=
    hW.2.2.1.mono fun _ hx => hx.1
  have heq (x : ℝ) (hx : x ∈ Icc 0 a) :
      scaleZ q W x = 1 + q * ∫ y in (0 : ℝ)..x, W y := by
    simp [scaleZ, max_eq_left hx.1]
  have hZ0 : scaleZ q W 0 = 1 := by simp [scaleZ]
  have hZc : ContinuousOn (scaleZ q W) (Icc 0 a) := by
    have hi : IntervalIntegrable W volume 0 a := hWc.intervalIntegrable_of_Icc ha.le
    have hp := intervalIntegral.continuousOn_primitive_interval' hi (left_mem_uIcc)
    have h : ContinuousOn (fun x => 1 + q * ∫ y in (0 : ℝ)..x, W y) (Icc 0 a) :=
      continuousOn_const.add (continuousOn_const.mul
      (show ContinuousOn (fun x => ∫ y in (0 : ℝ)..x, W y) (Icc 0 a) by
        simpa only [uIcc_of_le ha.le] using hp))
    exact h.congr fun x hx => heq x hx
  have hs : StrictMonoOn (scaleZ q W) (Icc 0 a) := by
    intro x hx y hy hxy
    have hxW : IntervalIntegrable W volume 0 x :=
      (hWc.mono (Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc hx.1
    have hxyWc : ContinuousOn W (Icc x y) :=
      hWc.mono (Icc_subset_Icc hx.1 hy.2)
    have hyW : IntervalIntegrable W volume x y :=
      hxyWc.intervalIntegrable_of_Icc hxy.le
    have hp : 0 < ∫ u in x..y, W u :=
      intervalIntegral.integral_pos hxy hxyWc
        (fun u hu => (hWpos u ⟨hx.1.trans hu.1.le, hu.2.trans hy.2⟩).le)
        ⟨x, left_mem_Icc.mpr hxy.le, hWpos x hx⟩
    rw [heq x hx, heq y hy, ← intervalIntegral.integral_add_adjacent_intervals hxW hyW, mul_add]
    linarith [mul_pos hq hp]
  have htarget : 1 + δ ∈ Icc (scaleZ q W 0) (scaleZ q W a) :=
    ⟨by rw [hZ0]; linarith, hδhi.le⟩
  obtain ⟨z, hz, he⟩ := intermediate_value_Icc ha.le hZc htarget
  have hz0 : 0 < z := by
    refine lt_of_le_of_ne hz.1 ?_
    intro heq'
    rw [← heq', hZ0] at he
    linarith
  have hza : z < a := by
    refine lt_of_le_of_ne hz.2 ?_
    intro heq'
    rw [← heq', he] at hδhi
    exact (lt_irrefl _ hδhi)
  refine ⟨z, ⟨hz0, hza, he⟩, ?_⟩
  rintro y ⟨hy0, hya, hy⟩
  exact hs.injOn ⟨hy0.le,hya.le⟩ hz (hy.trans he.symm)
