-- Prove2me | solution 1 for Kyprianou.Ch10.ProgenyClock.driver_encoded_exit_observers
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T12:20:04.435558+00:00
-- url     : https://prove2.me/submissions/1afd4824-af0a-4def-b19c-c5dbacecf92e

import Theorems.hex_53.hex_2d.Thm_Kyprianou_Ch10_ProgenyClock_strict_exit_clocks_ignore_time_zero_for_inside_start
import Theorems.hex_9d.hex_e0.Thm_Kyprianou_Ch10_Exercise102Repair_finite_strict_exit_times_cannot_tie
import Theorems.hex_a6.hex_ad.Thm_Kyprianou_Ch10_ProgenyClock_driver_upper_observations_are_rationally_visible
import Theorems.hex_94.hex_36.Thm_Kyprianou_Ch10_LampertiRepair_strict_upper_clock_restricted_to_lifetime
import Theorems.hex_3f.hex_93.Thm_Kyprianou_Ch10_LampertiRepair_encoded_stopped_path_lower_and_upper_observers
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.MeasurableSpace.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Topology.Order.Monotone

open MeasureTheory Set Filter Kyprianou.Ch10
open Kyprianou.Ch10.StageDExercises (firstAbove firstBelow)
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {D : Type} [MeasurableSpace D]
    (X : Levy.PositiveJumpPaths D) (w : D) (a : ℝ) (ha : 0 < a)
    (h0 : 0 ≤ X.path 0 w) (h0a : X.path 0 w ≤ a)
    (hX : ∀ t, ContinuousWithinAt (fun s => X.path s w) (Ici t) t) :
    let V (t : Time) := encodeKilled
      (Killing.atLifetime X.path (Levy.firstStrictNegative X.path) t w)
    let low := ⨅ r : ℚ, if (V (Real.toNNReal (r : ℝ))).2 ≠ 0 then
      (Real.toNNReal (r : ℝ) : Mass) else ⊤
    let upper := ⨅ r : ℚ, if (V (Real.toNNReal (r : ℝ))).2 = 0 ∧
      a < (V (Real.toNNReal (r : ℝ))).1 then (Real.toNNReal (r : ℝ) : Mass) else ⊤
    (low = firstBelow X 0 w) ∧
    (upper < low ↔ firstAbove X a w < firstBelow X 0 w) ∧
    (low < upper ↔ firstBelow X 0 w < firstAbove X a w) ∧
    (upper < low → upper = firstAbove X a w) := by
  let L := Levy.firstStrictNegative X.path w
  let V (t : Time) := encodeKilled (Killing.atLifetime X.path (Levy.firstStrictNegative X.path) t w)
  let S : Set Mass := {t | t ≠ ⊤ ∧ a < X.path t.toNNReal w}
  obtain ⟨hl,hu⟩ := Kyprianou.Ch10.ProgenyClock.strict_exit_clocks_ignore_time_zero_for_inside_start X w a h0 h0a
  change L = _ at hl
  change sInf S = _ at hu
  obtain ⟨_,_,hLow,hUp⟩ := Kyprianou.Ch10.LampertiRepair.encoded_stopped_path_lower_and_upper_observers a
  have hV (t : Time) : V t = if (t : Mass) < L then (X.path t w,0) else (0,1) := by
    by_cases h : (t : Mass) < L <;> simp [V,Killing.atLifetime,encodeKilled,L,h]
  have hRay (t : Time) : (V t).2 ≠ 0 ↔ L ≤ (t : Mass) := by
    rw [hV]
    by_cases h : (t : Mass) < L
    · simp [h,not_le_of_gt h]
    · simp [h,le_of_not_gt h]
  have hrV := Kyprianou.Ch10.ProgenyClock.driver_upper_observations_are_rationally_visible (fun s => X.path s w) L a hX
  have he : {t : Mass | t ≠ ⊤ ∧ (V t.toNNReal).2 = 0 ∧ a < (V t.toNNReal).1} =
      S ∩ Iio L := by
    ext t
    by_cases ht : t = ⊤
    · simp [ht,S]
    · simp only [mem_setOf_eq,ht,not_false_eq_true,true_and,mem_inter_iff,mem_Iio,S]
      rw [hV,ENNReal.coe_toNNReal ht]
      by_cases h : t < L <;> simp [h]
  have hVis : ∀ (t : Time) (b : Mass), (V t).2 = 0 → a < (V t).1 → (t : Mass) < b →
      ∃ r : ℚ, (Real.toNNReal (r : ℝ) : Mass) < b ∧
        (V (Real.toNNReal (r : ℝ))).2 = 0 ∧
        a < (V (Real.toNNReal (r : ℝ))).1 := by
    simpa only [hV] using hrV
  let low := ⨅ r : ℚ, if (V (Real.toNNReal (r : ℝ))).2 ≠ 0 then
    (Real.toNNReal (r : ℝ) : Mass) else ⊤
  let upper := ⨅ r : ℚ, if (V (Real.toNNReal (r : ℝ))).2 = 0 ∧
    a < (V (Real.toNNReal (r : ℝ))).1 then (Real.toNNReal (r : ℝ) : Mass) else ⊤
  change (low = firstBelow X 0 w) ∧ (upper < low ↔ firstAbove X a w < firstBelow X 0 w) ∧
    (low < upper ↔ firstBelow X 0 w < firstAbove X a w) ∧ (upper < low → upper = firstAbove X a w)
  have hlo : low = L := hLow V L hRay
  have hup : upper = sInf (S ∩ Iio L) := (hUp V hVis).trans (congrArg sInf he)
  rw [hlo,hup,← hl,← hu]
  obtain ⟨hEq,hLeft,hRight⟩ := Kyprianou.Ch10.LampertiRepair.strict_upper_clock_restricted_to_lifetime S L
  have hTie : sInf S ≠ L ∨ L = ⊤ := by
    by_cases hh : L = ⊤
    · exact Or.inr hh
    · refine Or.inl (fun eq => ?_)
      exact Kyprianou.Ch10.Exercise102Repair.finite_strict_exit_times_cannot_tie (fun t => X.path t w) hX 0 a ha
        (show firstAbove X a w ≠ ⊤ from fun he => hh (eq.symm.trans (hu.trans he)))
        (show firstBelow X 0 w = firstAbove X a w from hl.symm.trans (eq.symm.trans hu))
  exact ⟨rfl,hLeft,hRight hTie,fun h => hEq.trans (if_pos (hLeft.mp h))⟩
