-- Prove2me | solution 1 for Kyprianou.Ch10.ProgenyClock.population_rewards_from_encoded_lifetime
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T17:49:59.151243+00:00
-- url     : https://prove2.me/submissions/362232f4-2899-477b-b942-8dba891ecdf1

import Theorems.hex_9f.hex_14.Thm_Kyprianou_Ch10_SupremumRepair_population_sup_exceeds_iff_strict_exit_before_extinction
import Theorems.hex_e4.hex_e0.Thm_Kyprianou_Ch10_ProgenyClock_population_progeny_exit_rewards_match_two_driver_exits
import Theorems.hex_11.hex_84.Thm_Kyprianou_Ch10_ProgenyClock_reverse_population_and_driver_upper_clocks_agree
import Theorems.hex_46.hex_0a.Thm_Kyprianou_Ch10_ProgenyClock_actual_reverse_lifetime_equals_total_progeny_without_abrupt_crossings
import Theorems.hex_2d.hex_ff.Thm_Kyprianou_Ch10_ProgenyClock_encoded_terminal_ray_as_killed_readout
import Theorems.hex_94.hex_36.Thm_Kyprianou_Ch10_LampertiRepair_strict_upper_clock_restricted_to_lifetime
import Theorems.hex_3f.hex_93.Thm_Kyprianou_Ch10_LampertiRepair_encoded_stopped_path_lower_and_upper_observers
import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Definitions.hex_55.hex_12.Def_Kyprianou_Ch10_ProgenyExitRepairV3
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.MeasurableSpace.Pi
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Filter Kyprianou.Ch10
open Kyprianou.Ch10.StageD (upcross extinction extendedProgenyLaplace populationSup)
open Kyprianou.Ch10.Bridges (stoppedProgenyV3 LowerProgenyExitV3 discountedProgenyV3)
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω) (w : Ω) (x a q : Time) (L : Mass)
    (hStart : Y.process 0 w = (x : Mass)) (hxa : x ≤ a)
    (hPath : Measurable (fun z : ℝ => Y.process z.toNNReal w))
    (hRight : ∀ t : Time, ContinuousWithinAt (fun s => Y.process s w) (Ici t) t)
    (hAbs : ∀ s t : Time, s ≤ t → Y.process s w = 0 → Y.process t w = 0)
    (hFinite : ∀ n : ℕ, x ≤ (n : Time) → ∀ τ : Time,
      upcross Y (n : Time) w = (τ : Mass) → Y.process τ w < ⊤)
    (hA : ∀ τ : Time, upcross Y a w = (τ : Mass) → Y.process τ w < ⊤)
    (hRay : ∀ t : Time, (encodeKilled (lampertiReverse Y w t)).2 ≠ 0 ↔ L ≤ (t : Mass))
    (hBound : ∀ b : Time, ∃ M : ℕ, ∀ t : Time, t ≤ b →
      (encodeKilled (lampertiReverse Y w t)).1 ≤ (M : ℝ) ∨
      (encodeKilled (lampertiReverse Y w t)).2 ≠ 0)
    (hVisible : ∀ (t : Time) (b : Mass), (encodeKilled (lampertiReverse Y w t)).2 = 0 →
      (a : ℝ) < (encodeKilled (lampertiReverse Y w t)).1 → (t : Mass) < b →
      ∃ r : ℚ, (Real.toNNReal (r : ℝ) : Mass) < b ∧
        (encodeKilled (lampertiReverse Y w (Real.toNNReal (r : ℝ)))).2 = 0 ∧
        (a : ℝ) < (encodeKilled (lampertiReverse Y w (Real.toNNReal (r : ℝ)))).1) :
    let V (t : Time) := encodeKilled (lampertiReverse Y w t)
    let low := ⨅ r : ℚ, if (V (Real.toNNReal (r : ℝ))).2 ≠ 0 then
      (Real.toNNReal (r : ℝ) : Mass) else ⊤
    let upper := ⨅ r : ℚ, if (V (Real.toNNReal (r : ℝ))).2 = 0 ∧
      (a : ℝ) < (V (Real.toNNReal (r : ℝ))).1 then (Real.toNNReal (r : ℝ) : Mass) else ⊤
    (upcross Y a w < extinction Y w ↔ upper < low) ∧
    (w ∈ LowerProgenyExitV3 Y a ↔ low < upper) ∧
    (upcross Y a w < extinction Y w →
      discountedProgenyV3 Y q w (upcross Y a w) = extendedProgenyLaplace q upper) ∧
    (w ∈ LowerProgenyExitV3 Y a →
      discountedProgenyV3 Y q w (extinction Y w) = extendedProgenyLaplace q low) := by
  let V (t : Time) := encodeKilled (lampertiReverse Y w t)
  let X (t : Time) (_ : Unit) := (V t).1
  let life (_ : Unit) := L
  let S : Set Mass := {t | t ≠ ⊤ ∧ (a : ℝ) < X t.toNNReal ()}
  let upper := ⨅ r : ℚ, if (V (Real.toNNReal (r : ℝ))).2 = 0 ∧
    (a : ℝ) < (V (Real.toNNReal (r : ℝ))).1 then (Real.toNNReal (r : ℝ) : Mass) else ⊤
  obtain ⟨_,_,hLow,hUp⟩ := Kyprianou.Ch10.LampertiRepair.encoded_stopped_path_lower_and_upper_observers (a : ℝ)
  let low := ⨅ r : ℚ, if (V (Real.toNNReal (r : ℝ))).2 ≠ 0 then
    (Real.toNNReal (r : ℝ) : Mass) else ⊤
  change (upcross Y a w < extinction Y w ↔ upper < low) ∧
    (w ∈ LowerProgenyExitV3 Y a ↔ low < upper) ∧
    (upcross Y a w < extinction Y w →
      discountedProgenyV3 Y q w (upcross Y a w) = extendedProgenyLaplace q upper) ∧
    (w ∈ LowerProgenyExitV3 Y a →
      discountedProgenyV3 Y q w (extinction Y w) = extendedProgenyLaplace q low)
  have hlo : low = L := hLow V L hRay
  rw [hlo]
  have he : {t : Mass | t ≠ ⊤ ∧ (V t.toNNReal).2 = 0 ∧ (a : ℝ) < (V t.toNNReal).1} =
      S ∩ Iio L := by
    ext t
    by_cases ht : t = ⊤
    · simp [ht,S]
    · simp only [mem_setOf_eq,ht,not_false_eq_true,true_and,mem_inter_iff,mem_Iio,S,X]
      have h := not_congr (hRay t.toNNReal)
      rw [ENNReal.coe_toNNReal ht,not_ne_iff,not_le] at h
      rw [h]; tauto
  have hUpper := hUp V hVisible
  change upper = _ at hUpper
  rw [he,(Kyprianou.Ch10.LampertiRepair.strict_upper_clock_restricted_to_lifetime S L).1] at hUpper
  have hRestricted : (if upper < L then upper else ⊤) = upper := by
    by_cases h : sInf S < L
    · rw [hUpper,if_pos h,if_pos h]
    · rw [hUpper,if_neg h,if_neg (not_lt_of_ge le_top)]
  have hTie : L < ⊤ → L ≠ upper := by
    intro hL
    by_cases h : sInf S < L
    · rw [hUpper,if_pos h]
      exact ne_of_gt h
    · rw [hUpper,if_neg h]
      exact hL.ne
  have hMatch : ∀ t, lampertiReverse Y w t = Killing.atLifetime X life t () :=
    congrFun (Kyprianou.Ch10.ProgenyClock.encoded_terminal_ray_as_killed_readout (lampertiReverse Y w) L hRay)
  have hBound' (b : Time) : ∃ M : ℝ, ∀ t ≤ b, X t () ≤ M := by
    obtain ⟨m,hm⟩ := hBound b
    refine ⟨(m : ℝ),fun t ht => ?_⟩
    rcases hm t ht with h | h
    · exact h
    · have h' : (V t).1 = 0 := by
        cases hh : lampertiReverse Y w t with
        | none => simp [V,hh,encodeKilled]
        | some z => exact (h (by simp [hh,encodeKilled])).elim
      change (V t).1 ≤ (m : ℝ)
      rw [h']
      positivity
  have hLife : L = Progeny.total Y.process w :=
    Kyprianou.Ch10.ProgenyClock.actual_reverse_lifetime_equals_total_progeny_without_abrupt_crossings
      Y w X () life x hStart hPath hRight hFinite hBound' hMatch
  have hClock := Kyprianou.Ch10.ProgenyClock.reverse_population_and_driver_upper_clocks_agree
    Y w X () life a (hStart.trans_le (ENNReal.coe_le_coe.mpr hxa)) hPath hRight hA hMatch
  change _ = (if sInf S < L then sInf S else ⊤) at hClock
  rw [← hUpper] at hClock
  have hClock' := hClock.trans hRestricted.symm
  have hOrder : upcross Y a w < ⊤ → upcross Y a w < extinction Y w := by
    intro ht
    obtain ⟨u,hu,_⟩ := sInf_lt_iff.mp ht
    apply (Kyprianou.Ch10.SupremumRepair.population_sup_exceeds_iff_strict_exit_before_extinction Y w a hRight hAbs).mp
    exact hu.2.2.trans_le (le_sSup (mem_range_self u.toNNReal))
  obtain ⟨h₁,h₂,h₃,h₄⟩ := Kyprianou.Ch10.ProgenyClock.population_progeny_exit_rewards_match_two_driver_exits
    Y w a q upper L hClock' hLife hAbs hOrder hTie
  exact ⟨h₁,h₃,h₂,fun _ => h₄⟩
