-- Prove2me | solution 1 for Kyprianou.Ch10.Exercise102Repair.bounded_window_upper_killed_occupation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T21:48:27.557977+00:00
-- url     : https://prove2.me/submissions/938b2e31-ed23-4eef-96ec-6c507fe6b1ce

import Theorems.hex_52.hex_d3.Thm_Kyprianou_Ch10_Exercise102Repair_strict_exit_event_iUnion
import Theorems.hex_07.hex_ac.Thm_Kyprianou_Ch10_Exercise102Repair_time_integrated_section_measures_tendsto_union
import Theorems.hex_19.hex_8a.Thm_Kyprianou_Ch10_Exercise102Repair_upper_killed_interval_density_limit
import Theorems.hex_e7.hex_db.Thm_Kyprianou_Ch10_Exercise102Repair_reflect_interval_density_set
import Theorems.hex_1b.hex_2f.Thm_Kyprianou_Ch10_Exercise102Repair_reflected_strict_killed_interval_event_ae
import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Order.MonotoneConvergence

set_option autoImplicit false
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
open Kyprianou.Ch08 Kyprianou.Ch08.StageB Kyprianou.Ch10
open Kyprianou.Ch10.StageDExercises (firstAbove)

private theorem strict_upper_clock_mono {Ω : Type*} [MeasurableSpace Ω]
    (X : Levy.PositiveJumpPaths Ω) (w : Ω) : Monotone (fun a : ℝ => firstAbove X a w) := by
  intro a b hab
  apply sInf_le_sInf
  rintro s ⟨hs, hp, h⟩
  exact ⟨hs, hp, hab.trans_lt h⟩


theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Levy.PositiveJumpPaths Ω) (Z : Time → Ω → ℝ) (x : ℝ) (hx : 0 ≤ x)
    (hZ : ∀ t w, Z t w = X.path 0 w - X.path t w)
    (hstart : ∀ᵐ w ∂P, X.path 0 w = x)
    (hj : Measurable (fun p : Time × Ω => X.path p.1 p.2))
    (hτ : Measurable (Levy.firstStrictNegative X.path))
    (hU : ∀ a : ℝ, Measurable (firstAbove X a))
    (hBound : ∀ (t : Time) (w : Ω),
      BddAbove ((fun r : Time => X.path r w) '' Icc (0 : Time) (t+1)))
    (W : ℝ → ℝ) (hWm : Measurable W) (hWn : ∀ y, 0 ≤ W y)
    (hWmono : MonotoneOn W (Ici 0))
    (hWp : ∀ a : ℝ, 0 < a → 0 < W a)
    (hRatio : Tendsto (fun a : ℝ => W (a-x) / W a) atTop (𝓝 1))
    (hInterval : ∀ (a z : ℝ), 0 < a → 0 ≤ z → z ≤ a →
      ∀ A : Set ℝ, MeasurableSet A →
        ((volume.restrict (Icc (0 : ℝ) a)).withDensity
          (fun y => ENNReal.ofReal (killedIntervalDensity W a z y))) A =
        ∫⁻ t : Time, P {w | (t : WithTop Time) <
          min (tauMinus (shifted Z z) 0 w) (tauPlus (shifted Z z) a w) ∧
          shifted Z z t w ∈ A} ∂positiveTimeLebesgue)
    (B : Set ℝ) (hB : MeasurableSet B) (R : ℝ) (hR : 0 ≤ R) :
    (∫⁻ t : Time, P {w | (t : Mass) < Levy.firstStrictNegative X.path w ∧
      X.path t w ∈ B ∩ Icc (0 : ℝ) R} ∂positiveTimeLebesgue) =
    ∫⁻ y in B ∩ Icc (0 : ℝ) R, ENNReal.ofReal (W y - W (y-x)) := by
  let E := B ∩ Icc (0 : ℝ) R
  have hE : MeasurableSet E := hB.inter measurableSet_Icc
  let a := fun n : ℕ => x + R + 1 + (n : ℝ)
  have ha0 (n : ℕ) : 0 < a n := by dsimp [a]; positivity
  have hax (n : ℕ) : x ≤ a n := by dsimp [a]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have haR (n : ℕ) : R ≤ a n := by dsimp [a]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have ham : Monotone a := fun n m hn => add_le_add_right (show (n : ℝ) ≤ (m : ℝ) by exact_mod_cast hn) _
  have hat : Tendsto a atTop atTop :=
    tendsto_atTop_add_const_left atTop (x+R+1) tendsto_natCast_atTop_atTop
  let D := fun n : ℕ => {p : Time × Ω | (p.1 : Mass) <
    min (Levy.firstStrictNegative X.path p.2) (firstAbove X (a n) p.2) ∧
    X.path p.1 p.2 ∈ E}
  let Dlim := {p : Time × Ω | (p.1 : Mass) < Levy.firstStrictNegative X.path p.2 ∧
    X.path p.1 p.2 ∈ E}
  have hDm (n : ℕ) : MeasurableSet (D n) :=
    (measurableSet_lt (ENNReal.continuous_coe.measurable.comp measurable_fst)
      ((hτ.comp measurable_snd).min ((hU (a n)).comp measurable_snd))).inter (hj hE)
  have hDo : Monotone D := by
    intro n m h p hp
    rcases hp with ⟨hp,hpe⟩
    exact ⟨hp.trans_le (min_le_min_left _ (strict_upper_clock_mono X p.2 (ham h))),hpe⟩
  have hDU : (⋃ n : ℕ, D n) = Dlim := by
    ext p
    have H := congrArg (fun (s : Set Ω) => p.2 ∈ s)
      (Kyprianou.Ch10.Exercise102Repair.strict_exit_event_iUnion X (x+R+1) p.1 E (hBound p.1))
    simpa only [D, Dlim, mem_iUnion, mem_ofPred_eq, a] using Iff.of_eq H
  have ht := Kyprianou.Ch10.Exercise102Repair.time_integrated_section_measures_tendsto_union positiveTimeLebesgue P
    D Dlim hDm hDo hDU
  have hs := Kyprianou.Ch10.Exercise102Repair.upper_killed_interval_density_limit W hWm hWn hWmono x R hx hR a
    hax (fun n => hWp _ (ha0 n)) (hRatio.comp hat) B hB
  have hEq (n : ℕ) :
      (∫⁻ t : Time, P {w | (t,w) ∈ D n} ∂positiveTimeLebesgue) =
      ∫⁻ y in E, ENNReal.ofReal (killedIntervalDensity W (a n) (a n-x) (a n-y)) := by
    let A := (fun z : ℝ => a n - z) ⁻¹' E
    have hA : MeasurableSet A := (measurable_const.sub measurable_id) hE
    have HI := hInterval (a n) (a n-x) (ha0 n) (sub_nonneg.mpr (hax n))
      (sub_le_self _ hx) A hA
    rw [← Kyprianou.Ch10.Exercise102Repair.reflect_interval_density_set W hWm x (a n) R (haR n) B hB, HI]
    apply lintegral_congr
    intro t
    exact (measure_congr (Kyprianou.Ch10.Exercise102Repair.reflected_strict_killed_interval_event_ae P X Z x (a n) hx hZ hstart E t)).symm
  simp_rw [hEq] at ht
  exact tendsto_nhds_unique ht hs
