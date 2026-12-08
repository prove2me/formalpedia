-- Prove2me | solution 1 for Noba2018.Periodic.barrier_paid_adapted
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T18:22:19.421338+00:00
-- url     : https://prove2.me/submissions/408193d3-16e0-4970-8815-f93eb84f1637

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

open Noba2018.Periodic

private theorem observation_clipped_section_measurable {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (T : ℕ → Ω → ℝ≥0) (hstop : ∀ n t, MeasurableSet[𝓕 t] {ω | T n ω ≤ t})
    (n : ℕ) (t : ℝ≥0) : Measurable[𝓕 t] (fun ω => L.X (min (T n ω) t) ω) := by
  have hc : Measurable[𝓕 t] (fun ω => min (T n ω) t) := by
    refine measurable_of_Iic fun y => ?_
    by_cases h : t ≤ y
    · have he : (fun ω => min (T n ω) t) ⁻¹' Iic y = univ := eq_univ_of_forall fun ω =>
        (min_le_right (T n ω) t).trans h
      rw [he]
      exact MeasurableSet.univ
    · have he : (fun ω => min (T n ω) t) ⁻¹' Iic y = {ω | T n ω ≤ y} := by
        ext ω
        simp [h]
      rw [he]
      exact 𝓕.mono (le_of_not_ge h) _ (hstop n y)
  let F : ℝ≥0 → Ω → ℝ := fun s ω => L.X (min s t) ω
  have hm (s : ℝ≥0) : Measurable[𝓕 t] (F s) :=
    (L.adapted (min s t)).mono (𝓕.mono (min_le_right _ _)) le_rfl
  have hr (ω : Ω) (s : ℝ≥0) : ContinuousWithinAt (fun u => F u ω) (Ici s) s := by
    have hc' : ContinuousWithinAt (fun u : ℝ≥0 => min u t) (Ici s) s :=
      (continuous_id.min continuous_const).continuousWithinAt
    have hmap : MapsTo (fun u : ℝ≥0 => min u t) (Ici s) (Ici (min s t)) :=
      fun u hu => show min s t ≤ min u t from min_le_min hu le_rfl
    exact ContinuousWithinAt.comp (f := fun u : ℝ≥0 => min u t) (x := s)
      (L.rightCont ω (min s t)) hc' hmap
  letI : MeasurableSpace Ω := 𝓕 t
  have hj := rightContinuous_measurable_sections_joint_evaluation F hm hr
  have he := hj.comp (hc.prodMk measurable_id)
  change Measurable (fun ω => F (min (T n ω) t) ω) at he
  simpa only [F,min_assoc,min_self] using he

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (x b : ℝ) (T : ℕ → Ω → ℝ≥0) (hclock : ∀ ω, StrictMono (fun n => T n ω))
    (hstop : ∀ n t, MeasurableSet[𝓕 t] {ω | T n ω ≤ t}) :
    Adapted 𝓕 (paid T (barrierPayments L x b T)) := by
  intro t
  let B : ℕ → Ω → ℝ := fun n ω =>
    Nat.rec 0 (fun k a => max a (x+L.X (min (T k ω) t) ω-b)) n
  have hm (n : ℕ) : Measurable[𝓕 t] (B n) := by
    induction n with
    | zero => exact measurable_const
    | succ n ih =>
      exact ih.max ((measurable_const.add (observation_clipped_section_measurable L T hstop n t)).sub measurable_const)
  have he (ω : Ω) (n : ℕ) (hn : T n ω ≤ t) :
      (∀ j ≤ n+1, B j ω = barrierRecord L x b T ω j) := by
    intro j hj
    induction j with
    | zero => rfl
    | succ j ih =>
      have h : j ≤ n := Nat.le_of_succ_le_succ hj
      change max (B j ω) (x+L.X (min (T j ω) t) ω-b) =
        max (barrierRecord L x b T ω j) (x+L.X (T j ω) ω-b)
      rw [ih (Nat.le_succ_of_le h), min_eq_left (((hclock ω).monotone h).trans hn)]
  let d := fun n ω => if T n ω ≤ t then B (n+1) ω-B n ω else 0
  have dm (n : ℕ) : Measurable[𝓕 t] (d n) :=
    Measurable.ite (hstop n t) ((hm (n+1)).sub (hm n)) measurable_const
  have eq : paid T (barrierPayments L x b T) t = fun ω => ∑' n, d n ω := by
    funext ω
    apply tsum_congr
    intro n
    by_cases hn : T n ω ≤ t
    · rw [if_pos hn]
      simp only [d, if_pos hn, he ω n hn (n+1) le_rfl, he ω n hn n (Nat.le_succ n), barrierPayments]
    · simp [d, hn]
  rw [eq]
  letI : MeasurableSpace Ω := 𝓕 t
  exact Measurable.tsum dm

