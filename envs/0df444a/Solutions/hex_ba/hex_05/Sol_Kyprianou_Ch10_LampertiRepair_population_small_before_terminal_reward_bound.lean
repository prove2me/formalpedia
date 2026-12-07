-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.population_small_before_terminal_reward_bound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T08:28:01.489054+00:00
-- url     : https://prove2.me/submissions/bcc0297a-8100-4d2a-8fba-308323cf6cc6

import Definitions.hex_30.hex_bb.Def_Kyprianou_Ch10_Core04
import Theorems.hex_5a.hex_3a.Thm_Kyprianou_Ch10_Grey_population_natural_past
import Theorems.hex_7d.hex_87.Thm_Kyprianou_Ch10_Grey_population_markov_restricted_law
import Theorems.hex_53.hex_fd.Thm_Kyprianou_Ch10_Grey_actual_population_transition_kernel
import Theorems.hex_83.hex_33.Thm_Kyprianou_Ch10_Grey_first_observation_two_measure_bound
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Kyprianou.Ch10
open scoped ENNReal NNReal
set_option autoImplicit false

private theorem population_future_reward_on_history {Ω : Type} [MeasurableSpace Ω]
    (Y : CSBPRaw Ω) (hY : HasBranching Y) (hM : HasPathMarkov Y)
    (x s t : Time) (A : Set Ω) (hA : MeasurableSet[naturalPast Y s] A)
    (f : Mass → Mass) (hf : Measurable f) :
    (∫⁻ w in A, f (Y.process (s+t) w) ∂Y.law x) =
      ∫⁻ w in A, (∫⁻ z, f z ∂extendedTransition Y t (Y.process s w)) ∂Y.law x := by
  let P := (Y.law x).restrict A
  let K := extendedTransition Y t
  have hK : Measurable K := Kyprianou.Ch10.Grey.actual_population_transition_kernel Y hY t
  have hm := Kyprianou.Ch10.Grey.population_markov_restricted_law Y hY hM x s t A hA
  change (∫⁻ w, f (Y.process (s+t) w) ∂P) =
    ∫⁻ w, (∫⁻ z, f z ∂K (Y.process s w)) ∂P
  calc
    _ = ∫⁻ z, f z ∂P.map (Y.process (s+t)) :=
      (lintegral_map hf (Y.measurable_coordinate _)).symm
    _ = ∫⁻ z, f z ∂(P.map (Y.process s)).bind K := by rw [hm]
    _ = ∫⁻ a, (∫⁻ z, f z ∂K a) ∂P.map (Y.process s) :=
      Measure.lintegral_bind hK.aemeasurable hf.aemeasurable
    _ = _ := lintegral_map ((Measure.measurable_lintegral hf).comp hK) (Y.measurable_coordinate _)

theorem solution {Ω : Type} [m : MeasurableSpace Ω]
    (Y : CSBPRaw Ω) (hY : HasBranching Y) (hM : HasPathMarkov Y)
    (x t : Time) (f g : Mass → Mass) (hf : Measurable f) (hg : Measurable g)
    (ε K : Mass)
    (hBound : ∀ s < t, ∀ a, g a < ε →
      (∫⁻ z, f z ∂extendedTransition Y (t-s) a) ≤ K) :
    ((Y.law x).withDensity (fun w => f (Y.process t w)))
      (⋃ r : ℚ, {w | Real.toNNReal (r : ℝ) < t ∧
        g (Y.process (Real.toNNReal (r : ℝ)) w) < ε}) ≤ K := by
  let rtime (r : ℚ) := Real.toNNReal (r : ℝ)
  let A (r : ℚ) := {w | rtime r < t ∧ g (Y.process (rtime r) w) < ε}
  let past (r : ℚ) := naturalPast Y (rtime r)
  let P := Y.law x
  let Q := P.withDensity (fun w => f (Y.process t w))
  letI : IsProbabilityMeasure P := Y.probability x
  have hP := Kyprianou.Ch10.Grey.population_natural_past (m := m) Y
  have hp : Monotone past := fun a b hab => hP.1 (Real.toNNReal_mono (by exact_mod_cast hab))
  have hm (r : ℚ) : past r ≤ m := hP.2.1 _
  have hA (r : ℚ) : MeasurableSet[past r] (A r) := by
    by_cases hr : rtime r < t
    · have hG : Measurable[past r] (fun w => g (Y.process (rtime r) w)) := hg.comp (hP.2.2 _ _ le_rfl)
      have h : MeasurableSet[past r] {w | g (Y.process (rtime r) w) < ε} :=
        measurableSet_lt hG measurable_const
      simpa only [A,hr,true_and] using h
    · simp [A,hr]
  have hGeneral (r : ℚ) (B : Set Ω) (hB : MeasurableSet[past r] B) (hBA : B ⊆ A r) :
      Q B ≤ K * P B := by
    have hBm := hm r B hB
    by_cases hr : rtime r < t
    · rw [show Q B = (∫⁻ w in B, f (Y.process t w) ∂P) by exact withDensity_apply _ hBm]
      have hE := population_future_reward_on_history Y hY hM x (rtime r) (t-rtime r) B hB f hf
      rw [add_tsub_cancel_of_le hr.le] at hE
      rw [hE]
      calc
        _ ≤ ∫⁻ _ in B, K ∂P := by
          apply lintegral_mono_ae
          apply (ae_restrict_iff' hBm).2
          exact Filter.Eventually.of_forall fun w hw => hBound (rtime r) hr _ (hBA hw).2
        _ = _ := by rw [lintegral_const,Measure.restrict_apply_univ]
    · have h : B = ∅ := by apply eq_empty_iff_forall_notMem.2; exact fun w hw => hr (hBA hw).1
      simp [h]
  have h := Kyprianou.Ch10.Grey.first_observation_two_measure_bound P Q past hp hm A hA K hGeneral
  have hu : P (⋃ r, A r) ≤ (1 : Mass) := by
    rw [← measure_univ (μ := P)]
    exact measure_mono (subset_univ _)
  exact h.trans (by simpa using mul_le_mul' (le_refl K) hu)
