-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.original_reciprocal_inverse_strong_markov_at_cap
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T18:22:49.910559+00:00
-- url     : https://prove2.me/submissions/fdfcca8e-ca0d-44fa-b60c-30f19b693239

import Theorems.hex_27.hex_07.Thm_Kyprianou_Ch10_LampertiRepair_avram_strong_markov_at_capped_extended_clock
import Theorems.hex_b6.hex_04.Thm_Kyprianou_Ch10_LampertiRepair_original_reciprocal_inverse_is_stopping_time
import Theorems.hex_2d.hex_18.Thm_Kyprianou_Ch10_LampertiRepair_avram_levy_retains_law_in_right_continuous_history
import Theorems.hex_dd.hex_c1.Thm_Kyprianou_Ch10_LampertiRepair_centred_original_raw_driver_is_avram_model
import Theorems.hex_bf.hex_ab.Thm_Kyprianou_Ch10_LampertiRepair_original_driver_raw_laplace_from_independent_killing
import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Mathlib.Probability.Process.Stopping
import Mathlib.Tactic.Ring

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (levyNaturalPast)
open AvramDividend.Classical

theorem solution {Ω : Type} [m : MeasurableSpace Ω]
    (X : Levy.PositiveJumpPaths Ω) (T : Mechanism.Parameters) (kill : Ω → Mass)
    (x : ℝ) (u : Mass) (n : Time) (A : Set Ω)
    (hX : Levy.HasLevyLaw X) (hM : Measurable kill) (hI : IndependentKilling X kill)
    (hE : Killing.HasExponentialKilling (X.law x) kill T.killing)
    (hK : HasKilledLaplaceExponent X kill T)
    (hA : ∀ r j : Time, r < j → MeasurableSet[levyNaturalPast X j]
      (A ∩ {w | Clock.inverse (Clock.reciprocal X.path w) u ≤ (r : Mass)})) :
    let θ := fun w => Clock.inverse (Clock.reciprocal X.path w) u
    let τ := fun w => (min (θ w) (n : Mass)).toNNReal
    let B := A ∩ {w | θ w ≤ (n : Mass)}
    (X.law x).map (fun w => (B.indicator (fun _ : Ω => (1 : ℝ)) w,
       fun t : Time => X.path (τ w) w - X.path (τ w + t) w)) =
       ((X.law x).map (B.indicator (fun _ : Ω => (1 : ℝ)))).prod
         ((X.law x).map (fun w t => X.path 0 w - X.path t w)) := by
  let θ := fun w => Clock.inverse (Clock.reciprocal X.path w) u
  let τ := fun w => (min (θ w) (n : Mass)).toNNReal
  let B := A ∩ {w | θ w ≤ (n : Mass)}
  obtain ⟨F,L,hF,hLX,_⟩ := Kyprianou.Ch10.LampertiRepair.centred_original_raw_driver_is_avram_model X T hX x (Kyprianou.Ch10.LampertiRepair.original_driver_raw_laplace_from_independent_killing X kill T x hM hI hE hK)
  obtain ⟨L',hLX',_,_,_⟩ := Kyprianou.Ch10.LampertiRepair.avram_levy_retains_law_in_right_continuous_history L
  have hθ : IsStoppingTime F.rightCont θ := Kyprianou.Ch10.LampertiRepair.original_reciprocal_inverse_is_stopping_time X hX u F (fun r => (hF r).ge)
  have hAF (r : Time) : MeasurableSet[F.rightCont r] (A ∩ {w | θ w ≤ (r : Mass)}) := by
    rw [F.rightCont_eq]
    simp only [MeasurableSpace.measurableSet_iInf]
    intro j h
    rw [hF]
    exact hA r j h
  have h := Kyprianou.Ch10.LampertiRepair.avram_strong_markov_at_capped_extended_clock L' θ hθ A hAF n
  change (X.law x).map (fun w => (B.indicator (fun _ : Ω => (1 : ℝ)) w,
      fun t : Time => L'.X (τ w+t) w - L'.X (τ w) w)) =
      ((X.law x).map (B.indicator (fun _ : Ω => (1 : ℝ)))).prod
        ((X.law x).map (fun w t => L'.X t w)) at h
  simp only [hLX',hLX] at h
  have hEq (w : Ω) (t : Time) :
      X.path 0 w - X.path (τ w + t) w - (X.path 0 w - X.path (τ w) w) =
        X.path (τ w) w - X.path (τ w + t) w := by ring
  simpa only [hEq] using h
