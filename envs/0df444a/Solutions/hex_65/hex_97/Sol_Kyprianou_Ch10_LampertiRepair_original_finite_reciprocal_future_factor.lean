-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.original_finite_reciprocal_future_factor
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T18:25:53.52813+00:00
-- url     : https://prove2.me/submissions/2ebaf890-ef38-4e57-99ec-e96ad7929006

import Theorems.hex_62.hex_19.Thm_Kyprianou_Ch10_LampertiRepair_original_reciprocal_inverse_strong_markov_at_cap
import Theorems.hex_6a.hex_ce.Thm_Kyprianou_Ch10_LampertiRepair_stopped_future_factor_from_bounded_slices
import Theorems.hex_9e.hex_86.Thm_Kyprianou_Ch10_Bridges_reciprocal_inverse_measurable
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation
import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (levyNaturalPast)

theorem solution {Ω : Type} [m : MeasurableSpace Ω]
    (X : Levy.PositiveJumpPaths Ω) (T : Mechanism.Parameters) (kill : Ω → Mass)
    (x : ℝ) (u : Mass) (A : Set Ω)
    (hX : Levy.HasLevyLaw X) (hM : Measurable kill) (hI : IndependentKilling X kill)
    (hE : Killing.HasExponentialKilling (X.law x) kill T.killing)
    (hK : HasKilledLaplaceExponent X kill T)
    (hA0 : MeasurableSet A)
    (hA : ∀ r j : Time, r < j → MeasurableSet[levyNaturalPast X j]
      (A ∩ {w | Clock.inverse (Clock.reciprocal X.path w) u ≤ (r : Mass)})) :
    let θ := fun w => Clock.inverse (Clock.reciprocal X.path w) u
    let V := fun w t => X.path (θ w).toNNReal w - X.path ((θ w).toNNReal+t) w
    let Q := (X.law x).map (fun w t => X.path 0 w - X.path t w)
    ∀ C : Set (Time → ℝ), MeasurableSet C →
      X.law x ((A ∩ {w | θ w ≠ ⊤}) ∩ V ⁻¹' C) =
        X.law x (A ∩ {w | θ w ≠ ⊤}) * Q C := by
  let θ := fun w => Clock.inverse (Clock.reciprocal X.path w) u
  let τ (n : ℕ) := fun w => (min (θ w) (n : Mass)).toNNReal
  let Q := (X.law x).map (fun w t => X.path 0 w - X.path t w)
  let W (b : Ω → Time) := fun w t => X.path (b w) w - X.path (b w+t) w
  let V := W (fun w => (θ w).toNNReal)
  have hJoint : Measurable (fun z : Time × Ω => X.path z.1 z.2) :=
    AvramDividend.Classical.rightContinuous_measurable_sections_joint_evaluation X.path X.coordinate_measurable (fun w t => hX.1 w t)
  have hθ : Measurable θ := Kyprianou.Ch10.Bridges.reciprocal_inverse_measurable X hX u
  have hW (b : Ω → Time) (hb : Measurable b) : Measurable (W b) := by
    refine measurable_pi_lambda _ fun t => ?_
    exact (hJoint.comp (hb.prodMk measurable_id)).sub
      (hJoint.comp ((hb.add_const t).prodMk measurable_id))
  have hτ (n : ℕ) : Measurable (τ n) :=
    ENNReal.measurable_toNNReal.comp (hθ.min measurable_const)
  have hQ : Measurable (fun w t => X.path 0 w - X.path t w) :=
    measurable_pi_lambda _ fun t => (X.coordinate_measurable 0).sub (X.coordinate_measurable t)
  letI : IsProbabilityMeasure (X.law x) := X.probability x
  letI : IsProbabilityMeasure Q := Measure.isProbabilityMeasure_map hQ.aemeasurable
  apply Kyprianou.Ch10.LampertiRepair.stopped_future_factor_from_bounded_slices (X.law x) Q θ hθ A hA0 (fun n => W (τ n)) V (fun n => hW _ (hτ n))
  · intro n w hn
    simp [V,τ,W,min_eq_left hn]
  · intro n
    simpa only [ENNReal.coe_natCast] using Kyprianou.Ch10.LampertiRepair.original_reciprocal_inverse_strong_markov_at_cap X T kill x u (n : Time) A hX hM hI hE hK hA
