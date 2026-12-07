-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.actual_finite_observed_raw_future_product
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T18:47:14.793739+00:00
-- url     : https://prove2.me/submissions/c019eeff-9bec-4eae-bb4c-91842b5658b3

import Theorems.hex_65.hex_97.Thm_Kyprianou_Ch10_LampertiRepair_original_finite_reciprocal_future_factor
import Theorems.hex_8e.hex_ae.Thm_Kyprianou_Ch10_LampertiRepair_stopped_readout_product_from_event_factors
import Theorems.hex_9e.hex_86.Thm_Kyprianou_Ch10_Bridges_reciprocal_inverse_measurable
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation
import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Process.Stopping
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (levyNaturalPast)

theorem solution {Ω S : Type} [m : MeasurableSpace Ω] [MeasurableSpace S]
    (X : Levy.PositiveJumpPaths Ω) (T : Mechanism.Parameters) (kill : Ω → Mass)
    (x : ℝ) (u : Mass) (F : Filtration Time m) (hF : ∀ t, F t = levyNaturalPast X t)
    (hX : Levy.HasLevyLaw X) (hM : Measurable kill) (hI : IndependentKilling X kill)
    (hE : Killing.HasExponentialKilling (X.law x) kill T.killing)
    (hK : HasKilledLaplaceExponent X kill T)
    (hθ : IsStoppingTime F.rightCont (fun w => Clock.inverse (Clock.reciprocal X.path w) u))
    (B : Set Ω) (H : Ω → S) (hB : MeasurableSet[hθ.measurableSpace] B)
    (hH : Measurable[hθ.measurableSpace] H) :
    let θ := fun w => Clock.inverse (Clock.reciprocal X.path w) u
    let V := fun w t => X.path (θ w).toNNReal w - X.path ((θ w).toNNReal+t) w
    let Q := (X.law x).map (fun w t => X.path 0 w - X.path t w)
    let R := (X.law x).restrict (B ∩ {w | θ w ≠ ⊤})
    R.map (fun w => (H w,V w)) = (R.map H).prod Q := by
  let θ := fun w => Clock.inverse (Clock.reciprocal X.path w) u
  let V := fun w t => X.path (θ w).toNNReal w - X.path ((θ w).toNNReal+t) w
  let Q := (X.law x).map (fun w t => X.path 0 w - X.path t w)
  let D := B ∩ {w | θ w ≠ ⊤}
  have hθm : Measurable θ := Kyprianou.Ch10.Bridges.reciprocal_inverse_measurable X hX u
  have hJ : Measurable (fun z : Time × Ω => X.path z.1 z.2) :=
    AvramDividend.Classical.rightContinuous_measurable_sections_joint_evaluation X.path X.coordinate_measurable (fun w t => hX.1 w t)
  have hτ : Measurable (fun w => (θ w).toNNReal) := ENNReal.measurable_toNNReal.comp hθm
  have hV : Measurable V := measurable_pi_lambda _ fun t =>
    (hJ.comp (hτ.prodMk measurable_id)).sub (hJ.comp ((hτ.add_const t).prodMk measurable_id))
  have hQ : Measurable (fun w t => X.path 0 w - X.path t w) :=
    measurable_pi_lambda _ fun t => (X.coordinate_measurable 0).sub (X.coordinate_measurable t)
  letI : IsProbabilityMeasure (X.law x) := X.probability x
  letI : IsProbabilityMeasure Q := Measure.isProbabilityMeasure_map hQ.aemeasurable
  apply Kyprianou.Ch10.LampertiRepair.stopped_readout_product_from_event_factors (X.law x) Q D H V (hH.mono hθ.measurableSpace_le le_rfl) hV
  intro A C hA hC
  let A' := H ⁻¹' A ∩ B
  have hA' : MeasurableSet[hθ.measurableSpace] A' := (hH hA).inter hB
  have hA0 : MeasurableSet A' := hθ.measurableSpace_le _ hA'
  have hCut (r j : Time) (h : r < j) : MeasurableSet[levyNaturalPast X j]
      (A' ∩ {w | θ w ≤ (r : Mass)}) := by
    have HJ : F.rightCont r ≤ levyNaturalPast X j := by
      rw [← hF, F.rightCont_eq]
      exact iInf₂_le j h
    exact HJ _ (((hθ.measurableSet A').mp hA').2 r)
  simpa only [D,A',← inter_assoc] using
    Kyprianou.Ch10.LampertiRepair.original_finite_reciprocal_future_factor X T kill x u A' hX hM hI hE hK hA0 hCut C hC
