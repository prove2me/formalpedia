-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.actual_forward_residual_clock_joint_law
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T18:52:28.851924+00:00
-- url     : https://prove2.me/submissions/b3ccdce0-490b-40df-9e60-63fbb0e0a1ad

import Theorems.hex_0b.hex_07.Thm_Kyprianou_Ch10_LampertiRepair_actual_observed_raw_future_and_killing_product
import Theorems.hex_f8.hex_bf.Thm_Kyprianou_Ch10_LampertiRepair_residual_exponential_after_stopped_joint_product
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation
import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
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
    let H' := fun w => ((θ w).toNNReal,H w)
    let P := X.law x
    let Q := P.map (fun w t => X.path 0 w - X.path t w)
    let R := P.restrict (B ∩ {w | θ w ≠ ⊤})
    let E := P.map kill
    (R.restrict {w | ((θ w).toNNReal : Mass) < kill w}).map
      (fun w => ((H' w,V w), kill w - ((θ w).toNNReal : Mass))) =
       (((R.map H').withDensity (fun p => ENNReal.ofReal
         (Real.exp (-((T.killing : ℝ) * (p.1 : ℝ)))))).prod Q).prod E := by
  let θ := fun w => Clock.inverse (Clock.reciprocal X.path w) u
  let V := fun w t => X.path (θ w).toNNReal w - X.path ((θ w).toNNReal+t) w
  let H' := fun w => ((θ w).toNNReal,H w)
  let P := X.law x
  let Q := P.map (fun w t => X.path 0 w - X.path t w)
  let R := P.restrict (B ∩ {w | θ w ≠ ⊤})
  let E := P.map kill
  have ht : Measurable[hθ.measurableSpace] θ := hθ.measurable
  have ht' : Measurable[hθ.measurableSpace] (fun w => (θ w).toNNReal) :=
    ENNReal.measurable_toNNReal.comp ht
  have hh : Measurable[hθ.measurableSpace] H' := ht'.prodMk hH
  have hτ : Measurable (fun w => (θ w).toNNReal) := ht'.mono hθ.measurableSpace_le le_rfl
  have hJ : Measurable (fun p : Time × Ω => X.path p.1 p.2) :=
    AvramDividend.Classical.rightContinuous_measurable_sections_joint_evaluation X.path X.coordinate_measurable (fun w r => hX.1 w r)
  have hv : Measurable V := measurable_pi_lambda _ fun t =>
    (hJ.comp (hτ.prodMk measurable_id)).sub (hJ.comp ((hτ.add_const t).prodMk measurable_id))
  have hQ : Measurable (fun w t => X.path 0 w - X.path t w) :=
    measurable_pi_lambda _ fun t => (X.coordinate_measurable 0).sub (X.coordinate_measurable t)
  letI : IsProbabilityMeasure P := X.probability x
  letI : IsProbabilityMeasure Q := Measure.isProbabilityMeasure_map hQ.aemeasurable
  letI : IsProbabilityMeasure E := Measure.isProbabilityMeasure_map hM.aemeasurable
  letI : IsFiniteMeasure R := inferInstanceAs (IsFiniteMeasure (P.restrict (B ∩ {w | θ w ≠ ⊤})))
  have he : Killing.HasExponentialKilling E id T.killing := by
    intro t
    change (P.map kill) (Ioi (t : Mass)) = _
    rw [Measure.map_apply hM measurableSet_Ioi]
    exact hE t
  exact Kyprianou.Ch10.LampertiRepair.residual_exponential_after_stopped_joint_product R Q E T.killing he H' V kill Prod.fst
    (hh.mono hθ.measurableSpace_le le_rfl) hv hM measurable_fst
    (Kyprianou.Ch10.LampertiRepair.actual_observed_raw_future_and_killing_product X T kill x u F hF hX hM hI hE hK hθ B H' hB hh)
