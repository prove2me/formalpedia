-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.actual_forward_laplace_volterra
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T19:17:39.646475+00:00
-- url     : https://prove2.me/submissions/bbfd70ef-7dfd-49bd-a879-a26eadddccce

import Theorems.hex_23.hex_91.Thm_Kyprianou_Ch10_LampertiRepair_right_continuous_mass_path_jointly_measurable
import Theorems.hex_a6.hex_7b.Thm_Kyprianou_Ch10_LampertiRepair_compensated_mean_gives_forward_volterra
import Theorems.hex_31.hex_04.Thm_Kyprianou_Ch10_LampertiRepair_actual_forward_compensated_mean
import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Instances.NNReal.Lemmas

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution
    {Ω : Type} [m : MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
    (hX : Levy.HasLevyLaw X) (T : Mechanism.Parameters) (kill : Ω → Mass)
    (hM : Measurable kill) (hI : IndependentKilling X kill)
    (hK : HasKilledLaplaceExponent X kill T)
    (hSect : ∀ t, Measurable (fun w => lampertiForward X kill w t))
    (hRight : ∀ w t, ContinuousWithinAt (lampertiForward X kill w) (Ici t) t)
    (x u q : Time) (hx : 0 < (x : ℝ)) (hq : 0 < (q : ℝ))
    (hExp : Killing.HasExponentialKilling (X.law x) kill T.killing) :
    let Y (t : Time) (w : Ω) := lampertiForward X kill w t
    let P := X.law x
    (∫ w, (expNegMass q (Y u w)).toReal ∂P) =
      Real.exp (-((q : ℝ)*(x : ℝ))) + Mechanism.psi T q *
        (∫ s in Ioc (0 : ℝ) (u : ℝ), ∫ w, (Y (Real.toNNReal s) w).toReal *
          (expNegMass q (Y (Real.toNNReal s) w)).toReal ∂P) := by
  let Y (t : Time) (w : Ω) := lampertiForward X kill w t
  let P := X.law x
  letI : IsProbabilityMeasure P := X.probability x
  have hJ := Kyprianou.Ch10.LampertiRepair.right_continuous_mass_path_jointly_measurable Y hSect hRight
  have hYS (w : Ω) : Measurable (fun t => Y t w) :=
    hJ.comp (measurable_id.prodMk measurable_const)
  have hMean := Kyprianou.Ch10.LampertiRepair.actual_forward_compensated_mean X hX T kill hM hI hK hYS x u q hx hq hExp
  exact Kyprianou.Ch10.LampertiRepair.compensated_mean_gives_forward_volterra P Y hJ u q hq (Mechanism.psi T q) (x : ℝ) hMean
