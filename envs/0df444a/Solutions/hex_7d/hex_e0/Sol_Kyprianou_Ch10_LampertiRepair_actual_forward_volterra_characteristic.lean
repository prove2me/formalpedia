-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.actual_forward_volterra_characteristic
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T19:18:53.287624+00:00
-- url     : https://prove2.me/submissions/6d4f901d-30cf-447c-8e34-809b0303cce4

import Theorems.hex_80.hex_ac.Thm_Kyprianou_Ch10_LampertiRepair_actual_forward_laplace_volterra
import Theorems.hex_7f.hex_65.Thm_Kyprianou_Ch10_LampertiRepair_volterra_laplace_affine_from_characteristics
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
    (hJoint : Measurable (fun z : Time × Ω => lampertiForward X kill z.2 z.1))
    (hRight : ∀ w t, ContinuousWithinAt (lampertiForward X kill w) (Ici t) t)
    (x : Time) (hx : 0 < x)
    (hExp : Killing.HasExponentialKilling (X.law x) kill T.killing)
    (q a H : ℝ) (hq : 0 < q) (ha : 0 ≤ a) (haH : a < H)
    (y : ℝ → ℝ) (hy0 : y 0 = q)
    (hy : ∀ t ∈ Icc 0 H, 0 < y t ∧
      HasDerivWithinAt y (-(Mechanism.psi T (Real.toNNReal (y t)))) (Icc 0 H) t) :
    (∫ w, (expNegMass (Real.toNNReal q) (lampertiForward X kill w (Real.toNNReal a))).toReal ∂X.law x) =
      Real.exp (-(y a*(x : ℝ))) := by
  let Y (t : Time) (w : Ω) := lampertiForward X kill w t
  let P := X.law x
  letI : IsProbabilityMeasure P := X.probability x
  have hS (t : Time) : Measurable (Y t) :=
    hJoint.comp (measurable_const.prodMk measurable_id)
  have hp : ∀ (q : ℝ), 0 < q → ∀ t : Time,
      (∫ w, (expNegMass (Real.toNNReal q) (Y t w)).toReal ∂P) =
        Real.exp (-(q*(x : ℝ))) + Mechanism.psi T q.toNNReal *
          (∫ s in Ioc (0 : ℝ) (t : ℝ), ∫ w,
            (Y (Real.toNNReal s) w).toReal * Real.exp (-(q*(Y (Real.toNNReal s) w).toReal)) ∂P) := by
    intro q hq t
    have H := Kyprianou.Ch10.LampertiRepair.actual_forward_laplace_volterra X hX T kill hM hI hK hS hRight x t (Real.toNNReal q)
      (NNReal.coe_pos.mpr hx) (by rwa [Real.coe_toNNReal _ hq.le]) hExp
    have eq (z : Mass) : z.toReal * (expNegMass (Real.toNNReal q) z).toReal =
        z.toReal * Real.exp (-(q*z.toReal)) := by
      by_cases hz : z = ⊤
      · simp [hz]
      simp only [expNegMass,hz,if_false,ENNReal.toReal_ofReal (Real.exp_nonneg _),
        Real.coe_toNNReal _ hq.le]
    simpa only [Real.coe_toNNReal _ hq.le,Y,P,eq] using H
  exact Kyprianou.Ch10.LampertiRepair.volterra_laplace_affine_from_characteristics P Y hJoint (Eventually.of_forall hRight) (x : ℝ)
    (fun z : ℝ => Mechanism.psi T z.toNNReal) hp q a H hq ha haH y hy0 hy
