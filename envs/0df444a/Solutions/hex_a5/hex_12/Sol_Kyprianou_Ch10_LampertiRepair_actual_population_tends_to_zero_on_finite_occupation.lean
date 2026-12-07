-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.actual_population_tends_to_zero_on_finite_occupation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T09:51:27.289877+00:00
-- url     : https://prove2.me/submissions/7e5412ff-ff7d-4323-a147-e4ed5c98a648

import Theorems.hex_43.hex_d9.Thm_Kyprianou_Ch10_Grey_joint_population_version
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Probability.Martingale.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Theorems.hex_f2.hex_a6.Thm_Kyprianou_Ch10_LampertiRepair_actual_population_exponential_martingale_converges_on_finite_occupation
import Theorems.hex_bf.hex_0f.Thm_Kyprianou_Ch10_LampertiRepair_physical_compensator_converges_on_finite_occupation
import Theorems.hex_03.hex_09.Thm_Kyprianou_Ch10_LampertiRepair_finite_occupation_and_laplace_limit_force_zero_population

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 650000

theorem solution
    {Ω : Type} [m : MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (hB : HasBranching Y) (hM : HasPathMarkov Y) (hY : HasCadlagPaths Y)
    (T : Mechanism.Parameters) (hID : HasIdentifiedMechanism Y T) (x : Time) :
    ∀ᵐ w ∂Y.law x,
      (∫⁻ s in Ici (0 : ℝ), Y.process s.toNNReal w ∂volume) ≠ ⊤ →
      Tendsto (fun t : Time => Y.process t w) atTop (𝓝 0) := by
  obtain ⟨M,hRep,hLim⟩ :=
    Kyprianou.Ch10.LampertiRepair.actual_population_exponential_martingale_converges_on_finite_occupation Y hB hM hY T hID x 1 zero_lt_one
  obtain ⟨H,hH,hHExact⟩ := Kyprianou.Ch10.Grey.joint_population_version Y hY
  filter_upwards [hRep,hLim,hHExact x] with w hw hMw hVersion
  intro hFin
  obtain ⟨l,hl⟩ := hMw hFin
  have hMeas : Measurable (fun t : Time => Y.process t w) := by
    have H := hH.comp (measurable_id.prodMk (measurable_const (a := w)))
    convert H using 1
    funext t
    exact (hVersion t).symm
  have hBlim := Kyprianou.Ch10.LampertiRepair.physical_compensator_converges_on_finite_occupation
    (fun t => Y.process t w) hMeas 1 (Mechanism.psi T 1) hFin
  let B := ∫ r in Ioi (0 : ℝ), (Y.process r.toNNReal w).toReal *
    (Mechanism.psi T 1 * Real.exp (-(((1 : Time) : ℝ) * (Y.process r.toNNReal w).toReal)))
  have hE : Tendsto (fun t : Time => (expNegMass 1 (Y.process t w)).toReal) atTop (𝓝 (l+B)) := by
    apply (hl.add hBlim).congr
    intro t
    change M t w + _ = _
    rw [hw t,sub_add_cancel]
  exact (Kyprianou.Ch10.LampertiRepair.finite_occupation_and_laplace_limit_force_zero_population (fun t => Y.process t w) 1 zero_lt_one hFin (l+B) hE).2
