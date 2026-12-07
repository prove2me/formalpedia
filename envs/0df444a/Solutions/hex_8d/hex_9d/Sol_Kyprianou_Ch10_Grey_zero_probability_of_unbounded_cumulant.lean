-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.zero_probability_of_unbounded_cumulant
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T10:53:03.713667+00:00
-- url     : https://prove2.me/submissions/cb5d2b9f-633f-4064-a53f-6960801e9fc2

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Theorems.hex_cf.hex_ea.Thm_Kyprianou_Ch10_Grey_laplace_parameter_infinity_recovers_zero_mass
import Mathlib.Topology.Instances.ENNReal.Lemmas

set_option autoImplicit false
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem solution {Ω : Type*} [MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (u : Time → ℝ) (x t : Time) (hx : 0 < x)
    (hn : ∀ θ, 0 ≤ u θ)
    (hL : ∀ θ : Time, laplace Y x t θ =
      expNegMass (Real.toNNReal (u θ)) (x : Mass))
    (hU : Tendsto u atTop atTop) :
    Y.law x {w | Y.process t w = 0} = 0 := by
  have hx' : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
  have hE := Real.tendsto_exp_atBot.comp (hU.atTop_mul_const_of_neg (neg_lt_zero.mpr hx'))
  have hE' := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hE
  have hLap0 : Tendsto (laplace Y x t) atTop (nhds (0 : Mass)) := by
    have hEq : laplace Y x t = fun θ => ENNReal.ofReal (Real.exp (u θ * -(x : ℝ))) := by
      funext θ
      simp [hL,expNegMass,Real.coe_toNNReal _ (hn θ),mul_neg]
    simpa only [hEq,Function.comp_def,ENNReal.ofReal_zero] using hE'
  exact tendsto_nhds_unique
    (Kyprianou.Ch10.Grey.laplace_parameter_infinity_recovers_zero_mass Y x t) hLap0
