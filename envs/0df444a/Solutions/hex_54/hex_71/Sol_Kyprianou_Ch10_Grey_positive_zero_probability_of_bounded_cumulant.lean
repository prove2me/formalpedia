-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.positive_zero_probability_of_bounded_cumulant
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T10:56:34.799633+00:00
-- url     : https://prove2.me/submissions/18e2a635-d280-4c84-a8c2-c913a394a4ed

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Theorems.hex_cf.hex_ea.Thm_Kyprianou_Ch10_Grey_laplace_parameter_infinity_recovers_zero_mass
import Mathlib.Topology.Instances.ENNReal.Lemmas

set_option autoImplicit false
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem solution {Ω : Type*} [MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (u : Time → ℝ) (x t : Time) {b : ℝ}
    (hn : ∀ θ, 0 ≤ u θ) (hb : ∀ θ, u θ ≤ b)
    (hL : ∀ θ : Time, laplace Y x t θ =
      expNegMass (Real.toNNReal (u θ)) (x : Mass)) :
    0 < Y.law x {w | Y.process t w = 0} := by
  have he (θ : Time) : ENNReal.ofReal (Real.exp (-(b * (x : ℝ)))) ≤ laplace Y x t θ := by
    simp only [hL,expNegMass,ENNReal.coe_ne_top,if_false,ENNReal.coe_toReal,
      Real.coe_toNNReal _ (hn θ)]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (neg_le_neg (mul_le_mul_of_nonneg_right (hb θ) x.coe_nonneg)))
  exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).trans_le <|
    ge_of_tendsto' (Kyprianou.Ch10.Grey.laplace_parameter_infinity_recovers_zero_mass Y x t) he
