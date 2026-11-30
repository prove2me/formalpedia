-- Prove2me | solution 1 for Kyprianou.Ch05.nonnegativeLaplaceZeroAtomOfVanishingV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T08:57:52.412949+00:00
-- url     : https://prove2.me/submissions/9e54f712-2e95-48ec-aa3c-393b9e5a82c8

import Theorems.hex_b6.hex_e5.Thm_AvramDividend_Classical_nonnegative_laplace_transform_atom_zero_limit_nat
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch05 Classical

theorem solution
    {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega)
    [IsProbabilityMeasure P] (D : Omega → ℝ) (hD : AEMeasurable D P)
    (hNonneg : ∀ᵐ w ∂P, 0 ≤ D w) (c : ℝ) (hc : 0 ≤ c) (hc1 : c < 1)
    (hL : ∀ n : ℕ, (∫ w, Real.exp (-(n : ℝ)*D w) ∂P) ≤ c^n) :
    P {w | D w = 0} = 0  := by
  let Z := hD.mk D
  have hZ := hD.measurable_mk
  have hZnon : ∀ᵐ w ∂P, 0 ≤ Z w := by
    filter_upwards [hD.ae_eq_mk,hNonneg] with w he hn
    change D w = Z w at he
    rwa [← he]
  have hlim := AvramDividend.Classical.nonnegative_laplace_transform_atom_zero_limit_nat
    P Z hZ hZnon
  have hBound (n : ℕ) : (∫ w, Real.exp ((n : ℝ)*(-Z w)) ∂P) ≤ c^n := by
    have he : (fun w => Real.exp (-(n : ℝ)*D w)) =ᵐ[P]
        fun w => Real.exp ((n : ℝ)*(-Z w)) := by
      filter_upwards [hD.ae_eq_mk] with w hw
      change D w = Z w at hw
      rw [← hw,neg_mul,mul_neg]
    rw [← integral_congr_ae he]
    exact hL n
  have h := le_of_tendsto_of_tendsto hlim (tendsto_pow_atTop_nhds_zero_of_lt_one hc hc1)
    (Eventually.of_forall hBound)
  have hm : MeasurableSet {w | Z w = 0} := hZ (measurableSet_singleton 0)
  have hInt : (∫ w, if Z w = 0 then (1 : ℝ) else 0 ∂P) =
      (P {w | Z w = 0}).toReal := by
    change (∫ w, {w | Z w = 0}.indicator (fun _ => (1 : ℝ)) w ∂P) = _
    rw [integral_indicator hm]
    simp [Measure.real]
  rw [hInt] at h
  have hset : {w | Z w = 0} =ᵐ[P] {w | D w = 0} := by
    filter_upwards [hD.ae_eq_mk] with w hw
    change D w = Z w at hw
    change (Z w = 0) = (D w = 0)
    rw [hw]
  rw [measure_congr hset] at h
  rw [← ENNReal.ofReal_toReal (measure_ne_top P _),
    le_antisymm h ENNReal.toReal_nonneg, ENNReal.ofReal_zero]
