-- Prove2me | solution 1 for Kyprianou.Ch05.subordinatorZeroAtomLowerBoundOfLaplaceBoundV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T00:28:32.544968+00:00
-- url     : https://prove2.me/submissions/cd4b13ea-384f-464f-873b-a704194f0a81

import Theorems.hex_b6.hex_e5.Thm_AvramDividend_Classical_nonnegative_laplace_transform_atom_zero_limit_nat
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05 Classical

theorem solution
    {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega)
    [IsProbabilityMeasure P] (D : Omega → ℝ) (hD : AEMeasurable D P)
    (hNonneg : ∀ᵐ w ∂P, 0 ≤ D w) (c : ℝ)
    (hL : ∀ n : ℕ, c ≤ ∫ w, Real.exp (-(n : ℝ)*D w) ∂P) :
    c ≤ (P {w | D w = 0}).toReal  := by
  let Z := hD.mk D
  have hZ := hD.measurable_mk
  have hZnon : ∀ᵐ w ∂P, 0 ≤ Z w := by
    filter_upwards [hD.ae_eq_mk,hNonneg] with w he hn
    change D w = Z w at he
    rwa [← he]
  have hlim := AvramDividend.Classical.nonnegative_laplace_transform_atom_zero_limit_nat
    P Z hZ hZnon
  have hBound (n : ℕ) : c ≤ ∫ w, Real.exp ((n : ℝ)*(-Z w)) ∂P := by
    have he : (fun w => Real.exp (-(n : ℝ)*D w)) =ᵐ[P]
        fun w => Real.exp ((n : ℝ)*(-Z w)) := by
      filter_upwards [hD.ae_eq_mk] with w hw
      change D w = Z w at hw
      rw [← hw,neg_mul,mul_neg]
    rw [← integral_congr_ae he]
    exact hL n
  have h := ge_of_tendsto hlim (Eventually.of_forall hBound)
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
  rwa [measure_congr hset] at h
