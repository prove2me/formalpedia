-- Prove2me | solution 1 for Kyprianou.Ch05.cosineExponentialNormalisedRestrictionBoundV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T20:28:29.042142+00:00
-- url     : https://prove2.me/submissions/9de1d3da-4599-496c-9de4-07835578e7f9

import Mathlib
import Theorems.hex_19.hex_44.Thm_Kyprianou_Ch05_finiteRestrictionNormalisedProbabilityV1
import Theorems.hex_0e.hex_d0.Thm_Kyprianou_Ch05_exponentialCosineJensenV1
open MeasureTheory Filter Set
open scoped ENNReal
set_option autoImplicit false
theorem solution
    (ν : Measure ℝ) (s : Set ℝ)
    (h0 : ν s ≠ 0) (htop : ν s ≠ ⊤)
    (t : ℝ) (ht : 0 ≤ t) (u : ℝ)
    (hi : Integrable (fun z => 1 - Real.cos (u * z)) ν) :
    Real.exp (-2 * t * (∫ z, 1 - Real.cos (u * z) ∂ν)) ≤
      ∫ z, Real.exp (-2 * t * ((ν s).toReal * (1 - Real.cos (u * z))))
        ∂((ν s)⁻¹ • ν.restrict s) := by
  let μ : Measure ℝ := (ν s)⁻¹ • ν.restrict s
  let m := (ν s).toReal
  letI : IsProbabilityMeasure μ :=
    Kyprianou.Ch05.finiteRestrictionNormalisedProbabilityV1 ν s h0 htop
  have hm : 0 < m := ENNReal.toReal_pos h0 htop
  have hscale : m * (∫ z, 1 - Real.cos (u * z) ∂μ) =
      ∫ z in s, 1 - Real.cos (u * z) ∂ν := by
    dsimp [μ]
    rw [integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
    change m * (m⁻¹ * _) = _
    rw [← mul_assoc, mul_inv_cancel₀ hm.ne', one_mul]
  have hmono := integral_mono_measure (Measure.restrict_le_self (s := s))
    (Eventually.of_forall fun z => sub_nonneg.mpr (Real.cos_le_one (u * z))) hi
  have hcompare : -2 * t * (∫ z, 1 - Real.cos (u * z) ∂ν) ≤
      -(2 * t * m) * (∫ z, 1 - Real.cos (u * z) ∂μ) := by
    calc
      _ ≤ -2 * t * (∫ z in s, 1 - Real.cos (u * z) ∂ν) :=
        mul_le_mul_of_nonpos_left hmono (by linarith)
      _ = _ := by rw [← hscale]; ring
  have hJ := Kyprianou.Ch05.exponentialCosineJensenV1 μ (2 * t * m)
    (by positivity) u
  refine (Real.exp_le_exp.mpr hcompare).trans (hJ.trans_eq ?_)
  apply integral_congr_ae
  filter_upwards with z
  congr 1
  ring

