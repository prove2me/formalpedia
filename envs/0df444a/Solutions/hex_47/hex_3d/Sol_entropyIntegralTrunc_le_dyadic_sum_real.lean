-- Prove2me | solution 1 for entropyIntegralTrunc_le_dyadic_sum_real
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:11:31.507653+00:00
-- url     : https://prove2.me/submissions/355b450a-2141-420b-a50e-954d86268726

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Theorems.hex_d6.hex_f1.Thm_entropyIntegralENNRealTrunc_lt_top
import Theorems.hex_19.hex_36.Thm_dyadicRHS_ENNReal_toReal
import Theorems.hex_fa.hex_ec.Thm_entropyIntegralENNRealTrunc_le_dyadic_sum

set_option autoImplicit false
open Set Metric Real MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
variable {A : Type*} [PseudoMetricSpace A]
theorem _root_.solution
    {s : Set A} (hs : TotallyBounded s)
    {D : ℝ} (hD : 0 < D)
    {K : ℕ} (hK : 1 ≤ K) :
    let δ := D * (2 : ℝ)^(-(K : ℤ))
    entropyIntegralTrunc s δ D ≤ dyadicRHS_real s D K := by
  intro δ
  -- Get the ENNReal inequality
  have h_ENNReal := entropyIntegralENNRealTrunc_le_dyadic_sum hs hD hK
  -- Both sides are finite
  have hδ_pos : 0 < δ := by positivity
  have h_lhs_finite : entropyIntegralENNRealTrunc s δ D ≠ ⊤ :=
    ne_top_of_lt (entropyIntegralENNRealTrunc_lt_top hδ_pos hs)
  have h_rhs_finite : dyadicRHS_ENNReal s D K ≠ ⊤ := by
    -- The RHS is a sum of products of ENNReal.ofReal terms, which are finite
    unfold dyadicRHS_ENNReal
    apply ne_top_of_lt
    apply ENNReal.add_lt_top.mpr
    constructor
    · apply ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      rw [ENNReal.sum_lt_top]
      intro k _
      apply ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      unfold dudleyIntegrand
      exact ENNReal.ofReal_lt_top
    · apply ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      unfold dudleyIntegrand
      exact ENNReal.ofReal_lt_top
  -- Convert to real
  have h_toReal := (ENNReal.toReal_le_toReal h_lhs_finite h_rhs_finite).mpr h_ENNReal
  unfold entropyIntegralTrunc
  calc (entropyIntegralENNRealTrunc s δ D).toReal
      ≤ (dyadicRHS_ENNReal s D K).toReal := h_toReal
    _ = dyadicRHS_real s D K := dyadicRHS_ENNReal_toReal hD
