-- Prove2me | solution 1 for dyadicRHS_ENNReal_half_step
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:08:21.734819+00:00
-- url     : https://prove2.me/submissions/191d581a-ca68-48d4-871d-284aab76ad0b

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy

set_option autoImplicit false
open Set Metric Real MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
variable {A : Type*} [PseudoMetricSpace A]
theorem _root_.solution {s : Set A} {D : ℝ} {K : ℕ}
    (hD : 0 < D) :
    dyadicRHS_ENNReal s (D / 2) K + ENNReal.ofReal (D / 2) * dudleyIntegrand (D / 2) s ≤
    dyadicRHS_ENNReal s D (K + 1) := by
  -- Key: (D/2) * 2^{-(k+1)} = D * 2^{-(k+2)} allows reindexing
  apply le_of_eq
  unfold dyadicRHS_ENNReal

  have h2ne : (2 : ℝ) ≠ 0 := by norm_num

  have h_half_tail : (D / 2) * (2 : ℝ) ^ (-(K : ℤ)) = D * (2 : ℝ) ^ (-((K : ℤ) + 1)) := by
    rw [show -((K : ℤ) + 1) = -(K : ℤ) + (-1) by ring]
    rw [zpow_add₀ h2ne, zpow_neg_one]
    ring

  -- Split RHS sum: range (K+1) = {0} ∪ {1, ..., K}
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero]

  -- Rewrite LHS tail and extra terms
  have h_tail_eq : ENNReal.ofReal ((D / 2) * (2 : ℝ) ^ (-(K : ℤ))) *
      dudleyIntegrand ((D / 2) * (2 : ℝ) ^ (-(K : ℤ))) s =
      ENNReal.ofReal (D * (2 : ℝ) ^ (-((K : ℤ) + 1))) *
      dudleyIntegrand (D * (2 : ℝ) ^ (-((K : ℤ) + 1))) s := by
    rw [h_half_tail]

  have h_extra_eq : ENNReal.ofReal (D / 2) * dudleyIntegrand (D / 2) s =
      ENNReal.ofReal D * (ENNReal.ofReal ((2 : ℝ) ^ (-(1 : ℤ))) *
        dudleyIntegrand (D * (2 : ℝ) ^ (-(1 : ℤ))) s) := by
    rw [zpow_neg_one]
    have hD2 : D / 2 = D * 2⁻¹ := by ring
    rw [hD2]
    rw [ENNReal.ofReal_mul (le_of_lt hD)]
    ring

  -- Rewrite LHS sum via (D/2) * 2^{-(k+1)} = D * 2^{-(k+2)}
  have h_sum_transform :
      ENNReal.ofReal (D / 2) * ∑ k ∈ Finset.range K,
        ENNReal.ofReal ((2 : ℝ) ^ (-((k : ℤ) + 1))) *
          dudleyIntegrand ((D / 2) * (2 : ℝ) ^ (-((k : ℤ) + 1))) s =
      ENNReal.ofReal D * ∑ k ∈ Finset.range K,
        ENNReal.ofReal ((2 : ℝ) ^ (-(((k : ℤ) + 1) + 1))) *
          dudleyIntegrand (D * (2 : ℝ) ^ (-(((k : ℤ) + 1) + 1))) s := by
    -- Factor out D/2 = D * 2^{-1}
    have hD2 : D / 2 = D * 2⁻¹ := by ring
    rw [hD2, ENNReal.ofReal_mul (le_of_lt hD)]
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    -- Key identities
    have harg_eq : D * 2⁻¹ * (2 : ℝ) ^ (-((k : ℤ) + 1)) = D * (2 : ℝ) ^ (-((k : ℤ) + 1 + 1)) := by
      have h1 : -((k : ℤ) + 1 + 1) = -((k : ℤ) + 1) + (-1) := by ring
      rw [h1, zpow_add₀ h2ne, zpow_neg_one]
      ring
    have hcoef_eq : (2 : ℝ)⁻¹ * (2 : ℝ) ^ (-((k : ℤ) + 1)) = (2 : ℝ) ^ (-((k : ℤ) + 1 + 1)) := by
      have h1 : -((k : ℤ) + 1 + 1) = -((k : ℤ) + 1) + (-1) := by ring
      rw [h1, zpow_add₀ h2ne, zpow_neg_one, mul_comm]
    -- Transform via algebraic identities
    rw [harg_eq]
    rw [mul_assoc (ENNReal.ofReal D) (ENNReal.ofReal 2⁻¹) _]
    congr 1
    rw [← mul_assoc]
    congr 1
    rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2⁻¹), hcoef_eq]

  -- Now combine everything
  rw [h_sum_transform, h_tail_eq, h_extra_eq]

  -- Rearrange terms using associativity and commutativity
  rw [mul_add, add_assoc, add_assoc]
  congr 1
  rw [add_comm]
  simp only [zero_add, Int.reduceNeg, Nat.cast_add, Nat.cast_one]
