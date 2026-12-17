-- Prove2me | solution 1 for Young.Hybrid.integrable_phiLine_weight
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:21:46.314078+00:00
-- url     : https://prove2.me/submissions/48eec996-2d2c-4010-b968-552371548bb8

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_77.hex_1b.Def_Young_Hybrid_Averaging
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_fd.hex_50.Def_Young_Hybrid_CharDetect
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_39.hex_73.Def_Young_Hybrid_ConductorSplit
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_35.hex_1b.Def_Young_Hybrid_DeltaSep
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_bd.hex_fd.Def_Young_Hybrid_DyadicPartition
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_9d.hex_07.Def_Young_Hybrid_GcdParam
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_ca.hex_40.Def_Young_Hybrid_Lemma54
import Definitions.hex_ce.hex_b9.Def_Young_Hybrid_MellinShift
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_fc.hex_57.Def_Young_Hybrid_Prop53Bound
import Definitions.hex_87.hex_f8.Def_Young_Hybrid_Prop53Chars
import Definitions.hex_b0.hex_f8.Def_Young_Hybrid_Prop53Expand
import Definitions.hex_5e.hex_7c.Def_Young_Hybrid_Prop53Regroup
import Definitions.hex_15.hex_24.Def_Young_Hybrid_Prop53Sep
import Definitions.hex_7e.hex_d8.Def_Young_Hybrid_Prop53Shift
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_ff.hex_34.Def_Young_Hybrid_SInfty
import Definitions.hex_0f.hex_86.Def_Young_Hybrid_SInftyCount
import Definitions.hex_32.hex_fa.Def_Young_Hybrid_SInftyDetect
import Definitions.hex_64.hex_d3.Def_Young_Hybrid_SInftyDual
import Definitions.hex_70.hex_57.Def_Young_Hybrid_SInftyFam
import Definitions.hex_85.hex_5f.Def_Young_Hybrid_SInftyLine
import Definitions.hex_b2.hex_96.Def_Young_Hybrid_SInftyMainShift
import Definitions.hex_14.hex_90.Def_Young_Hybrid_SInftyNear
import Definitions.hex_45.hex_21.Def_Young_Hybrid_SInftyPieces
import Definitions.hex_04.hex_fe.Def_Young_Hybrid_SInftyPrim
import Definitions.hex_f8.hex_1c.Def_Young_Hybrid_SInftyReduce
import Definitions.hex_7b.hex_d0.Def_Young_Hybrid_SInftySep
import Definitions.hex_c1.hex_e6.Def_Young_Hybrid_SInftyTotal
import Definitions.hex_26.hex_94.Def_Young_Hybrid_Separation
import Definitions.hex_8b.hex_34.Def_Young_Hybrid_ShiftT
import Definitions.hex_c9.hex_de.Def_Young_Hybrid_SmoothCount
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_0f.hex_74.Def_Young_Hybrid_WHatDecay
import Definitions.hex_42.hex_25.Def_Young_Hybrid_WeightBil
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Theorems.hex_c8.hex_b1.Thm_Young_Hybrid_continuous_phiLine
import Theorems.hex_23.hex_78.Thm_Young_Hybrid_integrable_of_decay
import Theorems.hex_9c.hex_ea.Thm_Young_Hybrid_norm_phiLine_le_pow
import Mathlib

/-!
# The total shifted term `O₊'` (blueprint, Prop. 5.5 Step 9)

Summing the bound of `SInftyCount` over the gcd parameters `(g₁, g₂, e₁, e₂)` bounds `H_∞(y)`, and
the rapid decay of `Φ(y)` bounds `O₊' = (1/2π) ∫ Φ(y) H_∞(y) dy`.
-/

open Finset Complex MeasureTheory
open scoped ComplexConjugate

namespace Young.Hybrid



















section total
open ArithmeticFunction
open scoped ArithmeticFunction.Moebius



end total






end Young.Hybrid



open Finset Complex MeasureTheory
open scoped ComplexConjugate
open Young
open Young.Hybrid

/-- `∫ |Φ(y)| (1 + |ε + iy|)^4 dy < ∞`. -/
theorem solution (w : YWeight) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    Integrable fun y : ℝ ↦ ‖phiLine w ε y‖ * (1 + ‖(ε : ℂ) + y * I‖) ^ 4 := by
  obtain ⟨K, hK⟩ := norm_phiLine_le_pow w hε hε1 6
  have hc : Continuous fun y : ℝ ↦ ((‖phiLine w ε y‖ * (1 + ‖(ε : ℂ) + y * I‖) ^ 4 : ℝ) : ℂ) := by
    refine Complex.continuous_ofReal.comp ?_
    exact (continuous_phiLine w hε hε1).norm.mul ((continuous_const.add (continuous_const.add
      (Complex.continuous_ofReal.mul continuous_const)).norm).pow 4)
  have h := integrable_of_decay hc (K := 16 * K) (p := 2) le_rfl fun y ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hs : 1 + ‖(ε : ℂ) + y * I‖ ≤ 2 * (1 + |y|) := by
      have := Complex.norm_le_abs_re_add_abs_im ((ε : ℂ) + y * I)
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero, add_im, mul_im, zero_add] at this
      rw [abs_of_pos hε] at this
      linarith [abs_nonneg y]
    have h1 : (1 + ‖(ε : ℂ) + y * I‖) ^ 4 ≤ 16 * (1 + |y|) ^ 4 := by
      calc (1 + ‖(ε : ℂ) + y * I‖) ^ 4 ≤ (2 * (1 + |y|)) ^ 4 :=
            pow_le_pow_left₀ (by positivity) hs 4
        _ = 16 * (1 + |y|) ^ 4 := by ring
    have h2 := hK y
    calc ‖phiLine w ε y‖ * (1 + ‖(ε : ℂ) + y * I‖) ^ 4 * (1 + |y|) ^ 2
        ≤ ‖phiLine w ε y‖ * (16 * (1 + |y|) ^ 4) * (1 + |y|) ^ 2 := by gcongr
      _ = 16 * (‖phiLine w ε y‖ * (1 + |y|) ^ 6) := by ring
      _ ≤ 16 * K := by gcongr
  have := h.norm
  refine this.congr (Filter.Eventually.of_forall fun y ↦ ?_)
  simp only [Complex.norm_real, Real.norm_eq_abs]
  exact abs_of_nonneg (by positivity)
