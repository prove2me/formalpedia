-- Prove2me | solution 1 for Young.Hybrid.norm_phiLine_le_pow
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:16:47.983844+00:00
-- url     : https://prove2.me/submissions/93040441-a5a2-410c-9208-ac1eb8203d39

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
import Theorems.hex_f1.hex_26.Thm_Young_Hybrid_line_ne_one
import Theorems.hex_f7.hex_29.Thm_Young_Hybrid_norm_eProd_le
import Theorems.hex_92.hex_ec.Thm_Young_Hybrid_norm_mellinW_le_pow
import Theorems.hex_2f.hex_cb.Thm_Young_Hybrid_norm_riemannZeta_le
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

/-- `|Φ(y)| (1 + |y|)^n ≤ K` for every `n`. -/
theorem solution (w : YWeight) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (n : ℕ) :
    ∃ K, ∀ y : ℝ, ‖phiLine w ε y‖ * (1 + |y|) ^ n ≤ K := by
  obtain ⟨KM, hKM⟩ := norm_mellinW_le_pow w hε (n + 1)
  obtain ⟨C, hC⟩ := norm_eProd_le hε
  set Z := (1 - ε)⁻¹ + 1 + 1 / ε
  refine ⟨KM * Z * max C 0, fun y ↦ ?_⟩
  set s : ℂ := ε + y * I
  have hsre : s.re = ε := by simp [s]
  have hsim : s.im = y := by simp [s]
  have hM := hKM s (by rw [hsre]) (by rw [hsre]; linarith)
  rw [hsim] at hM
  have hE : ‖eProd s‖ ≤ max C 0 := (hC s (by rw [hsre])).trans (le_max_left _ _)
  have hζ : ‖riemannZeta s‖ ≤ Z * (1 + |y|) := by
    have h := norm_riemannZeta_le hε (s := s) (by rw [hsre]) (line_ne_one hε1 y)
    have h1 : 1 - ε ≤ ‖s - 1‖ := by
      have := abs_re_le_norm (s - 1)
      rw [sub_re, hsre, one_re, abs_of_neg (by linarith)] at this
      linarith
    have h2 : ‖s - 1‖⁻¹ ≤ (1 - ε)⁻¹ := inv_anti₀ (by linarith) h1
    have h3 : ‖s‖ ≤ 1 + |y| := by
      have := Complex.norm_le_abs_re_add_abs_im s
      rw [hsre, hsim, abs_of_pos hε] at this; linarith
    have hy : 0 ≤ |y| := abs_nonneg y
    have hZ1 : 0 ≤ (1 - ε)⁻¹ := inv_nonneg.2 (by linarith)
    calc ‖riemannZeta s‖ ≤ ‖s - 1‖⁻¹ + 1 + ‖s‖ / ε := h
      _ ≤ (1 - ε)⁻¹ + 1 + (1 + |y|) / ε := by gcongr
      _ ≤ Z * (1 + |y|) := by
          simp only [Z]
          rw [add_mul, add_mul, div_eq_mul_inv, one_div]
          nlinarith [mul_nonneg hZ1 hy, inv_nonneg.2 hε.le]
  have hKM0 : 0 ≤ KM := le_trans (by positivity) hM
  calc ‖phiLine w ε y‖ * (1 + |y|) ^ n
      = ‖mellinW w s‖ * ‖riemannZeta s‖ * ‖eProd s‖ * (1 + |y|) ^ n := by
        simp only [phiLine, norm_mul, s]
    _ ≤ ‖mellinW w s‖ * (Z * (1 + |y|)) * max C 0 * (1 + |y|) ^ n := by gcongr
    _ = (‖mellinW w s‖ * (1 + |y|) ^ (n + 1)) * Z * max C 0 := by ring
    _ ≤ KM * Z * max C 0 := by gcongr
