-- Prove2me | solution 1 for Young.Hybrid.norm_wGen_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:14:16.595059+00:00
-- url     : https://prove2.me/submissions/ed15f0b8-78b1-4db0-aab8-5f4315150349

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
import Definitions.hex_a3.hex_97.Def_Young_Hybrid_MainKey
import Definitions.hex_31.hex_d4.Def_Young_Hybrid_MainPair
import Definitions.hex_9f.hex_37.Def_Young_Hybrid_MainReduce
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
import Definitions.hex_26.hex_94.Def_Young_Hybrid_Separation
import Definitions.hex_8b.hex_34.Def_Young_Hybrid_ShiftT
import Definitions.hex_c9.hex_de.Def_Young_Hybrid_SmoothCount
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_0f.hex_74.Def_Young_Hybrid_WHatDecay
import Definitions.hex_42.hex_25.Def_Young_Hybrid_WeightBil
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Theorems.hex_e4.hex_97.Thm_Young_Hybrid_mem_allPrim
import Mathlib

/-!
# The far part of the main-term difference (blueprint, Section 5.5)

The far weight `R_far` vanishes unless `m₁ − m₂ > 2^{J₀(g)}`. With `α` supported in a dyadic box
and `2^{J₀(g)} g ≥ 4 N₁ N₂ Lam`, such pairs have `log(m₁/m₂) > Lam`, so `W` is tiny there.
-/

open Finset Complex ArithmeticFunction
open scoped ComplexConjugate ArithmeticFunction.Moebius

namespace Young.Hybrid

















end Young.Hybrid



open Finset Complex ArithmeticFunction
open scoped ComplexConjugate ArithmeticFunction.Moebius
open Young
open Young.Hybrid

open scoped Classical in
/-- **Crude bound for `𝒲[h]`.** -/
theorem solution {B k g m₁ m₂ : ℕ} {h : ℕ → ℕ → ℕ → ℂ} {Kκ H : ℝ}
    (hκ : ∀ c, 1 ≤ c → c ≤ B → ‖kap0 c (k * g * (m₁ * m₂))‖ ≤ Kκ) (hH : ∀ d r c, ‖h d r c‖ ≤ H) :
    ‖wGen B k g m₁ m₂ h‖ ≤ #g.divisors * (B * (#(allPrim B) * (Kκ * H))) := by
  have hH0 : 0 ≤ H := (norm_nonneg _).trans (hH 0 0 0)
  unfold wGen
  refine (norm_sum_le _ _).trans ?_
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun d _ ↦ ?_
  rw [norm_mul]
  have hμ : ‖(μ d : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  refine (mul_le_of_le_one_left (norm_nonneg _) hμ).trans ?_
  refine (norm_sum_le _ _).trans ?_
  have hB : (B : ℝ) = #(Icc 1 B) := by simp
  rw [hB, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun r _ ↦ ?_
  refine (norm_sum_le _ _).trans ?_
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun x hx ↦ ?_
  have hc := (mem_allPrim.1 hx).1
  have hKκ : 0 ≤ Kκ := (norm_nonneg _).trans (hκ x.1 hc.1 hc.2)
  split_ifs
  ·
    have h1 : ‖indC m₁ m₂ (d * k * r)‖ ≤ 1 := by unfold indC; split_ifs <;> simp
    have h2 : ‖x.2 m₁ * conj (x.2 m₂)‖ ≤ 1 := by
      rw [norm_mul, RCLike.norm_conj]
      exact mul_le_one₀ (DirichletCharacter.norm_le_one _ _) (norm_nonneg _)
        (DirichletCharacter.norm_le_one _ _)
    rw [norm_mul, norm_mul, norm_mul]
    have h3 := hκ x.1 hc.1 hc.2
    have h4 := hH d r x.1
    calc ‖indC m₁ m₂ (d * k * r)‖ * ‖x.2 m₁ * conj (x.2 m₂)‖ * ‖kap0 x.1 (k * g * (m₁ * m₂))‖ *
          ‖h d r x.1‖ ≤ 1 * 1 * Kκ * H := by gcongr
      _ = Kκ * H := by ring
  · rw [norm_zero]
    exact mul_nonneg hKκ hH0
