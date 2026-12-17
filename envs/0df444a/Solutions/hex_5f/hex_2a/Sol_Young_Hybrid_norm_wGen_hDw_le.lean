-- Prove2me | solution 1 for Young.Hybrid.norm_wGen_hDw_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:25:37.837657+00:00
-- url     : https://prove2.me/submissions/0fbfe2d3-635a-4bc8-b0ec-ca68cedd5c76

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
import Theorems.hex_e4.hex_97.Thm_Young_Hybrid_mem_allPrim
import Theorems.hex_79.hex_d4.Thm_Young_Hybrid_sum_kap0_le
import Mathlib

/-!
# The diagonal terms of the main-term difference (blueprint, Section 5.5)

`Σ_{r ∣ m^∞} Σ_{χ, c r ≤ Y} |κ₀(c, K)| ≪_ε Y^{1+2ε} m^ε K^ε`, which bounds both diagonals.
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
/-- **Crude bound for the `𝒟` weight**, used on the diagonal. -/
theorem solution {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Y : ℝ) (k B : ℕ) (g m₁ m₂ : ℕ), k ≠ 0 → g ≠ 0 →
      k * g * (m₁ * m₂) ≠ 0 → 1 ≤ Y →
      ‖wGen B k g m₁ m₂ (hDw Y g)‖ ≤
        #g.divisors * (2 * (C * Y ^ (1 + 2 * ε) * ((k * g : ℕ) : ℝ) ^ ε *
          ((k * g * (m₁ * m₂) : ℕ) : ℝ) ^ ε)) := by
  obtain ⟨C, hC, h⟩ := sum_kap0_le hε hε1
  refine ⟨C, hC, fun Y k B g m₁ m₂ hk hg hK hY ↦ ?_⟩
  have hYc : Y / (g : ℝ) ≤ Y :=
    div_le_self (by linarith) (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hg)
  have hkg : k * g ≠ 0 := mul_ne_zero hk hg
  have hS := h B (k * g) (k * g * (m₁ * m₂)) Y hkg hK hY
  unfold wGen
  refine (norm_sum_le _ _).trans ?_
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun d hd ↦ ?_
  have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
  rw [norm_mul]
  have hμ : ‖(μ d : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  refine (mul_le_of_le_one_left (norm_nonneg _) hμ).trans ?_
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hS (by norm_num : (0 : ℝ) ≤ 2))
  rw [mul_sum]
  refine sum_le_sum fun r _ ↦ (norm_sum_le _ _).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun x hx ↦ ?_
  have hc1 : 1 ≤ x.1 := (mem_allPrim.1 hx).1.1
  split_ifs with h1 h2
  · have e1 : ‖indC m₁ m₂ (d * k * r)‖ ≤ 1 := by unfold indC; split_ifs <;> simp
    have e2 : ‖x.2 m₁ * conj (x.2 m₂)‖ ≤ 1 := by
      rw [norm_mul, RCLike.norm_conj]
      exact mul_le_one₀ (DirichletCharacter.norm_le_one _ _) (norm_nonneg _)
        (DirichletCharacter.norm_le_one _ _)
    have e3 : ‖hDw Y g d r x.1‖ ≤ 2 := by
      unfold hDw
      refine (norm_sub_le _ _).trans ?_
      have a : ‖(if ((x.1 * (d * r) : ℕ) : ℝ) ≤ Y then (1 : ℂ) else 0)‖ ≤ 1 := by
        split_ifs <;> simp
      have b : ‖(if ((r * x.1 : ℕ) : ℝ) ≤ Y / g then (1 : ℂ) else 0)‖ ≤ 1 := by
        split_ifs <;> simp
      linarith
    rw [norm_mul, norm_mul, norm_mul]
    calc ‖indC m₁ m₂ (d * k * r)‖ * ‖x.2 m₁ * conj (x.2 m₂)‖ * ‖kap0 x.1 (k * g * (m₁ * m₂))‖ *
          ‖hDw Y g d r x.1‖ ≤ 1 * 1 * ‖kap0 x.1 (k * g * (m₁ * m₂))‖ * 2 := by gcongr
      _ = 2 * ‖kap0 x.1 (k * g * (m₁ * m₂))‖ := by ring
  · -- `c r > Y`: the weight vanishes
    have hlt : Y < ((x.1 * r : ℕ) : ℝ) := not_le.1 fun h' ↦ h2 ⟨h1.1, h'⟩
    have e3 : hDw Y g d r x.1 = 0 := by
      unfold hDw
      have a : ¬ ((x.1 * (d * r) : ℕ) : ℝ) ≤ Y := by
        intro h'
        have : ((x.1 * r : ℕ) : ℝ) ≤ ((x.1 * (d * r) : ℕ) : ℝ) := by
          exact_mod_cast Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hd1)
        linarith
      have b : ¬ ((r * x.1 : ℕ) : ℝ) ≤ Y / g := by
        rw [mul_comm]; intro h'; linarith
      rw [if_neg a, if_neg b, sub_zero]
    rw [e3, mul_zero, norm_zero]; simp
  · rw [norm_zero]; positivity
  · rw [norm_zero]; positivity
