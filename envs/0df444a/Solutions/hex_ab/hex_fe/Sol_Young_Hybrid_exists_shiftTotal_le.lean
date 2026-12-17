-- Prove2me | solution 1 for Young.Hybrid.exists_shiftTotal_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:41:51.442731+00:00
-- url     : https://prove2.me/submissions/4bca51ff-eb79-410f-8cb4-97e1e08d21e6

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
import Theorems.hex_32.hex_0d.Thm_Young_Hybrid_exists_hTot_le
import Theorems.hex_6d.hex_00.Thm_Young_Hybrid_integrable_phiLine_weight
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

/-- **The shifted term `O₊' = (1/2π) ∫ Φ(y) H_∞(y) dy`.** -/
theorem solution {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (w : YWeight) (n : ℕ) :
    ∃ Cn Cf Kp Cd Cs Cm Iφ : ℝ, 0 ≤ Cn ∧ 0 ≤ Cf ∧ 0 < Kp ∧ 1 ≤ Cd ∧ 1 ≤ Cs ∧ 1 ≤ Cm ∧ 0 ≤ Iφ ∧
    ∀ (T Bw : ℝ), 1 ≤ T → (∀ x, w.w x ≤ Bw) → ∀ (Q : ℝ) (k : ℕ), 1 ≤ Q → 1 ≤ k →
    ∀ (α : ℕ × ℕ → ℂ) (N N₁ N₂ : ℝ) (B J : ℕ), 1 ≤ N → 0 < N₁ → 0 < N₂ →
    BoxSupp α N₁ N₂ → N ≤ 8 * (N₁ * N₂) → N₁ * N₂ ≤ N → 1 ≤ B →
    4 * 2 ^ (J + 1) / (k * Q) ≤ B →
    ∀ Lam Kc D₀ : ℝ, 0 < Lam → 0 ≤ D₀ →
    32768 * N ^ 2 * (1024 * T * Lam ^ 2 + 1400 * Lam) / (k * Q ^ 2) ≤ Kc →
    (∀ (X R U C : ℝ) (ℓ : ℕ), 1 ≤ X → 1 ≤ R → 1 ≤ U → 1 ≤ C → 1 ≤ ℓ →
      X * R ^ 2 * ℓ * U ≤ Kc → X ≤ C → YoungBound allΘ R ℓ U (N / C) (D₀ / X)) →
    ‖1 / (2 * Real.pi) * ∫ t, phiLine (wDual w) ε t * hTot w Q T N ε k B J α t‖ ≤
      Iφ * shiftBound Cn Cf Kp Cd Cs Cm ε n T Bw Q k N B J Lam D₀ * ∑ x ∈ pairs N, ‖α x‖ ^ 2 := by
  obtain ⟨Cn, Cf, Kp, Cd, Cs, Cm, hCn, hCf, hKp, hCd, hCs, hCm, h⟩ :=
    exists_hTot_le hε hε1.le w n
  set Φw := fun t : ℝ ↦ ‖phiLine (wDual w) ε t‖ * (1 + ‖(ε : ℂ) + t * I‖) ^ 4 with hΦw
  have hint : Integrable Φw := integrable_phiLine_weight (wDual w) hε hε1
  refine ⟨Cn, Cf, Kp, Cd, Cs, Cm, 1 / (2 * Real.pi) * ∫ t, Φw t, hCn, hCf, hKp, hCd, hCs, hCm,
    mul_nonneg (by positivity) (integral_nonneg fun t ↦ by positivity), ?_⟩
  intro T Bw hT hB Q k hQ hk α N N₁ N₂ B J hN hN₁ hN₂ hα hN8 hNN hB1 hJB Lam Kc D₀ hLam hD₀ hKc hΔ
  set K := shiftBound Cn Cf Kp Cd Cs Cm ε n T Bw Q k N B J Lam D₀ * ∑ x ∈ pairs N, ‖α x‖ ^ 2
  have hpt : ∀ t, ‖phiLine (wDual w) ε t * hTot w Q T N ε k B J α t‖ ≤ Φw t * K := by
    intro t
    rw [norm_mul]
    have := h T Bw hT hB Q k hQ hk α N N₁ N₂ B J t hN hN₁ hN₂ hα hN8 hNN hB1 hJB Lam Kc D₀ hLam
      hD₀ hKc hΔ
    calc ‖phiLine (wDual w) ε t‖ * ‖hTot w Q T N ε k B J α t‖
        ≤ ‖phiLine (wDual w) ε t‖ * ((1 + ‖(ε : ℂ) + t * I‖) ^ 4 *
            shiftBound Cn Cf Kp Cd Cs Cm ε n T Bw Q k N B J Lam D₀ * ∑ x ∈ pairs N, ‖α x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left this (norm_nonneg _)
      _ = Φw t * K := by simp only [hΦw, K]; ring
  rw [norm_mul]
  have h1 : ‖(1 / (2 * Real.pi) : ℂ)‖ = 1 / (2 * Real.pi) := by
    rw [norm_div, norm_one, Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  have h2 := norm_integral_le_of_norm_le (hint.mul_const K) (Filter.Eventually.of_forall hpt)
  rw [integral_mul_const] at h2
  calc ‖(1 / (2 * Real.pi) : ℂ)‖ * ‖∫ t, phiLine (wDual w) ε t * hTot w Q T N ε k B J α t‖
      ≤ 1 / (2 * Real.pi) * ((∫ t, Φw t) * K) := by
        rw [h1]; exact mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by simp only [K]; ring
