-- Prove2me | solution 1 for Young.Hybrid.exists_bilin_restInf_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:31:44.497499+00:00
-- url     : https://prove2.me/submissions/583e8c0f-1f32-40dd-8426-9a70ed92b4fc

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
import Definitions.hex_26.hex_94.Def_Young_Hybrid_Separation
import Definitions.hex_8b.hex_34.Def_Young_Hybrid_ShiftT
import Definitions.hex_c9.hex_de.Def_Young_Hybrid_SmoothCount
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_0f.hex_74.Def_Young_Hybrid_WHatDecay
import Definitions.hex_42.hex_25.Def_Young_Hybrid_WeightBil
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Theorems.hex_a0.hex_9c.Thm_Young_Hybrid_bilin_restInf_eq
import Theorems.hex_99.hex_01.Thm_Young_Hybrid_exists_piece_le
import Theorems.hex_7f.hex_19.Thm_Young_Hybrid_pieceP_eq_zero_of_not_smooth
import Mathlib

/-!
# Counting the pieces of `H_∞` (blueprint, Prop. 5.5 Step 9)

For box-supported coefficients, a piece that is not far has `M ≍ M'` (the box size) and
`V ≪ M Λ` (`near_facts`).
-/

open Finset Complex
open scoped ComplexConjugate

namespace Young.Hybrid


















section bilin
open ArithmeticFunction
open scoped ArithmeticFunction.Moebius



end bilin

end Young.Hybrid



open Finset Complex
open scoped ComplexConjugate
open Young
open Young.Hybrid
open ArithmeticFunction
open scoped ArithmeticFunction.Moebius

open scoped Classical in
/-- **The bilinear form of `restInf` for one `g`**: the sum over all pieces. -/
theorem solution {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (w : YWeight) (n : ℕ) :
    ∃ Cn Cf Kp : ℝ, 0 ≤ Cn ∧ 0 ≤ Cf ∧ 0 < Kp ∧ ∀ (T Bw : ℝ), 1 ≤ T → (∀ x, w.w x ≤ Bw) →
    ∀ (Q : ℝ) (k g : ℕ), 1 ≤ Q → 1 ≤ k → 1 ≤ g →
    ∀ (A : ℕ × ℕ → ℂ) (N n₁ n₂ : ℝ) (B J Ii : ℕ) (t : ℝ), 0 < N → 0 < n₁ → 0 < n₂ →
    BoxSupp A n₁ n₂ → N ≤ 8 * (n₁ * n₂) → (⌊N⌋₊ : ℝ) * ⌊N⌋₊ ≤ 2 ^ Ii →
    4 * 2 ^ (J + 1) / (k * Q) ≤ B →
    ∀ Lam Kc D₀ : ℝ, 0 < Lam → 0 ≤ D₀ →
    32768 * g * (n₁ * n₂) ^ 2 * (1024 * T * Lam ^ 2 + 1400 * Lam) / (k * Q ^ 2) ≤ Kc →
    (∀ (X R U : ℝ) (ℓ : ℕ), 1 ≤ X → 1 ≤ R → 1 ≤ U → 1 ≤ ℓ → X ≤ g → X * R ^ 2 * ℓ * U ≤ Kc →
      YoungBound allΘ R ℓ U N (D₀ / X)) →
    ‖∑ u ∈ pairs N, ∑ v ∈ pairs N, A u * conj (A v) *
        restInf w Q T ε k B J g (u.1 * v.2) (v.1 * u.2) t‖ ≤
      ((#g.divisors : ℝ) * (J + 2 : ℕ) *
          (#((Icc 1 B).filter fun r ↦ ∀ p, p.Prime → p ∣ r → p ∣ k * g) : ℝ) * (Ii + 2 : ℕ)) *
        ((Cn * ((Nat.clog 2 B + 1 : ℕ) : ℝ) * (((g * k * B : ℕ) : ℝ)) ^ ε *
            ((2 : ℝ) ^ (J + 1)) ^ (3 * ε) * (((k * g : ℕ) : ℝ) * N) ^ (3 * ε) *
            (1 + ‖(ε : ℂ) + t * I‖) ^ 4 * Bw * (Q ^ 2 * k * T * D₀ / (g * N)) +
          (#(allPrim B) : ℝ) * (Kp * (Q * k) * (1 + k * B * B * Q) * B * (k * g * N ^ 4)) *
            (Cf * T / T ^ n / Lam ^ n) * (#(pairs N) : ℝ)) * ∑ u ∈ pairs N, ‖A u‖ ^ 2) := by
  obtain ⟨Cn, Cf, Kp, hCn, hCf, hKp, hP⟩ := exists_piece_le hε hε1 w n
  refine ⟨Cn, Cf, Kp, hCn, hCf, hKp, ?_⟩
  intro T Bw hT hB Q k g hQ hk hg A N n₁ n₂ B J Ii t hN n₁0 n₂0 hA hNM hI hJB Lam Kc D₀ hLam hD₀ hKc hΔ
  have hT0 : 0 < T := by linarith
  have hQ0 : 0 < Q := by linarith
  have hBw : 0 ≤ Bw := (w.nonneg 0).trans (hB 0)
  set S := ∑ u ∈ pairs N, ‖A u‖ ^ 2 with hS
  have hS0 : 0 ≤ S := sum_nonneg fun _ _ ↦ by positivity
  set E := (Cn * ((Nat.clog 2 B + 1 : ℕ) : ℝ) * (((g * k * B : ℕ) : ℝ)) ^ ε *
            ((2 : ℝ) ^ (J + 1)) ^ (3 * ε) * (((k * g : ℕ) : ℝ) * N) ^ (3 * ε) *
            (1 + ‖(ε : ℂ) + t * I‖) ^ 4 * Bw * (Q ^ 2 * k * T * D₀ / (g * N)) +
          (#(allPrim B) : ℝ) * (Kp * (Q * k) * (1 + k * B * B * Q) * B * (k * g * N ^ 4)) *
            (Cf * T / T ^ n / Lam ^ n) * (#(pairs N) : ℝ)) with hE
  -- each piece
  have hpiece : ∀ d ∈ g.divisors, ∀ j ∈ range (J + 2), ∀ r₀ ∈ Icc 1 B, ∀ i ∈ range (Ii + 2),
      ‖pieceP w Q T ε k g d r₀ A N B i j t‖ ≤
        if (∀ p, p.Prime → p ∣ r₀ → p ∣ k * g) then E * S else 0 := by
    intro d hd j hj r₀ hr₀ i _
    split_ifs with hsm
    swap
    · rw [pieceP_eq_zero_of_not_smooth w Q T ε d hsm, norm_zero]
    obtain ⟨hr1, hrB⟩ := mem_Icc.1 hr₀
    have hj' : j ≤ J + 1 := by have := mem_range.1 hj; omega
    have hpow : (2 : ℝ) ^ j ≤ 2 ^ (J + 1) := pow_le_pow_right₀ (by norm_num) hj'
    have hjB : 4 * 2 ^ j / (k * Q) ≤ (B : ℝ) :=
      le_trans (div_le_div_of_nonneg_right (by linarith) (by positivity)) hJB
    refine (hP T Bw hT hB Q k g d r₀ hQ hk (Nat.dvd_of_mem_divisors hd) hg hr1 A N n₁ n₂ B i j t
      hN n₁0 n₂0 hA hNM hrB hjB Lam Kc D₀ hLam hD₀ hKc hΔ).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ hS0
    have hrB' : (r₀ : ℝ) ≤ B := by exact_mod_cast hrB
    have hkQ : (0 : ℝ) ≤ k * Q := by positivity
    refine add_le_add ?_ ?_
    · have h1 : ((2 : ℝ) ^ j) ^ (3 * ε) ≤ ((2 : ℝ) ^ (J + 1)) ^ (3 * ε) :=
        Real.rpow_le_rpow (by positivity) hpow (by positivity)
      have h0 : 0 ≤ Cn * ((Nat.clog 2 B + 1 : ℕ) : ℝ) * (((g * k * B : ℕ) : ℝ)) ^ ε := by positivity
      have h2 : 0 ≤ (((k * g : ℕ) : ℝ) * N) ^ (3 * ε) * (1 + ‖(ε : ℂ) + t * I‖) ^ 4 * Bw *
          (Q ^ 2 * k * T * D₀ / (g * N)) := by
        lift N to NNReal using hN.le; lift T to NNReal using hT0.le; lift Bw to NNReal using hBw
        lift D₀ to NNReal using hD₀; positivity
      have := mul_le_mul_of_nonneg_left h1 h0
      have := mul_le_mul_of_nonneg_right this h2
      calc _ = Cn * ((Nat.clog 2 B + 1 : ℕ) : ℝ) * (((g * k * B : ℕ) : ℝ)) ^ ε *
            ((2 : ℝ) ^ j) ^ (3 * ε) * ((((k * g : ℕ) : ℝ) * N) ^ (3 * ε) *
            (1 + ‖(ε : ℂ) + t * I‖) ^ 4 * Bw * (Q ^ 2 * k * T * D₀ / (g * N))) := by ring
        _ ≤ _ := this
        _ = _ := by ring
    · have hf : 0 ≤ Cf * T / T ^ n / Lam ^ n :=
        div_nonneg (div_nonneg (mul_nonneg hCf hT0.le) (pow_nonneg hT0.le _)) (pow_nonneg hLam.le _)
      have h1 : (1 : ℝ) + k * r₀ * B * Q ≤ 1 + k * B * B * Q := by
        have : (k : ℝ) * r₀ * B * Q ≤ k * B * B * Q := by
          have : (k : ℝ) * r₀ ≤ k * B := mul_le_mul_of_nonneg_left hrB' (by positivity)
          have := mul_le_mul_of_nonneg_right this (Nat.cast_nonneg B)
          exact mul_le_mul_of_nonneg_right this hQ0.le
        linarith
      have h0 : 0 ≤ Kp * (Q * k) := mul_nonneg hKp.le (by positivity)
      have h3 : 0 ≤ (B : ℝ) * (k * g * N ^ 4) := by lift N to NNReal using hN.le; positivity
      have h4 := mul_le_mul_of_nonneg_left h1 h0
      have h5 := mul_le_mul_of_nonneg_right h4 h3
      have h6 := mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg (#(allPrim B)))
      have h7 := mul_le_mul_of_nonneg_right h6 (mul_nonneg hf (Nat.cast_nonneg (#(pairs N))))
      calc _ = (#(allPrim B) : ℝ) * (Kp * (Q * k) * (1 + k * r₀ * B * Q) * ((B : ℝ) * (k * g * N ^ 4))) *
            (Cf * T / T ^ n / Lam ^ n * (#(pairs N) : ℝ)) := by ring
        _ ≤ (#(allPrim B) : ℝ) * (Kp * (Q * k) * (1 + k * B * B * Q) * ((B : ℝ) * (k * g * N ^ 4))) *
            (Cf * T / T ^ n / Lam ^ n * (#(pairs N) : ℝ)) := h7
        _ = _ := by ring
  rw [bilin_restInf_eq w Q T ε k B J g A N Ii hI t]
  refine (norm_sum_le _ _).trans ?_
  have hd : ∀ d ∈ g.divisors, ‖(μ d : ℂ) * ∑ j ∈ range (J + 2), ∑ r₀ ∈ Icc 1 B,
      ∑ i ∈ range (Ii + 2), pieceP w Q T ε k g d r₀ A N B i j t‖ ≤
      (J + 2 : ℕ) * (#((Icc 1 B).filter fun r ↦ ∀ p, p.Prime → p ∣ r → p ∣ k * g) : ℝ) *
        (Ii + 2 : ℕ) * (E * S) := by
    intro d hd
    rw [norm_mul]
    have hμ : ‖(μ d : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]; exact_mod_cast abs_moebius_le_one
    refine (mul_le_of_le_one_left (norm_nonneg _) hμ).trans ?_
    refine (norm_sum_le _ _).trans ?_
    have : ∀ j ∈ range (J + 2), ‖∑ r₀ ∈ Icc 1 B, ∑ i ∈ range (Ii + 2),
        pieceP w Q T ε k g d r₀ A N B i j t‖ ≤
        (#((Icc 1 B).filter fun r ↦ ∀ p, p.Prime → p ∣ r → p ∣ k * g) : ℝ) *
          (Ii + 2 : ℕ) * (E * S) := by
      intro j hj
      refine (norm_sum_le _ _).trans ?_
      calc ∑ r₀ ∈ Icc 1 B, ‖∑ i ∈ range (Ii + 2), pieceP w Q T ε k g d r₀ A N B i j t‖
          ≤ ∑ r₀ ∈ Icc 1 B, (if (∀ p, p.Prime → p ∣ r₀ → p ∣ k * g) then
              ((Ii + 2 : ℕ) : ℝ) * (E * S) else 0) := by
            refine sum_le_sum fun r₀ hr₀ ↦ (norm_sum_le _ _).trans ?_
            refine (sum_le_sum fun i hi ↦ hpiece d hd j hj r₀ hr₀ i hi).trans ?_
            rw [sum_const, card_range, nsmul_eq_mul]
            split_ifs <;> simp
        _ = _ := by
            rw [← sum_filter, sum_const, nsmul_eq_mul]; ring
    refine (sum_le_sum this).trans (le_of_eq ?_)
    rw [sum_const, card_range, nsmul_eq_mul]
    push_cast; ring
  refine (sum_le_sum hd).trans (le_of_eq ?_)
  rw [sum_const, nsmul_eq_mul]
  push_cast; ring
