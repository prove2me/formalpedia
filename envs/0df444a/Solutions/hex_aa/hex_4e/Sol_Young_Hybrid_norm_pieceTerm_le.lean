-- Prove2me | solution 1 for Young.Hybrid.norm_pieceTerm_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:15:11.521775+00:00
-- url     : https://prove2.me/submissions/26c0eb3f-0032-4580-b8df-fbc71db2d511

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
import Theorems.hex_ee.hex_a8.Thm_Young_Hybrid_abs_omega0_le
import Theorems.hex_e4.hex_97.Thm_Young_Hybrid_mem_allPrim
import Theorems.hex_49.hex_d4.Thm_Young_Hybrid_mem_pairs
import Theorems.hex_6c.hex_7d.Thm_Young_Hybrid_norm_lineInf_le
import Theorems.hex_1c.hex_ba.Thm_Young_Hybrid_omega0_eq_zero
import Mathlib

/-!
# `H_∞` as a sum of pieces (blueprint, Prop. 5.5 Steps 8–9)

For fixed `g = g₁g₂` and reduced coefficients `A` on `pairs N`, the bilinear form
`Σ_{u,v} A_u \bar{A_v} restInf(g, u₁v₂, v₁u₂, t)` is `Σ_{d | g} μ(d) Σ_{j, r₀, i} P(d, j, r₀, i)`,
where `P` carries the `m₂`-range `ω₀(2m₂/2^i)` (`bilin_restInf_eq`). Each `P` is either a near
piece (bounded in `SInftyNear`) or a far piece, where `ŵ` is small.
-/

open Finset ArithmeticFunction Complex
open scoped ArithmeticFunction.Moebius ComplexConjugate

namespace Young.Hybrid




















theorem rpow_sub_one_le_one_add_inv {X ε : ℝ} (hX : 0 < X) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    X ^ (ε - 1) ≤ 1 + X⁻¹ := by
  rcases le_or_gt 1 X with h | h
  · have := Real.rpow_le_one_of_one_le_of_nonpos h (by linarith : ε - 1 ≤ 0)
    have : 0 ≤ X⁻¹ := by positivity
    linarith
  · have h2 := Real.rpow_le_rpow_of_exponent_ge hX h.le (by linarith : (-1 : ℝ) ≤ ε - 1)
    rw [Real.rpow_neg_one] at h2
    linarith



end Young.Hybrid



open Finset ArithmeticFunction Complex
open scoped ArithmeticFunction.Moebius ComplexConjugate
open Young
open Young.Hybrid

/-- A crude polynomial bound for the inner term of a piece (used for the far pieces). -/
theorem solution {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ (Q : ℝ) (k g d r₀ j : ℕ) (t : ℝ) (N : ℝ) (B₀ : ℕ), 1 ≤ Q → 1 ≤ k →
      1 ≤ g → 1 ≤ r₀ → ∀ x ∈ allPrim B₀, ∀ u ∈ pairs N, ∀ v ∈ pairs N,
      ‖pieceTerm Q ε k g d r₀ j t x u v‖ ≤
        K * (Q * k) * (1 + k * r₀ * B₀ * Q) * B₀ * (k * g * N ^ 4) := by
  obtain ⟨K, hK, hL⟩ := norm_lineInf_le hε
  refine ⟨K, hK, fun Q k g d r₀ j t N B₀ hQ hk hg hr₀ x hx u hu v hv ↦ ?_⟩
  obtain ⟨⟨hx1, hxB⟩, -⟩ := mem_allPrim.1 hx
  obtain ⟨hu1, hu2, hu3⟩ := mem_pairs hu
  obtain ⟨hv1, hv2, hv3⟩ := mem_pairs hv
  have hN : 1 ≤ N := by
    have : (1 : ℝ) ≤ (u.1 : ℝ) * u.2 := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hu1)
      (by exact_mod_cast hu2)
    linarith
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hg' : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hr' : (1 : ℝ) ≤ r₀ := by exact_mod_cast hr₀
  have hx1' : (1 : ℝ) ≤ x.1 := by exact_mod_cast hx1
  have hxB' : (x.1 : ℝ) ≤ B₀ := by exact_mod_cast hxB
  have hB' : (1 : ℝ) ≤ B₀ := hx1'.trans hxB'
  have hRHS : 0 ≤ K * (Q * k) * (1 + k * r₀ * B₀ * Q) * B₀ * (k * g * N ^ 4) := by positivity
  unfold pieceTerm
  split_ifs with h
  swap
  · simpa using hRHS
  set D : ℕ := u.1 * v.2 - v.1 * u.2 with hD
  rcases Nat.eq_zero_or_pos D with hD0 | hDpos
  · rw [hD0, omega0_eq_zero (by simp)]; simpa using hRHS
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hDpos
  -- the elementary factors
  have hind : ‖indC (u.1 * v.2) (v.1 * u.2) (d * k * r₀)‖ ≤ 1 := by
    unfold indC; split_ifs <;> simp
  have hchi : ‖x.2 (u.1 * v.2 : ℕ) * conj (x.2 (v.1 * u.2 : ℕ))‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_one₀ (DirichletCharacter.norm_le_one _ _) (norm_nonneg _)
      (DirichletCharacter.norm_le_one _ _)
  have hom : ‖(omega0 (2 * (D : ℝ) / 2 ^ j) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_omega0_le _
  have hphi : ‖(x.1.totient : ℂ)⁻¹ * ((Q * k / 2 : ℝ) : ℂ)‖ ≤ Q * k := by
    have ht : (1 : ℝ) ≤ x.1.totient := by
      exact_mod_cast Nat.totient_pos.2 (by omega)
    rw [norm_mul, norm_inv, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    calc (x.1.totient : ℝ)⁻¹ * (Q * k / 2) ≤ 1 * (Q * k / 2) :=
          mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ ht) (by positivity)
      _ ≤ Q * k := by
          have : 0 ≤ Q * k := mul_nonneg (by linarith) (by linarith)
          linarith
  -- the line factor
  set X : ℝ := 2 * ((D : ℝ) / (k * r₀ * x.1 * Q)) with hX
  have hX0 : 0 < X := by positivity
  have hm1 : ((u.1 * v.2 : ℕ) : ℝ) ≤ N ^ 2 := by
    push_cast
    have h1 : (u.1 : ℝ) ≤ N := (le_mul_of_one_le_right (by positivity)
      (by exact_mod_cast hu2)).trans hu3
    have h2 : (v.2 : ℝ) ≤ N := (le_mul_of_one_le_left (by positivity)
      (by exact_mod_cast hv1)).trans hv3
    rw [sq]; exact mul_le_mul h1 h2 (by positivity) (by linarith)
  have hm2 : ((v.1 * u.2 : ℕ) : ℝ) ≤ N ^ 2 := by
    push_cast
    have h1 : (v.1 : ℝ) ≤ N := (le_mul_of_one_le_right (by positivity)
      (by exact_mod_cast hv2)).trans hv3
    have h2 : (u.2 : ℝ) ≤ N := (le_mul_of_one_le_left (by positivity)
      (by exact_mod_cast hu1)).trans hu3
    rw [sq]; exact mul_le_mul h1 h2 (by positivity) (by linarith)
  have hline : ‖lineInf X ε x.1 (k * g * ((u.1 * v.2) * (v.1 * u.2))) t‖ ≤
      K * ((1 + k * r₀ * B₀ * Q) * B₀ * (k * g * N ^ 4)) := by
    have hd0 : k * g * ((u.1 * v.2) * (v.1 * u.2)) ≠ 0 := by
      have : 0 < u.1 * v.2 := by positivity
      have : 0 < v.1 * u.2 := by positivity
      positivity
    refine (hL X hX0 x.1 _ (by omega) hd0 t).trans ?_
    have e1 : X ^ (ε - 1) ≤ 1 + k * r₀ * B₀ * Q := by
      refine (rpow_sub_one_le_one_add_inv hX0 hε hε1).trans ?_
      have : X⁻¹ ≤ k * r₀ * B₀ * Q := by
        rw [hX, inv_le_iff_one_le_mul₀ (by positivity)]
        have hkr : (0 : ℝ) < k * r₀ * x.1 * Q := by positivity
        rw [show (k : ℝ) * r₀ * B₀ * Q * (2 * (D / (k * r₀ * x.1 * Q))) =
          2 * D * (B₀ / x.1) by field_simp]
        have : (1 : ℝ) ≤ B₀ / x.1 := by rw [le_div_iff₀ (by positivity)]; linarith
        rw [mul_assoc]
        exact one_le_mul_of_one_le_of_one_le (by linarith)
          (one_le_mul_of_one_le_of_one_le hD1 this)
      linarith
    have e2 : (x.1 : ℝ) ^ ε ≤ B₀ := by
      calc (x.1 : ℝ) ^ ε ≤ (x.1 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1' hε1
        _ = x.1 := Real.rpow_one _
        _ ≤ B₀ := hxB'
    have e3 : (((k * g * ((u.1 * v.2) * (v.1 * u.2)) : ℕ) : ℝ)) ^ ε ≤ k * g * N ^ 4 := by
      have h1 : (1 : ℝ) ≤ ((k * g * ((u.1 * v.2) * (v.1 * u.2)) : ℕ) : ℝ) := by
        exact_mod_cast Nat.one_le_iff_ne_zero.2 hd0
      calc _ ≤ (((k * g * ((u.1 * v.2) * (v.1 * u.2)) : ℕ) : ℝ)) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le h1 hε1
        _ = (k : ℝ) * g * (((u.1 * v.2 : ℕ) : ℝ) * ((v.1 * u.2 : ℕ) : ℝ)) := by
            rw [Real.rpow_one]; push_cast; ring
        _ ≤ k * g * (N ^ 2 * N ^ 2) := by gcongr
        _ = k * g * N ^ 4 := by ring
    calc X ^ (ε - 1) * K * (x.1 : ℝ) ^ ε * (((k * g * ((u.1 * v.2) * (v.1 * u.2)) : ℕ) : ℝ)) ^ ε
        = K * (X ^ (ε - 1) * (x.1 : ℝ) ^ ε *
          (((k * g * ((u.1 * v.2) * (v.1 * u.2)) : ℕ) : ℝ)) ^ ε) := by ring
      _ ≤ K * ((1 + k * r₀ * B₀ * Q) * B₀ * (k * g * N ^ 4)) := by gcongr
  rw [norm_mul, norm_mul, norm_mul, norm_mul]
  calc ‖indC (u.1 * v.2) (v.1 * u.2) (d * k * r₀)‖ *
        ‖x.2 (u.1 * v.2 : ℕ) * conj (x.2 (v.1 * u.2 : ℕ))‖ * ‖(omega0 (2 * (D : ℝ) / 2 ^ j) : ℂ)‖ *
        ‖(x.1.totient : ℂ)⁻¹ * ((Q * k / 2 : ℝ) : ℂ)‖ *
        ‖lineInf X ε x.1 (k * g * ((u.1 * v.2) * (v.1 * u.2))) t‖
      ≤ 1 * 1 * 1 * (Q * k) * (K * ((1 + k * r₀ * B₀ * Q) * B₀ * (k * g * N ^ 4))) := by
        gcongr
    _ = _ := by ring
