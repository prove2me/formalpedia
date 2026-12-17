-- Prove2me | solution 1 for Young.Hybrid.exists_Om_piece_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:28:04.623956+00:00
-- url     : https://prove2.me/submissions/d48c010f-247a-4b86-88b2-69111582492a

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
import Definitions.hex_b0.hex_b8.Def_Young_Hybrid_MainDBil
import Definitions.hex_a3.hex_97.Def_Young_Hybrid_MainKey
import Definitions.hex_83.hex_e8.Def_Young_Hybrid_MainOm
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
import Theorems.hex_2b.hex_29.Thm_Young_Hybrid_coprime_level_of
import Theorems.hex_fd.hex_d1.Thm_Young_Hybrid_exists_dyadic_kernel_le
import Theorems.hex_58.hex_21.Thm_Young_Hybrid_norm_kapOm_le
import Theorems.hex_a8.hex_35.Thm_Young_Hybrid_youngBound_shift_T
import Mathlib

set_option maxHeartbeats 1600000

/-!
# The sum `S^{(0)}_{∞,2}` (blueprint, Section 5.5)

The weight `R_Ω(g; m₁, m₂)` is expanded into pieces `(d, r₀, j, i, S, χ)` exactly as the near
pieces of `S_∞`, at `s = 1`, with the conductor weight
`κ_Ω(c) = 1[(c, kg) = 1] 1[4·2^j/(kQ) < r₀c ≤ Y/g] ν_c(1)/φ(c)`.
-/

open Finset Complex ArithmeticFunction
open scoped ComplexConjugate ArithmeticFunction.Moebius

namespace Young.Hybrid















open scoped Classical in
theorem kapOm_ne_zero {Q Y : ℝ} {k g r j c : ℕ} (h : kapOm Q Y k g r j c ≠ 0) :
    Nat.Coprime c (k * g) ∧ 4 * 2 ^ j / (k * Q) < ((r * c : ℕ) : ℝ) ∧
      ((r * c : ℕ) : ℝ) ≤ Y / g := by
  unfold kapOm at h
  by_contra h'
  exact h (if_neg h')




theorem om_KD_le {Kp Z D₀ q X Xb Y T L r d Wf : ℝ} (hKp : 0 ≤ Kp) (hZ : 0 ≤ Z) (hD₀ : 0 ≤ D₀)
    (hq : 0 < q) (hX : 0 < X) (hXb : 0 < Xb) (hY : 0 < Y) (hT : 0 < T) (hL : 0 < L) (hr : 0 < r)
    (hd : 0 < d) (hXbq : Xb * (q * r * d) = Y * T * L) (hXW : Xb ≤ 4 * X * Wf) :
    Kp * Z * 2 / q * (D₀ / X) ≤ 8 * Kp * Z * D₀ * r * d / Y * Wf / (T * L) := by
  have hP : 0 ≤ Kp * Z * D₀ := by positivity
  have hYTL : Y * (T * L) = Xb * (q * r * d) := by rw [hXbq]; ring
  calc Kp * Z * 2 / q * (D₀ / X) = 2 * (Kp * Z * D₀) / (q * X) := by field_simp
    _ ≤ 8 * (Kp * Z * D₀) * Wf / (Xb * q) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h := mul_le_mul_of_nonneg_left hXW (show 0 ≤ 2 * (Kp * Z * D₀) * q by positivity)
        have e1 : 2 * (Kp * Z * D₀) * (Xb * q) = 2 * (Kp * Z * D₀) * q * Xb := by ring
        have e2 : 8 * (Kp * Z * D₀) * Wf * (q * X) = 2 * (Kp * Z * D₀) * q * (4 * X * Wf) := by ring
        rw [e1, e2]; exact h
    _ = 8 * Kp * Z * D₀ * r * d / Y * Wf / (T * L) := by
        rw [show 8 * Kp * Z * D₀ * r * d / Y * Wf / (T * L) =
          8 * Kp * Z * D₀ * r * d * Wf / (Y * (T * L)) by ring, hYTL]
        field_simp

theorem om_Xb_le {Xb Y T L q r d k Q V Mk g Wf : ℝ} (hXb : 0 < Xb) (hY : 0 < Y) (hT : 0 < T)
    (hq : 0 < q) (hr : 0 < r) (hk : 0 < k) (hQ : 0 < Q) (hMk : 0 < Mk) (hg : 0 < g)
    (hXbq : Xb * (q * r * d) = Y * T * L) (h8 : 8 * V < q * r * (k * Q)) (hLM : L * Mk ≤ V)
    (hd : 1 ≤ d) (hW : Y * T * k * Q / (8 * g * Mk) ≤ Wf) : Xb ≤ g * Wf := by
  have h1 : Xb * (q * r) ≤ Y * T * L := by
    rw [← hXbq]
    have : Xb * (q * r) * 1 ≤ Xb * (q * r) * d := mul_le_mul_of_nonneg_left hd (by positivity)
    linarith [show Xb * (q * r * d) = Xb * (q * r) * d by ring]
  have h2 : Y * T * L * (8 * Mk) ≤ Y * T * (8 * V) := by
    have := mul_le_mul_of_nonneg_left hLM (show 0 ≤ 8 * (Y * T) by positivity)
    linarith [show Y * T * L * (8 * Mk) = 8 * (Y * T) * (L * Mk) by ring,
      show Y * T * (8 * V) = 8 * (Y * T) * V by ring]
  have h3 : Y * T * (8 * V) ≤ Y * T * (q * r * (k * Q)) :=
    mul_le_mul_of_nonneg_left h8.le (by positivity)
  have h4 : Xb * (q * r) * (8 * Mk) ≤ Y * T * L * (8 * Mk) :=
    mul_le_mul_of_nonneg_right h1 (by positivity)
  have h5 : (Xb * (8 * Mk)) * (q * r) ≤ (Y * T * k * Q) * (q * r) := by
    linarith [show Xb * (q * r) * (8 * Mk) = (Xb * (8 * Mk)) * (q * r) by ring,
      show Y * T * (q * r * (k * Q)) = (Y * T * k * Q) * (q * r) by ring]
  have h6 : Xb * (8 * Mk) ≤ Y * T * k * Q := le_of_mul_le_mul_right h5 (by positivity)
  have h7 : Xb ≤ Y * T * k * Q / (8 * Mk) := by rw [le_div_iff₀ (by positivity)]; exact h6
  calc Xb ≤ Y * T * k * Q / (8 * Mk) := h7
    _ = g * (Y * T * k * Q / (8 * g * Mk)) := by field_simp
    _ ≤ g * Wf := mul_le_mul_of_nonneg_left hW hg.le













end Young.Hybrid



set_option maxHeartbeats 1600000
open Finset Complex ArithmeticFunction
open scoped ComplexConjugate ArithmeticFunction.Moebius
open Young
open Young.Hybrid

set_option maxHeartbeats 1600000 in
open scoped Classical in
/-- **One `Ω` piece** `(d, r₀, i, j, S)`, with `M = 2^i/2`, `V = 2^j/2`. Each dyadic block of
conductors is bounded by the kernel-family bound, either directly with `X = min(X_b, g)`,
`X_b = Y T L/(2^b r₀ d)`, or, when `X_b < 1`, through the `t`-shift (Lemma T). -/
theorem solution {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ Cp : ℝ, 0 ≤ Cp ∧ ∀ (w : YWeight) (T Bw : ℝ), 2 ≤ T → (∀ x, w.w x ≤ Bw) →
    ∀ (Q Y : ℝ) (k g d r i j : ℕ), 0 < Q → 1 ≤ Y → 1 ≤ k → d ∣ g → 1 ≤ g → 1 ≤ r →
    (∀ p, p.Prime → p ∣ r → p ∣ k * g) →
    ∀ (N : ℝ) (A A' : ℕ × ℕ → ℂ) (B₀ : ℕ) (D₀ Kc : ℝ), ⌊Y⌋₊ ≤ B₀ → 0 ≤ D₀ →
    4 * Y ^ 2 * k * T * (T * k * Q * Y / (2 * g * ((2 : ℝ) ^ i / 2)) + 7) ≤ Kc →
    (∀ (X R U : ℝ) (ℓ : ℕ), 1 ≤ X → 1 ≤ R → 1 ≤ U → 1 ≤ ℓ → X ≤ g → X * R ^ 2 * ℓ * U ≤ Kc →
      YoungBound allΘ R ℓ U N (D₀ / X)) →
    ((d * k * r).totient : ℝ) * ‖∑ x ∈ allPrim B₀, kapOm Q Y k g r j x.1 *
        formK w T N (d * k * r) (2 ^ i / 2) (2 ^ j / 2) A A' x‖ ≤
      (Nat.clog 2 ⌊Y / (g * r)⌋₊ + 1 : ℕ) * (Cp * Bw *
        (Y ^ (2 * ε) * D₀ * r * d / Y * max 1 (Y * T * k * Q / (8 * g * ((2 : ℝ) ^ i / 2)))) *
        (∑ u ∈ pairs N, ‖A u‖ ^ 2 + ∑ u ∈ pairs N, ‖A' u‖ ^ 2)) := by
  obtain ⟨Kp, hKp, hκ⟩ := norm_kapOm_le hε hε1
  obtain ⟨C, hC, hdk⟩ := exists_dyadic_kernel_le
  refine ⟨C * 8 * Kp, by positivity, ?_⟩
  intro w T Bw hT hB Q Y k g d r i j hQ hY hk hd hg hr hsm N A A' B₀ D₀ Kc hYB hD₀ hKc hΔ
  have hBw : 0 ≤ Bw := (w.nonneg 0).trans (hB 0)
  have hd0 : d ≠ 0 := by rintro rfl; rw [zero_dvd_iff] at hd; omega
  have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.2 hd0
  have hdg : d ≤ g := Nat.le_of_dvd (by omega) hd
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have hdg' : (d : ℝ) ≤ g := by exact_mod_cast hdg
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hg' : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hY0 : (0 : ℝ) < Y := by linarith
  have hT0 : (0 : ℝ) < T := by linarith
  have hℓ : 1 ≤ d * k * r := Nat.one_le_iff_ne_zero.2 (by positivity)
  set Mk : ℝ := (2 : ℝ) ^ i / 2 with hMk
  set V : ℝ := (2 : ℝ) ^ j / 2 with hV
  have hMk0 : 0 < Mk := by positivity
  have hV0 : 0 < V := by positivity
  set L : ℝ := min (V / Mk) 1 with hL
  have hL0 : 0 < L := lt_min (div_pos hV0 hMk0) one_pos
  have hLV : L ≤ V / Mk := min_le_left _ _
  set sb : ℝ := 4 * T + 2 * Real.pi / L with hsb
  have hsb0 : 0 < sb := by positivity
  have hs4 : 4 * T ≤ sb := by
    rw [hsb]; have : 0 ≤ 2 * Real.pi / L := by positivity
    linarith
  have hsc : 2 * Real.pi / L ≤ sb := by rw [hsb]; linarith
  set Wf : ℝ := max 1 (Y * T * k * Q / (8 * g * Mk)) with hWf
  have hWf1 : 1 ≤ Wf := le_max_left _ _
  set E' : ℝ := 8 * Kp * Y ^ (2 * ε) * D₀ * r * d / Y * Wf with hE'
  have hE'0 : 0 ≤ E' := by positivity
  have hsupp : ∀ c, kapOm Q Y k g r j c ≠ 0 → c ≤ ⌊Y / (g * r)⌋₊ ∧ Nat.Coprime c (d * k * r) := by
    intro c hc
    have h := kapOm_ne_zero hc
    refine ⟨Nat.le_floor ?_, coprime_level_of h.1 hd hsm⟩
    have h2 := h.2.2
    push_cast at h2
    rw [le_div_iff₀ (by positivity)]
    rw [le_div_iff₀ (by positivity)] at h2
    linarith
  have hMB : ⌊Y / (g * r)⌋₊ ≤ B₀ :=
    (Nat.floor_mono (div_le_self hY0.le (one_le_mul_of_one_le_of_one_le hg' hr'))).trans hYB
  have h := hdk w T Bw hT0 hB (d * k * r) hℓ N (kapOm Q Y k g r j) ⌊Y / (g * r)⌋₊ B₀ hMB hsupp
    A A' Mk V hMk0 hV0 sb (E' / (T * L)) (by positivity) hs4 hsc ?_
  · refine h.trans (le_of_eq ?_)
    rw [hE', ← hL]
    field_simp
  intro b _ ⟨c₀, hc₀1, hc₀2, hc₀⟩
  obtain ⟨-, hc₀V, hc₀Y⟩ := kapOm_ne_zero hc₀
  push_cast at hc₀V hc₀Y
  set q : ℝ := 2 ^ b with hq
  have hq1 : 1 ≤ q := one_le_pow₀ (by norm_num)
  have hq0 : 0 < q := by linarith
  have hc₀0 : (0 : ℝ) < c₀ := by linarith [show (0 : ℝ) < q / 2 by positivity]
  have hqc : q < 2 * c₀ := by linarith
  -- basic facts
  have hrcg : (r : ℝ) * c₀ * g ≤ Y := by rwa [le_div_iff₀ (by linarith)] at hc₀Y
  have h8V : 8 * V / (k * Q) < r * c₀ := by
    have : 4 * 2 ^ j / (k * Q) = 8 * V / (k * Q) := by rw [hV]; ring
    linarith
  have hVY : V < k * Q * Y / (8 * g) := by
    have h1 : 8 * V < r * c₀ * (k * Q) := by rwa [div_lt_iff₀ (by positivity)] at h8V
    rw [lt_div_iff₀ (by positivity)]
    have hkQ : (0 : ℝ) ≤ k * Q := by positivity
    have h2 : (r : ℝ) * c₀ * g * (k * Q) ≤ Y * (k * Q) := mul_le_mul_of_nonneg_right hrcg hkQ
    have h3 : 8 * V * g < r * c₀ * (k * Q) * g := mul_lt_mul_of_pos_right h1 (by linarith)
    have e : V * (8 * g) = 8 * V * g := by ring
    have e2 : (r : ℝ) * c₀ * (k * Q) * g = r * c₀ * g * (k * Q) := by ring
    have e3 : (k : ℝ) * Q * Y = Y * (k * Q) := by ring
    linarith
  have hqrg : q * r * g ≤ 2 * Y := by
    have : q * (r * g) ≤ 2 * c₀ * (r * g) := mul_le_mul_of_nonneg_right hqc.le (by positivity)
    have e1 : q * r * g = q * (r * g) := by ring
    have e2 : (2 : ℝ) * c₀ * r * g = 2 * c₀ * (r * g) := by ring
    have e3 : (r : ℝ) * c₀ * g = c₀ * (r * g) := by ring
    linarith
  have hqr8 : 8 * V / (k * Q) < q * r := by
    have : (r : ℝ) * c₀ ≤ q * r := by
      rw [mul_comm q]; exact mul_le_mul_of_nonneg_left hc₀2 (by positivity)
    linarith
  set Xb : ℝ := Y * T * L / (q * r * d) with hXb
  have hXb0 : 0 < Xb := by positivity
  have hXbq : Xb * (q * r * d) = Y * T * L := by rw [hXb]; field_simp
  -- `X_b ≤ g W_f`
  have hF1 : Xb ≤ g * Wf := by
    have h1 : 8 * V < q * r * (k * Q) := by rwa [div_lt_iff₀ (by positivity)] at hqr8
    have h2 : L * Mk ≤ V := by rwa [le_div_iff₀ hMk0] at hLV
    exact om_Xb_le hXb0 hY0 hT0 hq0 (by linarith) (by linarith) hQ hMk0 (by linarith) hXbq h1 h2 hd'
      (le_max_right _ _)
  -- the core constraint `Y T L q k (2 sb) ≤ K_c`
  have hcore : Y * T * L * q * k * (2 * sb) ≤ Kc := by
    have hLsb : L * sb = 4 * T * L + 2 * Real.pi := by rw [hsb]; field_simp
    have hTL : 4 * T * L < T * k * Q * Y / (2 * g * Mk) := by
      have h2 : L * Mk ≤ V := by rwa [le_div_iff₀ hMk0] at hLV
      rw [lt_div_iff₀ (by positivity)]
      have h3 : 4 * T * L * (2 * g * Mk) ≤ 8 * T * g * V := by
        have e : 4 * T * L * (2 * g * Mk) = 8 * T * g * (L * Mk) := by ring
        rw [e]; exact mul_le_mul_of_nonneg_left h2 (by positivity)
      have h4 : 8 * T * g * V < 8 * T * g * (k * Q * Y / (8 * g)) :=
        mul_lt_mul_of_pos_left hVY (by positivity)
      have h5 : 8 * T * g * (k * Q * Y / (8 * g)) = T * k * Q * Y := by field_simp
      linarith
    have hpi : 2 * Real.pi < 7 := by have := Real.pi_lt_d2; linarith
    have hP : 4 * T * L + 2 * Real.pi ≤ T * k * Q * Y / (2 * g * Mk) + 7 := by linarith
    have hqk : 2 * Y * T * k * q ≤ 4 * Y ^ 2 * k * T := by
      have hq2 : q ≤ 2 * Y := by
        have : q * 1 ≤ q * (r * g) :=
          mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le hr' hg') hq0.le
        linarith [show q * r * g = q * (r * g) by ring]
      have := mul_le_mul_of_nonneg_left hq2 (show 0 ≤ 2 * Y * T * k by positivity)
      linarith [show 2 * Y * T * k * (2 * Y) = 4 * Y ^ 2 * k * T by ring]
    calc Y * T * L * q * k * (2 * sb) = (2 * Y * T * k * q) * (L * sb) := by ring
      _ ≤ (4 * Y ^ 2 * k * T) * (T * k * Q * Y / (2 * g * Mk) + 7) := by
          rw [hLsb]
          have : 0 ≤ 4 * T * L + 2 * Real.pi := by positivity
          exact mul_le_mul hqk hP this (by positivity)
      _ ≤ Kc := hKc
  have hK : ∀ c : ℕ, q / 2 < c → (c : ℝ) ≤ q → ‖kapOm Q Y k g r j c‖ ≤ Kp * Y ^ (2 * ε) * 2 / q := by
    intro c h1 _
    have hc0 : (0 : ℝ) < c := by linarith [show (0 : ℝ) < q / 2 by positivity]
    refine (hκ Q Y k g r j c hY0.le (by omega) hr).trans ?_
    rw [div_le_div_iff₀ hc0 hq0]
    have h0 : 0 ≤ Kp * Y ^ (2 * ε) := by positivity
    have := mul_le_mul_of_nonneg_left (show q ≤ 2 * c by linarith) h0
    linarith [show Kp * Y ^ (2 * ε) * 2 * c = Kp * Y ^ (2 * ε) * (2 * c) by ring]
  have hℓ' : ((d * k * r : ℕ) : ℝ) = d * k * r := by push_cast; ring
  by_cases hX : 1 ≤ Xb
  · -- direct
    set X : ℝ := min Xb g with hXdef
    have hX1 : 1 ≤ X := le_min hX hg'
    have hXg : X ≤ g := min_le_right _ _
    have hXXb : X ≤ Xb := min_le_left _ _
    refine ⟨Kp * Y ^ (2 * ε) * 2 / q, D₀ / X, hK, ?_, ?_⟩
    · -- `K D ≤ E'/(T L)`
      have hXW : Xb ≤ 4 * X * Wf := by
        rcases le_total Xb (g : ℝ) with h | h
        · rw [hXdef, min_eq_left h]
          have : Xb * 1 ≤ Xb * Wf := mul_le_mul_of_nonneg_left hWf1 hXb0.le
          linarith
        · rw [hXdef, min_eq_right h]
          have : 0 ≤ (g : ℝ) * Wf := by positivity
          linarith
      exact om_KD_le (Z := Y ^ (2 * ε)) hKp (by positivity) hD₀ hq0 (by linarith) hXb0 hY0 hT0 hL0 (by linarith)
        (by linarith) hXbq hXW
    · refine hΔ X q (2 * sb) (d * k * r) hX1 hq1 (by linarith) hℓ hXg ?_
      rw [hℓ']
      calc X * q ^ 2 * (d * k * r) * (2 * sb) ≤ Xb * q ^ 2 * (d * k * r) * (2 * sb) := by gcongr
        _ = Y * T * L * q * k * (2 * sb) := by
            rw [show Xb * q ^ 2 * (d * k * r) * (2 * sb) = Xb * (q * r * d) * q * k * (2 * sb) by ring,
              hXbq]
        _ ≤ Kc := hcore
  · -- Lemma T
    push_neg at hX
    set U : ℝ := 2 * sb with hU
    have hU1 : 1 ≤ U := by rw [hU]; linarith
    set U'' : ℝ := max 1 (Xb * U) with hU''
    have hU''1 : 1 ≤ U'' := le_max_left _ _
    have hU''U : U'' ≤ U := max_le hU1 (by
      have := mul_le_mul_of_nonneg_right hX.le (show (0 : ℝ) ≤ U by linarith); linarith)
    have hY1 := hΔ 1 q U'' (d * k * r) le_rfl hq1 hU''1 hℓ hg' (by
      rw [hℓ', one_mul]
      rcases le_total 1 (Xb * U) with h | h
      · rw [hU'', max_eq_right h]
        calc q ^ 2 * (d * k * r) * (Xb * U) = Xb * (q * r * d) * q * k * U := by ring
          _ = Y * T * L * q * k * (2 * sb) := by rw [hXbq, hU]
          _ ≤ Kc := hcore
      · rw [hU'', max_eq_left h, mul_one]
        have b : q ^ 2 * (d * k * r) ≤ 4 * Y ^ 2 * k := by
          have h1 : q ^ 2 * (d * k * r) ≤ q ^ 2 * (g * k * r) := by gcongr
          have h2 : q ^ 2 * (g * k * r) * 1 ≤ q ^ 2 * (g * k * r) * (g * r) :=
            mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le hg' hr') (by positivity)
          have h3 : q ^ 2 * (g * k * r) * (g * r) = (q * r * g) ^ 2 * k := by ring
          have h4 : (q * r * g) ^ 2 ≤ (2 * Y) ^ 2 := pow_le_pow_left₀ (by positivity) hqrg 2
          have h5 := mul_le_mul_of_nonneg_right h4 (show (0 : ℝ) ≤ k by positivity)
          linarith [show (2 * Y) ^ 2 * k = 4 * Y ^ 2 * k by ring]
        have c : 4 * Y ^ 2 * k ≤ 4 * Y ^ 2 * k * T * (T * k * Q * Y / (2 * g * Mk) + 7) := by
          have h0 : 0 ≤ T * k * Q * Y / (2 * g * Mk) := by positivity
          have h1 : (1 : ℝ) ≤ T * (T * k * Q * Y / (2 * g * Mk) + 7) := by nlinarith
          have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 4 * Y ^ 2 * k by positivity)
          linarith [show 4 * Y ^ 2 * k * (T * (T * k * Q * Y / (2 * g * Mk) + 7)) =
            4 * Y ^ 2 * k * T * (T * k * Q * Y / (2 * g * Mk) + 7) by ring]
        linarith)
    rw [div_one] at hY1
    have hY2 := youngBound_shift_T (by linarith) hU''U hD₀ hY1
    refine ⟨Kp * Y ^ (2 * ε) * 2 / q, 4 * (U / U'') * D₀, hK, ?_, hY2⟩
    have key : Xb * U ≤ U'' := le_max_right _ _
    have hU0 : 0 < U := by linarith
    have hXW : Xb ≤ 4 * (U'' / (4 * U)) * Wf := by
      rw [show 4 * (U'' / (4 * U)) * Wf = U'' * Wf / U by field_simp, le_div_iff₀ hU0]
      have : U'' * 1 ≤ U'' * Wf := mul_le_mul_of_nonneg_left hWf1 (by linarith)
      linarith
    have h := om_KD_le (Z := Y ^ (2 * ε)) hKp (by positivity) hD₀ hq0 (by positivity) hXb0 hY0 hT0 hL0 (by linarith)
      (by linarith) hXbq hXW
    rw [hE', show 4 * (U / U'') * D₀ = D₀ / (U'' / (4 * U)) by field_simp]
    exact h
