-- Prove2me | solution 1 for Young.Hybrid.exists_D_form_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:37:36.00385+00:00
-- url     : https://prove2.me/submissions/42b1fe54-4312-471a-9661-b9db1f810b69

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
import Theorems.hex_a7.hex_d9.Thm_Young_Hybrid_RD_form_sep
import Theorems.hex_56.hex_04.Thm_Young_Hybrid_card_divisors_le_rpow
import Theorems.hex_7e.hex_82.Thm_Young_Hybrid_card_smooth_filter_le
import Theorems.hex_58.hex_fe.Thm_Young_Hybrid_exists_D_dr_le
import Mathlib

set_option maxHeartbeats 1600000

/-!
# The error sum `𝒟` as separated bilinear forms (blueprint, Section 5.5)

For fixed `g`, the bilinear form `Σ_{u,v} A_u \bar A_v R_𝒟(g; u₁v₂, v₁u₂)` is expanded into
pieces indexed by `(d, r₀, S, χ)`: Möbius over `d ∣ g`, the `(kg)`-smooth `r₀`, the separation
subsets `S` of `δ_{kg u₁u₂v₁v₂}(1)`, and the primitive characters `χ`.
-/

open Finset Complex ArithmeticFunction
open scoped ComplexConjugate ArithmeticFunction.Moebius

namespace Young.Hybrid

























end Young.Hybrid



set_option maxHeartbeats 1600000
open Finset Complex ArithmeticFunction
open scoped ComplexConjugate ArithmeticFunction.Moebius
open Young
open Young.Hybrid

open scoped Classical in
/-- **The `𝒟` bilinear bound** for fixed `g`:
`|Σ_{u,v} A_u \bar A_v R_𝒟(g; u₁v₂, v₁u₂)| ≪ B_w (YkgN)^{10ε} (D₀/Y) ‖A‖²`. -/
theorem solution {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : YWeight) (T Bw : ℝ), 2 ≤ T → (∀ x, w.w x ≤ Bw) →
    ∀ (Y : ℝ) (k g : ℕ), 1 ≤ Y → 1 ≤ k → 1 ≤ g →
    ∀ (N : ℝ) (A : ℕ × ℕ → ℂ) (B : ℕ) (D₀ Kc : ℝ), 1 ≤ N → ⌊Y⌋₊ ≤ B → 0 ≤ D₀ →
    8 * Y ^ 2 * k * T ≤ Kc →
    (∀ (X R U : ℝ) (ℓ : ℕ), 1 ≤ X → 1 ≤ R → 1 ≤ U → 1 ≤ ℓ → X ≤ g → X * R ^ 2 * ℓ * U ≤ Kc →
      YoungBound allΘ R ℓ U N (D₀ / X)) →
    ‖∑ u ∈ pairs N, ∑ v ∈ pairs N, A u * conj (A v) * RD w T Y k B g (u.1 * v.2) (v.1 * u.2)‖ ≤
      C * Bw * (Y * k * g * N) ^ (10 * ε) * (D₀ / (k * Y)) * ∑ u ∈ pairs N, ‖A u‖ ^ 2 := by
  obtain ⟨C₁, hC₁, hdr⟩ := exists_D_dr_le hε hε1
  obtain ⟨Cs, hCs, hsm⟩ := card_smooth_filter_le hε
  obtain ⟨Cd, hCd, hdiv⟩ := card_divisors_le_rpow hε
  refine ⟨Cd * Cs * C₁, by positivity, ?_⟩
  intro w T Bw hT hB Y k g hY hk hg N A B D₀ Kc hN hYB hD₀ hKc hΔ
  have hBw : 0 ≤ Bw := (w.nonneg 0).trans (hB 0)
  have hY0 : (0 : ℝ) < Y := by linarith
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hg' : (1 : ℝ) ≤ g := by exact_mod_cast hg
  set Z : ℝ := Y * k * g * N with hZ
  set G : ℝ := C₁ * Bw * (g * k * Y) ^ ε * Y ^ (3 * ε) * (k * g * N) ^ (3 * ε) * (D₀ / (k * Y)) *
    ∑ u ∈ pairs N, ‖A u‖ ^ 2 with hG
  have hG0 : 0 ≤ G := by positivity
  rw [RD_form_sep w (by omega) (by omega) A]
  refine (norm_sum_le _ _).trans ?_
  have hd : ∀ d ∈ g.divisors, ‖∑ r ∈ Icc 1 B, ∑ S ∈ (primeBox (k * g) N).powerset,
      (μ d : ℂ) * (if ∀ p, p.Prime → p ∣ r → p ∣ k * g then 1 else 0) * (∏ p ∈ S, sepF 1 p) *
        ∑ x ∈ allPrim B, kapD Y k g d r x.1 *
          formD w T N (d * k * r) (sepCoeff A (k * g) S 1) (sepCoeff' A (k * g) S 1) x‖ ≤
      Cs * Y ^ ε * ((k * g : ℕ) : ℝ) ^ ε * G := by
    intro d hd
    have hdg : d ∣ g := Nat.dvd_of_mem_divisors hd
    refine (norm_sum_le _ _).trans ?_
    refine (sum_le_sum fun r hr ↦ hdr w T Bw hT hB Y k g d r hY hk hdg hg (mem_Icc.1 hr).1 N A B
      D₀ Kc hN hYB hD₀ hKc hΔ).trans ?_
    rw [← sum_filter]
    rw [sum_const, nsmul_eq_mul]
    have hY1 : 1 ≤ ⌊Y⌋₊ := Nat.le_floor (by simpa using hY)
    have hc := hsm (k * g) ⌊Y⌋₊ (by positivity) hY1
    have hsub : (Icc 1 B).filter (fun r ↦ (∀ p, p.Prime → p ∣ r → p ∣ k * g) ∧ (r : ℝ) ≤ Y) ⊆
        (Icc 1 ⌊Y⌋₊).filter (fun r ↦ ∀ p, p.Prime → p ∣ r → p ∣ k * g) := by
      intro r hr
      simp only [mem_filter, mem_Icc] at hr ⊢
      exact ⟨⟨hr.1.1, Nat.le_floor hr.2.2⟩, hr.2.1⟩
    have hcard := card_le_card hsub
    have e : (G = C₁ * Bw * (g * k * Y) ^ ε * Y ^ (3 * ε) * (k * g * N) ^ (3 * ε) * (D₀ / (k * Y)) *
      ∑ u ∈ pairs N, ‖A u‖ ^ 2) := hG
    rw [← e]
    calc (#((Icc 1 B).filter (fun r ↦ (∀ p, p.Prime → p ∣ r → p ∣ k * g) ∧ (r : ℝ) ≤ Y)) : ℝ) * G
        ≤ (#((Icc 1 ⌊Y⌋₊).filter (fun r ↦ ∀ p, p.Prime → p ∣ r → p ∣ k * g)) : ℝ) * G := by
          gcongr
      _ ≤ (Cs * (⌊Y⌋₊ : ℝ) ^ ε * ((k * g : ℕ) : ℝ) ^ ε) * G := by gcongr
      _ ≤ Cs * Y ^ ε * ((k * g : ℕ) : ℝ) ^ ε * G := by
          gcongr; exact Nat.floor_le hY0.le
  refine (sum_le_sum hd).trans ?_
  rw [sum_const, nsmul_eq_mul]
  have hD := hdiv g (by omega)
  have hZ1 : (1 : ℝ) ≤ Z := by
    rw [hZ]; have : (1 : ℝ) ≤ Y * k := by nlinarith
    have : (1 : ℝ) ≤ Y * k * g := by nlinarith
    nlinarith
  have hYk : (1 : ℝ) ≤ Y * k := by nlinarith
  have hYkg : (1 : ℝ) ≤ Y * k * g := by nlinarith
  have b1 : (g : ℝ) ≤ Z := by rw [hZ]; nlinarith
  have b2 : Y ≤ Z := by rw [hZ]; nlinarith
  have b3 : ((k * g : ℕ) : ℝ) ≤ Z := by rw [hZ]; push_cast; nlinarith
  have b4 : (g : ℝ) * k * Y ≤ Z := by rw [hZ]; nlinarith
  have b5 : (k : ℝ) * g * N ≤ Z := by rw [hZ]; nlinarith
  have hSA : 0 ≤ ∑ u ∈ pairs N, ‖A u‖ ^ 2 := by positivity
  have hZe : Z ^ (10 * ε) = Z ^ ε * Z ^ ε * Z ^ ε * Z ^ ε * Z ^ (3 * ε) * Z ^ (3 * ε) := by
    rw [← Real.rpow_add (by linarith), ← Real.rpow_add (by linarith), ← Real.rpow_add (by linarith),
      ← Real.rpow_add (by linarith), ← Real.rpow_add (by linarith)]
    ring_nf
  calc (#g.divisors : ℝ) * (Cs * Y ^ ε * ((k * g : ℕ) : ℝ) ^ ε * G)
      ≤ (Cd * (g : ℝ) ^ ε) * (Cs * Y ^ ε * ((k * g : ℕ) : ℝ) ^ ε * G) := by gcongr
    _ = Cd * Cs * C₁ * Bw * ((g : ℝ) ^ ε * Y ^ ε * ((k * g : ℕ) : ℝ) ^ ε * (g * k * Y) ^ ε *
          Y ^ (3 * ε) * (k * g * N) ^ (3 * ε)) * (D₀ / (k * Y)) * ∑ u ∈ pairs N, ‖A u‖ ^ 2 := by
        rw [hG]; ring
    _ ≤ Cd * Cs * C₁ * Bw * (Z ^ ε * Z ^ ε * Z ^ ε * Z ^ ε * Z ^ (3 * ε) * Z ^ (3 * ε)) *
          (D₀ / (k * Y)) * ∑ u ∈ pairs N, ‖A u‖ ^ 2 := by
        gcongr
    _ = _ := by rw [hZe]
