-- Prove2me | solution 1 for Young.Hybrid.sum_gcd_mult_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:16:50.088181+00:00
-- url     : https://prove2.me/submissions/38e94619-75ee-4069-8d3a-75b18c83bd64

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
import Theorems.hex_56.hex_04.Thm_Young_Hybrid_card_divisors_le_rpow
import Theorems.hex_49.hex_d4.Thm_Young_Hybrid_mem_pairs
import Mathlib

/-!
# The total shifted term `O₊'` (blueprint, Prop. 5.5 Step 9)

Summing the bound of `SInftyCount` over the gcd parameters `(g₁, g₂, e₁, e₂)` bounds `H_∞(y)`, and
the rapid decay of `Φ(y)` bounds `O₊' = (1/2π) ∫ Φ(y) H_∞(y) dy`.
-/

open Finset Complex MeasureTheory
open scoped ComplexConjugate

namespace Young.Hybrid










theorem sum_Icc_dvd_le (M a : ℕ) (ha : a ≠ 0) :
    (∑ n ∈ Icc 1 M, if n ∣ a then (1 : ℝ) else 0) ≤ #a.divisors := by
  classical
  rw [Finset.sum_boole]
  exact_mod_cast card_le_card fun n hn ↦ by
    rw [mem_filter] at hn; exact Nat.mem_divisors.2 ⟨hn.2, ha⟩








section total
open ArithmeticFunction
open scoped ArithmeticFunction.Moebius



end total






end Young.Hybrid



open Finset Complex MeasureTheory
open scoped ComplexConjugate
open Young
open Young.Hybrid

open scoped Classical in
/-- **Multiplicity of the gcd parameters**: `Σ_{g, e} ‖A^{g,e}‖² ≪ N^ε ‖α‖²`. -/
theorem solution {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (N : ℝ) (α : ℕ × ℕ → ℂ), 0 ≤ N →
      ∑ g₁ ∈ Icc 1 ⌊N⌋₊, ∑ g₂ ∈ Icc 1 ⌊N⌋₊, ∑ e₁ ∈ Icc 1 ⌊N⌋₊, ∑ e₂ ∈ Icc 1 ⌊N⌋₊,
        ∑ x ∈ pairs N, (if g₁ * e₁ ∣ x.1 ∧ g₂ * e₂ ∣ x.2 then ‖α x‖ ^ 2 else 0) ≤
        C * N ^ ε * ∑ x ∈ pairs N, ‖α x‖ ^ 2 := by
  obtain ⟨Cd, hCd, hd⟩ := card_divisors_le_rpow (ε := ε / 2) (by positivity)
  refine ⟨Cd ^ 4, one_le_pow₀ hCd, fun N α hN ↦ ?_⟩
  set M := ⌊N⌋₊
  -- bring `x` outside
  have hswap : ∑ g₁ ∈ Icc 1 M, ∑ g₂ ∈ Icc 1 M, ∑ e₁ ∈ Icc 1 M, ∑ e₂ ∈ Icc 1 M,
      ∑ x ∈ pairs N, (if g₁ * e₁ ∣ x.1 ∧ g₂ * e₂ ∣ x.2 then ‖α x‖ ^ 2 else 0) =
      ∑ x ∈ pairs N, ‖α x‖ ^ 2 * ∑ g₁ ∈ Icc 1 M, ∑ g₂ ∈ Icc 1 M, ∑ e₁ ∈ Icc 1 M, ∑ e₂ ∈ Icc 1 M,
        (if g₁ * e₁ ∣ x.1 ∧ g₂ * e₂ ∣ x.2 then (1 : ℝ) else 0) := by
    symm
    simp_rw [mul_sum, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_comm (s := pairs N)]; refine sum_congr rfl fun g₁ _ ↦ ?_
    rw [Finset.sum_comm (s := pairs N)]; refine sum_congr rfl fun g₂ _ ↦ ?_
    rw [Finset.sum_comm (s := pairs N)]; refine sum_congr rfl fun e₁ _ ↦ ?_
    rw [Finset.sum_comm (s := pairs N)]
  rw [hswap, mul_sum]
  refine sum_le_sum fun x hx ↦ ?_
  obtain ⟨h1, h2, h12⟩ := mem_pairs hx
  have ha : x.1 ≠ 0 := by omega
  have hb : x.2 ≠ 0 := by omega
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  set fa : ℕ → ℝ := fun n ↦ if n ∣ x.1 then 1 else 0
  set fb : ℕ → ℝ := fun n ↦ if n ∣ x.2 then 1 else 0
  have hpt : ∀ g₁ g₂ e₁ e₂ : ℕ, (if g₁ * e₁ ∣ x.1 ∧ g₂ * e₂ ∣ x.2 then (1 : ℝ) else 0) ≤
      fa g₁ * fb g₂ * (fa e₁ * fb e₂) := by
    intro g₁ g₂ e₁ e₂
    split_ifs with h
    · have : g₁ ∣ x.1 := (Dvd.intro e₁ rfl).trans h.1
      have : e₁ ∣ x.1 := (Dvd.intro_left g₁ rfl).trans h.1
      have : g₂ ∣ x.2 := (Dvd.intro e₂ rfl).trans h.2
      have : e₂ ∣ x.2 := (Dvd.intro_left g₂ rfl).trans h.2
      simp [fa, fb, *]
    · simp only [fa, fb]; split_ifs <;> norm_num
  have hA := sum_Icc_dvd_le M x.1 ha
  have hB := sum_Icc_dvd_le M x.2 hb
  have hfa : 0 ≤ ∑ n ∈ Icc 1 M, fa n := sum_nonneg fun n _ ↦ by simp only [fa]; split_ifs <;> norm_num
  have hfb : 0 ≤ ∑ n ∈ Icc 1 M, fb n := sum_nonneg fun n _ ↦ by simp only [fb]; split_ifs <;> norm_num
  calc ∑ g₁ ∈ Icc 1 M, ∑ g₂ ∈ Icc 1 M, ∑ e₁ ∈ Icc 1 M, ∑ e₂ ∈ Icc 1 M,
        (if g₁ * e₁ ∣ x.1 ∧ g₂ * e₂ ∣ x.2 then (1 : ℝ) else 0)
      ≤ ∑ g₁ ∈ Icc 1 M, ∑ g₂ ∈ Icc 1 M, ∑ e₁ ∈ Icc 1 M, ∑ e₂ ∈ Icc 1 M,
        fa g₁ * fb g₂ * (fa e₁ * fb e₂) :=
        sum_le_sum fun _ _ ↦ sum_le_sum fun _ _ ↦ sum_le_sum fun _ _ ↦ sum_le_sum fun _ _ ↦
          hpt _ _ _ _
    _ = (∑ n ∈ Icc 1 M, fa n) ^ 2 * (∑ n ∈ Icc 1 M, fb n) ^ 2 := by
        simp_rw [← mul_sum, ← sum_mul]; rw [← sum_mul_sum]; ring
    _ ≤ (#x.1.divisors : ℝ) ^ 2 * (#x.2.divisors : ℝ) ^ 2 := by gcongr
    _ ≤ (Cd * (x.1 : ℝ) ^ (ε / 2)) ^ 2 * (Cd * (x.2 : ℝ) ^ (ε / 2)) ^ 2 := by
        gcongr
        · exact hd _ ha
        · exact hd _ hb
    _ = Cd ^ 4 * ((x.1 : ℝ) * x.2) ^ ε := by
        rw [Real.mul_rpow (by positivity) (by positivity), mul_pow, mul_pow,
          ← Real.rpow_natCast ((x.1 : ℝ) ^ (ε / 2)), ← Real.rpow_natCast ((x.2 : ℝ) ^ (ε / 2)),
          ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)]
        push_cast; ring_nf
    _ ≤ Cd ^ 4 * N ^ ε := by gcongr
