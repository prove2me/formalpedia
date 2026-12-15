-- Prove2me | solution 1 for Young.Hybrid.choose_P
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:41:29.242006+00:00
-- url     : https://prove2.me/submissions/471678ee-a8aa-4c1a-bbf2-aee7a694671d

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Mathlib

/-!
# Pushing `Q` or `N` up by a given factor

For `η > 0` there are constants such that, for `X = QkTN` and `1 ≤ Y ≤ X`,
`Δ(Q, k, T, N) ≪_η sup Δ(Q', k, T, N)` over `Q' ∈ [QY, QY · K X^η]`
(`youngBound_push_Q`), and likewise for `N` (`youngBound_push_N`).
-/

open Finset Real

namespace Young.Hybrid

variable {Θ : ThetaSel}

theorem log_le_two_sqrt {y : ℝ} (hy : 0 < y) : log y ≤ 2 * √y := by
  have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hy)
  have e : log y = 2 * log √y := by
    rw [← Real.log_rpow (Real.sqrt_pos.2 hy), show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, Real.sq_sqrt hy.le]
  linarith









end Young.Hybrid



open Finset Real
open Young
open Young.Hybrid
variable {Θ : ThetaSel}

/-- The choice of `P = P₀ X^η` and of the number `m ≤ M₀` of steps. -/
theorem solution {η : ℝ} (hη : 0 < η) : ∃ P0 : ℝ, 2 ^ 20 ≤ P0 ∧ ∃ M0 : ℕ,
    ∀ X Y : ℝ, 1 ≤ X → 1 ≤ Y → Y ≤ X → ∃ m : ℕ, m ≤ M0 ∧ Y ≤ (P0 * X ^ η) ^ m ∧
      (P0 * X ^ η) ^ m ≤ Y * (P0 * X ^ η) ∧
      2 * (log X + 2 * log (X * (8 * (P0 * X ^ η)) ^ m)) + 1 ≤ (P0 * X ^ η - log X) / 2 := by
  set M0 : ℕ := ⌈1 / η⌉₊ with hM0
  set c : ℝ := (M0 : ℝ) with hc
  have hc0 : 0 ≤ c := Nat.cast_nonneg _
  have hcη : c * η ≤ 1 + η := by
    have := (Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 1 / η)).le
    have h2 : c ≤ 1 / η + 1 := this
    calc c * η ≤ (1 / η + 1) * η := mul_le_mul_of_nonneg_right h2 hη.le
      _ = 1 + η := by field_simp
  set b : ℝ := (7 + 4 * (1 + η)) / η with hb
  have hb0 : 0 ≤ b := by positivity
  set P0 : ℝ := 2 ^ 20 + (32 * c + 32) ^ 2 + 4 * b + 48 * c + 8 with hP0
  have hP0ge : 2 ^ 20 ≤ P0 := by nlinarith
  refine ⟨P0, hP0ge, M0, fun X Y hX hY hYX ↦ ?_⟩
  have hXη : 1 ≤ X ^ η := Real.one_le_rpow hX hη.le
  set P := P0 * X ^ η with hP
  have hP1 : 2 ^ 20 ≤ P := by nlinarith
  have hPpos : 0 < P := by linarith
  set L := log X with hL
  have hL0 : 0 ≤ L := Real.log_nonneg hX
  have hlogP : log P = log P0 + η * L := by
    rw [hP, Real.log_mul (by linarith) (by positivity), Real.log_rpow (by linarith)]
  have hlogP0 : 0 < log P0 := Real.log_pos (by linarith)
  have hlogPpos : 0 < log P := by rw [hlogP]; positivity
  have hlogY : log Y ≤ L := Real.log_le_log (by linarith) hYX
  have hlogY0 : 0 ≤ log Y := Real.log_nonneg hY
  set m : ℕ := ⌈log Y / log P⌉₊ with hm
  have hratio : log Y / log P ≤ 1 / η := by
    rw [div_le_div_iff₀ hlogPpos hη]
    rw [hlogP]; nlinarith
  have hmM : m ≤ M0 := Nat.ceil_mono hratio
  have hmc : (m : ℝ) ≤ c := by rw [hc]; exact_mod_cast hmM
  have hm1 : log Y / log P ≤ m := Nat.le_ceil _
  have hm2 : (m : ℝ) < log Y / log P + 1 := Nat.ceil_lt_add_one (by positivity)
  have hlogPm : log (P ^ m) = m * log P := Real.log_pow _ _
  refine ⟨m, hmM, ?_, ?_, ?_⟩
  · rw [← Real.log_le_log_iff (by linarith) (by positivity), hlogPm]
    rwa [div_le_iff₀ hlogPpos] at hm1
  · rw [← Real.log_le_log_iff (by positivity) (by positivity), hlogPm,
      Real.log_mul (show Y ≠ 0 by linarith) (show P ≠ 0 by linarith)]
    have := (lt_div_iff₀ hlogPpos).1 (show (m : ℝ) - 1 < log Y / log P by linarith)
    have e : ((m : ℝ) - 1) * log P = m * log P - log P := by ring
    linarith
  · have hlog8 : log 8 < 3 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 8 by norm_num)
      have h2 : log 8 = 3 * log 2 := by
        rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
      have := Real.log_two_lt_d9
      linarith
    have hexp : log (X * (8 * P) ^ m) = L + m * (log 8 + log P0 + η * L) := by
      rw [Real.log_mul (by linarith) (by positivity), Real.log_pow,
        Real.log_mul (by norm_num) (by linarith), hlogP]
      ring
    rw [hexp]
    have hLX : L ≤ X ^ η / η := Real.log_le_rpow_div (by linarith) hη
    have hsq : 32 * c + 32 ≤ √P0 := by
      rw [Real.le_sqrt (by positivity) (by linarith)]
      rw [hP0]; linarith
    have hsqP0 : √P0 * √P0 = P0 := Real.mul_self_sqrt (by linarith)
    have hlogP0' : log P0 ≤ 2 * √P0 := log_le_two_sqrt (by linarith)
    have h1 : 4 * c * log P0 ≤ P0 / 4 := by
      have hs0 := Real.sqrt_nonneg P0
      have e1 : 4 * c * log P0 ≤ 4 * c * (2 * √P0) := mul_le_mul_of_nonneg_left hlogP0' (by positivity)
      have e2 : 8 * c * √P0 ≤ √P0 / 4 * √P0 := mul_le_mul_of_nonneg_right (by linarith) hs0
      nlinarith
    have h2 : (6.5 + 4 * (1 + η)) * L ≤ b * X ^ η := by
      have hηL : L * η ≤ X ^ η := (le_div_iff₀ hη).1 hLX
      have k1 : (6.5 + 4 * (1 + η)) * L ≤ (7 + 4 * (1 + η)) * L := by nlinarith
      have k2 : (7 + 4 * (1 + η)) * L = (7 + 4 * (1 + η)) / η * (L * η) := by
        field_simp
      have k3 : (7 + 4 * (1 + η)) / η * (L * η) ≤ b * X ^ η :=
        mul_le_mul_of_nonneg_left hηL hb0
      linarith
    have h3 : (m : ℝ) * (log 8 + log P0 + η * L) ≤ c * (3 + log P0) + (1 + η) * L := by
      have k1 : (m : ℝ) * η ≤ 1 + η := (mul_le_mul_of_nonneg_right hmc hη.le).trans hcη
      have k2 : (m : ℝ) * (log 8 + log P0) ≤ c * (3 + log P0) :=
        mul_le_mul hmc (by linarith) (by linarith [Real.log_nonneg (show (1:ℝ) ≤ 8 by norm_num)]) hc0
      have k3 : (m : ℝ) * η * L ≤ (1 + η) * L := mul_le_mul_of_nonneg_right k1 hL0
      have e : (m : ℝ) * (log 8 + log P0 + η * L) =
          (m : ℝ) * (log 8 + log P0) + (m : ℝ) * η * L := by ring
      linarith
    have hP0b : 4 * b + 48 * c + 8 ≤ P0 := by
      rw [hP0]; linarith [sq_nonneg (32 * c + 32)]
    have h5 : b * X ^ η + 12 * c + 4 * c * log P0 + 1 ≤ P0 * X ^ η / 2 := by
      have k : (P0 / 2 - b) * 1 ≤ (P0 / 2 - b) * X ^ η :=
        mul_le_mul_of_nonneg_left hXη (by linarith)
      have e : (P0 / 2 - b) * X ^ η = P0 * X ^ η / 2 - b * X ^ η := by ring
      linarith
    have e2 : (6.5 + 4 * (1 + η)) * L = 6.5 * L + 4 * ((1 + η) * L) := by ring
    linarith
