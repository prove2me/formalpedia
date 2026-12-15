-- Prove2me | solution 1 for Young.Hybrid.deltaPrime_of_h2
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:41:19.928033+00:00
-- url     : https://prove2.me/submissions/ce126899-6419-4065-a8ce-87d7e4b47ead

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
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
import Theorems.hex_32.hex_e8.Thm_Young_Hybrid_deltaPrime_aux
import Theorems.hex_d3.hex_49.Thm_Young_Hybrid_youngBound_mono
import Mathlib

/-!
# The bootstrap of Section 2: Theorems 1.5 and 1.6 imply Theorem 1.1

`H1 e`: `Δ ≪ X^ε (Q²kT + N^e)` and `H2 e`: `Δ ≪ X^ε ((Q²kT)^e + N)`, with `X = QkTN`.
The trivial bound gives `H2 2` (`h2_two`).  Young's Proposition 2.6 (`h1_of_h2`) and
Proposition 2.5 (`h2_of_h1`) improve `e` to `2 - 1/e`, and `H1 e` for `e` close to `1` gives
Theorem 1.1 (`theorem11_of_h1`).  This file: the setup, Lemmas 2.3 and 2.4, and the two ends of
the chain.
-/

open Finset Real

namespace Young.Hybrid







theorem pairs_eq_empty {N : ℝ} (hN : N < 1) : pairs N = ∅ := by
  unfold pairs
  rw [Nat.floor_eq_zero.2 hN]
  simp

theorem youngBound_of_lt_one {Θ : ThetaSel} {Q T N D : ℝ} {k : ℕ} (hN : N < 1) :
    YoungBound Θ Q k T N D := by
  intro α
  simp [youngSum, pairs_eq_empty hN]









/-! ### The two ends of the chain -/











end Young.Hybrid



open Finset Real
open Young
open Young.Hybrid

/-- **Young's Lemma 2.4**: `H2(e)` bounds `Δ'`. -/
theorem solution {e : ℝ} (he : 1 ≤ e) (h : H2 allΘ e) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R U M : ℝ) (k : ℕ), 0 ≤ M →
      DeltaPrimeBound R k U M (C * ((R ^ 2 * k * U) ^ 3 * M) ^ η * ((R ^ 2 * k * U) ^ e + M)) := by
  unfold H2 HBound at h
  obtain ⟨C, hC0, hC⟩ := h η hη
  refine ⟨C, hC0, fun R U M k hM X' R' U' C' ℓ hX hR' hU' hC' hℓ hB hXC ↦ ?_⟩
  set B := R ^ 2 * k * U
  by_cases hM1 : M / C' < 1
  · exact youngBound_of_lt_one hM1
  push Not at hM1
  refine youngBound_mono (hC R' U' (M / C') ℓ hR' hℓ hU' hM1) ?_
  obtain ⟨ha, hS, hXS, hXM, hMC⟩ := deltaPrime_aux hX hR' hU' hC' hℓ hB hM
  have hB1 : 1 ≤ B := le_trans (by nlinarith) hXS
  rw [le_div_iff₀ (by linarith)]
  have h1 : (R' * ℓ * U' * (M / C')) ^ η ≤ (B ^ 3 * M) ^ η :=
    Real.rpow_le_rpow (by positivity) ha hη.le
  have h2 : X' * (R' ^ 2 * ℓ * U') ^ e ≤ B ^ e := by
    have : X' ≤ X' ^ e := by
      simpa using Real.rpow_le_rpow_of_exponent_le hX he
    calc X' * (R' ^ 2 * ℓ * U') ^ e ≤ X' ^ e * (R' ^ 2 * ℓ * U') ^ e :=
          mul_le_mul_of_nonneg_right this (by positivity)
      _ = (X' * (R' ^ 2 * ℓ * U')) ^ e := (Real.mul_rpow (by linarith) (by linarith)).symm
      _ ≤ B ^ e := Real.rpow_le_rpow (by positivity) hXS (by linarith)
  have h3 : X' * (M / C') ≤ M := by
    rw [hXM]; exact mul_le_of_le_one_right hM ((div_le_one (by linarith)).2 hXC)
  have hpos : 0 ≤ C * (R' * ℓ * U' * (M / C')) ^ η := by positivity
  calc C * (R' * ℓ * U' * (M / C')) ^ η * ((R' ^ 2 * ℓ * U') ^ e + M / C') * X'
      = C * (R' * ℓ * U' * (M / C')) ^ η * (X' * (R' ^ 2 * ℓ * U') ^ e + X' * (M / C')) := by
        ring
    _ ≤ C * (R' * ℓ * U' * (M / C')) ^ η * (B ^ e + M) :=
        mul_le_mul_of_nonneg_left (add_le_add h2 h3) hpos
    _ ≤ C * (B ^ 3 * M) ^ η * (B ^ e + M) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hC0) (by positivity)
