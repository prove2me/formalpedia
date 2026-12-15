-- Prove2me | solution 1 for Young.Hybrid.deltaPrime_of_h1
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:41:20.675717+00:00
-- url     : https://prove2.me/submissions/482cc903-1c88-439c-8edf-29e23b5b7419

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

/-- **Young's Lemma 2.3**: `H1(e)` bounds `Δ'`. -/
theorem solution {e : ℝ} (he : 1 ≤ e) (h : H1 allΘ e) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R U M : ℝ) (k : ℕ), 0 ≤ M →
      DeltaPrimeBound R k U M (C * ((R ^ 2 * k * U) ^ 3 * M) ^ η * (R ^ 2 * k * U + M ^ e)) := by
  unfold H1 HBound at h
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
  have h3 : X' * (M / C') ^ e ≤ M ^ e := by
    rw [Real.div_rpow hM (by linarith)]
    have hCe : C' ≤ C' ^ e := by simpa using Real.rpow_le_rpow_of_exponent_le hC' he
    have hCe0 : 0 < C' ^ e := by positivity
    rw [mul_div_assoc', div_le_iff₀ hCe0]
    exact mul_le_mul (hXC.trans hCe) le_rfl (by positivity) (by positivity) |>.trans_eq
      (by ring)
  have hpos : 0 ≤ C * (R' * ℓ * U' * (M / C')) ^ η := by positivity
  calc C * (R' * ℓ * U' * (M / C')) ^ η * (R' ^ 2 * ℓ * U' + (M / C') ^ e) * X'
      = C * (R' * ℓ * U' * (M / C')) ^ η * (X' * (R' ^ 2 * ℓ * U') + X' * (M / C') ^ e) := by
        ring
    _ ≤ C * (R' * ℓ * U' * (M / C')) ^ η * (B + M ^ e) :=
        mul_le_mul_of_nonneg_left (add_le_add hXS h3) hpos
    _ ≤ C * (B ^ 3 * M) ^ η * (B + M ^ e) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hC0) (by positivity)
