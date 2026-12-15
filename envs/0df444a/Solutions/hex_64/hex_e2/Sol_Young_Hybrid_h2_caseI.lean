-- Prove2me | solution 1 for Young.Hybrid.h2_caseI
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:43:07.515336+00:00
-- url     : https://prove2.me/submissions/038ebb4f-4b5f-48e2-955e-eebfe9181ff9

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
import Theorems.hex_af.hex_46.Thm_Young_Hybrid_deltaPrimeBound_mono
import Theorems.hex_72.hex_7b.Thm_Young_Hybrid_deltaPrime_of_h1
import Theorems.hex_17.hex_4f.Thm_Young_Hybrid_le_prod_facts
import Theorems.hex_d3.hex_49.Thm_Young_Hybrid_youngBound_mono
import Mathlib

/-!
# Young's Propositions 2.5 and 2.6

* `h1_of_h2` (Proposition 2.6): Theorem 1.6 and `H2(e)` give `H1(2 - 1/e)`.
* `h2_of_h1` (Proposition 2.5): Theorem 1.5 and `H1(e)` give `H2(2 - 1/e)`.

In each, the main case (`Q²kT ≥ N^{2-1/e}`, resp. `N ≥ (Q²kT)^{2-1/e}`) is the theorem with
`Δ̄'` bounded by Lemma 2.4 (resp. 2.3); the other case is reduced to it by pushing `Q`
(resp. `N`) up with Lemma 2.2 (resp. 2.1).
-/

open Finset Real

namespace Young.Hybrid

variable {Θ : ThetaSel}

theorem pow_rpow_comm' {x : ℝ} (hx : 0 ≤ x) (n : ℕ) (η : ℝ) : (x ^ n) ^ η = (x ^ η) ^ n := by
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hx, ← Real.rpow_mul hx,
    mul_comm]

theorem rpow_le_sq_of_le {x y e : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : 1 ≤ y) (he0 : 0 ≤ e)
    (he2 : e ≤ 2) : x ^ e ≤ y ^ 2 := by
  calc x ^ e ≤ y ^ e := Real.rpow_le_rpow hx hxy he0
    _ ≤ y ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hy he2
    _ = y ^ 2 := Real.rpow_two y

/-- `(V^n)^η ≤ V` when `nη ≤ 1` and `V ≥ 1`. -/
theorem pow_rpow_le_self {V η : ℝ} (hV : 1 ≤ V) (hη : 0 ≤ η) {n : ℕ} (hn : n * η ≤ 1) :
    (V ^ n) ^ η ≤ V := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
  calc V ^ ((n : ℝ) * η) ≤ V ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hV hn
    _ = V := Real.rpow_one V

/-- `(x^{1/e})^e = x`. -/
theorem rpow_inv_rpow' {x e : ℝ} (hx : 0 ≤ x) (he : 0 < e) : (x ^ (1 / e)) ^ e = x := by
  rw [← Real.rpow_mul hx, one_div, inv_mul_cancel₀ he.ne', Real.rpow_one]



/-! ### Proposition 2.6 -/







/-! ### Proposition 2.5 -/

theorem A_le_X_sq {Q T N : ℝ} {k : ℕ} (hQ : 1 ≤ Q) (hk : 1 ≤ k) (hT : 1 ≤ T) (hN : 1 ≤ N) :
    Q ^ 2 * k * T ≤ (Q * k * T * N) ^ 2 := by
  obtain ⟨hX1, hQX, hkX, hTX, hNX⟩ := le_prod_facts hQ hk hT hN
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : Q * k * T ≤ Q * k * T * N := le_mul_of_one_le_right (by positivity) hN
  calc Q ^ 2 * k * T = Q * (Q * k * T) := by ring
    _ ≤ (Q * k * T * N) * (Q * k * T * N) := mul_le_mul hQX h1 (by positivity) (by linarith)
    _ = (Q * k * T * N) ^ 2 := by ring











end Young.Hybrid



open Finset Real
open Young
open Young.Hybrid
variable {Θ : ThetaSel}

/-- The main case of Proposition 2.5: `(Q²kT)² ≤ N (Q²kT)^{1/e}`, i.e. `(Q²kT)^{2-1/e} ≤ N`. -/
theorem solution (T15 : Theorem15' Θ) {e : ℝ} (he1 : 1 ≤ e) (he2 : e ≤ 2) (h : H1 allΘ e) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ (Q T N : ℝ) (k : ℕ), 1 ≤ Q → 1 ≤ k → 1 ≤ T → 1 ≤ N →
      (Q ^ 2 * k * T) ^ 2 ≤ N * (Q ^ 2 * k * T) ^ (1 / e) →
        YoungBound Θ Q k T N (C * (Q * k * T * N) ^ ε * N) := by
  intro ε hε
  set η := min (ε / 30) (1 / 60) with hηdef
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  have hη30 : 30 * η ≤ ε := by have := min_le_left (ε / 30) (1 / 60); linarith
  have hη60 : 60 * η ≤ 1 := by have := min_le_right (ε / 30) (1 / 60); linarith
  obtain ⟨C15, hC15, hT15⟩ := T15 η hη
  obtain ⟨C1, hC1, hDP⟩ := deltaPrime_of_h1 he1 h hη
  refine ⟨C15 * (1 + 2 * C1), by positivity, fun Q T N k hQ hk hT hN hcase ↦ ?_⟩
  obtain ⟨hX1, hQX, hkX, hTX, hNX⟩ := le_prod_facts hQ hk hT hN
  have hAX := A_le_X_sq hQ hk hT hN
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  set A := Q ^ 2 * k * T with hAdef
  set X := Q * k * T * N with hXdef
  have hA : 1 ≤ A := by
    have := one_le_pow₀ (n := 2) hQ
    have := one_le_mul_of_one_le_of_one_le this hk'
    exact one_le_mul_of_one_le_of_one_le this hT
  have he0 : 0 < e := by linarith
  have hAe : A ^ (1 / e) ≤ A := by
    calc A ^ (1 / e) ≤ A ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hA (by rw [div_le_one he0]; exact he1)
      _ = A := Real.rpow_one A
  have hAN : A ≤ N := by nlinarith [Real.rpow_nonneg (show (0 : ℝ) ≤ A by linarith) (1 / e)]
  have hcond : A ≤ N := hAN
  set Ns := Q ^ 4 * k ^ 2 * T ^ 2 / N with hNs
  have hNsA : Ns = A ^ 2 / N := by rw [hNs, hAdef]; ring
  have hNs0 : 0 ≤ Ns := by positivity
  set W := (Q ^ 2 * k * T * Ns) ^ η with hW
  have hW0 : 0 ≤ W := by positivity
  set V := X ^ η with hV
  have hV1 : 1 ≤ V := Real.one_le_rpow hX1 hη.le
  have hWV : W ≤ V ^ 6 := by
    rw [hW, hV, ← pow_rpow_comm' (by linarith)]
    refine Real.rpow_le_rpow (by positivity) ?_ hη.le
    rw [hNsA]
    have h1 : A * (A ^ 2 / N) ≤ A ^ 3 := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith [pow_pos (by linarith : (0:ℝ) < A) 3]
    calc A * (A ^ 2 / N) ≤ A ^ 3 := h1
      _ ≤ ((X) ^ 2) ^ 3 := pow_le_pow_left₀ (by linarith) hAX 3
      _ = X ^ 6 := by ring
  set B := A * W ^ 3 with hB
  have hB0 : 0 ≤ B := by positivity
  set Dw := C1 * (B ^ 3 * (Ns * W)) ^ η * (B + (Ns * W) ^ e) with hDw
  have hbar : DeltaPrimeBarBound η Q k T Ns Dw := by
    intro R U M hR1 hR2 hU1 hU2 hM1 hM2
    refine deltaPrimeBound_mono (hDP R U M k (by linarith)) ?_
    have hRk : R ^ 2 * k * U ≤ B := by
      have hR : R ^ 2 ≤ (Q * W) ^ 2 := pow_le_pow_left₀ (by linarith) hR2 2
      calc R ^ 2 * k * U ≤ (Q * W) ^ 2 * k * (T * W) := by gcongr; linarith
        _ = B := by rw [hB, hAdef]; ring
    have hRk0 : 0 ≤ R ^ 2 * k * U := by
      have : 0 ≤ U := by linarith
      positivity
    have hM0 : 0 ≤ M := by linarith
    refine mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
      (mul_le_mul (pow_le_pow_left₀ hRk0 hRk 3) hM2 hM0 (by positivity)) hη.le) hC1)
      (add_le_add hRk (Real.rpow_le_rpow hM0 hM2 (by linarith))) (by positivity)
      (by positivity)
  have hY := hT15 Q T N k hQ hk hT hN hcond Dw (by positivity) hbar
  refine youngBound_mono hY ?_
  -- the arithmetic
  have hA2N : A ^ 2 / N ≤ A ^ (1 / e) := by
    rw [div_le_iff₀ (by linarith)]; linarith [mul_comm N (A ^ (1 / e))]
  have hNsWe : (Ns * W) ^ e ≤ A * V ^ 18 := by
    rw [Real.mul_rpow hNs0 hW0, hNsA]
    have h1 : (A ^ 2 / N) ^ e ≤ A := by
      calc (A ^ 2 / N) ^ e ≤ (A ^ (1 / e)) ^ e :=
            Real.rpow_le_rpow (by positivity) hA2N (by linarith)
        _ = A := rpow_inv_rpow' (by linarith) he0
    have h2 : W ^ e ≤ (V ^ 6) ^ 2 := rpow_le_sq_of_le hW0 hWV (one_le_pow₀ hV1) (by linarith) he2
    have h3 : (V ^ 6) ^ 2 ≤ V ^ 18 := by
      rw [← pow_mul]; exact pow_le_pow_right₀ hV1 (by norm_num)
    exact mul_le_mul h1 (h2.trans h3) (by positivity) (by linarith)
  have hBle : B ≤ A * V ^ 18 := by
    rw [hB]
    calc A * W ^ 3 ≤ A * (V ^ 6) ^ 3 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hW0 hWV 3) (by linarith)
      _ = A * V ^ 18 := by ring
  have hpowη : (B ^ 3 * (Ns * W)) ^ η ≤ V ^ 11 := by
    have hNsle : Ns ≤ X ^ 4 := by
      rw [hNsA]
      calc A ^ 2 / N ≤ A ^ 2 := div_le_self (by positivity) hN
        _ ≤ (X ^ 2) ^ 2 := pow_le_pow_left₀ (by linarith) hAX 2
        _ = X ^ 4 := by ring
    have h1 : B ^ 3 * (Ns * W) ≤ X ^ 10 * V ^ 60 := by
      have hB' : B ≤ X ^ 2 * V ^ 18 := by
        rw [hB]
        calc A * W ^ 3 ≤ X ^ 2 * (V ^ 6) ^ 3 :=
              mul_le_mul hAX (pow_le_pow_left₀ hW0 hWV 3) (by positivity) (by positivity)
          _ = X ^ 2 * V ^ 18 := by ring
      calc B ^ 3 * (Ns * W) ≤ (X ^ 2 * V ^ 18) ^ 3 * (X ^ 4 * V ^ 6) :=
            mul_le_mul (pow_le_pow_left₀ hB0 hB' 3) (mul_le_mul hNsle hWV hW0 (by positivity))
              (by positivity) (by positivity)
        _ = X ^ 10 * V ^ 60 := by ring
    calc (B ^ 3 * (Ns * W)) ^ η ≤ (X ^ 10 * V ^ 60) ^ η :=
          Real.rpow_le_rpow (by positivity) h1 hη.le
      _ = (X ^ 10) ^ η * (V ^ 60) ^ η := Real.mul_rpow (by positivity) (by positivity)
      _ = V ^ 10 * (V ^ 60) ^ η := by rw [pow_rpow_comm' (by linarith)]
      _ ≤ V ^ 10 * V := mul_le_mul_of_nonneg_left
          (pow_rpow_le_self hV1 hη.le (by push_cast; linarith)) (by positivity)
      _ = V ^ 11 := by ring
  have hDw : N / A * Dw ≤ 2 * C1 * V ^ 29 * N := by
    have hNA0 : 0 ≤ N / A := by positivity
    have h1 : N / A * (B + (Ns * W) ^ e) ≤ 2 * N * V ^ 18 := by
      have := add_le_add hBle hNsWe
      calc N / A * (B + (Ns * W) ^ e) ≤ N / A * (A * V ^ 18 + A * V ^ 18) :=
            mul_le_mul_of_nonneg_left this hNA0
        _ = 2 * N * V ^ 18 := by field_simp; ring
    calc N / A * Dw = C1 * (B ^ 3 * (Ns * W)) ^ η * (N / A * (B + (Ns * W) ^ e)) := by
          rw [hDw]; ring
      _ ≤ C1 * V ^ 11 * (2 * N * V ^ 18) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpowη hC1) h1 (by positivity) (by positivity)
      _ = 2 * C1 * V ^ 29 * N := by ring
  have hV30 : V ^ 30 ≤ X ^ ε := by
    rw [hV, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    exact Real.rpow_le_rpow_of_exponent_le hX1 (by push_cast; linarith)
  calc C15 * X ^ η * (N + N / A * Dw) ≤ C15 * V * (N + 2 * C1 * V ^ 29 * N) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ ≤ C15 * V * (V ^ 29 * N + 2 * C1 * V ^ 29 * N) := by
        gcongr
        exact le_mul_of_one_le_left (by linarith) (one_le_pow₀ hV1)
    _ = C15 * (1 + 2 * C1) * V ^ 30 * N := by ring
    _ ≤ C15 * (1 + 2 * C1) * X ^ ε * N := by gcongr
