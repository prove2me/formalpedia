-- Prove2me | solution 1 for QNatProofs.corollary_3_2_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:33:56.191856+00:00
-- url     : https://prove2.me/submissions/efb286d0-c33d-4a0b-80da-5fa830dc4fcf

import Mathlib
import Definitions.hex_41.hex_4e.Def_QNatProofs_psiState

set_option autoImplicit false

open QNatProofs
/-- **Corollary 3.2.1 (Parameters for random function security)** (Li, Parham, *Natural proofs for
quantum state preparation lower bounds*, arXiv:2610.06826 (held copy sha256 b604fa11…), p.15): "Let
`N = 2ⁿ ≥ 2`, let `T ∈ ℕ`, and let `ε ∈ (0, 1)` satisfying `ε ≥ 2e^{-N/8}`. Let `C ≥ 1` be a
universal constant for which Theorem 3.1 holds, and let `Samp` be a complex Gaussian sampler as in
Definition 3.1 with parameters `s ≥ 1/2`, `ξ ≤ ε/(16 C N^{3/2} 2^T)`, `η_samp ≤ ε/(4N)`. (20)
Then for `γ = 1/(2s)`, the state ensemble `D_rf` defined using `Samp` and `γ` is `ε`-close to the
Haar measure when viewing only truncated amplitude lists at precision `T`:
`TVD(al_T(D_rf), al_T(Haar_n)) ≤ ε`. (21)" -/
theorem solution (C : ℝ) (hC : 1 ≤ C) (hC31 : Thm31Const C) (n : ℕ) (hn : 2 ≤ 2 ^ n)
    (T : ℕ) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hεN : 2 * Real.exp (-((2 : ℝ) ^ n / 8)) ≤ ε) {R q : ℕ} (Samp : Sampler R q) (s ξ η : ℝ)
    (hSamp : IsComplexGaussianSampler s ξ η Samp) (hs : 1 / 2 ≤ s)
    (hξ : ξ ≤ ε / (16 * C * ((2 : ℝ) ^ n) ^ ((3 : ℝ) / 2) * (2 : ℝ) ^ T))
    (hη : η ≤ ε / (4 * (2 : ℝ) ^ n)) :
    tvdAl T (Drf n (1 / (2 * s)) Samp) (haar n) ≤ ε := by
  have hξ0 : 0 ≤ ξ := hSamp.2.1
  have hn1 : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      norm_num at hn
    · exact h
  have hN2 : (2 : ℝ) ≤ (2 : ℝ) ^ n := by
    have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn1
    simpa using this
  have hs0 : 0 < s := by linarith
  have hγ0 : 0 < 1 / (2 * s) := by positivity
  have hγ1 : 1 / (2 * s) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have hsγ : s * (1 / (2 * s)) = 1 / 2 := by
    field_simp
  have hN32 : 1 ≤ ((2 : ℝ) ^ n) ^ ((3 : ℝ) / 2) :=
    Real.one_le_rpow (by linarith) (by norm_num)
  have h2T : (1 : ℝ) ≤ 2 ^ T := one_le_pow₀ (by norm_num)
  have hK1 : 1 ≤ C * ((2 : ℝ) ^ n) ^ ((3 : ℝ) / 2) * (2 : ℝ) ^ T := by
    have h1 : 1 ≤ C * ((2 : ℝ) ^ n) ^ ((3 : ℝ) / 2) := by nlinarith
    nlinarith
  have hKpos : 0 < C * ((2 : ℝ) ^ n) ^ ((3 : ℝ) / 2) * (2 : ℝ) ^ T := by linarith
  have hξ' : ξ ≤ ε / (16 * (C * ((2 : ℝ) ^ n) ^ ((3 : ℝ) / 2) * (2 : ℝ) ^ T)) := by
    have e : 16 * C * ((2 : ℝ) ^ n) ^ ((3 : ℝ) / 2) * (2 : ℝ) ^ T =
        16 * (C * ((2 : ℝ) ^ n) ^ ((3 : ℝ) / 2) * (2 : ℝ) ^ T) := by ring
    rw [← e]
    exact hξ
  have hξsmall : ξ < 1 / 16 := by
    calc ξ ≤ ε / (16 * (C * ((2 : ℝ) ^ n) ^ ((3 : ℝ) / 2) * (2 : ℝ) ^ T)) := hξ'
      _ ≤ ε / 16 := by
          apply div_le_div_of_nonneg_left hε0.le (by norm_num)
          linarith
      _ < 1 / 16 := by linarith
  have hβ0 : 0 < 1 / 2 + ξ := by linarith
  have hβ1 : 1 / 2 + ξ < 1 := by linarith
  have hcond : s * (1 / (2 * s)) + ξ ≤ 1 / 2 + ξ := by rw [hsγ]
  have hmain := hC31 n hn1 (1 / (2 * s)) hγ0 hγ1 R q Samp s ξ η hSamp (1 / 2 + ξ) hβ0 hβ1
    hcond T
  have t1 : (2 : ℝ) ^ n * η ≤ ε / 4 := by
    have := mul_le_mul_of_nonneg_left hη (by linarith : (0 : ℝ) ≤ (2 : ℝ) ^ n)
    calc (2 : ℝ) ^ n * η ≤ (2 : ℝ) ^ n * (ε / (4 * (2 : ℝ) ^ n)) := this
      _ = ε / 4 := by field_simp
  have t2 : Real.exp (-((2 : ℝ) ^ n * (1 - (1 / 2 + ξ) ^ 2) ^ 2 / 2)) ≤ ε / 2 := by
    have hexp : Real.exp (-((2 : ℝ) ^ n * (1 - (1 / 2 + ξ) ^ 2) ^ 2 / 2)) ≤
        Real.exp (-((2 : ℝ) ^ n / 8)) := by
      apply Real.exp_le_exp.2
      have hb2 : (1 / 2 + ξ) ^ 2 ≤ 81 / 256 := by nlinarith
      have h1b : 175 / 256 ≤ 1 - (1 / 2 + ξ) ^ 2 := by linarith
      have h3 : (175 / 256 : ℝ) ^ 2 ≤ (1 - (1 / 2 + ξ) ^ 2) ^ 2 := by gcongr
      have h4 : (2 : ℝ) ^ n * (175 / 256 : ℝ) ^ 2 ≤ (2 : ℝ) ^ n * (1 - (1 / 2 + ξ) ^ 2) ^ 2 :=
        mul_le_mul_of_nonneg_left h3 (by linarith)
      nlinarith
    linarith
  have t3 : C * ((2 : ℝ) ^ n) ^ ((3 : ℝ) / 2) * (2 : ℝ) ^ T * (2 * ξ / (1 / 2 + ξ)) ≤
      ε / 4 := by
    have h1 : 2 * ξ / (1 / 2 + ξ) ≤ 4 * ξ := by
      rw [div_le_iff₀ hβ0]
      nlinarith
    calc C * ((2 : ℝ) ^ n) ^ ((3 : ℝ) / 2) * (2 : ℝ) ^ T * (2 * ξ / (1 / 2 + ξ))
        ≤ C * ((2 : ℝ) ^ n) ^ ((3 : ℝ) / 2) * (2 : ℝ) ^ T * (4 * ξ) :=
          mul_le_mul_of_nonneg_left h1 hKpos.le
      _ ≤ C * ((2 : ℝ) ^ n) ^ ((3 : ℝ) / 2) * (2 : ℝ) ^ T *
            (4 * (ε / (16 * (C * ((2 : ℝ) ^ n) ^ ((3 : ℝ) / 2) * (2 : ℝ) ^ T)))) := by
          gcongr
      _ = ε / 4 := by
          field_simp
          ring
  linarith
