-- Prove2me | solution 1 for InfoCausalityTLM.eq_A24_A25
-- status  : ACCEPTED   (prove)
-- author  : @mambocab
-- created : 2026-12-10T10:17:37.154417+00:00
-- url     : https://prove2.me/submissions/fe156447-2a9d-4514-8a18-cdcd418fa270

import Mathlib
import Definitions.hex_69.hex_5c.Def_InfoCausalityTLM_Box

open scoped Matrix
open InfoCausalityTLM

/-
Proof found and written by AI agents (Claude); machine-checked by Lean, not reviewed by a
mathematician. Thank you to the human verifier.
Style: ponytail (https://github.com/DietrichGebert/ponytail); comments follow the ethos of
LLM UI Smells (https://gist.github.com/birep/bb865b2799d3f86d55fde62d7911afbb).
-/

theorem solution (P : Behaviour) (hP : IsNSBox P) (hnd : NondetMarginals P)
    (ε : ℝ) (hε0 : -1 < ε) (hε1 : ε < 1) :
    let M : Matrix (Fin 2) (Fin 2) ℝ :=
      !![(1 + ε) / (1 - ε) * (1 - D P 0 0 ^ 2) + 1 - D P 0 1 ^ 2,
          D P 0 1 * D P 1 1 - D P 0 0 * D P 1 0;
         D P 0 1 * D P 1 1 - D P 0 0 * D P 1 0,
          (1 - ε) / (1 + ε) * (1 - D P 1 0 ^ 2) + 1 - D P 1 1 ^ 2]
    ((∀ κ₀ κ₁ : ℝ,
        κ₀ ^ 2 * (D P 0 0 ^ 2 * ((1 + ε) / 2) ^ 2 + D P 0 1 ^ 2 * ((1 - ε ^ 2) / 4)
            - (1 + ε) / 2)
          + κ₁ ^ 2 * (D P 1 0 ^ 2 * ((1 - ε) / 2) ^ 2 + D P 1 1 ^ 2 * ((1 - ε ^ 2) / 4)
            - (1 - ε) / 2)
          + 2 * κ₀ * κ₁ * ((1 - ε ^ 2) / 4) * (D P 0 0 * D P 1 0 - D P 0 1 * D P 1 1) ≤ 0)
        ↔ M.PosSemidef) ∧
    (0 ≤ M 0 0 ∧ 0 ≤ M 1 1) ∧
    (M.PosSemidef ↔
      (D P 0 0 * D P 1 0 - D P 0 1 * D P 1 1) ^ 2 ≤
        ((1 + ε) / (1 - ε) * (1 - D P 0 0 ^ 2) + 1 - D P 0 1 ^ 2) *
          ((1 - ε) / (1 + ε) * (1 - D P 1 0 ^ 2) + 1 - D P 1 1 ^ 2)) := by
  have hD : ∀ x y, D P x y ^ 2 ≤ 1 := by
    intro x y
    have hA : ∀ x y, corrA P x = (P 0 0 x y + P 0 1 x y) - (P 1 0 x y + P 1 1 x y) := by
      intro x y
      have h0 := hP.noSignalingA 0 x
      have h1 := hP.noSignalingA 1 x
      fin_cases y <;> simp_all [corrA, margA, sgn, Fin.sum_univ_two] <;> linarith
    have hB : ∀ x y, corrB P y = (P 0 0 x y + P 1 0 x y) - (P 0 1 x y + P 1 1 x y) := by
      intro x y
      have h0 := hP.noSignalingB 0 y
      have h1 := hP.noSignalingB 1 y
      fin_cases x <;> simp_all [corrB, margB, sgn, Fin.sum_univ_two] <;> linarith
    have hu : 0 < (1 - corrA P x ^ 2) * (1 - corrB P y ^ 2) := by
      have h1 := sq_lt_one_iff_abs_lt_one _ |>.mpr (hnd.1 x)
      have h2 := sq_lt_one_iff_abs_lt_one _ |>.mpr (hnd.2 y)
      exact mul_pos (by linarith) (by linarith)
    have hs := hP.normalized x y
    simp only [Fin.sum_univ_two] at hs
    unfold D
    rw [div_pow, Real.sq_sqrt hu.le, div_le_one hu]
    have hAB : corrAB P x y = P 0 0 x y + P 1 1 x y - P 0 1 x y - P 1 0 x y := by
      simp [corrAB, sgn, Fin.sum_univ_two]; ring
    rw [hAB, hA x y, hB x y]
    have a1 := hP.nonneg 0 0 x y
    have a2 := hP.nonneg 0 1 x y
    have a3 := hP.nonneg 1 0 x y
    have a4 := hP.nonneg 1 1 x y
    generalize P 0 0 x y = a at *
    generalize P 0 1 x y = b at *
    generalize P 1 0 x y = c at *
    generalize P 1 1 x y = d at *
    obtain rfl : d = 1 - a - b - c := by linarith
    nlinarith [mul_nonneg a1 a2, mul_nonneg a3 a4, mul_nonneg a1 a3, mul_nonneg a2 a4,
      mul_nonneg a1 a4, mul_nonneg a2 a3]
  have psdq : ∀ m n k : ℝ, (!![m, n; n, k] : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef ↔
      ∀ s t, 0 ≤ m * s ^ 2 + 2 * n * s * t + k * t ^ 2 := by
    intro m n k
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    have herm : (!![m, n; n, k] : Matrix (Fin 2) (Fin 2) ℝ).IsHermitian := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    simp only [herm, true_and]
    refine ⟨fun h s t => ?_, fun h x => ?_⟩
    · have := h ![s, t]
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at this
      linarith
    · have := h (x 0) (x 1)
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      linarith
  have psd2 : ∀ m n k : ℝ, 0 ≤ m → 0 ≤ k →
      ((!![m, n; n, k] : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef ↔ n ^ 2 ≤ m * k) := by
    intro m n k hm hk
    rw [psdq]
    constructor
    · intro h
      rcases hm.eq_or_lt with rfl | hm
      · by_contra hn
        have hn' : n ≠ 0 := by rintro rfl; simp at hn
        have := h (-(k + 1) / (2 * n)) 1
        have e : 2 * n * (-(k + 1) / (2 * n)) * 1 = -(k + 1) := by field_simp
        linarith
      · by_contra hn
        nlinarith [mul_pos hm (sub_pos.mpr (not_le.mp hn)), h n (-m)]
    · intro h s t
      rcases hm.eq_or_lt with rfl | hm
      · have : n = 0 := by nlinarith [sq_nonneg n]
        subst this; simp; positivity
      · nlinarith [sq_nonneg (m * s + n * t), sq_nonneg t, mul_nonneg hm.le (sub_nonneg.2 h),
          mul_nonneg (mul_nonneg hm.le (sub_nonneg.2 h)) (sq_nonneg t)]
  have h00 := hD 0 0
  have h01 := hD 0 1
  have h10 := hD 1 0
  have h11 := hD 1 1
  generalize D P 0 0 = a at *
  generalize D P 0 1 = b at *
  generalize D P 1 0 = c at *
  generalize D P 1 1 = e at *
  have hp : 0 < 1 + ε := by linarith
  have hq : 0 < 1 - ε := by linarith
  have hm : 0 ≤ (1 + ε) / (1 - ε) * (1 - a ^ 2) + 1 - b ^ 2 := by
    have : 0 ≤ (1 + ε) / (1 - ε) * (1 - a ^ 2) := by
      apply mul_nonneg (by positivity); linarith
    linarith
  have hk : 0 ≤ (1 - ε) / (1 + ε) * (1 - c ^ 2) + 1 - e ^ 2 := by
    have : 0 ≤ (1 - ε) / (1 + ε) * (1 - c ^ 2) := by
      apply mul_nonneg (by positivity); linarith
    linarith
  have key := psd2 _ (b * e - a * c) _ hm hk
  intro M
  have hsq : (a * c - b * e) ^ 2 = (b * e - a * c) ^ 2 := by ring
  refine ⟨?_, ⟨hm, hk⟩, by rw [hsq]; exact key⟩
  rw [show M.PosSemidef ↔ _ from psdq _ _ _]
  refine forall₂_congr fun s t => ?_
  have hid : s ^ 2 * (a ^ 2 * ((1 + ε) / 2) ^ 2 + b ^ 2 * ((1 - ε ^ 2) / 4) - (1 + ε) / 2)
      + t ^ 2 * (c ^ 2 * ((1 - ε) / 2) ^ 2 + e ^ 2 * ((1 - ε ^ 2) / 4) - (1 - ε) / 2)
      + 2 * s * t * ((1 - ε ^ 2) / 4) * (a * c - b * e) =
      -((1 - ε ^ 2) / 4) * (((1 + ε) / (1 - ε) * (1 - a ^ 2) + 1 - b ^ 2) * s ^ 2
        + 2 * (b * e - a * c) * s * t
        + ((1 - ε) / (1 + ε) * (1 - c ^ 2) + 1 - e ^ 2) * t ^ 2) := by
    field_simp; ring
  rw [hid]
  have : 0 < (1 - ε ^ 2) / 4 := by nlinarith
  constructor <;> intro h <;> nlinarith
