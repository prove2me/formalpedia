-- Prove2me | solution 1 for Helfgott.typeII_637_book
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-12T02:52:41.535371+00:00
-- url     : https://prove2.me/submissions/097a61e6-ae94-49e8-977d-0477ec0ad5e2
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_63.hex_4c.Def_V2T33_TIIDefs2
import Theorems.hex_c8.hex_8b.Thm_Helfgott_norm_typeII_le_637_book
import Theorems.hex_41.hex_cd.Thm_Helfgott_pointwise_637_book
import Theorems.hex_71.hex_6e.Thm_Helfgott_integral_G637_le_book

set_option maxHeartbeats 4000000

open Real Finset MeasureTheory
open TernaryGoldbach.MinorArcs
open Helfgott

theorem solution {α x Q : ℝ} {a k : ℤ} {q : ℕ} (hq : 1 ≤ q) (hcop : IsCoprime a (q : ℤ))
    (hα : |2 * α - a / q - k| ≤ 1 / (q * Q)) (hx : 0 < x) {U V : ℕ} (hU : 1 ≤ U)
    (hV : (2000000 : ℝ) ≤ V) (hVU : (V : ℝ) ≤ x / U) (hQ : 3.5 * (x / U) ≤ Q)
    (hqV : 2 * rexp 1 * q ≤ V) :
    ‖typeIIbook α x U V‖ ≤
      x / √(2 * Nat.totient q) * √((Real.log (x / (U * V)) + Real.log (2 * q) *
        (Real.log (Real.log (x / U / (2 * q))) - Real.log (Real.log (V / (2 * q))))) *
        (0.60428 * Real.log (x / (U * V)) + 0.0924 + 8 * zeta3 * √(x / V) / U)) +
      4 * √(kap1 x U V * q * x / (2 * Nat.totient q)) *
        (2 * √(x / U) + √(Real.log (2 * q)) *
        (2 * rexp 1 * √(2 * q) + 4 * √(x / U / Real.log (x / U / (2 * q))))) +
      8 * 1.4262 * x * √(kap1 x U V * (1 / 2 + 1 / U)) / √V := by
  have zeta3_nonneg : 0 ≤ zeta3 := by
    unfold TernaryGoldbach.MinorArcs.zeta3
    have := TernaryGoldbach.MinorArcs.zeta_three_halves_nonneg
    positivity

  have hU1 : (1 : ℝ) ≤ U := by exact_mod_cast hU
  have hU0 : (0 : ℝ) < U := by linarith
  have hV0 : (0 : ℝ) < V := by linarith
  have hV2 : 2 ≤ V := by exact_mod_cast (show (2 : ℝ) ≤ V by linarith)
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hφ : (0 : ℝ) < Nat.totient q := by exact_mod_cast Nat.totient_pos.2 hq
  have he : (2 : ℝ) < rexp 1 := by have := Real.add_one_lt_exp (one_ne_zero (α := ℝ)); linarith
  have hκ : 0 ≤ kap1 x U V := by unfold kap1; have := zeta3_nonneg; positivity
  have hζ := zeta3_nonneg
  set φ := (Nat.totient q : ℝ)
  set Λ₀ := Real.log (x / (U * V))
  set Φ := Real.log (2 * q) * (Real.log (Real.log (x / U / (2 * q))) -
    Real.log (Real.log (V / (2 * q))))
  set B := 0.15107 * Λ₀ + 0.0231 + 2 * zeta3 * √(x / V) / U
  have hRHS3 : 0 ≤ 8 * 1.4262 * x * √(kap1 x U V * (1 / 2 + 1 / U)) / √V := by positivity
  have hl2q : 0 < Real.log (2 * q) := Real.log_pos (by linarith)
  have hRHS2 : 0 ≤ 4 * √(kap1 x U V * q * x / (2 * φ)) * (2 * √(x / U) + √(Real.log (2 * q)) *
      (2 * rexp 1 * √(2 * q) + 4 * √(x / U / Real.log (x / U / (2 * q))))) := by positivity
  have hRHS1 : 0 ≤ x / √(2 * φ) * √((Λ₀ + Φ) * (0.60428 * Λ₀ + 0.0924 + 8 * zeta3 * √(x / V) / U)) := by
    positivity
  rcases hVU.lt_or_eq with hlt | heq
  swap
  · -- Degenerate range.
    have hint : IntervalIntegrable (G637 x U V q 1) volume V (x / U) := by
      first | (rw [← heq]) | (rw [← heq]; exact IntervalIntegrable.refl)
    have h := norm_typeII_le_637_book α hx hU hV2 hVU hint (fun W hW =>
      pointwise_637_book hq hcop hα hx hU hV hQ hqV one_pos hW)
    rw [← heq, intervalIntegral.integral_same, mul_zero] at h
    linarith
  -- Main case.
  have hΛ : 0 < Λ₀ := Real.log_pos (by
    rw [lt_div_iff₀ (by positivity)]; rw [lt_div_iff₀ hU0] at hlt; linarith)
  have hL1 : 1 ≤ Real.log (V / (2 * q)) := by
    rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ (by positivity)]; linarith
  have hΦ : 0 ≤ Φ := by
    refine mul_nonneg hl2q.le (sub_nonneg.2 (Real.log_le_log (by linarith)
      (Real.log_le_log (by positivity) (div_le_div_of_nonneg_right hVU (by positivity)))))
  set A := Λ₀ + Φ
  have hA : 0 < A := by linarith
  have hB : 0 < B := by positivity
  set β := √(B / A)
  have hβ : 0 < β := Real.sqrt_pos.2 (div_pos hB hA)
  obtain ⟨iG, IG⟩ := integral_G637_le_book hx hq hU hV0 hVU hqV hβ
  have h := norm_typeII_le_637_book α hx hU hV2 hVU iG (fun W hW =>
    pointwise_637_book hq hcop hα hx hU hV hQ hqV hβ hW)
  refine h.trans ((mul_le_mul_of_nonneg_left IG (by norm_num)).trans (le_of_eq ?_))
  -- `β = √B/√A` balances the main term.
  have hsA : 0 < √A := Real.sqrt_pos.2 hA
  have hsB : 0 < √B := Real.sqrt_pos.2 hB
  have hβe : β = √B / √A := Real.sqrt_div' _ hA.le
  have h8 : √(8 * φ) = 2 * √(2 * φ) := by
    rw [show 8 * φ = 2 ^ 2 * (2 * φ) by ring, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  have h4 : √(A * (0.60428 * Λ₀ + 0.0924 + 8 * zeta3 * √(x / V) / U)) = 2 * (√A * √B) := by
    rw [show A * (0.60428 * Λ₀ + 0.0924 + 8 * zeta3 * √(x / V) / U) = 2 ^ 2 * (A * B) by simp only [B]; ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num), Real.sqrt_mul hA.le]
  rw [h4, hβe, h8]
  have h2φ : 0 < √(2 * φ) := Real.sqrt_pos.2 (by positivity)
  have hAA : √A * √A = A := Real.mul_self_sqrt hA.le
  have hBB : √B * √B = B := Real.mul_self_sqrt hB.le
  have balance : ∀ X s a b : ℝ, 0 < s → 0 < a → 0 < b →
      4 * (X / (2 * s) * (b / a) / 2 * (a * a) + X / (2 * s) / (2 * (b / a)) * (b * b)) =
        X / s * (2 * (a * b)) := by
    intro X s a b hs ha hb; field_simp; ring
  have hbal := balance x (√(2 * φ)) (√A) (√B) h2φ hsA hsB
  rw [hAA, hBB] at hbal
  linear_combination hbal
