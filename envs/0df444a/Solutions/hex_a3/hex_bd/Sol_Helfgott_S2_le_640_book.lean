-- Prove2me | solution 1 for Helfgott.S2_le_640_book
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-12T04:50:41.459896+00:00
-- url     : https://prove2.me/submissions/a22ec590-a130-4961-9651-44701af84b56
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_63.hex_4c.Def_V2T33_TIIDefs2
import Definitions.hex_5c.hex_81.Def_V2T34_TIIDefs3
import Theorems.hex_52.hex_64.Thm_Helfgott_odd_block_bound_book

set_option maxHeartbeats 2000000

open Real Finset MeasureTheory
open ArithmeticFunction (moebius)
open TernaryGoldbach.MinorArcs

namespace TernaryGoldbach.MinorArcs

theorem logSqSum_nonneg (W' W : ℝ) : 0 ≤ logSqSum W' W := by
  unfold logSqSum
  exact sum_nonneg fun p _ => by positivity

theorem abs_sub_le_of_mem_Ioc {A₀ A₁ : ℝ} {m m' : ℤ} (hm : m ∈ Ioc ⌊A₀⌋ ⌊A₁⌋)
    (hm' : m' ∈ Ioc ⌊A₀⌋ ⌊A₁⌋) : |((m - m' : ℤ) : ℝ)| ≤ A₁ - A₀ := by
  rw [mem_Ioc] at hm hm'
  have h1 : (⌊A₁⌋ : ℝ) ≤ A₁ := Int.floor_le _
  have h2 : A₀ < (⌊A₀⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  have : |m - m'| ≤ ⌊A₁⌋ - ⌊A₀⌋ - 1 := by rw [abs_le]; omega
  have : ((|m - m'| : ℤ) : ℝ) ≤ ⌊A₁⌋ - ⌊A₀⌋ - 1 := by exact_mod_cast this
  rw [← Int.cast_abs]; linarith

theorem prop_5_2_4_c {α x δ U' W' W : ℝ} {a k : ℤ} {q : ℕ} (hq : 1 ≤ q)
    (hcop : IsCoprime a (q : ℤ)) (h2α : 2 * α = a / q + δ / x + k) (hx : 0 < x) (hW : 0 < W)
    (hδ0 : δ ≠ 0) (hcond : x / (4 * W) + q ≤ x / (|δ| * q)) (hU' : x / (2 * W) ≤ U')
    (hW' : 0 ≤ W') :
    (S2 α x U' W' W ≤ (W - W' + x / (|δ| * q)) * logSqSum W' W) ∧
    (∀ R : ℝ, 1 ≤ R → R ≤ W' → R ^ 2 ≤ x / (|δ| * q) / (q + x / (4 * W)) →
      Nat.totient q / q * Real.log R * S2 α x U' W' W ≤
        (W - W' + x / (|δ| * q)) * logSqSum W' W) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hδpos : 0 < |δ| := abs_pos.2 hδ0
  set s := (Ioc ⌊U'⌋ ⌊x / W⌋).filter Odd
  have hS2 : S2 α x U' W' W = ∑ m ∈ s, ‖primeExpSum W' W (α * m)‖ ^ 2 := by
    rw [S2, oddSqSum, sum_filter]
  have hcond' : (q + x / (4 * W)) * |δ| / x ≤ 1 / q := by
    rw [div_le_div_iff₀ hx hq0]
    rw [le_div_iff₀ (by positivity)] at hcond
    nlinarith
  have hres := Helfgott.odd_block_bound_book hq hcop h2α hx hδ0 s (fun m hm => (mem_filter.1 hm).2) (W' := W')
    (W := W)
    (Δ := x / (4 * W)) (by positivity) (by
      intro m hm m' hm'
      have := abs_sub_le_of_mem_Ioc (mem_filter.1 hm).1 (mem_filter.1 hm').1
      have h2 : x / W - U' ≤ 2 * (x / (4 * W)) := by
        have : x / W - x / (2 * W) = 2 * (x / (4 * W)) := by field_simp; ring
        linarith
      linarith) hcond' hW'
  rw [hS2]
  refine ⟨hres.1, fun R hR hRW hR2 => hres.2 R hR hRW ?_⟩
  have hpos : 0 < (q : ℝ) + x / (4 * W) := by positivity
  rw [le_div_iff₀ hpos] at hR2
  have : R ^ 2 * (q + x / (4 * W)) * (|δ| * q) ≤ x := by
    rwa [le_div_iff₀ (by positivity)] at hR2
  rw [mul_div_assoc', div_le_one hx]
  nlinarith

theorem S2_le_640' {α x δ Q : ℝ} {a k : ℤ} {q : ℕ} (hq : 1 ≤ q) (hcop : IsCoprime a (q : ℤ))
    (h2α : 2 * α = a / q + δ / x + k) (hδQ : |δ / x| ≤ 1 / (q * Q)) (hδ8 : 8 ≤ |δ|) (hx : 0 < x)
    (hQx : x ≤ Q ^ 2) {U V : ℕ} (hU : 1 ≤ U) {A : ℝ} (hVA : (V : ℝ) ≤ A)
    (hcV : |δ| * q * (1 + x / (2 * U * Q)) / 4 * rexp 1 ≤ A)
    {W : ℝ} (hW : W ∈ Set.Icc A (x / U)) :
    S2 α x (max U (x / (2 * W))) (max V (W / 2)) W ≤
      (2 / |δ| * x / (Nat.totient q * Real.log (W / (|δ| * q * (1 + x / (2 * U * Q)) / 4))) +
        q / Nat.totient q * (W / Real.log (W / (|δ| * q * (1 + x / (2 * U * Q)) / 4)))) *
        logSqSum (max V (W / 2)) W := by
  obtain ⟨hAW, hWx⟩ := hW
  have hVW : (V : ℝ) ≤ W := hVA.trans hAW
  replace hcV := hcV.trans hAW
  have hU1 : (1 : ℝ) ≤ U := by exact_mod_cast hU
  have hU0 : (0 : ℝ) < U := by linarith
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hφ : (0 : ℝ) < Nat.totient q := by exact_mod_cast Nat.totient_pos.2 hq
  have he : (2 : ℝ) < rexp 1 := by have := Real.add_one_lt_exp (one_ne_zero (α := ℝ)); linarith
  have hδ0 : δ ≠ 0 := by intro h; rw [h, abs_zero] at hδ8; linarith
  have hδp : 0 < |δ| := by linarith
  -- `|δ| q Q ≤ x`, `q ≤ x/8Q ≤ Q/8`.
  have hQ0 : 0 < Q := by
    by_contra hQ; push Not at hQ
    have : 1 / (q * Q) ≤ 0 := div_nonpos_of_nonneg_of_nonpos zero_le_one
      (mul_nonpos_of_nonneg_of_nonpos hq0.le hQ)
    have : |δ / x| ≤ 0 := hδQ.trans this
    rw [abs_div, abs_of_pos hx] at this
    have : 0 < |δ| / x := by positivity
    linarith
  have hδqQ : |δ| * q * Q ≤ x := by
    rw [abs_div, abs_of_pos hx, div_le_div_iff₀ hx (by positivity)] at hδQ; linarith
  have hq8 : q * (8 * Q) ≤ x := by nlinarith
  have hqQ : 8 * q ≤ Q := by
    by_contra h; push Not at h
    nlinarith
  set ε₁ := x / (2 * U * Q)
  have hε : 0 ≤ ε₁ := by positivity
  set c := |δ| * q * (1 + ε₁) / 4
  have hc2 : 2 ≤ c := by
    simp only [c]
    have : 8 * 1 * 1 ≤ |δ| * q * (1 + ε₁) := by
      have := mul_le_mul hδ8 hq1 zero_le_one hδp.le
      nlinarith
    linarith
  have hW0 : 0 < W := by have : (0 : ℝ) < c * rexp 1 := by positivity
                         linarith
  have hcW : c ≤ W := by nlinarith
  have hδqW : |δ| * q < 2 * W := by
    have h0 : 0 ≤ |δ| * q * ε₁ := by positivity
    have : |δ| * q ≤ 4 * c := by simp only [c]; linarith
    have h2c : 2 * c < W := by nlinarith
    linarith
  -- Hypotheses of (5.56).
  have hcond : x / (4 * W) + q ≤ x / (|δ| * q) := by
    rw [le_div_iff₀ (by positivity)]
    have h1 : x / (4 * W) * (|δ| * q) ≤ x / 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have h2 : q * (|δ| * q) ≤ x / 8 := by nlinarith
    nlinarith
  set R := √(W / c)
  have hR2 : R ^ 2 = W / c := Real.sq_sqrt (by positivity)
  have hR1 : 1 ≤ R := by rw [Real.one_le_sqrt, one_le_div (by positivity)]; exact hcW
  have hRW : R ≤ max (V : ℝ) (W / 2) := by
    refine le_trans ?_ (le_max_right _ _)
    rw [Real.sqrt_le_left (by positivity), div_le_iff₀ (by positivity)]
    have hW2 : 2 ≤ W := le_trans hc2 hcW
    nlinarith
  have hRcond : R ^ 2 ≤ x / (|δ| * q) / (q + x / (4 * W)) := by
    rw [hR2, div_le_div_iff₀ (by positivity) (by positivity)]
    have hqx : (q : ℝ) ≤ x / (8 * Q) := by rw [le_div_iff₀ (by positivity)]; linarith
    have hqW : q * W ≤ x * ε₁ / 4 := by
      have := mul_le_mul hqx hWx hW0.le (by positivity)
      refine this.trans (le_of_eq ?_)
      simp only [ε₁]; field_simp; ring
    simp only [c]
    rw [show x / (|δ| * q) * (|δ| * q * (1 + ε₁) / 4) = x * (1 + ε₁) / 4 by field_simp]
    have : W * (q + x / (4 * W)) = q * W + x / 4 := by field_simp
    rw [this]; linarith
  obtain ⟨-, hii⟩ := prop_5_2_4_c hq hcop h2α hx hW0 hδ0 hcond (U' := max (U : ℝ) (x / (2 * W)))
    (le_max_right _ _) (by positivity : (0 : ℝ) ≤ max (V : ℝ) (W / 2))
  have h := hii R hR1 hRW hRcond
  set L := Real.log (W / c)
  have hL : 0 < L := Real.log_pos (by rw [one_lt_div (by positivity)]; nlinarith)
  have hlogR : Real.log R = L / 2 := by simp only [R, L]; rw [Real.log_sqrt (by positivity)]
  rw [hlogR] at h
  have hlss := logSqSum_nonneg (max (V : ℝ) (W / 2)) W
  have hWW' : W - max (V : ℝ) (W / 2) ≤ W / 2 := by have := le_max_right (V : ℝ) (W / 2); linarith
  -- `S₂ ≤ (2q/(φL)) (W/2 + x/|δ|q) Σ`.
  have key : Nat.totient q / q * (L / 2) * S2 α x (max U (x / (2 * W))) (max V (W / 2)) W ≤
      Nat.totient q / q * (L / 2) * ((2 / |δ| * x / (Nat.totient q * L) +
        q / Nat.totient q * (W / L)) * logSqSum (max V (W / 2)) W) := by
    calc Nat.totient q / q * (L / 2) * S2 α x (max U (x / (2 * W))) (max V (W / 2)) W
        ≤ (W - max (V : ℝ) (W / 2) + x / (|δ| * q)) * logSqSum (max V (W / 2)) W := h
      _ ≤ (W / 2 + x / (|δ| * q)) * logSqSum (max V (W / 2)) W :=
          mul_le_mul_of_nonneg_right (by linarith) hlss
      _ = _ := by field_simp; ring
  exact le_of_mul_le_mul_left key (by positivity)

end TernaryGoldbach.MinorArcs

theorem solution {α x δ Q : ℝ} {a k : ℤ} {q : ℕ} (hq : 1 ≤ q) (hcop : IsCoprime a (q : ℤ))
    (h2α : 2 * α = a / q + δ / x + k) (hδQ : |δ / x| ≤ 1 / (q * Q)) (hδ8 : 8 ≤ |δ|) (hx : 0 < x)
    (hQx : x ≤ Q ^ 2) {U V : ℕ} (hU : 1 ≤ U) {A : ℝ} (hVA : (V : ℝ) ≤ A)
    (hcV : |δ| * q * (1 + x / (2 * U * Q)) / 4 * rexp 1 ≤ A)
    {W : ℝ} (hW : W ∈ Set.Icc A (x / U)) :
    TernaryGoldbach.MinorArcs.S2 α x (max U (x / (2 * W))) (max V (W / 2)) W ≤
      (2 / |δ| * x / (Nat.totient q * Real.log (W / (|δ| * q * (1 + x / (2 * U * Q)) / 4))) +
        q / Nat.totient q * (W / Real.log (W / (|δ| * q * (1 + x / (2 * U * Q)) / 4)))) *
        TernaryGoldbach.MinorArcs.logSqSum (max V (W / 2)) W :=
  TernaryGoldbach.MinorArcs.S2_le_640' hq hcop h2α hδQ hδ8 hx hQx hU hVA hcV hW
