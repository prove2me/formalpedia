-- Prove2me | solution 1 for Helfgott.gxbook_hfunbook_scale_le_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-09T01:05:19.235511+00:00
-- url     : https://prove2.me/submissions/23edf997-2676-4c86-9a5c-112756e284ce

import Mathlib
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_7a.hex_59.Def_Helfgott_MinorTotalNumerics
import Definitions.hex_c9.hex_3e.Def_Helfgott_Smoothings
open MeasureTheory
open Real Set
open scoped BigOperators Classical

namespace Helfgott

/-! ## Numerics for the base constant `e^γ` and the exponential

The `book` normalisation replaces `e^γ` by the decimal `0.5772156649...` inside
`Real.exp`.  We record the only lower bound needed below. -/

theorem one_half_le_exp_gamma_book :
    (1.5 : ℝ) ≤ Real.exp 0.5772156649015328606065120900824024 := by
  have hlog : Real.log (1.5 : ℝ) ≤ 0.5772156649015328606065120900824024 := by
    have h1 : Real.log (1.5 : ℝ) ≤ 1.5 - 1 :=
      Real.log_le_sub_one_of_pos (by norm_num)
    linarith
  calc (1.5 : ℝ) = Real.exp (Real.log 1.5) := (Real.exp_log (by norm_num)).symm
    _ ≤ Real.exp 0.5772156649015328606065120900824024 := Real.exp_le_exp.mpr hlog

theorem exp_six_le : rexp 6 ≤ 670 := by
  have h := Real.exp_one_lt_d9
  have e : rexp 6 = rexp 1 ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
  rw [e]
  calc rexp 1 ^ 6 ≤ 2.7182818286 ^ 6 := by gcongr
    _ ≤ 670 := by norm_num

theorem exp_nine_le : rexp 9 ≤ 8200 := by
  have h := Real.exp_one_lt_d9
  have e : rexp 9 = rexp 1 ^ 9 := by rw [← Real.exp_nat_mul]; norm_num
  rw [e]
  calc rexp 1 ^ 9 ≤ 2.7182818286 ^ 9 := by gcongr
    _ ≤ 8200 := by norm_num

theorem log_six_ge : (1.79 : ℝ) ≤ Real.log 6 := by
  have h : rexp 1.79 ≤ 6 := by
    have hb := Real.exp_bound' (x := 0.79) (by norm_num) (by norm_num) (n := 6) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at hb
    have e : rexp 1.79 = rexp 1 * rexp 0.79 := by rw [← Real.exp_add]; norm_num
    rw [e]; nlinarith [Real.exp_one_lt_d9, Real.exp_pos 0.79]
  rw [Real.le_log_iff_exp_le (by norm_num)]
  exact h

/-! ## Monotonicity of `Frbook` and `Lgbook` -/

theorem Frbook_monotoneOn : MonotoneOn Frbook (Ici 670) := by
  intro a ha b hb hab
  have ha670 : (670 : ℝ) ≤ a := ha
  have hb670 : (670 : ℝ) ≤ b := hb
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hla : (6 : ℝ) ≤ Real.log a := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    exact exp_six_le.trans ha670
  have hlb : (6 : ℝ) ≤ Real.log b := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    exact exp_six_le.trans hb670
  have hu : (1.79 : ℝ) ≤ Real.log (Real.log a) := by
    have h6 : (0 : ℝ) < Real.log a := by linarith
    calc (1.79 : ℝ) ≤ Real.log 6 := log_six_ge
      _ ≤ Real.log (Real.log a) := Real.log_le_log (by norm_num) hla
  have huv : Real.log (Real.log a) ≤ Real.log (Real.log b) :=
    Real.log_le_log (by linarith) (Real.log_le_log ha0 hab)
  have hv : (1.79 : ℝ) ≤ Real.log (Real.log b) := hu.trans huv
  have hua0 : Real.log (Real.log a) ≠ 0 := by linarith
  have hvb0 : Real.log (Real.log b) ≠ 0 := by linarith
  have hprodne : Real.log (Real.log a) * Real.log (Real.log b) ≠ 0 :=
    mul_ne_zero hua0 hvb0
  have hprod : (0 : ℝ) < Real.log (Real.log a) * Real.log (Real.log b) := by positivity
  have hfrac : 2.50637 / (Real.log (Real.log a) * Real.log (Real.log b)) ≤ 1.5 := by
    rw [div_le_iff₀ hprod]
    have hsq : (1.79 : ℝ) * 1.79 ≤ Real.log (Real.log a) * Real.log (Real.log b) :=
      mul_le_mul hu hv (by norm_num) (by linarith)
    nlinarith
  have hc := one_half_le_exp_gamma_book
  have heq : Frbook b - Frbook a =
      (Real.log (Real.log b) - Real.log (Real.log a)) *
        (Real.exp 0.5772156649015328606065120900824024 -
          2.50637 / (Real.log (Real.log a) * Real.log (Real.log b))) := by
    unfold Frbook
    field_simp [hua0, hvb0, hprodne]
    ring
  have hnonneg : 0 ≤ (Real.log (Real.log b) - Real.log (Real.log a)) *
      (Real.exp 0.5772156649015328606065120900824024 -
        2.50637 / (Real.log (Real.log a) * Real.log (Real.log b))) := by
    apply mul_nonneg
    · linarith
    · linarith
  linarith [heq, hnonneg]

theorem Frbook_pos {r : ℝ} (hr : 670 ≤ r) : 0 < Frbook r := by
  have h6 : (6 : ℝ) ≤ Real.log r := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    exact exp_six_le.trans hr
  have hu : (1.79 : ℝ) ≤ Real.log (Real.log r) := by
    calc (1.79 : ℝ) ≤ Real.log 6 := log_six_ge
      _ ≤ Real.log (Real.log r) := Real.log_le_log (by norm_num) h6
  have hu0 : 0 < Real.log (Real.log r) := by linarith
  unfold Frbook
  have h1 : 0 < Real.exp 0.5772156649015328606065120900824024 * Real.log (Real.log r) :=
    mul_pos (Real.exp_pos _) hu0
  have h2 : 0 < 2.50637 / Real.log (Real.log r) := div_pos (by norm_num) hu0
  linarith

theorem Lgbook_monotoneOn : MonotoneOn Lgbook (Ici 1340) := by
  intro a ha b hb hab
  have ha1340 : (1340 : ℝ) ≤ a := ha
  have hb1340 : (1340 : ℝ) ≤ b := hb
  have ha' : (670 : ℝ) ≤ a / 2 := by linarith
  have hb' : (670 : ℝ) ≤ b / 2 := by linarith
  have hF : Frbook (a / 2) ≤ Frbook (b / 2) :=
    Frbook_monotoneOn (show a / 2 ∈ Ici (670 : ℝ) from ha')
      (show b / 2 ∈ Ici (670 : ℝ) from hb') (by linarith)
  have hFb : 0 < Frbook (b / 2) := Frbook_pos hb'
  have hl : Real.log a ≤ Real.log b := Real.log_le_log (by linarith) hab
  have hla : 0 ≤ Real.log a := Real.log_nonneg (by linarith)
  unfold Lgbook
  have h1 : Frbook (a / 2) * (13 / 4 * Real.log a + 7.82) ≤
      Frbook (b / 2) * (13 / 4 * Real.log b + 7.82) :=
    mul_le_mul hF (by linarith) (by linarith) (by linarith)
  linarith

/-! ## The logarithmic factor `Rbook` -/

theorem Rbook_nonneg {x t : ℝ} (ht1 : 1 ≤ t) (ht : t ≤ x ^ (1 / 3 : ℝ) / 3) :
    0 ≤ Rbook x t := by
  unfold Rbook
  have h4 : 0 < Real.log (4 * t) := Real.log_pos (by linarith)
  have hb : 1 < 9 * x ^ (1 / 3 : ℝ) / (2.004 * t) := by
    rw [one_lt_div (by positivity)]; linarith
  have hl : 0 < Real.log (9 * x ^ (1 / 3 : ℝ) / (2.004 * t)) := Real.log_pos hb
  have : 0 ≤ Real.log (1 + Real.log (4 * t) / (2 * Real.log (9 * x ^ (1 / 3 : ℝ) / (2.004 * t)))) :=
    Real.log_nonneg (by
      have := div_pos h4 (by positivity : (0:ℝ) < 2 * Real.log (9 * x ^ (1 / 3 : ℝ) / (2.004 * t)))
      linarith)
  linarith

theorem Rbook_le_Rbook {z z' t t' : ℝ} (ht' : 1 ≤ 4 * t') (htt : t' ≤ t)
    (hb : 1 < 9 * z ^ (1 / 3 : ℝ) / (2.004 * t))
    (hbb : 9 * z ^ (1 / 3 : ℝ) / (2.004 * t) ≤ 9 * z' ^ (1 / 3 : ℝ) / (2.004 * t')) :
    Rbook z' t' ≤ Rbook z t := by
  unfold Rbook
  have ht0 : 0 < t' := by linarith
  have hu := Real.log_le_log (by linarith) (show 4 * t' ≤ 4 * t by linarith)
  have hu0 : 0 ≤ Real.log (4 * t') := Real.log_nonneg ht'
  have hv0 : 0 < Real.log (9 * z ^ (1 / 3 : ℝ) / (2.004 * t)) := Real.log_pos hb
  have hv := Real.log_le_log (by linarith) hbb
  have hq : Real.log (4 * t') / (2 * Real.log (9 * z' ^ (1 / 3 : ℝ) / (2.004 * t'))) ≤
      Real.log (4 * t) / (2 * Real.log (9 * z ^ (1 / 3 : ℝ) / (2.004 * t))) := by
    apply div_le_div₀ (hu0.trans hu) hu (by positivity) (by linarith)
  have hq0 : 0 ≤ Real.log (4 * t') / (2 * Real.log (9 * z' ^ (1 / 3 : ℝ) / (2.004 * t'))) :=
    div_nonneg hu0 (by linarith)
  have := Real.log_le_log (by linarith) (add_le_add_right hq 1)
  linarith

/-! ## Scaling of `gxbook` -/

theorem gxbook_scale_le_of_le_one {y n w : ℝ} (hy : 0 < y) (hw : 0 < w) (hw1 : w ≤ 1)
    (hn : 670 ≤ w * n) (hny : n ≤ y ^ (1 / 3 : ℝ) / 6) :
    gxbook (w * y) (w * n) ≤ gxbook y n / w := by
  have hn0 : 0 < n := by nlinarith
  have hn670 : 670 ≤ n := by nlinarith
  have hw13 : w ≤ w ^ (1 / 3 : ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hw hw1 (show (1 / 3 : ℝ) ≤ 1 by norm_num)
  have hY : 0 < y ^ (1 / 3 : ℝ) := by positivity
  have hwy : (w * y) ^ (1 / 3 : ℝ) = w ^ (1 / 3 : ℝ) * y ^ (1 / 3 : ℝ) :=
    Real.mul_rpow hw.le hy.le
  have hR : Rbook (w * y) (2 * (w * n)) ≤ Rbook y (2 * n) := by
    refine Rbook_le_Rbook (by nlinarith) (by nlinarith) ?_ ?_
    · rw [one_lt_div (by positivity)]; nlinarith
    · rw [hwy, div_le_div_iff₀ (by positivity) (by positivity)]
      have : y ^ (1 / 3 : ℝ) * (2.004 * (2 * (w * n))) ≤
          w ^ (1 / 3 : ℝ) * y ^ (1 / 3 : ℝ) * (2.004 * (2 * n)) := by
        have := mul_le_mul_of_nonneg_left hw13 (by positivity : (0:ℝ) ≤ y ^ (1 / 3 : ℝ) * 4.008 * n)
        nlinarith
      nlinarith
  have hR0 : 0 ≤ Rbook (w * y) (2 * (w * n)) := Rbook_nonneg (by nlinarith) (by
    rw [hwy]
    have := mul_le_mul_of_nonneg_left hw13 (by positivity : (0:ℝ) ≤ y ^ (1 / 3 : ℝ))
    nlinarith)
  have hl : Real.log (2 * (w * n)) ≤ Real.log (2 * n) := Real.log_le_log (by nlinarith) (by nlinarith)
  have hl0 : 0 ≤ Real.log (2 * (w * n)) := Real.log_nonneg (by nlinarith)
  have hF : Frbook (w * n) ≤ Frbook n :=
    Frbook_monotoneOn (show w * n ∈ Ici (670 : ℝ) from hn)
      (show n ∈ Ici (670 : ℝ) from hn670) (by nlinarith)
  have hF0 := Frbook_pos hn
  have hnum : (Rbook (w * y) (2 * (w * n)) * Real.log (2 * (w * n)) + 0.8764) * √(Frbook (w * n)) + 2.511 ≤
      (Rbook y (2 * n) * Real.log (2 * n) + 0.8764) * √(Frbook n) + 2.511 := by
    have h1 : Rbook (w * y) (2 * (w * n)) * Real.log (2 * (w * n)) ≤ Rbook y (2 * n) * Real.log (2 * n) :=
      mul_le_mul hR hl hl0 (hR0.trans hR)
    have h2 := Real.sqrt_le_sqrt hF
    have := mul_le_mul (add_le_add_right h1 0.8764) h2 (Real.sqrt_nonneg _) (by
      have := mul_nonneg (hR0.trans hR) (hl0.trans hl); linarith)
    linarith
  have hnum0 : 0 ≤ (Rbook y (2 * n) * Real.log (2 * n) + 0.8764) * √(Frbook n) + 2.511 := by
    have := mul_nonneg (hR0.trans hR) (hl0.trans hl); positivity
  have hsq : √(2 * (w * n)) = √w * √(2 * n) := by
    rw [show 2 * (w * n) = w * (2 * n) by ring, Real.sqrt_mul hw.le]
  have hsw : w ≤ √w := by
    rw [Real.le_sqrt hw.le hw.le]; nlinarith
  have hA : ((Rbook (w * y) (2 * (w * n)) * Real.log (2 * (w * n)) + 0.8764) * √(Frbook (w * n)) + 2.511) /
      √(2 * (w * n)) ≤ ((Rbook y (2 * n) * Real.log (2 * n) + 0.8764) * √(Frbook n) + 2.511) / √(2 * n) / w := by
    rw [div_div, hsq]
    calc _ ≤ ((Rbook y (2 * n) * Real.log (2 * n) + 0.8764) * √(Frbook n) + 2.511) / (√w * √(2 * n)) :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ ≤ _ := by
          apply div_le_div_of_nonneg_left hnum0 (by positivity)
          rw [mul_comm]; exact mul_le_mul_of_nonneg_right hsw (Real.sqrt_nonneg _)
  have hL : Lgbook (2 * (w * n)) / (w * n) ≤ Lgbook (2 * n) / n / w := by
    rw [div_div, mul_comm n w]
    exact div_le_div_of_nonneg_right (Lgbook_monotoneOn (show 2 * (w * n) ∈ Ici (1340 : ℝ) by
      simp only [mem_Ici]; linarith) (show 2 * n ∈ Ici (1340 : ℝ) by simp only [mem_Ici]; linarith)
      (by nlinarith)) (by positivity)
  have hC : 3.8 * (w * y) ^ (-1 / 6 : ℝ) ≤ 3.8 * y ^ (-1 / 6 : ℝ) / w := by
    have h1 : w ^ (-1 / 6 : ℝ) ≤ w⁻¹ := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_ge hw hw1 (by norm_num)
    have := mul_le_mul_of_nonneg_left h1 (by positivity : (0:ℝ) ≤ 3.8 * y ^ (-1 / 6 : ℝ))
    calc 3.8 * (w * y) ^ (-1 / 6 : ℝ) = 3.8 * y ^ (-1 / 6 : ℝ) * w ^ (-1 / 6 : ℝ) := by
          rw [Real.mul_rpow hw.le hy.le]; ring
      _ ≤ 3.8 * y ^ (-1 / 6 : ℝ) * w⁻¹ := this
      _ = 3.8 * y ^ (-1 / 6 : ℝ) / w := by ring
  have e : gxbook y n / w = ((Rbook y (2 * n) * Real.log (2 * n) + 0.8764) * √(Frbook n) + 2.511) / √(2 * n) / w +
      Lgbook (2 * n) / n / w + 3.8 * y ^ (-1 / 6 : ℝ) / w := by unfold gxbook; ring
  rw [e]
  unfold gxbook
  linarith

theorem gxbook_scale_le_of_one_le {y n w : ℝ} (hy : 0 < y) (hw : 1 ≤ w)
    (hn : 670 ≤ n) (hny : n ≤ y ^ (1 / 3 : ℝ) / 6) :
    gxbook (w * y) n ≤ gxbook y n := by
  have hw0 : 0 < w := by linarith
  have hY : 0 < y ^ (1 / 3 : ℝ) := by positivity
  have hYw : y ^ (1 / 3 : ℝ) ≤ (w * y) ^ (1 / 3 : ℝ) :=
    Real.rpow_le_rpow hy.le (by nlinarith) (by norm_num)
  have hR : Rbook (w * y) (2 * n) ≤ Rbook y (2 * n) := by
    refine Rbook_le_Rbook (by linarith) le_rfl ?_ ?_
    · rw [one_lt_div (by positivity)]; nlinarith
    · exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hR0 : 0 ≤ Rbook (w * y) (2 * n) := Rbook_nonneg (by linarith) (by linarith)
  have hl0 : 0 ≤ Real.log (2 * n) := Real.log_nonneg (by linarith)
  have hF0 := Frbook_pos hn
  have hA : (Rbook (w * y) (2 * n) * Real.log (2 * n) + 0.8764) * √(Frbook n) ≤
      (Rbook y (2 * n) * Real.log (2 * n) + 0.8764) * √(Frbook n) :=
    mul_le_mul_of_nonneg_right (by nlinarith) (Real.sqrt_nonneg _)
  have hC : (w * y) ^ (-1 / 6 : ℝ) ≤ y ^ (-1 / 6 : ℝ) :=
    Real.rpow_le_rpow_of_nonpos hy (by nlinarith) (by norm_num)
  unfold gxbook
  have := div_le_div_of_nonneg_right (show (Rbook (w * y) (2 * n) * Real.log (2 * n) + 0.8764) * √(Frbook n) + 2.511 ≤
    (Rbook y (2 * n) * Real.log (2 * n) + 0.8764) * √(Frbook n) + 2.511 by linarith) (Real.sqrt_nonneg (2 * n))
  have := mul_le_mul_of_nonneg_left hC (show (0:ℝ) ≤ 3.8 by norm_num)
  linarith

theorem gxbook_scale_le {y n w : ℝ} (hy : 0 < y) (hw : 0 < w) (hn : 670 ≤ min 1 w * n)
    (hny : n ≤ y ^ (1 / 3 : ℝ) / 6) :
    gxbook (w * y) (min 1 w * n) ≤ gxbook y n * max 1 (1 / w) := by
  rcases le_total w 1 with h | h
  · rw [min_eq_right h] at hn ⊢
    rw [max_eq_right (by rw [le_div_iff₀ hw]; linarith), ← div_eq_mul_one_div]
    exact gxbook_scale_le_of_le_one hy hw h hn hny
  · rw [min_eq_left h, one_mul] at hn ⊢
    rw [max_eq_left (by rw [div_le_iff₀ hw]; linarith), mul_one]
    exact gxbook_scale_le_of_one_le hy h hn hny

/-! ## The second-case function `hfunbook` -/

theorem antitoneOn_mul_exp_neg {Q Q' : ℝ → ℝ} {s₁ s₂ p : ℝ}
    (hd : ∀ s ∈ Icc s₁ s₂, HasDerivAt Q (Q' s) s) (hle : ∀ s ∈ Icc s₁ s₂, Q' s ≤ p * Q s) :
    AntitoneOn (fun s => Q s * rexp (-p * s)) (Icc s₁ s₂) := by
  have hD : ∀ s ∈ Icc s₁ s₂, HasDerivAt (fun s => Q s * rexp (-p * s))
      (Q' s * rexp (-p * s) + Q s * (rexp (-p * s) * (-p))) s := by
    intro s hs
    have h1 : HasDerivAt (fun s => -p * s) (-p) s := by
      simpa using (hasDerivAt_id s).const_mul (-p)
    exact (hd s hs).mul h1.exp
  refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    (fun s hs => (hD s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hD s (interior_subset hs)).differentiableAt.differentiableWithinAt) fun s hs => ?_
  rw [(hD s (interior_subset hs)).deriv]
  have := hle s (interior_subset hs)
  have he := (Real.exp_pos (-p * s)).le
  nlinarith [mul_nonneg (sub_nonneg.2 this) he]

theorem hfunbook_mul_self {z : ℝ} (hz : 0 < z) :
    0.276 * z ^ (5 / 6 : ℝ) * Real.log z ^ (3 / 2 : ℝ) + 1234 * z ^ (2 / 3 : ℝ) * Real.log z =
      hfunbook z * z := by
  unfold hfunbook
  have e1 : z ^ (5 / 6 : ℝ) = z ^ (-1 / 6 : ℝ) * z := by
    rw [← Real.rpow_add_one hz.ne']; norm_num
  have e2 : z ^ (2 / 3 : ℝ) = z ^ (-1 / 3 : ℝ) * z := by
    rw [← Real.rpow_add_one hz.ne']; norm_num
  rw [e1, e2]; ring

theorem hfunbook_antitone {z₁ z₂ : ℝ} (h9 : rexp 9 ≤ z₁) (h12 : z₁ ≤ z₂) :
    hfunbook z₂ ≤ hfunbook z₁ := by
  have hz₁ : 0 < z₁ := lt_of_lt_of_le (Real.exp_pos 9) h9
  have hz₂ : 0 < z₂ := by linarith
  have hs₁ : 9 ≤ Real.log z₁ := by rw [Real.le_log_iff_exp_le hz₁]; exact h9
  have hs12 := Real.log_le_log hz₁ h12
  have hrp : ∀ z : ℝ, 0 < z → ∀ p : ℝ, z ^ p = rexp (p * Real.log z) := fun z hz p => by
    rw [Real.rpow_def_of_pos hz, mul_comm]
  have hA := antitoneOn_mul_exp_neg (Q := fun s => s ^ (3 / 2 : ℝ))
    (Q' := fun s => 3 / 2 * s ^ (1 / 2 : ℝ)) (s₁ := 9) (s₂ := Real.log z₂) (p := 1 / 6)
    (fun s hs => by
      have := Real.hasDerivAt_rpow_const (x := s) (p := 3 / 2) (Or.inl (by linarith [hs.1]))
      convert this using 2; norm_num)
    (fun s hs => by
      have hs0 : 0 < s := by linarith [hs.1]
      have e : s ^ (3 / 2 : ℝ) = s * s ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_one_add' hs0.le (by norm_num)]; norm_num
      rw [e]
      have : 0 ≤ s ^ (1 / 2 : ℝ) := by positivity
      nlinarith [hs.1])
  have hB := antitoneOn_mul_exp_neg (Q := fun s => s) (Q' := fun _ => 1) (s₁ := 9)
    (s₂ := Real.log z₂) (p := 1 / 3) (fun s _ => hasDerivAt_id s) (fun s hs => by
      linarith [hs.1])
  have m1 : Real.log z₁ ∈ Icc 9 (Real.log z₂) := ⟨hs₁, hs12⟩
  have m2 : Real.log z₂ ∈ Icc 9 (Real.log z₂) := ⟨hs₁.trans hs12, le_rfl⟩
  have h1 := hA m1 m2 hs12
  have h2 := hB m1 m2 hs12
  simp only at h1 h2
  unfold hfunbook
  rw [hrp z₁ hz₁, hrp z₂ hz₂, hrp z₁ hz₁ (-1 / 3), hrp z₂ hz₂ (-1 / 3)]
  have e1 : ∀ s : ℝ, rexp (-1 / 6 * s) = rexp (-(1 / 6) * s) := fun s => by ring_nf
  have e2 : ∀ s : ℝ, rexp (-1 / 3 * s) = rexp (-(1 / 3) * s) := fun s => by ring_nf
  rw [e1, e1, e2, e2]
  nlinarith

theorem hfunbook_nonneg {z : ℝ} (hz : 1 ≤ z) : 0 ≤ hfunbook z := by
  unfold hfunbook
  have := Real.log_nonneg hz
  positivity

theorem hfunbook_scale_le_of_le_one {y w : ℝ} (hy0 : 0 < y) (hw : 0 < w) (hw1 : w ≤ 1)
    (hwy1 : 1 ≤ w * y) :
    hfunbook (w * y) ≤ hfunbook y * (1 / w) := by
  have hwy0 : 0 < w * y := by positivity
  have hl : Real.log (w * y) ≤ Real.log y := Real.log_le_log hwy0 (by nlinarith)
  have hl0 : 0 ≤ Real.log (w * y) := Real.log_nonneg hwy1
  have h6 : (w * y) ^ (-1 / 6 : ℝ) ≤ y ^ (-1 / 6 : ℝ) * (1 / w) := by
    rw [Real.mul_rpow hw.le hy0.le, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_ge hw hw1 (by norm_num)
  have h3 : (w * y) ^ (-1 / 3 : ℝ) ≤ y ^ (-1 / 3 : ℝ) * (1 / w) := by
    rw [Real.mul_rpow hw.le hy0.le, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_ge hw hw1 (by norm_num)
  have hp : Real.log (w * y) ^ (3 / 2 : ℝ) ≤ Real.log y ^ (3 / 2 : ℝ) :=
    Real.rpow_le_rpow hl0 hl (by norm_num)
  have hp0 : 0 ≤ Real.log (w * y) ^ (3 / 2 : ℝ) := by positivity
  unfold hfunbook
  have t1 : 0.276 * (w * y) ^ (-1 / 6 : ℝ) * Real.log (w * y) ^ (3 / 2 : ℝ) ≤
      0.276 * (y ^ (-1 / 6 : ℝ) * (1 / w)) * Real.log y ^ (3 / 2 : ℝ) := by
    gcongr
  have t2 : 1234 * (w * y) ^ (-1 / 3 : ℝ) * Real.log (w * y) ≤
      1234 * (y ^ (-1 / 3 : ℝ) * (1 / w)) * Real.log y := by
    gcongr
  nlinarith

theorem hfunbook_scale_le_of_one_le {y w : ℝ} (hy : rexp 9 ≤ y) (hw : 1 ≤ w) :
    hfunbook (w * y) ≤ hfunbook y := by
  have hy0 : 0 < y := lt_of_lt_of_le (Real.exp_pos 9) hy
  exact hfunbook_antitone hy (by nlinarith)

end Helfgott

open Helfgott in
theorem solution (y n w : ℝ) (hy : 0 < y) (h9 : rexp 9 ≤ y) (hw : 0 < w)
    (hn : 670 ≤ min 1 w * n) (hny : n ≤ y ^ (1 / 3 : ℝ) / 6) :
    gxbook (w * y) (min 1 w * n) ≤ gxbook y n * max 1 (1 / w) ∧
      hfunbook (w * y) ≤ hfunbook y * max 1 (1 / w) := by
  refine ⟨gxbook_scale_le hy hw hn hny, ?_⟩
  rcases le_total 1 w with h | h
  · rw [max_eq_left (by rw [div_le_iff₀ hw]; linarith), mul_one]
    exact hfunbook_scale_le_of_one_le h9 h
  · rw [max_eq_right (by rw [le_div_iff₀ hw]; linarith)]
    have hwy1 : (1 : ℝ) ≤ w * y := by
      have hy1 : (1 : ℝ) ≤ y := by
        have := Real.add_one_le_exp 9
        linarith
      have hn1 : 670 ≤ w * n := by simpa [min_eq_right h] using hn
      have hn0 : 0 < n := by nlinarith
      have hn2 : w * n ≤ w * (y ^ (1 / 3 : ℝ) / 6) := mul_le_mul_of_nonneg_left hny hw.le
      have h40 : 4020 ≤ w * y ^ (1 / 3 : ℝ) := by nlinarith
      have hy23 : (1 : ℝ) ≤ y ^ (2 / 3 : ℝ) := by
        calc (1 : ℝ) = (1 : ℝ) ^ (2 / 3 : ℝ) := by norm_num
          _ ≤ y ^ (2 / 3 : ℝ) := Real.rpow_le_rpow (by norm_num) hy1 (by norm_num)
      have hydec : y ^ (1 / 3 : ℝ) * y ^ (2 / 3 : ℝ) = y := by
        rw [← Real.rpow_add hy]; norm_num
      calc (1 : ℝ) ≤ 4020 := by norm_num
        _ = 4020 * 1 := by ring
        _ ≤ (w * y ^ (1 / 3 : ℝ)) * y ^ (2 / 3 : ℝ) :=
            mul_le_mul h40 hy23 (by norm_num) (by positivity)
        _ = w * y := by rw [mul_assoc, hydec]
    exact hfunbook_scale_le_of_le_one hy hw h hwy1