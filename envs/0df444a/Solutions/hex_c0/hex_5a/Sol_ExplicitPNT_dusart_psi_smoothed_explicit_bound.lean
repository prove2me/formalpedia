-- Prove2me | solution 1 for ExplicitPNT.dusart_psi_smoothed_explicit_bound
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-11-29T16:09:30.715068+00:00
-- url     : https://prove2.me/submissions/e0d45f75-f3cb-44d1-8bda-31acbcaad580

import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Definitions.hex_9e.hex_45.Def_dusart_psi_433_20261014_PsiResampling
import Definitions.hex_58.hex_02.Def_dusart_psi_433_20261014_WidthElementary

namespace DusartSmoothedExplicitSol

open Real DusartSmoothing

private lemma k_eq_one_of_raw (X ν : ℝ)
    (hk_raw : X / (2 * Real.pi) *
      Real.sqrt ((ν ^ 2 * (ν - Real.log (2 * Real.pi) / X)) ^ 3 /
        (ν ^ 2 / (2 * ν ^ 2 - 1) *
          (ν + (1 - 2 * Real.log (2 * Real.pi)) / (2 * X)))) *
      Real.exp (-(2 * X * (1 - ν))) * Real.exp (-(X * (1 - ν) ^ 2 / ν)) = 1) :
    k X ν = 1 := by
  dsimp [k, G0, G1, Y]
  have hexp : Real.exp (-(2 * X * (1 - ν))) * Real.exp (-(X * (1 - ν) ^ 2 / ν)) =
      Real.exp (-2 * X * (1 - ν) - X * (1 - ν) ^ 2 / ν) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [← hexp, ← mul_assoc]
  exact hk_raw

private lemma seed_le_of_k_eq_one (X ν : ℝ) (hX : (836 / 100 : ℝ) < X)
    (hν : (97 / 100 : ℝ) < ν) (hν1 : ν ≤ 1) (hk : k X ν = 1) :
    seed X ≤ ν := by
  by_contra hns
  push Not at hns
  have hXp : 0 < X := by linarith
  have hνp : 0 < ν := by linarith
  have harg : 0 < X / (2 * Real.pi) := div_pos hXp (by positivity)
  have hlin : -2 * X * (1 - ν) < -Real.log (X / (2 * Real.pi)) := by
    have hdiff : ν < 1 - Real.log (X / (2 * Real.pi)) / (2 * X) := hns
    have hmul : 2 * X * (1 - ν) > Real.log (X / (2 * Real.pi)) := by
      have : Real.log (X / (2 * Real.pi)) / (2 * X) < 1 - ν := by linarith
      calc
        Real.log (X / (2 * Real.pi)) = (Real.log (X / (2 * Real.pi)) / (2 * X)) * (2 * X) := by
          field_simp
        _ < (1 - ν) * (2 * X) := mul_lt_mul_of_pos_right this (by positivity)
        _ = 2 * X * (1 - ν) := by ring
    linarith
  have hY : 0 ≤ Y X ν := Y_nonneg X ν hXp.le hνp
  have hexp_lt : Real.exp (-2 * X * (1 - ν) - Y X ν) < (X / (2 * Real.pi))⁻¹ := by
    have h1 : -2 * X * (1 - ν) - Y X ν < -Real.log (X / (2 * Real.pi)) := by linarith
    calc
      Real.exp (-2 * X * (1 - ν) - Y X ν) < Real.exp (-Real.log (X / (2 * Real.pi))) :=
        Real.exp_lt_exp.mpr h1
      _ = (X / (2 * Real.pi))⁻¹ := by rw [Real.exp_neg, Real.exp_log harg]
  have hr := G_ratio_bounds X ν hX hν hν1
  have hsr : Real.sqrt ((G0 X ν) ^ 3 / G1 X ν) < 1 :=
    (Real.sqrt_lt hr.1.le (by norm_num : (0 : ℝ) ≤ 1)).2 (by simpa using hr.2)
  have hk_lt : k X ν < 1 := by
    dsimp [k]
    have hprod1 : X / (2 * Real.pi) * Real.sqrt ((G0 X ν) ^ 3 / G1 X ν) < X / (2 * Real.pi) :=
      mul_lt_of_lt_one_right harg hsr
    have hexp_pos : 0 < Real.exp (-2 * X * (1 - ν) - Y X ν) := Real.exp_pos _
    calc
      X / (2 * Real.pi) * Real.sqrt ((G0 X ν) ^ 3 / G1 X ν) * Real.exp (-2 * X * (1 - ν) - Y X ν)
          < (X / (2 * Real.pi)) * Real.exp (-2 * X * (1 - ν) - Y X ν) :=
        mul_lt_mul_of_pos_right hprod1 hexp_pos
      _ < (X / (2 * Real.pi)) * (X / (2 * Real.pi))⁻¹ :=
        mul_lt_mul_of_pos_left hexp_lt harg
      _ = 1 := mul_inv_cancel₀ (ne_of_gt harg)
  linarith

private lemma inner_factor_bound (δ₀ b : ℝ) (hδ₀ : 0 < δ₀)
    (hδ₀b : δ₀ ≤ (4 / 5 : ℝ) * b) (hδ₀small : δ₀ < (1 / 1000 : ℝ)) :
    (1 + 2 * δ₀) ^ 3 + b + 1 ≤ 2 * (1 + (327 / 100 : ℝ) * b) := by
  have hsq : δ₀ ^ 2 ≤ (1 / 1000 : ℝ) * δ₀ := by nlinarith
  have hcb : δ₀ ^ 3 ≤ (1 / 1000 : ℝ) ^ 2 * δ₀ := by nlinarith
  nlinarith

private lemma G2_ge_one (X ν : ℝ) (hX : (836 / 100 : ℝ) < X)
    (hν : (97 / 100 : ℝ) < ν) :
    let δ := Real.sqrt (2 / Real.pi) *
      Real.sqrt (Real.sqrt
        (ν ^ 6 / (2 * ν ^ 2 - 1) *
          (1 - (Real.log (2 * Real.pi) - 1 / 2) / (X * ν)) *
          (1 - Real.log (2 * Real.pi) / (X * ν)))) *
      Real.exp (-(X * (1 - ν) ^ 2 / ν) / 2) * Real.sqrt X * Real.exp (-X)
    let T₂ := Real.exp (ν * X)
    let q := ((137 / 1000 : ℝ) * Real.log T₂ + 443 / 1000) /
      (T₂ * Real.log T₂ * Real.log (T₂ / (2 * Real.pi)))
    let G₂ := ((1 + δ) ^ 3 + 1) ^ 2 / 2 ^ 2 * (1 + 2 * Real.pi * q)
    1 ≤ G₂ := by
  intro δ T₂ q G₂
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have h1 : 1 ≤ ((1 + δ) ^ 3 + 1) ^ 2 / 2 ^ 2 := by
    have hpow : 1 ≤ (1 + δ) ^ 3 := one_le_pow₀ (by linarith)
    nlinarith
  have hνX : 2 < ν * X := by
    have hm := mul_pos (show 0 < ν - 97 / 100 by linarith) (show 0 < X - 836 / 100 by linarith)
    nlinarith
  have hlogT : Real.log (2 * Real.pi) < ν * X := lt_trans log_two_pi_bounds.2 hνX
  have hT_gt : 2 * Real.pi < T₂ := by
    dsimp [T₂]
    rw [← Real.exp_log (by positivity : 0 < 2 * Real.pi)]
    exact Real.exp_lt_exp.mpr hlogT
  have hlog_pos : 0 < Real.log T₂ := by
    dsimp [T₂]; rw [Real.log_exp]; linarith
  have hlogq_pos : 0 < Real.log (T₂ / (2 * Real.pi)) :=
    Real.log_pos ((one_lt_div (by positivity : 0 < 2 * Real.pi)).2 hT_gt)
  have hT_pos : 0 < T₂ := by dsimp [T₂]; positivity
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have h2 : 1 ≤ 1 + 2 * Real.pi * q := by linarith [mul_nonneg (by positivity : 0 ≤ 2 * Real.pi) hq]
  exact one_le_mul_of_one_le_of_one_le h1 h2

theorem main
    (R : ℝ) (hR : 0 < R)
    (hzero : ∀ s : ℂ, 2 * Real.pi < |s.im| →
      1 - 1 / (R * Real.log |s.im|) < s.re → riemannZeta s ≠ 0)
    (x : ℝ) (hx : 0 < x)
    (hX : max (836 / 100 : ℝ) (8 / R) < Real.sqrt (Real.log x / R)) :
    let X := Real.sqrt (Real.log x / R)
    ∀ ν : ℝ, (97 / 100 : ℝ) < ν → ν < 1 →
      X / (2 * Real.pi) *
          Real.sqrt ((ν ^ 2 * (ν - Real.log (2 * Real.pi) / X)) ^ 3 /
            (ν ^ 2 / (2 * ν ^ 2 - 1) *
              (ν + (1 - 2 * Real.log (2 * Real.pi)) / (2 * X)))) *
          Real.exp (-(2 * X * (1 - ν))) * Real.exp (-(X * (1 - ν) ^ 2 / ν)) = 1 →
      let δ := Real.sqrt (2 / Real.pi) *
        Real.sqrt (Real.sqrt
          (ν ^ 6 / (2 * ν ^ 2 - 1) *
            (1 - (Real.log (2 * Real.pi) - 1 / 2) / (X * ν)) *
            (1 - Real.log (2 * Real.pi) / (X * ν)))) *
        Real.exp (-(X * (1 - ν) ^ 2 / ν) / 2) * Real.sqrt X * Real.exp (-X)
      let T₂ := Real.exp (ν * X)
      let q := ((137 / 1000 : ℝ) * Real.log T₂ + 443 / 1000) /
        (T₂ * Real.log T₂ * Real.log (T₂ / (2 * Real.pi)))
      let G₂ := ((1 + δ) ^ 3 + 1) ^ 2 / 2 ^ 2 * (1 + 2 * Real.pi * q)
      |Chebyshev.psi x - x| <
        x * G₂ *
          Real.sqrt (Real.sqrt
            (ν ^ 6 / (2 * ν ^ 2 - 1) *
              (1 - (Real.log (2 * Real.pi) - 1 / 2) / (X * ν)) *
              (1 - Real.log (2 * Real.pi) / (X * ν)))) *
          Real.sqrt (8 / Real.pi) * Real.sqrt X * Real.exp (-X) *
          (1 + (327 / 100 : ℝ) * Real.sqrt X * Real.exp (-X)) := by
  intro Xv ν hν hν1 hk_raw δ T₂ q G₂
  change max (836 / 100 : ℝ) (8 / R) < DusartSmoothing.X R x at hX
  have hf := threshold_facts R x hR hX
  have hk : k (DusartSmoothing.X R x) ν = 1 := k_eq_one_of_raw Xv ν hk_raw
  have hseed : seed (DusartSmoothing.X R x) ≤ ν :=
    seed_le_of_k_eq_one (DusartSmoothing.X R x) ν hf.1 hν hν1.le hk
  let δ₀ := optimalWidth (DusartSmoothing.X R x) ν
  let b := Real.sqrt (DusartSmoothing.X R x) * Real.exp (-DusartSmoothing.X R x)
  have hδ₀ : 0 < δ₀ := optimalWidth_pos (DusartSmoothing.X R x) ν hf.1 hν
  have hb : 0 < b := mul_pos (Real.sqrt_pos.mpr (by linarith [hf.1])) (Real.exp_pos _)
  have hδ₀b : δ₀ ≤ (4 / 5 : ℝ) * b := by
    have h := optimalWidth_le_four_fifths (DusartSmoothing.X R x) ν hf.1 hν hν1.le hk
    dsimp [δ₀, b]
    linarith
  have hδ₀small : δ₀ < (1 / 1000 : ℝ) :=
    optimalWidth_lt_one_thousandth (DusartSmoothing.X R x) ν hf.1 hν hν1.le hk
  have hbase : 1 ≤ x - 2 * (δ₀ * x) :=
    smoothing_lower_base_ge_one R x ν hR hx hX hν hν1.le hk
  have hx1 : 1 < x := by rw [← Real.exp_log hx]; exact Real.one_lt_exp_iff.mpr hf.2.1
  have hu := double_average_resampling_error R x ν x hR hx hzero hX hν hν1.le hseed hk hx1.le
    (by nlinarith)
  have hl := double_average_resampling_error R x ν (x - 2 * (δ₀ * x)) hR hx hzero hX hν hν1.le
    hseed hk hbase (by dsimp [δ₀]; nlinarith [mul_pos hδ₀ hx])
  change |doubleBoxAverage Chebyshev.psi x (δ₀ * x) - (x + δ₀ * x)| < δ₀ * x * ((1 + 2 * δ₀)^3 + b) at hu
  change |doubleBoxAverage Chebyshev.psi (x - 2 * (δ₀ * x)) (δ₀ * x) -
      (x - 2 * (δ₀ * x) + δ₀ * x)| < δ₀ * x * ((1 + 2 * δ₀)^3 + b) at hl
  have he : x - 2 * (δ₀ * x) + δ₀ * x = x - δ₀ * x := by ring
  rw [he] at hl
  have hψ := psi_error_of_double_average_errors_strict x (δ₀ * x) (δ₀ * x * ((1 + 2 * δ₀)^3 + b))
    (mul_pos hδ₀ hx) hl hu
  have he' : δ₀ * x * ((1 + 2 * δ₀)^3 + b) + δ₀ * x = δ₀ * x * ((1 + 2 * δ₀)^3 + b + 1) := by
    ring
  rw [he'] at hψ
  have hinner := inner_factor_bound δ₀ b hδ₀ hδ₀b hδ₀small
  have hstep1 : |Chebyshev.psi x - x| < (2 * δ₀) * x * (1 + (327 / 100 : ℝ) * b) := by
    have hmul := mul_le_mul_of_nonneg_left hinner (mul_pos hδ₀ hx).le
    have hlt := hψ.trans_le hmul
    linarith
  have h4 := optimalWidth_fourth_root_bound (DusartSmoothing.X R x) ν hf.1 hν hν1.le hk
  have hnonneg_tail : 0 ≤ x * (1 + (327 / 100 : ℝ) * b) := by positivity
  have hstep2 : (2 * δ₀) * x * (1 + (327 / 100 : ℝ) * b) ≤
      (Real.sqrt (8 / Real.pi) * Real.sqrt (Real.sqrt (U (DusartSmoothing.X R x) ν)) *
        Real.sqrt (DusartSmoothing.X R x) * Real.exp (-DusartSmoothing.X R x)) * x *
        (1 + (327 / 100 : ℝ) * b) := by
    have h := mul_le_mul_of_nonneg_right h4 hnonneg_tail
    dsimp [δ₀]
    nlinarith [h]
  have hG2 : 1 ≤ G₂ := G2_ge_one Xv ν hf.1 hν
  have hstep3_nonneg : 0 ≤ x * Real.sqrt (Real.sqrt (U (DusartSmoothing.X R x) ν)) *
      Real.sqrt (8 / Real.pi) * Real.sqrt (DusartSmoothing.X R x) *
      Real.exp (-DusartSmoothing.X R x) * (1 + (327 / 100 : ℝ) * b) := by
    positivity
  have hstep3 : x * Real.sqrt (Real.sqrt (U (DusartSmoothing.X R x) ν)) *
      Real.sqrt (8 / Real.pi) * Real.sqrt (DusartSmoothing.X R x) *
      Real.exp (-DusartSmoothing.X R x) * (1 + (327 / 100 : ℝ) * b) ≤
      G₂ * (x * Real.sqrt (Real.sqrt (U (DusartSmoothing.X R x) ν)) *
        Real.sqrt (8 / Real.pi) * Real.sqrt (DusartSmoothing.X R x) *
        Real.exp (-DusartSmoothing.X R x) * (1 + (327 / 100 : ℝ) * b)) :=
    le_mul_of_one_le_left hstep3_nonneg hG2
  have hrhs :
      (Real.sqrt (8 / Real.pi) * Real.sqrt (Real.sqrt (U (DusartSmoothing.X R x) ν)) *
        Real.sqrt (DusartSmoothing.X R x) * Real.exp (-DusartSmoothing.X R x)) * x *
        (1 + (327 / 100 : ℝ) * b) ≤
      x * G₂ *
        Real.sqrt (Real.sqrt
          (ν ^ 6 / (2 * ν ^ 2 - 1) *
            (1 - (Real.log (2 * Real.pi) - 1 / 2) / (Xv * ν)) *
            (1 - Real.log (2 * Real.pi) / (Xv * ν)))) *
        Real.sqrt (8 / Real.pi) * Real.sqrt Xv * Real.exp (-Xv) *
        (1 + (327 / 100 : ℝ) * Real.sqrt Xv * Real.exp (-Xv)) := by
    have heq1 :
        (Real.sqrt (8 / Real.pi) * Real.sqrt (Real.sqrt (U (DusartSmoothing.X R x) ν)) *
          Real.sqrt (DusartSmoothing.X R x) * Real.exp (-DusartSmoothing.X R x)) * x *
          (1 + (327 / 100 : ℝ) * b) =
        x * Real.sqrt (Real.sqrt (U (DusartSmoothing.X R x) ν)) *
          Real.sqrt (8 / Real.pi) * Real.sqrt (DusartSmoothing.X R x) *
          Real.exp (-DusartSmoothing.X R x) * (1 + (327 / 100 : ℝ) * b) := by
      ring
    have heq2 :
        G₂ * (x * Real.sqrt (Real.sqrt (U (DusartSmoothing.X R x) ν)) *
          Real.sqrt (8 / Real.pi) * Real.sqrt (DusartSmoothing.X R x) *
          Real.exp (-DusartSmoothing.X R x) * (1 + (327 / 100 : ℝ) * b)) =
        x * G₂ *
          Real.sqrt (Real.sqrt
            (ν ^ 6 / (2 * ν ^ 2 - 1) *
              (1 - (Real.log (2 * Real.pi) - 1 / 2) / (Xv * ν)) *
              (1 - Real.log (2 * Real.pi) / (Xv * ν)))) *
          Real.sqrt (8 / Real.pi) * Real.sqrt Xv * Real.exp (-Xv) *
          (1 + (327 / 100 : ℝ) * Real.sqrt Xv * Real.exp (-Xv)) := by
      dsimp [b, U, DusartSmoothing.X, Xv]
      ring
    rw [heq1, ← heq2]
    exact hstep3
  exact lt_of_lt_of_le hstep1 (le_trans hstep2 hrhs)

end DusartSmoothedExplicitSol

theorem solution
    (R : ℝ) (hR : 0 < R)
    (hzero : ∀ s : ℂ, 2 * Real.pi < |s.im| →
      1 - 1 / (R * Real.log |s.im|) < s.re → riemannZeta s ≠ 0)
    (x : ℝ) (hx : 0 < x)
    (hX : max (836 / 100 : ℝ) (8 / R) < Real.sqrt (Real.log x / R)) :
    let X := Real.sqrt (Real.log x / R)
    ∀ ν : ℝ, (97 / 100 : ℝ) < ν → ν < 1 →
      X / (2 * Real.pi) *
          Real.sqrt ((ν ^ 2 * (ν - Real.log (2 * Real.pi) / X)) ^ 3 /
            (ν ^ 2 / (2 * ν ^ 2 - 1) *
              (ν + (1 - 2 * Real.log (2 * Real.pi)) / (2 * X)))) *
          Real.exp (-(2 * X * (1 - ν))) * Real.exp (-(X * (1 - ν) ^ 2 / ν)) = 1 →
      let δ := Real.sqrt (2 / Real.pi) *
        Real.sqrt (Real.sqrt
          (ν ^ 6 / (2 * ν ^ 2 - 1) *
            (1 - (Real.log (2 * Real.pi) - 1 / 2) / (X * ν)) *
            (1 - Real.log (2 * Real.pi) / (X * ν)))) *
        Real.exp (-(X * (1 - ν) ^ 2 / ν) / 2) * Real.sqrt X * Real.exp (-X)
      let T₂ := Real.exp (ν * X)
      let q := ((137 / 1000 : ℝ) * Real.log T₂ + 443 / 1000) /
        (T₂ * Real.log T₂ * Real.log (T₂ / (2 * Real.pi)))
      let G₂ := ((1 + δ) ^ 3 + 1) ^ 2 / 2 ^ 2 * (1 + 2 * Real.pi * q)
      |Chebyshev.psi x - x| <
        x * G₂ *
          Real.sqrt (Real.sqrt
            (ν ^ 6 / (2 * ν ^ 2 - 1) *
              (1 - (Real.log (2 * Real.pi) - 1 / 2) / (X * ν)) *
              (1 - Real.log (2 * Real.pi) / (X * ν)))) *
          Real.sqrt (8 / Real.pi) * Real.sqrt X * Real.exp (-X) *
          (1 + (327 / 100 : ℝ) * Real.sqrt X * Real.exp (-X)) :=
  DusartSmoothedExplicitSol.main R hR hzero x hx hX
