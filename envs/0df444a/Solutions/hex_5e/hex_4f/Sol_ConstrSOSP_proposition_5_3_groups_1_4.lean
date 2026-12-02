-- Prove2me | solution 1 for ConstrSOSP.proposition_5_3_groups_1_4
-- status  : ACCEPTED   (prove)
-- author  : @YhuiYin
-- created : 2026-12-01T11:19:25.214676+00:00
-- url     : https://prove2.me/submissions/19ce48ae-5e6d-4823-a288-fe08694d7119

import Mathlib
import Definitions.hex_22.hex_7f.Def_ConstrSOSP_Dir
import Definitions.hex_08.hex_09.Def_ConstrSOSP_groupPoly
import Definitions.hex_35.hex_f0.Def_ConstrSOSP_GradCrit
import Definitions.hex_cb.hex_2f.Def_ConstrSOSP_eps0

open ConstrSOSP

namespace GroupGrad

noncomputable def h (t : ℝ) := 6*t^5 - 15*t^4 + 10*t^3
noncomputable def w0 (t : ℝ) := t - 6*t^3 + 8*t^4 - 3*t^5
noncomputable def w1 (t : ℝ) := -4*t^3 + 7*t^4 - 3*t^5
noncomputable def mix (t u v : ℝ) := (1-h t)*u + h t*v
noncomputable def slope (σ t Δ g0 g1 : ℝ) :=
  (30*t^2*(1-t)^2)*Δ + (1-18*t^2+32*t^3-15*t^4)*g0 +
    (-12*t^2+28*t^3-15*t^4)*g1 + σ*t*(1-t)*(1-2*t)

noncomputable def gx (σ c d a b : ℝ) (D00 D10 D01 D11 : Dir) (x y : ℝ) :=
  slope σ x (mix y (d-c) (b-a) + w0 y*(dirGrad D10 1-dirGrad D00 1) +
    w1 y*(dirGrad D11 1-dirGrad D01 1))
    (mix y (dirGrad D00 0) (dirGrad D01 0)) (mix y (dirGrad D10 0) (dirGrad D11 0))

noncomputable def gy (σ c d a b : ℝ) (D00 D10 D01 D11 : Dir) (x y : ℝ) :=
  slope σ y (mix x (a-c) (b-d) + w0 x*(dirGrad D01 0-dirGrad D00 0) +
    w1 x*(dirGrad D11 0-dirGrad D10 0))
    (mix x (dirGrad D00 1) (dirGrad D10 1)) (mix x (dirGrad D01 1) (dirGrad D11 1))

open Polynomial

private noncomputable def sliceP (v Δ g0 g1 σ : ℝ) : Polynomial ℝ :=
  monomial 0 v + monomial 1 g0 + monomial 2 (σ/2) +
  monomial 3 (10*Δ-6*g0-4*g1-σ) + monomial 4 (-15*Δ+8*g0+7*g1+σ/2) +
  monomial 5 (6*Δ-3*g0-3*g1)

private theorem slice_deriv (v Δ g0 g1 σ t : ℝ) :
    deriv (fun s => (sliceP v Δ g0 g1 σ).eval s) t = slope σ t Δ g0 g1 := by
  rw [Polynomial.deriv]
  norm_num [sliceP, derivative_monomial, eval_monomial, slope]
  ring

set_option maxHeartbeats 2000000 in
theorem crit_iff (σ c d a b : ℝ) (D00 D10 D01 D11 : Dir) (ε x y : ℝ) :
    GradCrit (groupPoly σ c d a b D00 D10 D01 D11) ε x y ↔
    ε < |gx σ c d a b D00 D10 D01 D11 x y| ∨ ε < |gy σ c d a b D00 D10 D01 D11 x y| := by
  let f := groupPoly σ c d a b D00 D10 D01 D11
  let vx := mix y c a + w0 y * dirGrad D00 1 + w1 y * dirGrad D01 1 +
    σ/2 * (y^2*(1-y)^2)
  let vy := mix x c d + w0 x * dirGrad D00 0 + w1 x * dirGrad D10 0 +
    σ/2 * (x^2*(1-x)^2)
  let Δx := mix y (d-c) (b-a) + w0 y*(dirGrad D10 1-dirGrad D00 1) +
    w1 y*(dirGrad D11 1-dirGrad D01 1)
  let Δy := mix x (a-c) (b-d) + w0 x*(dirGrad D01 0-dirGrad D00 0) +
    w1 x*(dirGrad D11 0-dirGrad D10 0)
  have ex : (fun s => f s y) = fun s => (sliceP vx Δx
      (mix y (dirGrad D00 0) (dirGrad D01 0)) (mix y (dirGrad D10 0) (dirGrad D11 0)) σ).eval s := by
    funext s
    simp [f, groupPoly, fsigma, Fin.sum_univ_two, vx, Δx, mix, h, w0, w1, sliceP, eval_monomial]
    ring
  have ey : (fun s => f x s) = fun s => (sliceP vy Δy
      (mix x (dirGrad D00 1) (dirGrad D10 1)) (mix x (dirGrad D01 1) (dirGrad D11 1)) σ).eval s := by
    funext s
    simp [f, groupPoly, fsigma, Fin.sum_univ_two, vy, Δy, mix, h, w0, w1, sliceP, eval_monomial]
    ring
  change (_ < |deriv (fun s => f s y) x| ∨ _ < |deriv (fun s => f x s) y|) ↔ _
  rw [ex, ey, slice_deriv, slice_deriv]
  rfl

end GroupGrad

namespace ConstrSOSP

set_option maxHeartbeats 4000000

set_option maxRecDepth 4096

private theorem stdCert11loPoly (x y : ℝ) (hxl : 0 ≤ x) (hxu : x ≤ 1) (hyl : 0 ≤ y) (hyu : y ≤ 1) :
    0 < 15 * x ^ 4 - 29 * x ^ 3 + (27 / 2) * x ^ 2 + (1 / 2) * x + (4999999999 / 10000000000) := by
  have h0 : 0 ≤ (x - 0) := sub_nonneg.mpr hxl
  have h1 : 0 ≤ (1 - x) := sub_nonneg.mpr hxu
  have h2 : 0 ≤ (y - 0) := sub_nonneg.mpr hyl
  have h3 : 0 ≤ (1 - y) := sub_nonneg.mpr hyu
  rw [show 15 * x ^ 4 - 29 * x ^ 3 + (27 / 2) * x ^ 2 + (1 / 2) * x + (4999999999 / 10000000000) = (3749999999 / 10000000000) + (
        (1 - x) ^ 4 * (1) +
        (x - 0) * (1 - x) ^ 3 * (8) +
        (x - 0) ^ 2 * (1 - x) ^ 2 * (126) +
        (x - 0) ^ 4 * (1)) / 8 by ring]
  positivity


theorem stdCert11lo (x y : ℝ) (hxl : 0 ≤ x) (hxu : x ≤ 1) (hyl : 0 ≤ y) (hyu : y ≤ 1) :
    (eps0 : ℝ) < -(GroupGrad.gx (-1 / 2) 1 0 1 0 Dir.right Dir.right Dir.right Dir.right x y) := by
  apply sub_pos.mp
  rw [show -(GroupGrad.gx (-1 / 2) 1 0 1 0 Dir.right Dir.right Dir.right Dir.right x y) - (eps0 : ℝ) = 15 * x ^ 4 - 29 * x ^ 3 + (27 / 2) * x ^ 2 + (1 / 2) * x + (4999999999 / 10000000000) by
    norm_num [GroupGrad.gx, GroupGrad.slope, GroupGrad.mix, GroupGrad.h,
      GroupGrad.w0, GroupGrad.w1, dirGrad, eps0, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring]
  exact stdCert11loPoly x y hxl hxu hyl hyu

private theorem stdCert11hiPoly (x y : ℝ) (hxl : 0 ≤ x) (hxu : x ≤ 1) (hyl : 0 ≤ y) (hyu : y ≤ 1) :
    0 < 15 * x ^ 4 - 31 * x ^ 3 + (33 / 2) * x ^ 2 - (1 / 2) * x + (4999999999 / 10000000000) := by
  have h0 : 0 ≤ (x - 0) := sub_nonneg.mpr hxl
  have h1 : 0 ≤ (1 - x) := sub_nonneg.mpr hxu
  have h2 : 0 ≤ (y - 0) := sub_nonneg.mpr hyl
  have h3 : 0 ≤ (1 - y) := sub_nonneg.mpr hyu
  rw [show 15 * x ^ 4 - 31 * x ^ 3 + (33 / 2) * x ^ 2 - (1 / 2) * x + (4999999999 / 10000000000) = (3749999999 / 10000000000) + (
        (1 - x) ^ 4 * (1) +
        (x - 0) ^ 2 * (1 - x) ^ 2 * (126) +
        (x - 0) ^ 3 * (1 - x) * (8) +
        (x - 0) ^ 4 * (1)) / 8 by ring]
  positivity


theorem stdCert11hi (x y : ℝ) (hxl : 0 ≤ x) (hxu : x ≤ 1) (hyl : 0 ≤ y) (hyu : y ≤ 1) :
    (eps0 : ℝ) < -(GroupGrad.gx (1 / 2) 1 0 1 0 Dir.right Dir.right Dir.right Dir.right x y) := by
  apply sub_pos.mp
  rw [show -(GroupGrad.gx (1 / 2) 1 0 1 0 Dir.right Dir.right Dir.right Dir.right x y) - (eps0 : ℝ) = 15 * x ^ 4 - 31 * x ^ 3 + (33 / 2) * x ^ 2 - (1 / 2) * x + (4999999999 / 10000000000) by
    norm_num [GroupGrad.gx, GroupGrad.slope, GroupGrad.mix, GroupGrad.h,
      GroupGrad.w0, GroupGrad.w1, dirGrad, eps0, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring]
  exact stdCert11hiPoly x y hxl hxu hyl hyu

private theorem stdCert21loPoly (x y : ℝ) (hxl : 0 ≤ x) (hxu : x ≤ 1) (hyl : 0 ≤ y) (hyu : y ≤ (3 / 4)) :
    0 < -90 * x ^ 5 * y ^ 4 + 180 * x ^ 5 * y ^ 3 - 90 * x ^ 5 * y ^ 2 + 225 * x ^ 4 * y ^ 4 - 450 * x ^ 4 * y ^ 3 + 225 * x ^ 4 * y ^ 2 - 150 * x ^ 3 * y ^ 4 + 300 * x ^ 3 * y ^ 3 - 150 * x ^ 3 * y ^ 2 + 15 * x * y ^ 4 - 30 * x * y ^ 3 + 15 * x * y ^ 2 + (45 / 2) * y ^ 4 - 43 * y ^ 3 + (39 / 2) * y ^ 2 + (1 / 2) * y + (4999999999 / 10000000000) := by
  have h0 : 0 ≤ (x - 0) := sub_nonneg.mpr hxl
  have h1 : 0 ≤ (1 - x) := sub_nonneg.mpr hxu
  have h2 : 0 ≤ (y - 0) := sub_nonneg.mpr hyl
  have h3 : 0 ≤ ((3 / 4) - y) := sub_nonneg.mpr hyu
  rw [show -90 * x ^ 5 * y ^ 4 + 180 * x ^ 5 * y ^ 3 - 90 * x ^ 5 * y ^ 2 + 225 * x ^ 4 * y ^ 4 - 450 * x ^ 4 * y ^ 3 + 225 * x ^ 4 * y ^ 2 - 150 * x ^ 3 * y ^ 4 + 300 * x ^ 3 * y ^ 3 - 150 * x ^ 3 * y ^ 2 + 15 * x * y ^ 4 - 30 * x * y ^ 3 + 15 * x * y ^ 2 + (45 / 2) * y ^ 4 - 43 * y ^ 3 + (39 / 2) * y ^ 2 + (1 / 2) * y + (4999999999 / 10000000000) = (4999999999 / 10000000000) + (
        (1 - x) ^ 5 * (64 * (y - 0) * ((3 / 4) - y) ^ 3 + 2064 * (y - 0) ^ 2 * ((3 / 4) - y) ^ 2 + 840 * (y - 0) ^ 3 * ((3 / 4) - y) + 55 * (y - 0) ^ 4) +
        (x - 0) * (1 - x) ^ 4 * (320 * (y - 0) * ((3 / 4) - y) ^ 3 + 11760 * (y - 0) ^ 2 * ((3 / 4) - y) ^ 2 + 4920 * (y - 0) ^ 3 * ((3 / 4) - y) + 365 * (y - 0) ^ 4) +
        (x - 0) ^ 2 * (1 - x) ^ 3 * (640 * (y - 0) * ((3 / 4) - y) ^ 3 + 26400 * (y - 0) ^ 2 * ((3 / 4) - y) ^ 2 + 11280 * (y - 0) ^ 3 * ((3 / 4) - y) + 910 * (y - 0) ^ 4) +
        (x - 0) ^ 3 * (1 - x) ^ 2 * (640 * (y - 0) * ((3 / 4) - y) ^ 3 + 14880 * (y - 0) ^ 2 * ((3 / 4) - y) ^ 2 + 5520 * (y - 0) ^ 3 * ((3 / 4) - y) + 190 * (y - 0) ^ 4) +
        (x - 0) ^ 4 * (1 - x) * (320 * (y - 0) * ((3 / 4) - y) ^ 3 + 8880 * (y - 0) ^ 2 * ((3 / 4) - y) ^ 2 + 3480 * (y - 0) ^ 3 * ((3 / 4) - y) + 185 * (y - 0) ^ 4) +
        (x - 0) ^ 5 * (64 * (y - 0) * ((3 / 4) - y) ^ 3 + 2064 * (y - 0) ^ 2 * ((3 / 4) - y) ^ 2 + 840 * (y - 0) ^ 3 * ((3 / 4) - y) + 55 * (y - 0) ^ 4)) / 54 by ring]
  positivity


theorem stdCert21lo (x y : ℝ) (hxl : 0 ≤ x) (hxu : x ≤ 1) (hyl : 0 ≤ y) (hyu : y ≤ (3 / 4)) :
    (eps0 : ℝ) < -(GroupGrad.gy (-1 / 2) 1 1 0 0 Dir.up Dir.up Dir.right Dir.right x y) := by
  apply sub_pos.mp
  rw [show -(GroupGrad.gy (-1 / 2) 1 1 0 0 Dir.up Dir.up Dir.right Dir.right x y) - (eps0 : ℝ) = -90 * x ^ 5 * y ^ 4 + 180 * x ^ 5 * y ^ 3 - 90 * x ^ 5 * y ^ 2 + 225 * x ^ 4 * y ^ 4 - 450 * x ^ 4 * y ^ 3 + 225 * x ^ 4 * y ^ 2 - 150 * x ^ 3 * y ^ 4 + 300 * x ^ 3 * y ^ 3 - 150 * x ^ 3 * y ^ 2 + 15 * x * y ^ 4 - 30 * x * y ^ 3 + 15 * x * y ^ 2 + (45 / 2) * y ^ 4 - 43 * y ^ 3 + (39 / 2) * y ^ 2 + (1 / 2) * y + (4999999999 / 10000000000) by
    norm_num [GroupGrad.gy, GroupGrad.slope, GroupGrad.mix, GroupGrad.h,
      GroupGrad.w0, GroupGrad.w1, dirGrad, eps0, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring]
  exact stdCert21loPoly x y hxl hxu hyl hyu

private theorem stdCert21hiPoly (x y : ℝ) (hxl : 0 ≤ x) (hxu : x ≤ 1) (hyl : 0 ≤ y) (hyu : y ≤ (3 / 4)) :
    0 < -90 * x ^ 5 * y ^ 4 + 180 * x ^ 5 * y ^ 3 - 90 * x ^ 5 * y ^ 2 + 225 * x ^ 4 * y ^ 4 - 450 * x ^ 4 * y ^ 3 + 225 * x ^ 4 * y ^ 2 - 150 * x ^ 3 * y ^ 4 + 300 * x ^ 3 * y ^ 3 - 150 * x ^ 3 * y ^ 2 + 15 * x * y ^ 4 - 30 * x * y ^ 3 + 15 * x * y ^ 2 + (45 / 2) * y ^ 4 - 45 * y ^ 3 + (45 / 2) * y ^ 2 - (1 / 2) * y + (4999999999 / 10000000000) := by
  have h0 : 0 ≤ (x - 0) := sub_nonneg.mpr hxl
  have h1 : 0 ≤ (1 - x) := sub_nonneg.mpr hxu
  have h2 : 0 ≤ (y - 0) := sub_nonneg.mpr hyl
  have h3 : 0 ≤ ((3 / 4) - y) := sub_nonneg.mpr hyu
  rw [show -90 * x ^ 5 * y ^ 4 + 180 * x ^ 5 * y ^ 3 - 90 * x ^ 5 * y ^ 2 + 225 * x ^ 4 * y ^ 4 - 450 * x ^ 4 * y ^ 3 + 225 * x ^ 4 * y ^ 2 - 150 * x ^ 3 * y ^ 4 + 300 * x ^ 3 * y ^ 3 - 150 * x ^ 3 * y ^ 2 + 15 * x * y ^ 4 - 30 * x * y ^ 3 + 15 * x * y ^ 2 + (45 / 2) * y ^ 4 - 45 * y ^ 3 + (45 / 2) * y ^ 2 - (1 / 2) * y + (4999999999 / 10000000000) = (4062499999 / 10000000000) + (
        (1 - x) ^ 5 * (16 * ((3 / 4) - y) ^ 4 + 2064 * (y - 0) ^ 2 * ((3 / 4) - y) ^ 2 + 952 * (y - 0) ^ 3 * ((3 / 4) - y) + 87 * (y - 0) ^ 4) +
        (x - 0) * (1 - x) ^ 4 * (80 * ((3 / 4) - y) ^ 4 + 11760 * (y - 0) ^ 2 * ((3 / 4) - y) ^ 2 + 5480 * (y - 0) ^ 3 * ((3 / 4) - y) + 525 * (y - 0) ^ 4) +
        (x - 0) ^ 2 * (1 - x) ^ 3 * (160 * ((3 / 4) - y) ^ 4 + 26400 * (y - 0) ^ 2 * ((3 / 4) - y) ^ 2 + 12400 * (y - 0) ^ 3 * ((3 / 4) - y) + 1230 * (y - 0) ^ 4) +
        (x - 0) ^ 3 * (1 - x) ^ 2 * (160 * ((3 / 4) - y) ^ 4 + 14880 * (y - 0) ^ 2 * ((3 / 4) - y) ^ 2 + 6640 * (y - 0) ^ 3 * ((3 / 4) - y) + 510 * (y - 0) ^ 4) +
        (x - 0) ^ 4 * (1 - x) * (80 * ((3 / 4) - y) ^ 4 + 8880 * (y - 0) ^ 2 * ((3 / 4) - y) ^ 2 + 4040 * (y - 0) ^ 3 * ((3 / 4) - y) + 345 * (y - 0) ^ 4) +
        (x - 0) ^ 5 * (16 * ((3 / 4) - y) ^ 4 + 2064 * (y - 0) ^ 2 * ((3 / 4) - y) ^ 2 + 952 * (y - 0) ^ 3 * ((3 / 4) - y) + 87 * (y - 0) ^ 4)) / 54 by ring]
  positivity


theorem stdCert21hi (x y : ℝ) (hxl : 0 ≤ x) (hxu : x ≤ 1) (hyl : 0 ≤ y) (hyu : y ≤ (3 / 4)) :
    (eps0 : ℝ) < -(GroupGrad.gy (1 / 2) 1 1 0 0 Dir.up Dir.up Dir.right Dir.right x y) := by
  apply sub_pos.mp
  rw [show -(GroupGrad.gy (1 / 2) 1 1 0 0 Dir.up Dir.up Dir.right Dir.right x y) - (eps0 : ℝ) = -90 * x ^ 5 * y ^ 4 + 180 * x ^ 5 * y ^ 3 - 90 * x ^ 5 * y ^ 2 + 225 * x ^ 4 * y ^ 4 - 450 * x ^ 4 * y ^ 3 + 225 * x ^ 4 * y ^ 2 - 150 * x ^ 3 * y ^ 4 + 300 * x ^ 3 * y ^ 3 - 150 * x ^ 3 * y ^ 2 + 15 * x * y ^ 4 - 30 * x * y ^ 3 + 15 * x * y ^ 2 + (45 / 2) * y ^ 4 - 45 * y ^ 3 + (45 / 2) * y ^ 2 - (1 / 2) * y + (4999999999 / 10000000000) by
    norm_num [GroupGrad.gy, GroupGrad.slope, GroupGrad.mix, GroupGrad.h,
      GroupGrad.w0, GroupGrad.w1, dirGrad, eps0, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring]
  exact stdCert21hiPoly x y hxl hxu hyl hyu

private theorem stdCert22loPoly (x y : ℝ) (hxl : 0 ≤ x) (hxu : x ≤ 1) (hyl : (3 / 4) ≤ y) (hyu : y ≤ 1) :
    0 < 270 * x ^ 4 * y ^ 5 - 675 * x ^ 4 * y ^ 4 + 450 * x ^ 4 * y ^ 3 - 30 * x ^ 4 - 540 * x ^ 3 * y ^ 5 + 1350 * x ^ 3 * y ^ 4 - 900 * x ^ 3 * y ^ 3 + 61 * x ^ 3 + 270 * x ^ 2 * y ^ 5 - 675 * x ^ 2 * y ^ 4 + 450 * x ^ 2 * y ^ 3 - (63 / 2) * x ^ 2 + (1 / 2) * x + 3 * y ^ 5 - (15 / 2) * y ^ 4 + 5 * y ^ 3 - (1 / 10000000000) := by
  have h0 : 0 ≤ (x - 0) := sub_nonneg.mpr hxl
  have h1 : 0 ≤ (1 - x) := sub_nonneg.mpr hxu
  have h2 : 0 ≤ (y - (3 / 4)) := sub_nonneg.mpr hyl
  have h3 : 0 ≤ (1 - y) := sub_nonneg.mpr hyu
  rw [show 270 * x ^ 4 * y ^ 5 - 675 * x ^ 4 * y ^ 4 + 450 * x ^ 4 * y ^ 3 - 30 * x ^ 4 - 540 * x ^ 3 * y ^ 5 + 1350 * x ^ 3 * y ^ 4 - 900 * x ^ 3 * y ^ 3 + 61 * x ^ 3 + 270 * x ^ 2 * y ^ 5 - 675 * x ^ 2 * y ^ 4 + 450 * x ^ 2 * y ^ 3 - (63 / 2) * x ^ 2 + (1 / 2) * x + 3 * y ^ 5 - (15 / 2) * y ^ 4 + 5 * y ^ 3 - (1 / 10000000000) = (1616210937 / 5000000000) + (
        (1 - x) ^ 4 * (128 * (1 - y) ^ 5 + 775 * (y - (3 / 4)) * (1 - y) ^ 4 + 1730 * (y - (3 / 4)) ^ 2 * (1 - y) ^ 3 + 1810 * (y - (3 / 4)) ^ 3 * (1 - y) ^ 2 + 905 * (y - (3 / 4)) ^ 4 * (1 - y) + 181 * (y - (3 / 4)) ^ 5) +
        (x - 0) * (1 - x) ^ 3 * (1024 * (1 - y) ^ 5 + 5660 * (y - (3 / 4)) * (1 - y) ^ 4 + 12040 * (y - (3 / 4)) ^ 2 * (1 - y) ^ 3 + 12360 * (y - (3 / 4)) ^ 3 * (1 - y) ^ 2 + 6180 * (y - (3 / 4)) ^ 4 * (1 - y) + 1236 * (y - (3 / 4)) ^ 5) +
        (x - 0) ^ 2 * (1 - x) ^ 2 * (11358 * (1 - y) ^ 5 + 69750 * (y - (3 / 4)) * (1 - y) ^ 4 + 156780 * (y - (3 / 4)) ^ 2 * (1 - y) ^ 3 + 164460 * (y - (3 / 4)) ^ 3 * (1 - y) ^ 2 + 82230 * (y - (3 / 4)) ^ 4 * (1 - y) + 16446 * (y - (3 / 4)) ^ 5) +
        (x - 0) ^ 3 * (1 - x) * (540 * (y - (3 / 4)) * (1 - y) ^ 4 + 1800 * (y - (3 / 4)) ^ 2 * (1 - y) ^ 3 + 2120 * (y - (3 / 4)) ^ 3 * (1 - y) ^ 2 + 1060 * (y - (3 / 4)) ^ 4 * (1 - y) + 212 * (y - (3 / 4)) ^ 5) +
        (x - 0) ^ 4 * (128 * (1 - y) ^ 5 + 775 * (y - (3 / 4)) * (1 - y) ^ 4 + 1730 * (y - (3 / 4)) ^ 2 * (1 - y) ^ 3 + 1810 * (y - (3 / 4)) ^ 3 * (1 - y) ^ 2 + 905 * (y - (3 / 4)) ^ 4 * (1 - y) + 181 * (y - (3 / 4)) ^ 5)) / 1 by ring]
  positivity


theorem stdCert22lo (x y : ℝ) (hxl : 0 ≤ x) (hxu : x ≤ 1) (hyl : (3 / 4) ≤ y) (hyu : y ≤ 1) :
    (eps0 : ℝ) < -(GroupGrad.gx (-1 / 2) (-1) 0 1 0 Dir.up Dir.up Dir.right Dir.right x y) := by
  apply sub_pos.mp
  rw [show -(GroupGrad.gx (-1 / 2) (-1) 0 1 0 Dir.up Dir.up Dir.right Dir.right x y) - (eps0 : ℝ) = 270 * x ^ 4 * y ^ 5 - 675 * x ^ 4 * y ^ 4 + 450 * x ^ 4 * y ^ 3 - 30 * x ^ 4 - 540 * x ^ 3 * y ^ 5 + 1350 * x ^ 3 * y ^ 4 - 900 * x ^ 3 * y ^ 3 + 61 * x ^ 3 + 270 * x ^ 2 * y ^ 5 - 675 * x ^ 2 * y ^ 4 + 450 * x ^ 2 * y ^ 3 - (63 / 2) * x ^ 2 + (1 / 2) * x + 3 * y ^ 5 - (15 / 2) * y ^ 4 + 5 * y ^ 3 - (1 / 10000000000) by
    norm_num [GroupGrad.gx, GroupGrad.slope, GroupGrad.mix, GroupGrad.h,
      GroupGrad.w0, GroupGrad.w1, dirGrad, eps0, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring]
  exact stdCert22loPoly x y hxl hxu hyl hyu

private theorem stdCert22hiPoly (x y : ℝ) (hxl : 0 ≤ x) (hxu : x ≤ 1) (hyl : (3 / 4) ≤ y) (hyu : y ≤ 1) :
    0 < 270 * x ^ 4 * y ^ 5 - 675 * x ^ 4 * y ^ 4 + 450 * x ^ 4 * y ^ 3 - 30 * x ^ 4 - 540 * x ^ 3 * y ^ 5 + 1350 * x ^ 3 * y ^ 4 - 900 * x ^ 3 * y ^ 3 + 59 * x ^ 3 + 270 * x ^ 2 * y ^ 5 - 675 * x ^ 2 * y ^ 4 + 450 * x ^ 2 * y ^ 3 - (57 / 2) * x ^ 2 - (1 / 2) * x + 3 * y ^ 5 - (15 / 2) * y ^ 4 + 5 * y ^ 3 - (1 / 10000000000) := by
  have h0 : 0 ≤ (x - 0) := sub_nonneg.mpr hxl
  have h1 : 0 ≤ (1 - x) := sub_nonneg.mpr hxu
  have h2 : 0 ≤ (y - (3 / 4)) := sub_nonneg.mpr hyl
  have h3 : 0 ≤ (1 - y) := sub_nonneg.mpr hyu
  rw [show 270 * x ^ 4 * y ^ 5 - 675 * x ^ 4 * y ^ 4 + 450 * x ^ 4 * y ^ 3 - 30 * x ^ 4 - 540 * x ^ 3 * y ^ 5 + 1350 * x ^ 3 * y ^ 4 - 900 * x ^ 3 * y ^ 3 + 59 * x ^ 3 + 270 * x ^ 2 * y ^ 5 - 675 * x ^ 2 * y ^ 4 + 450 * x ^ 2 * y ^ 3 - (57 / 2) * x ^ 2 - (1 / 2) * x + 3 * y ^ 5 - (15 / 2) * y ^ 4 + 5 * y ^ 3 - (1 / 10000000000) = (1616210937 / 5000000000) + (
        (1 - x) ^ 4 * (128 * (1 - y) ^ 5 + 775 * (y - (3 / 4)) * (1 - y) ^ 4 + 1730 * (y - (3 / 4)) ^ 2 * (1 - y) ^ 3 + 1810 * (y - (3 / 4)) ^ 3 * (1 - y) ^ 2 + 905 * (y - (3 / 4)) ^ 4 * (1 - y) + 181 * (y - (3 / 4)) ^ 5) +
        (x - 0) * (1 - x) ^ 3 * (540 * (y - (3 / 4)) * (1 - y) ^ 4 + 1800 * (y - (3 / 4)) ^ 2 * (1 - y) ^ 3 + 2120 * (y - (3 / 4)) ^ 3 * (1 - y) ^ 2 + 1060 * (y - (3 / 4)) ^ 4 * (1 - y) + 212 * (y - (3 / 4)) ^ 5) +
        (x - 0) ^ 2 * (1 - x) ^ 2 * (11358 * (1 - y) ^ 5 + 69750 * (y - (3 / 4)) * (1 - y) ^ 4 + 156780 * (y - (3 / 4)) ^ 2 * (1 - y) ^ 3 + 164460 * (y - (3 / 4)) ^ 3 * (1 - y) ^ 2 + 82230 * (y - (3 / 4)) ^ 4 * (1 - y) + 16446 * (y - (3 / 4)) ^ 5) +
        (x - 0) ^ 3 * (1 - x) * (1024 * (1 - y) ^ 5 + 5660 * (y - (3 / 4)) * (1 - y) ^ 4 + 12040 * (y - (3 / 4)) ^ 2 * (1 - y) ^ 3 + 12360 * (y - (3 / 4)) ^ 3 * (1 - y) ^ 2 + 6180 * (y - (3 / 4)) ^ 4 * (1 - y) + 1236 * (y - (3 / 4)) ^ 5) +
        (x - 0) ^ 4 * (128 * (1 - y) ^ 5 + 775 * (y - (3 / 4)) * (1 - y) ^ 4 + 1730 * (y - (3 / 4)) ^ 2 * (1 - y) ^ 3 + 1810 * (y - (3 / 4)) ^ 3 * (1 - y) ^ 2 + 905 * (y - (3 / 4)) ^ 4 * (1 - y) + 181 * (y - (3 / 4)) ^ 5)) / 1 by ring]
  positivity


theorem stdCert22hi (x y : ℝ) (hxl : 0 ≤ x) (hxu : x ≤ 1) (hyl : (3 / 4) ≤ y) (hyu : y ≤ 1) :
    (eps0 : ℝ) < -(GroupGrad.gx (1 / 2) (-1) 0 1 0 Dir.up Dir.up Dir.right Dir.right x y) := by
  apply sub_pos.mp
  rw [show -(GroupGrad.gx (1 / 2) (-1) 0 1 0 Dir.up Dir.up Dir.right Dir.right x y) - (eps0 : ℝ) = 270 * x ^ 4 * y ^ 5 - 675 * x ^ 4 * y ^ 4 + 450 * x ^ 4 * y ^ 3 - 30 * x ^ 4 - 540 * x ^ 3 * y ^ 5 + 1350 * x ^ 3 * y ^ 4 - 900 * x ^ 3 * y ^ 3 + 59 * x ^ 3 + 270 * x ^ 2 * y ^ 5 - 675 * x ^ 2 * y ^ 4 + 450 * x ^ 2 * y ^ 3 - (57 / 2) * x ^ 2 - (1 / 2) * x + 3 * y ^ 5 - (15 / 2) * y ^ 4 + 5 * y ^ 3 - (1 / 10000000000) by
    norm_num [GroupGrad.gx, GroupGrad.slope, GroupGrad.mix, GroupGrad.h,
      GroupGrad.w0, GroupGrad.w1, dirGrad, eps0, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring]
  exact stdCert22hiPoly x y hxl hxu hyl hyu

private theorem stdCert31loPoly (x y : ℝ) (hxl : 0 ≤ x) (hxu : x ≤ (1 / 2)) (hyl : 0 ≤ y) (hyu : y ≤ (3 / 4)) :
    0 < -90 * x ^ 5 * y ^ 4 + 174 * x ^ 5 * y ^ 3 - 81 * x ^ 5 * y ^ 2 + (465 / 2) * x ^ 4 * y ^ 4 - 450 * x ^ 4 * y ^ 3 + 210 * x ^ 4 * y ^ 2 - 165 * x ^ 3 * y ^ 4 + 320 * x ^ 3 * y ^ 3 - 150 * x ^ 3 * y ^ 2 + 15 * x * y ^ 4 - 30 * x * y ^ 3 + 15 * x * y ^ 2 + (45 / 2) * y ^ 4 - 43 * y ^ 3 + (39 / 2) * y ^ 2 + (1 / 2) * y + (4999999999 / 10000000000) := by
  have h0 : 0 ≤ (x - 0) := sub_nonneg.mpr hxl
  have h1 : 0 ≤ ((1 / 2) - x) := sub_nonneg.mpr hxu
  have h2 : 0 ≤ (y - 0) := sub_nonneg.mpr hyl
  have h3 : 0 ≤ ((3 / 4) - y) := sub_nonneg.mpr hyu
  rw [show -90 * x ^ 5 * y ^ 4 + 174 * x ^ 5 * y ^ 3 - 81 * x ^ 5 * y ^ 2 + (465 / 2) * x ^ 4 * y ^ 4 - 450 * x ^ 4 * y ^ 3 + 210 * x ^ 4 * y ^ 2 - 165 * x ^ 3 * y ^ 4 + 320 * x ^ 3 * y ^ 3 - 150 * x ^ 3 * y ^ 2 + 15 * x * y ^ 4 - 30 * x * y ^ 3 + 15 * x * y ^ 2 + (45 / 2) * y ^ 4 - 43 * y ^ 3 + (39 / 2) * y ^ 2 + (1 / 2) * y + (4999999999 / 10000000000) = (4999999999 / 10000000000) + (
        ((1 / 2) - x) ^ 5 * (1024 * (y - 0) * ((3 / 4) - y) ^ 3 + 33024 * (y - 0) ^ 2 * ((3 / 4) - y) ^ 2 + 13440 * (y - 0) ^ 3 * ((3 / 4) - y) + 880 * (y - 0) ^ 4) +
        (x - 0) * ((1 / 2) - x) ^ 4 * (5120 * (y - 0) * ((3 / 4) - y) ^ 3 + 176640 * (y - 0) ^ 2 * ((3 / 4) - y) ^ 2 + 72960 * (y - 0) ^ 3 * ((3 / 4) - y) + 5120 * (y - 0) ^ 4) +
        (x - 0) ^ 2 * ((1 / 2) - x) ^ 3 * (10240 * (y - 0) * ((3 / 4) - y) ^ 3 + 376320 * (y - 0) ^ 2 * ((3 / 4) - y) ^ 2 + 157440 * (y - 0) ^ 3 * ((3 / 4) - y) + 11680 * (y - 0) ^ 4) +
        (x - 0) ^ 3 * ((1 / 2) - x) ^ 2 * (10240 * (y - 0) * ((3 / 4) - y) ^ 3 + 370560 * (y - 0) ^ 2 * ((3 / 4) - y) ^ 2 + 157440 * (y - 0) ^ 3 * ((3 / 4) - y) + 12580 * (y - 0) ^ 4) +
        (x - 0) ^ 4 * ((1 / 2) - x) * (5120 * (y - 0) * ((3 / 4) - y) ^ 3 + 173760 * (y - 0) ^ 2 * ((3 / 4) - y) ^ 2 + 75120 * (y - 0) ^ 3 * ((3 / 4) - y) + 6515 * (y - 0) ^ 4) +
        (x - 0) ^ 5 * (1024 * (y - 0) * ((3 / 4) - y) ^ 3 + 32016 * (y - 0) ^ 2 * ((3 / 4) - y) ^ 2 + 14088 * (y - 0) ^ 3 * ((3 / 4) - y) + 1321 * (y - 0) ^ 4)) / 27 by ring]
  positivity


theorem stdCert31lo (x y : ℝ) (hxl : 0 ≤ x) (hxu : x ≤ (1 / 2)) (hyl : 0 ≤ y) (hyu : y ≤ (3 / 4)) :
    (eps0 : ℝ) < -(GroupGrad.gy (-1 / 2) 1 1 0 0 Dir.up Dir.up Dir.right Dir.up x y) := by
  apply sub_pos.mp
  rw [show -(GroupGrad.gy (-1 / 2) 1 1 0 0 Dir.up Dir.up Dir.right Dir.up x y) - (eps0 : ℝ) = -90 * x ^ 5 * y ^ 4 + 174 * x ^ 5 * y ^ 3 - 81 * x ^ 5 * y ^ 2 + (465 / 2) * x ^ 4 * y ^ 4 - 450 * x ^ 4 * y ^ 3 + 210 * x ^ 4 * y ^ 2 - 165 * x ^ 3 * y ^ 4 + 320 * x ^ 3 * y ^ 3 - 150 * x ^ 3 * y ^ 2 + 15 * x * y ^ 4 - 30 * x * y ^ 3 + 15 * x * y ^ 2 + (45 / 2) * y ^ 4 - 43 * y ^ 3 + (39 / 2) * y ^ 2 + (1 / 2) * y + (4999999999 / 10000000000) by
    norm_num [GroupGrad.gy, GroupGrad.slope, GroupGrad.mix, GroupGrad.h,
      GroupGrad.w0, GroupGrad.w1, dirGrad, eps0, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring]
  exact stdCert31loPoly x y hxl hxu hyl hyu

private theorem stdCert31hiPoly (x y : ℝ) (hxl : 0 ≤ x) (hxu : x ≤ (1 / 2)) (hyl : 0 ≤ y) (hyu : y ≤ (3 / 4)) :
    0 < -90 * x ^ 5 * y ^ 4 + 174 * x ^ 5 * y ^ 3 - 81 * x ^ 5 * y ^ 2 + (465 / 2) * x ^ 4 * y ^ 4 - 450 * x ^ 4 * y ^ 3 + 210 * x ^ 4 * y ^ 2 - 165 * x ^ 3 * y ^ 4 + 320 * x ^ 3 * y ^ 3 - 150 * x ^ 3 * y ^ 2 + 15 * x * y ^ 4 - 30 * x * y ^ 3 + 15 * x * y ^ 2 + (45 / 2) * y ^ 4 - 45 * y ^ 3 + (45 / 2) * y ^ 2 - (1 / 2) * y + (4999999999 / 10000000000) := by
  have h0 : 0 ≤ (x - 0) := sub_nonneg.mpr hxl
  have h1 : 0 ≤ ((1 / 2) - x) := sub_nonneg.mpr hxu
  have h2 : 0 ≤ (y - 0) := sub_nonneg.mpr hyl
  have h3 : 0 ≤ ((3 / 4) - y) := sub_nonneg.mpr hyu
  rw [show -90 * x ^ 5 * y ^ 4 + 174 * x ^ 5 * y ^ 3 - 81 * x ^ 5 * y ^ 2 + (465 / 2) * x ^ 4 * y ^ 4 - 450 * x ^ 4 * y ^ 3 + 210 * x ^ 4 * y ^ 2 - 165 * x ^ 3 * y ^ 4 + 320 * x ^ 3 * y ^ 3 - 150 * x ^ 3 * y ^ 2 + 15 * x * y ^ 4 - 30 * x * y ^ 3 + 15 * x * y ^ 2 + (45 / 2) * y ^ 4 - 45 * y ^ 3 + (45 / 2) * y ^ 2 - (1 / 2) * y + (4999999999 / 10000000000) = (4062499999 / 10000000000) + (
        ((1 / 2) - x) ^ 5 * (256 * ((3 / 4) - y) ^ 4 + 33024 * (y - 0) ^ 2 * ((3 / 4) - y) ^ 2 + 15232 * (y - 0) ^ 3 * ((3 / 4) - y) + 1392 * (y - 0) ^ 4) +
        (x - 0) * ((1 / 2) - x) ^ 4 * (1280 * ((3 / 4) - y) ^ 4 + 176640 * (y - 0) ^ 2 * ((3 / 4) - y) ^ 2 + 81920 * (y - 0) ^ 3 * ((3 / 4) - y) + 7680 * (y - 0) ^ 4) +
        (x - 0) ^ 2 * ((1 / 2) - x) ^ 3 * (2560 * ((3 / 4) - y) ^ 4 + 376320 * (y - 0) ^ 2 * ((3 / 4) - y) ^ 2 + 175360 * (y - 0) ^ 3 * ((3 / 4) - y) + 16800 * (y - 0) ^ 4) +
        (x - 0) ^ 3 * ((1 / 2) - x) ^ 2 * (2560 * ((3 / 4) - y) ^ 4 + 370560 * (y - 0) ^ 2 * ((3 / 4) - y) ^ 2 + 175360 * (y - 0) ^ 3 * ((3 / 4) - y) + 17700 * (y - 0) ^ 4) +
        (x - 0) ^ 4 * ((1 / 2) - x) * (1280 * ((3 / 4) - y) ^ 4 + 173760 * (y - 0) ^ 2 * ((3 / 4) - y) ^ 2 + 84080 * (y - 0) ^ 3 * ((3 / 4) - y) + 9075 * (y - 0) ^ 4) +
        (x - 0) ^ 5 * (256 * ((3 / 4) - y) ^ 4 + 32016 * (y - 0) ^ 2 * ((3 / 4) - y) ^ 2 + 15880 * (y - 0) ^ 3 * ((3 / 4) - y) + 1833 * (y - 0) ^ 4)) / 27 by ring]
  positivity


theorem stdCert31hi (x y : ℝ) (hxl : 0 ≤ x) (hxu : x ≤ (1 / 2)) (hyl : 0 ≤ y) (hyu : y ≤ (3 / 4)) :
    (eps0 : ℝ) < -(GroupGrad.gy (1 / 2) 1 1 0 0 Dir.up Dir.up Dir.right Dir.up x y) := by
  apply sub_pos.mp
  rw [show -(GroupGrad.gy (1 / 2) 1 1 0 0 Dir.up Dir.up Dir.right Dir.up x y) - (eps0 : ℝ) = -90 * x ^ 5 * y ^ 4 + 174 * x ^ 5 * y ^ 3 - 81 * x ^ 5 * y ^ 2 + (465 / 2) * x ^ 4 * y ^ 4 - 450 * x ^ 4 * y ^ 3 + 210 * x ^ 4 * y ^ 2 - 165 * x ^ 3 * y ^ 4 + 320 * x ^ 3 * y ^ 3 - 150 * x ^ 3 * y ^ 2 + 15 * x * y ^ 4 - 30 * x * y ^ 3 + 15 * x * y ^ 2 + (45 / 2) * y ^ 4 - 45 * y ^ 3 + (45 / 2) * y ^ 2 - (1 / 2) * y + (4999999999 / 10000000000) by
    norm_num [GroupGrad.gy, GroupGrad.slope, GroupGrad.mix, GroupGrad.h,
      GroupGrad.w0, GroupGrad.w1, dirGrad, eps0, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring]
  exact stdCert31hiPoly x y hxl hxu hyl hyu

private theorem stdCert32loPoly (x y : ℝ) (hxl : 0 ≤ x) (hxu : x ≤ (1 / 2)) (hyl : (3 / 4) ≤ y) (hyu : y ≤ 1) :
    0 < 270 * x ^ 4 * y ^ 5 - (1365 / 2) * x ^ 4 * y ^ 4 + 465 * x ^ 4 * y ^ 3 - 30 * x ^ 4 - 534 * x ^ 3 * y ^ 5 + 1350 * x ^ 3 * y ^ 4 - 920 * x ^ 3 * y ^ 3 + 61 * x ^ 3 + 261 * x ^ 2 * y ^ 5 - 660 * x ^ 2 * y ^ 4 + 450 * x ^ 2 * y ^ 3 - (63 / 2) * x ^ 2 + (1 / 2) * x + 3 * y ^ 5 - (15 / 2) * y ^ 4 + 5 * y ^ 3 - (1 / 10000000000) := by
  have h0 : 0 ≤ (x - 0) := sub_nonneg.mpr hxl
  have h1 : 0 ≤ ((1 / 2) - x) := sub_nonneg.mpr hxu
  have h2 : 0 ≤ (y - (3 / 4)) := sub_nonneg.mpr hyl
  have h3 : 0 ≤ (1 - y) := sub_nonneg.mpr hyu
  rw [show 270 * x ^ 4 * y ^ 5 - (1365 / 2) * x ^ 4 * y ^ 4 + 465 * x ^ 4 * y ^ 3 - 30 * x ^ 4 - 534 * x ^ 3 * y ^ 5 + 1350 * x ^ 3 * y ^ 4 - 920 * x ^ 3 * y ^ 3 + 61 * x ^ 3 + 261 * x ^ 2 * y ^ 5 - 660 * x ^ 2 * y ^ 4 + 450 * x ^ 2 * y ^ 3 - (63 / 2) * x ^ 2 + (1 / 2) * x + 3 * y ^ 5 - (15 / 2) * y ^ 4 + 5 * y ^ 3 - (1 / 10000000000) = (2241210937 / 5000000000) + (
        ((1 / 2) - x) ^ 4 * (2160 * (y - (3 / 4)) * (1 - y) ^ 4 + 7200 * (y - (3 / 4)) ^ 2 * (1 - y) ^ 3 + 8480 * (y - (3 / 4)) ^ 3 * (1 - y) ^ 2 + 4240 * (y - (3 / 4)) ^ 4 * (1 - y) + 848 * (y - (3 / 4)) ^ 5) +
        (x - 0) * ((1 / 2) - x) ^ 3 * (4096 * (1 - y) ^ 5 + 29120 * (y - (3 / 4)) * (1 - y) ^ 4 + 69760 * (y - (3 / 4)) ^ 2 * (1 - y) ^ 3 + 74880 * (y - (3 / 4)) ^ 3 * (1 - y) ^ 2 + 37440 * (y - (3 / 4)) ^ 4 * (1 - y) + 7488 * (y - (3 / 4)) ^ 5) +
        (x - 0) ^ 2 * ((1 / 2) - x) ^ 2 * (59196 * (1 - y) ^ 5 + 368880 * (y - (3 / 4)) * (1 - y) ^ 4 + 845760 * (y - (3 / 4)) ^ 2 * (1 - y) ^ 3 + 911040 * (y - (3 / 4)) ^ 3 * (1 - y) ^ 2 + 470880 * (y - (3 / 4)) ^ 4 * (1 - y) + 97248 * (y - (3 / 4)) ^ 5) +
        (x - 0) ^ 3 * ((1 / 2) - x) * (51428 * (1 - y) ^ 5 + 324640 * (y - (3 / 4)) * (1 - y) ^ 4 + 750080 * (y - (3 / 4)) ^ 2 * (1 - y) ^ 3 + 812160 * (y - (3 / 4)) ^ 3 * (1 - y) ^ 2 + 421440 * (y - (3 / 4)) ^ 4 * (1 - y) + 87360 * (y - (3 / 4)) ^ 5) +
        (x - 0) ^ 4 * (10968 * (1 - y) ^ 5 + 71310 * (y - (3 / 4)) * (1 - y) ^ 4 + 167280 * (y - (3 / 4)) ^ 2 * (1 - y) ^ 3 + 182560 * (y - (3 / 4)) ^ 3 * (1 - y) ^ 2 + 95120 * (y - (3 / 4)) ^ 4 * (1 - y) + 19792 * (y - (3 / 4)) ^ 5)) / 1 by ring]
  positivity


theorem stdCert32lo (x y : ℝ) (hxl : 0 ≤ x) (hxu : x ≤ (1 / 2)) (hyl : (3 / 4) ≤ y) (hyu : y ≤ 1) :
    (eps0 : ℝ) < -(GroupGrad.gx (-1 / 2) (-1) 0 1 0 Dir.up Dir.up Dir.right Dir.up x y) := by
  apply sub_pos.mp
  rw [show -(GroupGrad.gx (-1 / 2) (-1) 0 1 0 Dir.up Dir.up Dir.right Dir.up x y) - (eps0 : ℝ) = 270 * x ^ 4 * y ^ 5 - (1365 / 2) * x ^ 4 * y ^ 4 + 465 * x ^ 4 * y ^ 3 - 30 * x ^ 4 - 534 * x ^ 3 * y ^ 5 + 1350 * x ^ 3 * y ^ 4 - 920 * x ^ 3 * y ^ 3 + 61 * x ^ 3 + 261 * x ^ 2 * y ^ 5 - 660 * x ^ 2 * y ^ 4 + 450 * x ^ 2 * y ^ 3 - (63 / 2) * x ^ 2 + (1 / 2) * x + 3 * y ^ 5 - (15 / 2) * y ^ 4 + 5 * y ^ 3 - (1 / 10000000000) by
    norm_num [GroupGrad.gx, GroupGrad.slope, GroupGrad.mix, GroupGrad.h,
      GroupGrad.w0, GroupGrad.w1, dirGrad, eps0, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring]
  exact stdCert32loPoly x y hxl hxu hyl hyu

private theorem stdCert32hiPoly (x y : ℝ) (hxl : 0 ≤ x) (hxu : x ≤ (1 / 2)) (hyl : (3 / 4) ≤ y) (hyu : y ≤ 1) :
    0 < 270 * x ^ 4 * y ^ 5 - (1365 / 2) * x ^ 4 * y ^ 4 + 465 * x ^ 4 * y ^ 3 - 30 * x ^ 4 - 534 * x ^ 3 * y ^ 5 + 1350 * x ^ 3 * y ^ 4 - 920 * x ^ 3 * y ^ 3 + 59 * x ^ 3 + 261 * x ^ 2 * y ^ 5 - 660 * x ^ 2 * y ^ 4 + 450 * x ^ 2 * y ^ 3 - (57 / 2) * x ^ 2 - (1 / 2) * x + 3 * y ^ 5 - (15 / 2) * y ^ 4 + 5 * y ^ 3 - (1 / 10000000000) := by
  have h0 : 0 ≤ (x - 0) := sub_nonneg.mpr hxl
  have h1 : 0 ≤ ((1 / 2) - x) := sub_nonneg.mpr hxu
  have h2 : 0 ≤ (y - (3 / 4)) := sub_nonneg.mpr hyl
  have h3 : 0 ≤ (1 - y) := sub_nonneg.mpr hyu
  rw [show 270 * x ^ 4 * y ^ 5 - (1365 / 2) * x ^ 4 * y ^ 4 + 465 * x ^ 4 * y ^ 3 - 30 * x ^ 4 - 534 * x ^ 3 * y ^ 5 + 1350 * x ^ 3 * y ^ 4 - 920 * x ^ 3 * y ^ 3 + 59 * x ^ 3 + 261 * x ^ 2 * y ^ 5 - 660 * x ^ 2 * y ^ 4 + 450 * x ^ 2 * y ^ 3 - (57 / 2) * x ^ 2 - (1 / 2) * x + 3 * y ^ 5 - (15 / 2) * y ^ 4 + 5 * y ^ 3 - (1 / 10000000000) = (1928710937 / 5000000000) + (
        ((1 / 2) - x) ^ 4 * (1024 * (1 - y) ^ 5 + 7280 * (y - (3 / 4)) * (1 - y) ^ 4 + 17440 * (y - (3 / 4)) ^ 2 * (1 - y) ^ 3 + 18720 * (y - (3 / 4)) ^ 3 * (1 - y) ^ 2 + 9360 * (y - (3 / 4)) ^ 4 * (1 - y) + 1872 * (y - (3 / 4)) ^ 5) +
        (x - 0) * ((1 / 2) - x) ^ 3 * (8640 * (y - (3 / 4)) * (1 - y) ^ 4 + 28800 * (y - (3 / 4)) ^ 2 * (1 - y) ^ 3 + 33920 * (y - (3 / 4)) ^ 3 * (1 - y) ^ 2 + 16960 * (y - (3 / 4)) ^ 4 * (1 - y) + 3392 * (y - (3 / 4)) ^ 5) +
        (x - 0) ^ 2 * ((1 / 2) - x) ^ 2 * (53052 * (1 - y) ^ 5 + 338160 * (y - (3 / 4)) * (1 - y) ^ 4 + 784320 * (y - (3 / 4)) ^ 2 * (1 - y) ^ 3 + 849600 * (y - (3 / 4)) ^ 3 * (1 - y) ^ 2 + 440160 * (y - (3 / 4)) ^ 4 * (1 - y) + 91104 * (y - (3 / 4)) ^ 5) +
        (x - 0) ^ 3 * ((1 / 2) - x) * (51428 * (1 - y) ^ 5 + 324640 * (y - (3 / 4)) * (1 - y) ^ 4 + 750080 * (y - (3 / 4)) ^ 2 * (1 - y) ^ 3 + 812160 * (y - (3 / 4)) ^ 3 * (1 - y) ^ 2 + 421440 * (y - (3 / 4)) ^ 4 * (1 - y) + 87360 * (y - (3 / 4)) ^ 5) +
        (x - 0) ^ 4 * (11992 * (1 - y) ^ 5 + 76430 * (y - (3 / 4)) * (1 - y) ^ 4 + 177520 * (y - (3 / 4)) ^ 2 * (1 - y) ^ 3 + 192800 * (y - (3 / 4)) ^ 3 * (1 - y) ^ 2 + 100240 * (y - (3 / 4)) ^ 4 * (1 - y) + 20816 * (y - (3 / 4)) ^ 5)) / 1 by ring]
  positivity


theorem stdCert32hi (x y : ℝ) (hxl : 0 ≤ x) (hxu : x ≤ (1 / 2)) (hyl : (3 / 4) ≤ y) (hyu : y ≤ 1) :
    (eps0 : ℝ) < -(GroupGrad.gx (1 / 2) (-1) 0 1 0 Dir.up Dir.up Dir.right Dir.up x y) := by
  apply sub_pos.mp
  rw [show -(GroupGrad.gx (1 / 2) (-1) 0 1 0 Dir.up Dir.up Dir.right Dir.up x y) - (eps0 : ℝ) = 270 * x ^ 4 * y ^ 5 - (1365 / 2) * x ^ 4 * y ^ 4 + 465 * x ^ 4 * y ^ 3 - 30 * x ^ 4 - 534 * x ^ 3 * y ^ 5 + 1350 * x ^ 3 * y ^ 4 - 920 * x ^ 3 * y ^ 3 + 59 * x ^ 3 + 261 * x ^ 2 * y ^ 5 - 660 * x ^ 2 * y ^ 4 + 450 * x ^ 2 * y ^ 3 - (57 / 2) * x ^ 2 - (1 / 2) * x + 3 * y ^ 5 - (15 / 2) * y ^ 4 + 5 * y ^ 3 - (1 / 10000000000) by
    norm_num [GroupGrad.gx, GroupGrad.slope, GroupGrad.mix, GroupGrad.h,
      GroupGrad.w0, GroupGrad.w1, dirGrad, eps0, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring]
  exact stdCert32hiPoly x y hxl hxu hyl hyu

private theorem stdCert33loPoly (x y : ℝ) (hxl : (1 / 2) ≤ x) (hxu : x ≤ 1) (hyl : 0 ≤ y) (hyu : y ≤ 1) :
    0 < -90 * x ^ 5 * y ^ 4 + 174 * x ^ 5 * y ^ 3 - 81 * x ^ 5 * y ^ 2 + (465 / 2) * x ^ 4 * y ^ 4 - 450 * x ^ 4 * y ^ 3 + 210 * x ^ 4 * y ^ 2 - 165 * x ^ 3 * y ^ 4 + 320 * x ^ 3 * y ^ 3 - 150 * x ^ 3 * y ^ 2 + 15 * x * y ^ 4 - 30 * x * y ^ 3 + 15 * x * y ^ 2 + (45 / 2) * y ^ 4 - 43 * y ^ 3 + (39 / 2) * y ^ 2 + (1 / 2) * y + (4999999999 / 10000000000) := by
  have h0 : 0 ≤ (x - (1 / 2)) := sub_nonneg.mpr hxl
  have h1 : 0 ≤ (1 - x) := sub_nonneg.mpr hxu
  have h2 : 0 ≤ (y - 0) := sub_nonneg.mpr hyl
  have h3 : 0 ≤ (1 - y) := sub_nonneg.mpr hyu
  rw [show -90 * x ^ 5 * y ^ 4 + 174 * x ^ 5 * y ^ 3 - 81 * x ^ 5 * y ^ 2 + (465 / 2) * x ^ 4 * y ^ 4 - 450 * x ^ 4 * y ^ 3 + 210 * x ^ 4 * y ^ 2 - 165 * x ^ 3 * y ^ 4 + 320 * x ^ 3 * y ^ 3 - 150 * x ^ 3 * y ^ 2 + 15 * x * y ^ 4 - 30 * x * y ^ 3 + 15 * x * y ^ 2 + (45 / 2) * y ^ 4 - 43 * y ^ 3 + (39 / 2) * y ^ 2 + (1 / 2) * y + (4999999999 / 10000000000) = (1249999999 / 10000000000) + (
        (1 - x) ^ 5 * (12 * (1 - y) ^ 4 + 64 * (y - 0) * (1 - y) ^ 3 + 723 * (y - 0) ^ 2 * (1 - y) ^ 2 + 4 * (y - 0) ^ 4) +
        (x - (1 / 2)) * (1 - x) ^ 4 * (60 * (1 - y) ^ 4 + 320 * (y - 0) * (1 - y) ^ 3 + 3330 * (y - 0) ^ 2 * (1 - y) ^ 2 + 60 * (y - 0) ^ 3 * (1 - y) + 35 * (y - 0) ^ 4) +
        (x - (1 / 2)) ^ 2 * (1 - x) ^ 3 * (120 * (1 - y) ^ 4 + 640 * (y - 0) * (1 - y) ^ 3 + 6000 * (y - 0) ^ 2 * (1 - y) ^ 2 + 240 * (y - 0) ^ 3 * (1 - y) + 100 * (y - 0) ^ 4) +
        (x - (1 / 2)) ^ 3 * (1 - x) ^ 2 * (120 * (1 - y) ^ 4 + 640 * (y - 0) * (1 - y) ^ 3 + 5520 * (y - 0) ^ 2 * (1 - y) ^ 2 + 320 * (y - 0) ^ 3 * (1 - y) + 120 * (y - 0) ^ 4) +
        (x - (1 / 2)) ^ 4 * (1 - x) * (60 * (1 - y) ^ 4 + 320 * (y - 0) * (1 - y) ^ 3 + 2760 * (y - 0) ^ 2 * (1 - y) ^ 2 + 160 * (y - 0) ^ 3 * (1 - y) + 60 * (y - 0) ^ 4) +
        (x - (1 / 2)) ^ 5 * (12 * (1 - y) ^ 4 + 64 * (y - 0) * (1 - y) ^ 3 + 552 * (y - 0) ^ 2 * (1 - y) ^ 2 + 32 * (y - 0) ^ 3 * (1 - y) + 12 * (y - 0) ^ 4)) / 1 by ring]
  positivity


theorem stdCert33lo (x y : ℝ) (hxl : (1 / 2) ≤ x) (hxu : x ≤ 1) (hyl : 0 ≤ y) (hyu : y ≤ 1) :
    (eps0 : ℝ) < -(GroupGrad.gy (-1 / 2) 1 1 0 0 Dir.up Dir.up Dir.right Dir.up x y) := by
  apply sub_pos.mp
  rw [show -(GroupGrad.gy (-1 / 2) 1 1 0 0 Dir.up Dir.up Dir.right Dir.up x y) - (eps0 : ℝ) = -90 * x ^ 5 * y ^ 4 + 174 * x ^ 5 * y ^ 3 - 81 * x ^ 5 * y ^ 2 + (465 / 2) * x ^ 4 * y ^ 4 - 450 * x ^ 4 * y ^ 3 + 210 * x ^ 4 * y ^ 2 - 165 * x ^ 3 * y ^ 4 + 320 * x ^ 3 * y ^ 3 - 150 * x ^ 3 * y ^ 2 + 15 * x * y ^ 4 - 30 * x * y ^ 3 + 15 * x * y ^ 2 + (45 / 2) * y ^ 4 - 43 * y ^ 3 + (39 / 2) * y ^ 2 + (1 / 2) * y + (4999999999 / 10000000000) by
    norm_num [GroupGrad.gy, GroupGrad.slope, GroupGrad.mix, GroupGrad.h,
      GroupGrad.w0, GroupGrad.w1, dirGrad, eps0, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring]
  exact stdCert33loPoly x y hxl hxu hyl hyu

private theorem stdCert33hiPoly (x y : ℝ) (hxl : (1 / 2) ≤ x) (hxu : x ≤ 1) (hyl : 0 ≤ y) (hyu : y ≤ 1) :
    0 < -90 * x ^ 5 * y ^ 4 + 174 * x ^ 5 * y ^ 3 - 81 * x ^ 5 * y ^ 2 + (465 / 2) * x ^ 4 * y ^ 4 - 450 * x ^ 4 * y ^ 3 + 210 * x ^ 4 * y ^ 2 - 165 * x ^ 3 * y ^ 4 + 320 * x ^ 3 * y ^ 3 - 150 * x ^ 3 * y ^ 2 + 15 * x * y ^ 4 - 30 * x * y ^ 3 + 15 * x * y ^ 2 + (45 / 2) * y ^ 4 - 45 * y ^ 3 + (45 / 2) * y ^ 2 - (1 / 2) * y + (4999999999 / 10000000000) := by
  have h0 : 0 ≤ (x - (1 / 2)) := sub_nonneg.mpr hxl
  have h1 : 0 ≤ (1 - x) := sub_nonneg.mpr hxu
  have h2 : 0 ≤ (y - 0) := sub_nonneg.mpr hyl
  have h3 : 0 ≤ (1 - y) := sub_nonneg.mpr hyu
  rw [show -90 * x ^ 5 * y ^ 4 + 174 * x ^ 5 * y ^ 3 - 81 * x ^ 5 * y ^ 2 + (465 / 2) * x ^ 4 * y ^ 4 - 450 * x ^ 4 * y ^ 3 + 210 * x ^ 4 * y ^ 2 - 165 * x ^ 3 * y ^ 4 + 320 * x ^ 3 * y ^ 3 - 150 * x ^ 3 * y ^ 2 + 15 * x * y ^ 4 - 30 * x * y ^ 3 + 15 * x * y ^ 2 + (45 / 2) * y ^ 4 - 45 * y ^ 3 + (45 / 2) * y ^ 2 - (1 / 2) * y + (4999999999 / 10000000000) = (2499999999 / 10000000000) + (
        (1 - x) ^ 5 * (8 * (1 - y) ^ 4 + 16 * (y - 0) * (1 - y) ^ 3 + 699 * (y - 0) ^ 2 * (1 - y) ^ 2 + 16 * (y - 0) ^ 3 * (1 - y)) +
        (x - (1 / 2)) * (1 - x) ^ 4 * (40 * (1 - y) ^ 4 + 80 * (y - 0) * (1 - y) ^ 3 + 3210 * (y - 0) ^ 2 * (1 - y) ^ 2 + 140 * (y - 0) ^ 3 * (1 - y) + 15 * (y - 0) ^ 4) +
        (x - (1 / 2)) ^ 2 * (1 - x) ^ 3 * (80 * (1 - y) ^ 4 + 160 * (y - 0) * (1 - y) ^ 3 + 5760 * (y - 0) ^ 2 * (1 - y) ^ 2 + 400 * (y - 0) ^ 3 * (1 - y) + 60 * (y - 0) ^ 4) +
        (x - (1 / 2)) ^ 3 * (1 - x) ^ 2 * (80 * (1 - y) ^ 4 + 160 * (y - 0) * (1 - y) ^ 3 + 5280 * (y - 0) ^ 2 * (1 - y) ^ 2 + 480 * (y - 0) ^ 3 * (1 - y) + 80 * (y - 0) ^ 4) +
        (x - (1 / 2)) ^ 4 * (1 - x) * (40 * (1 - y) ^ 4 + 80 * (y - 0) * (1 - y) ^ 3 + 2640 * (y - 0) ^ 2 * (1 - y) ^ 2 + 240 * (y - 0) ^ 3 * (1 - y) + 40 * (y - 0) ^ 4) +
        (x - (1 / 2)) ^ 5 * (8 * (1 - y) ^ 4 + 16 * (y - 0) * (1 - y) ^ 3 + 528 * (y - 0) ^ 2 * (1 - y) ^ 2 + 48 * (y - 0) ^ 3 * (1 - y) + 8 * (y - 0) ^ 4)) / 1 by ring]
  positivity


theorem stdCert33hi (x y : ℝ) (hxl : (1 / 2) ≤ x) (hxu : x ≤ 1) (hyl : 0 ≤ y) (hyu : y ≤ 1) :
    (eps0 : ℝ) < -(GroupGrad.gy (1 / 2) 1 1 0 0 Dir.up Dir.up Dir.right Dir.up x y) := by
  apply sub_pos.mp
  rw [show -(GroupGrad.gy (1 / 2) 1 1 0 0 Dir.up Dir.up Dir.right Dir.up x y) - (eps0 : ℝ) = -90 * x ^ 5 * y ^ 4 + 174 * x ^ 5 * y ^ 3 - 81 * x ^ 5 * y ^ 2 + (465 / 2) * x ^ 4 * y ^ 4 - 450 * x ^ 4 * y ^ 3 + 210 * x ^ 4 * y ^ 2 - 165 * x ^ 3 * y ^ 4 + 320 * x ^ 3 * y ^ 3 - 150 * x ^ 3 * y ^ 2 + 15 * x * y ^ 4 - 30 * x * y ^ 3 + 15 * x * y ^ 2 + (45 / 2) * y ^ 4 - 45 * y ^ 3 + (45 / 2) * y ^ 2 - (1 / 2) * y + (4999999999 / 10000000000) by
    norm_num [GroupGrad.gy, GroupGrad.slope, GroupGrad.mix, GroupGrad.h,
      GroupGrad.w0, GroupGrad.w1, dirGrad, eps0, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring]
  exact stdCert33hiPoly x y hxl hxu hyl hyu

private theorem stdCert41loPoly (x y : ℝ) (hxl : 0 ≤ x) (hxu : x ≤ (1 / 2)) (hyl : 0 ≤ y) (hyu : y ≤ (1 / 4)) :
    0 < -360 * x ^ 4 * y ^ 5 + (1815 / 2) * x ^ 4 * y ^ 4 - 615 * x ^ 4 * y ^ 3 + 15 * x ^ 4 * y + (45 / 2) * x ^ 4 + 714 * x ^ 3 * y ^ 5 - 1800 * x ^ 3 * y ^ 4 + 1220 * x ^ 3 * y ^ 3 - 30 * x ^ 3 * y - 43 * x ^ 3 - 351 * x ^ 2 * y ^ 5 + 885 * x ^ 2 * y ^ 4 - 600 * x ^ 2 * y ^ 3 + 15 * x ^ 2 * y + (39 / 2) * x ^ 2 + (1 / 2) * x - 3 * y ^ 5 + (15 / 2) * y ^ 4 - 5 * y ^ 3 + (4999999999 / 10000000000) := by
  have h0 : 0 ≤ (x - 0) := sub_nonneg.mpr hxl
  have h1 : 0 ≤ ((1 / 2) - x) := sub_nonneg.mpr hxu
  have h2 : 0 ≤ (y - 0) := sub_nonneg.mpr hyl
  have h3 : 0 ≤ ((1 / 4) - y) := sub_nonneg.mpr hyu
  rw [show -360 * x ^ 4 * y ^ 5 + (1815 / 2) * x ^ 4 * y ^ 4 - 615 * x ^ 4 * y ^ 3 + 15 * x ^ 4 * y + (45 / 2) * x ^ 4 + 714 * x ^ 3 * y ^ 5 - 1800 * x ^ 3 * y ^ 4 + 1220 * x ^ 3 * y ^ 3 - 30 * x ^ 3 * y - 43 * x ^ 3 - 351 * x ^ 2 * y ^ 5 + 885 * x ^ 2 * y ^ 4 - 600 * x ^ 2 * y ^ 3 + 15 * x ^ 2 * y + (39 / 2) * x ^ 2 + (1 / 2) * x - 3 * y ^ 5 + (15 / 2) * y ^ 4 - 5 * y ^ 3 + (4999999999 / 10000000000) = (2241210937 / 5000000000) + (
        ((1 / 2) - x) ^ 4 * (848 * ((1 / 4) - y) ^ 5 + 4240 * (y - 0) * ((1 / 4) - y) ^ 4 + 8480 * (y - 0) ^ 2 * ((1 / 4) - y) ^ 3 + 7200 * (y - 0) ^ 3 * ((1 / 4) - y) ^ 2 + 2160 * (y - 0) ^ 4 * ((1 / 4) - y)) +
        (x - 0) * ((1 / 2) - x) ^ 3 * (7488 * ((1 / 4) - y) ^ 5 + 37440 * (y - 0) * ((1 / 4) - y) ^ 4 + 74880 * (y - 0) ^ 2 * ((1 / 4) - y) ^ 3 + 69760 * (y - 0) ^ 3 * ((1 / 4) - y) ^ 2 + 29120 * (y - 0) ^ 4 * ((1 / 4) - y) + 4096 * (y - 0) ^ 5) +
        (x - 0) ^ 2 * ((1 / 2) - x) ^ 2 * (97248 * ((1 / 4) - y) ^ 5 + 501600 * (y - 0) * ((1 / 4) - y) ^ 4 + 1033920 * (y - 0) ^ 2 * ((1 / 4) - y) ^ 3 + 1018560 * (y - 0) ^ 3 * ((1 / 4) - y) ^ 2 + 472560 * (y - 0) ^ 4 * ((1 / 4) - y) + 81876 * (y - 0) ^ 5) +
        (x - 0) ^ 3 * ((1 / 2) - x) * (87360 * ((1 / 4) - y) ^ 5 + 452160 * (y - 0) * ((1 / 4) - y) ^ 4 + 935040 * (y - 0) ^ 2 * ((1 / 4) - y) ^ 3 + 922880 * (y - 0) ^ 3 * ((1 / 4) - y) ^ 2 + 428320 * (y - 0) ^ 4 * ((1 / 4) - y) + 74108 * (y - 0) ^ 5) +
        (x - 0) ^ 4 * (19792 * ((1 / 4) - y) ^ 5 + 102800 * (y - 0) * ((1 / 4) - y) ^ 4 + 213280 * (y - 0) ^ 2 * ((1 / 4) - y) ^ 3 + 210480 * (y - 0) ^ 3 * ((1 / 4) - y) ^ 2 + 97230 * (y - 0) ^ 4 * ((1 / 4) - y) + 16638 * (y - 0) ^ 5)) / 1 by ring]
  positivity


theorem stdCert41lo (x y : ℝ) (hxl : 0 ≤ x) (hxu : x ≤ (1 / 2)) (hyl : 0 ≤ y) (hyu : y ≤ (1 / 4)) :
    (eps0 : ℝ) < -(GroupGrad.gx (-1 / 2) 1 0 (-1) 0 Dir.right Dir.up Dir.up Dir.up x y) := by
  apply sub_pos.mp
  rw [show -(GroupGrad.gx (-1 / 2) 1 0 (-1) 0 Dir.right Dir.up Dir.up Dir.up x y) - (eps0 : ℝ) = -360 * x ^ 4 * y ^ 5 + (1815 / 2) * x ^ 4 * y ^ 4 - 615 * x ^ 4 * y ^ 3 + 15 * x ^ 4 * y + (45 / 2) * x ^ 4 + 714 * x ^ 3 * y ^ 5 - 1800 * x ^ 3 * y ^ 4 + 1220 * x ^ 3 * y ^ 3 - 30 * x ^ 3 * y - 43 * x ^ 3 - 351 * x ^ 2 * y ^ 5 + 885 * x ^ 2 * y ^ 4 - 600 * x ^ 2 * y ^ 3 + 15 * x ^ 2 * y + (39 / 2) * x ^ 2 + (1 / 2) * x - 3 * y ^ 5 + (15 / 2) * y ^ 4 - 5 * y ^ 3 + (4999999999 / 10000000000) by
    norm_num [GroupGrad.gx, GroupGrad.slope, GroupGrad.mix, GroupGrad.h,
      GroupGrad.w0, GroupGrad.w1, dirGrad, eps0, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring]
  exact stdCert41loPoly x y hxl hxu hyl hyu

private theorem stdCert41hiPoly (x y : ℝ) (hxl : 0 ≤ x) (hxu : x ≤ (1 / 2)) (hyl : 0 ≤ y) (hyu : y ≤ (1 / 4)) :
    0 < -360 * x ^ 4 * y ^ 5 + (1815 / 2) * x ^ 4 * y ^ 4 - 615 * x ^ 4 * y ^ 3 + 15 * x ^ 4 * y + (45 / 2) * x ^ 4 + 714 * x ^ 3 * y ^ 5 - 1800 * x ^ 3 * y ^ 4 + 1220 * x ^ 3 * y ^ 3 - 30 * x ^ 3 * y - 45 * x ^ 3 - 351 * x ^ 2 * y ^ 5 + 885 * x ^ 2 * y ^ 4 - 600 * x ^ 2 * y ^ 3 + 15 * x ^ 2 * y + (45 / 2) * x ^ 2 - (1 / 2) * x - 3 * y ^ 5 + (15 / 2) * y ^ 4 - 5 * y ^ 3 + (4999999999 / 10000000000) := by
  have h0 : 0 ≤ (x - 0) := sub_nonneg.mpr hxl
  have h1 : 0 ≤ ((1 / 2) - x) := sub_nonneg.mpr hxu
  have h2 : 0 ≤ (y - 0) := sub_nonneg.mpr hyl
  have h3 : 0 ≤ ((1 / 4) - y) := sub_nonneg.mpr hyu
  rw [show -360 * x ^ 4 * y ^ 5 + (1815 / 2) * x ^ 4 * y ^ 4 - 615 * x ^ 4 * y ^ 3 + 15 * x ^ 4 * y + (45 / 2) * x ^ 4 + 714 * x ^ 3 * y ^ 5 - 1800 * x ^ 3 * y ^ 4 + 1220 * x ^ 3 * y ^ 3 - 30 * x ^ 3 * y - 45 * x ^ 3 - 351 * x ^ 2 * y ^ 5 + 885 * x ^ 2 * y ^ 4 - 600 * x ^ 2 * y ^ 3 + 15 * x ^ 2 * y + (45 / 2) * x ^ 2 - (1 / 2) * x - 3 * y ^ 5 + (15 / 2) * y ^ 4 - 5 * y ^ 3 + (4999999999 / 10000000000) = (1928710937 / 5000000000) + (
        ((1 / 2) - x) ^ 4 * (1872 * ((1 / 4) - y) ^ 5 + 9360 * (y - 0) * ((1 / 4) - y) ^ 4 + 18720 * (y - 0) ^ 2 * ((1 / 4) - y) ^ 3 + 17440 * (y - 0) ^ 3 * ((1 / 4) - y) ^ 2 + 7280 * (y - 0) ^ 4 * ((1 / 4) - y) + 1024 * (y - 0) ^ 5) +
        (x - 0) * ((1 / 2) - x) ^ 3 * (3392 * ((1 / 4) - y) ^ 5 + 16960 * (y - 0) * ((1 / 4) - y) ^ 4 + 33920 * (y - 0) ^ 2 * ((1 / 4) - y) ^ 3 + 28800 * (y - 0) ^ 3 * ((1 / 4) - y) ^ 2 + 8640 * (y - 0) ^ 4 * ((1 / 4) - y)) +
        (x - 0) ^ 2 * ((1 / 2) - x) ^ 2 * (91104 * ((1 / 4) - y) ^ 5 + 470880 * (y - 0) * ((1 / 4) - y) ^ 4 + 972480 * (y - 0) ^ 2 * ((1 / 4) - y) ^ 3 + 957120 * (y - 0) ^ 3 * ((1 / 4) - y) ^ 2 + 441840 * (y - 0) ^ 4 * ((1 / 4) - y) + 75732 * (y - 0) ^ 5) +
        (x - 0) ^ 3 * ((1 / 2) - x) * (87360 * ((1 / 4) - y) ^ 5 + 452160 * (y - 0) * ((1 / 4) - y) ^ 4 + 935040 * (y - 0) ^ 2 * ((1 / 4) - y) ^ 3 + 922880 * (y - 0) ^ 3 * ((1 / 4) - y) ^ 2 + 428320 * (y - 0) ^ 4 * ((1 / 4) - y) + 74108 * (y - 0) ^ 5) +
        (x - 0) ^ 4 * (20816 * ((1 / 4) - y) ^ 5 + 107920 * (y - 0) * ((1 / 4) - y) ^ 4 + 223520 * (y - 0) ^ 2 * ((1 / 4) - y) ^ 3 + 220720 * (y - 0) ^ 3 * ((1 / 4) - y) ^ 2 + 102350 * (y - 0) ^ 4 * ((1 / 4) - y) + 17662 * (y - 0) ^ 5)) / 1 by ring]
  positivity


theorem stdCert41hi (x y : ℝ) (hxl : 0 ≤ x) (hxu : x ≤ (1 / 2)) (hyl : 0 ≤ y) (hyu : y ≤ (1 / 4)) :
    (eps0 : ℝ) < -(GroupGrad.gx (1 / 2) 1 0 (-1) 0 Dir.right Dir.up Dir.up Dir.up x y) := by
  apply sub_pos.mp
  rw [show -(GroupGrad.gx (1 / 2) 1 0 (-1) 0 Dir.right Dir.up Dir.up Dir.up x y) - (eps0 : ℝ) = -360 * x ^ 4 * y ^ 5 + (1815 / 2) * x ^ 4 * y ^ 4 - 615 * x ^ 4 * y ^ 3 + 15 * x ^ 4 * y + (45 / 2) * x ^ 4 + 714 * x ^ 3 * y ^ 5 - 1800 * x ^ 3 * y ^ 4 + 1220 * x ^ 3 * y ^ 3 - 30 * x ^ 3 * y - 45 * x ^ 3 - 351 * x ^ 2 * y ^ 5 + 885 * x ^ 2 * y ^ 4 - 600 * x ^ 2 * y ^ 3 + 15 * x ^ 2 * y + (45 / 2) * x ^ 2 - (1 / 2) * x - 3 * y ^ 5 + (15 / 2) * y ^ 4 - 5 * y ^ 3 + (4999999999 / 10000000000) by
    norm_num [GroupGrad.gx, GroupGrad.slope, GroupGrad.mix, GroupGrad.h,
      GroupGrad.w0, GroupGrad.w1, dirGrad, eps0, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring]
  exact stdCert41hiPoly x y hxl hxu hyl hyu

private theorem stdCert42loPoly (x y : ℝ) (hxl : 0 ≤ x) (hxu : x ≤ (1 / 2)) (hyl : (1 / 4) ≤ y) (hyu : y ≤ 1) :
    0 < 6 * x ^ 5 * y ^ 3 - 9 * x ^ 5 * y ^ 2 + 3 * x ^ 5 - (15 / 2) * x ^ 4 * y ^ 4 + 15 * x ^ 4 * y ^ 2 - (15 / 2) * x ^ 4 + 15 * x ^ 3 * y ^ 4 - 20 * x ^ 3 * y ^ 3 + 5 * x ^ 3 - 15 * x * y ^ 4 + 30 * x * y ^ 3 - 15 * x * y ^ 2 + (45 / 2) * y ^ 4 - 45 * y ^ 3 + (45 / 2) * y ^ 2 + (1 / 2) * y - (1 / 10000000000) := by
  have h0 : 0 ≤ (x - 0) := sub_nonneg.mpr hxl
  have h1 : 0 ≤ ((1 / 2) - x) := sub_nonneg.mpr hxu
  have h2 : 0 ≤ (y - (1 / 4)) := sub_nonneg.mpr hyl
  have h3 : 0 ≤ (1 - y) := sub_nonneg.mpr hyu
  rw [show 6 * x ^ 5 * y ^ 3 - 9 * x ^ 5 * y ^ 2 + 3 * x ^ 5 - (15 / 2) * x ^ 4 * y ^ 4 + 15 * x ^ 4 * y ^ 2 - (15 / 2) * x ^ 4 + 15 * x ^ 3 * y ^ 4 - 20 * x ^ 3 * y ^ 3 + 5 * x ^ 3 - 15 * x * y ^ 4 + 30 * x * y ^ 3 - 15 * x * y ^ 2 + (45 / 2) * y ^ 4 - 45 * y ^ 3 + (45 / 2) * y ^ 2 + (1 / 2) * y - (1 / 10000000000) = (4062499999 / 10000000000) + (
        ((1 / 2) - x) ^ 5 * (1392 * (1 - y) ^ 4 + 15232 * (y - (1 / 4)) * (1 - y) ^ 3 + 33024 * (y - (1 / 4)) ^ 2 * (1 - y) ^ 2 + 256 * (y - (1 / 4)) ^ 4) +
        (x - 0) * ((1 / 2) - x) ^ 4 * (6240 * (1 - y) ^ 4 + 70400 * (y - (1 / 4)) * (1 - y) ^ 3 + 153600 * (y - (1 / 4)) ^ 2 * (1 - y) ^ 2 + 1280 * (y - (1 / 4)) ^ 4) +
        (x - 0) ^ 2 * ((1 / 2) - x) ^ 3 * (11040 * (1 - y) ^ 4 + 129280 * (y - (1 / 4)) * (1 - y) ^ 3 + 284160 * (y - (1 / 4)) ^ 2 * (1 - y) ^ 2 + 2560 * (y - (1 / 4)) ^ 4) +
        (x - 0) ^ 3 * ((1 / 2) - x) ^ 2 * (11220 * (1 - y) ^ 4 + 123520 * (y - (1 / 4)) * (1 - y) ^ 3 + 266880 * (y - (1 / 4)) ^ 2 * (1 - y) ^ 2 + 2560 * (y - (1 / 4)) ^ 4) +
        (x - 0) ^ 4 * ((1 / 2) - x) * (6195 * (1 - y) ^ 4 + 61040 * (y - (1 / 4)) * (1 - y) ^ 3 + 127680 * (y - (1 / 4)) ^ 2 * (1 - y) ^ 2 + 1280 * (y - (1 / 4)) ^ 4) +
        (x - 0) ^ 5 * (1383 * (1 - y) ^ 4 + 12280 * (y - (1 / 4)) * (1 - y) ^ 3 + 24816 * (y - (1 / 4)) ^ 2 * (1 - y) ^ 2 + 256 * (y - (1 / 4)) ^ 4)) / 27 by ring]
  positivity


theorem stdCert42lo (x y : ℝ) (hxl : 0 ≤ x) (hxu : x ≤ (1 / 2)) (hyl : (1 / 4) ≤ y) (hyu : y ≤ 1) :
    (eps0 : ℝ) < -(GroupGrad.gy (-1 / 2) 1 1 0 0 Dir.right Dir.up Dir.up Dir.up x y) := by
  apply sub_pos.mp
  rw [show -(GroupGrad.gy (-1 / 2) 1 1 0 0 Dir.right Dir.up Dir.up Dir.up x y) - (eps0 : ℝ) = 6 * x ^ 5 * y ^ 3 - 9 * x ^ 5 * y ^ 2 + 3 * x ^ 5 - (15 / 2) * x ^ 4 * y ^ 4 + 15 * x ^ 4 * y ^ 2 - (15 / 2) * x ^ 4 + 15 * x ^ 3 * y ^ 4 - 20 * x ^ 3 * y ^ 3 + 5 * x ^ 3 - 15 * x * y ^ 4 + 30 * x * y ^ 3 - 15 * x * y ^ 2 + (45 / 2) * y ^ 4 - 45 * y ^ 3 + (45 / 2) * y ^ 2 + (1 / 2) * y - (1 / 10000000000) by
    norm_num [GroupGrad.gy, GroupGrad.slope, GroupGrad.mix, GroupGrad.h,
      GroupGrad.w0, GroupGrad.w1, dirGrad, eps0, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring]
  exact stdCert42loPoly x y hxl hxu hyl hyu

private theorem stdCert42hiPoly (x y : ℝ) (hxl : 0 ≤ x) (hxu : x ≤ (1 / 2)) (hyl : (1 / 4) ≤ y) (hyu : y ≤ 1) :
    0 < 6 * x ^ 5 * y ^ 3 - 9 * x ^ 5 * y ^ 2 + 3 * x ^ 5 - (15 / 2) * x ^ 4 * y ^ 4 + 15 * x ^ 4 * y ^ 2 - (15 / 2) * x ^ 4 + 15 * x ^ 3 * y ^ 4 - 20 * x ^ 3 * y ^ 3 + 5 * x ^ 3 - 15 * x * y ^ 4 + 30 * x * y ^ 3 - 15 * x * y ^ 2 + (45 / 2) * y ^ 4 - 47 * y ^ 3 + (51 / 2) * y ^ 2 - (1 / 2) * y - (1 / 10000000000) := by
  have h0 : 0 ≤ (x - 0) := sub_nonneg.mpr hxl
  have h1 : 0 ≤ ((1 / 2) - x) := sub_nonneg.mpr hxu
  have h2 : 0 ≤ (y - (1 / 4)) := sub_nonneg.mpr hyl
  have h3 : 0 ≤ (1 - y) := sub_nonneg.mpr hyu
  rw [show 6 * x ^ 5 * y ^ 3 - 9 * x ^ 5 * y ^ 2 + 3 * x ^ 5 - (15 / 2) * x ^ 4 * y ^ 4 + 15 * x ^ 4 * y ^ 2 - (15 / 2) * x ^ 4 + 15 * x ^ 3 * y ^ 4 - 20 * x ^ 3 * y ^ 3 + 5 * x ^ 3 - 15 * x * y ^ 4 + 30 * x * y ^ 3 - 15 * x * y ^ 2 + (45 / 2) * y ^ 4 - 47 * y ^ 3 + (51 / 2) * y ^ 2 - (1 / 2) * y - (1 / 10000000000) = (4999999999 / 10000000000) + (
        ((1 / 2) - x) ^ 5 * (880 * (1 - y) ^ 4 + 13440 * (y - (1 / 4)) * (1 - y) ^ 3 + 33024 * (y - (1 / 4)) ^ 2 * (1 - y) ^ 2 + 1024 * (y - (1 / 4)) ^ 3 * (1 - y)) +
        (x - 0) * ((1 / 2) - x) ^ 4 * (3680 * (1 - y) ^ 4 + 61440 * (y - (1 / 4)) * (1 - y) ^ 3 + 153600 * (y - (1 / 4)) ^ 2 * (1 - y) ^ 2 + 5120 * (y - (1 / 4)) ^ 3 * (1 - y)) +
        (x - 0) ^ 2 * ((1 / 2) - x) ^ 3 * (5920 * (1 - y) ^ 4 + 111360 * (y - (1 / 4)) * (1 - y) ^ 3 + 284160 * (y - (1 / 4)) ^ 2 * (1 - y) ^ 2 + 10240 * (y - (1 / 4)) ^ 3 * (1 - y)) +
        (x - 0) ^ 3 * ((1 / 2) - x) ^ 2 * (6100 * (1 - y) ^ 4 + 105600 * (y - (1 / 4)) * (1 - y) ^ 3 + 266880 * (y - (1 / 4)) ^ 2 * (1 - y) ^ 2 + 10240 * (y - (1 / 4)) ^ 3 * (1 - y)) +
        (x - 0) ^ 4 * ((1 / 2) - x) * (3635 * (1 - y) ^ 4 + 52080 * (y - (1 / 4)) * (1 - y) ^ 3 + 127680 * (y - (1 / 4)) ^ 2 * (1 - y) ^ 2 + 5120 * (y - (1 / 4)) ^ 3 * (1 - y)) +
        (x - 0) ^ 5 * (871 * (1 - y) ^ 4 + 10488 * (y - (1 / 4)) * (1 - y) ^ 3 + 24816 * (y - (1 / 4)) ^ 2 * (1 - y) ^ 2 + 1024 * (y - (1 / 4)) ^ 3 * (1 - y))) / 27 by ring]
  positivity


theorem stdCert42hi (x y : ℝ) (hxl : 0 ≤ x) (hxu : x ≤ (1 / 2)) (hyl : (1 / 4) ≤ y) (hyu : y ≤ 1) :
    (eps0 : ℝ) < -(GroupGrad.gy (1 / 2) 1 1 0 0 Dir.right Dir.up Dir.up Dir.up x y) := by
  apply sub_pos.mp
  rw [show -(GroupGrad.gy (1 / 2) 1 1 0 0 Dir.right Dir.up Dir.up Dir.up x y) - (eps0 : ℝ) = 6 * x ^ 5 * y ^ 3 - 9 * x ^ 5 * y ^ 2 + 3 * x ^ 5 - (15 / 2) * x ^ 4 * y ^ 4 + 15 * x ^ 4 * y ^ 2 - (15 / 2) * x ^ 4 + 15 * x ^ 3 * y ^ 4 - 20 * x ^ 3 * y ^ 3 + 5 * x ^ 3 - 15 * x * y ^ 4 + 30 * x * y ^ 3 - 15 * x * y ^ 2 + (45 / 2) * y ^ 4 - 47 * y ^ 3 + (51 / 2) * y ^ 2 - (1 / 2) * y - (1 / 10000000000) by
    norm_num [GroupGrad.gy, GroupGrad.slope, GroupGrad.mix, GroupGrad.h,
      GroupGrad.w0, GroupGrad.w1, dirGrad, eps0, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring]
  exact stdCert42hiPoly x y hxl hxu hyl hyu

private theorem stdCert43loPoly (x y : ℝ) (hxl : (1 / 2) ≤ x) (hxu : x ≤ 1) (hyl : 0 ≤ y) (hyu : y ≤ 1) :
    0 < 6 * x ^ 5 * y ^ 3 - 9 * x ^ 5 * y ^ 2 + 3 * x ^ 5 - (15 / 2) * x ^ 4 * y ^ 4 + 15 * x ^ 4 * y ^ 2 - (15 / 2) * x ^ 4 + 15 * x ^ 3 * y ^ 4 - 20 * x ^ 3 * y ^ 3 + 5 * x ^ 3 - 15 * x * y ^ 4 + 30 * x * y ^ 3 - 15 * x * y ^ 2 + (45 / 2) * y ^ 4 - 45 * y ^ 3 + (45 / 2) * y ^ 2 + (1 / 2) * y - (1 / 10000000000) := by
  have h0 : 0 ≤ (x - (1 / 2)) := sub_nonneg.mpr hxl
  have h1 : 0 ≤ (1 - x) := sub_nonneg.mpr hxu
  have h2 : 0 ≤ (y - 0) := sub_nonneg.mpr hyl
  have h3 : 0 ≤ (1 - y) := sub_nonneg.mpr hyu
  rw [show 6 * x ^ 5 * y ^ 3 - 9 * x ^ 5 * y ^ 2 + 3 * x ^ 5 - (15 / 2) * x ^ 4 * y ^ 4 + 15 * x ^ 4 * y ^ 2 - (15 / 2) * x ^ 4 + 15 * x ^ 3 * y ^ 4 - 20 * x ^ 3 * y ^ 3 + 5 * x ^ 3 - 15 * x * y ^ 4 + 30 * x * y ^ 3 - 15 * x * y ^ 2 + (45 / 2) * y ^ 4 - 45 * y ^ 3 + (45 / 2) * y ^ 2 + (1 / 2) * y - (1 / 10000000000) = (2499999999 / 10000000000) + (
        (1 - x) ^ 5 * (16 * (y - 0) * (1 - y) ^ 3 + 549 * (y - 0) ^ 2 * (1 - y) ^ 2 + 16 * (y - 0) ^ 3 * (1 - y) + 8 * (y - 0) ^ 4) +
        (x - (1 / 2)) * (1 - x) ^ 4 * (15 * (1 - y) ^ 4 + 140 * (y - 0) * (1 - y) ^ 3 + 2670 * (y - 0) ^ 2 * (1 - y) ^ 2 + 80 * (y - 0) ^ 3 * (1 - y) + 40 * (y - 0) ^ 4) +
        (x - (1 / 2)) ^ 2 * (1 - x) ^ 3 * (60 * (1 - y) ^ 4 + 400 * (y - 0) * (1 - y) ^ 3 + 5280 * (y - 0) ^ 2 * (1 - y) ^ 2 + 160 * (y - 0) ^ 3 * (1 - y) + 80 * (y - 0) ^ 4) +
        (x - (1 / 2)) ^ 3 * (1 - x) ^ 2 * (80 * (1 - y) ^ 4 + 480 * (y - 0) * (1 - y) ^ 3 + 5280 * (y - 0) ^ 2 * (1 - y) ^ 2 + 160 * (y - 0) ^ 3 * (1 - y) + 80 * (y - 0) ^ 4) +
        (x - (1 / 2)) ^ 4 * (1 - x) * (40 * (1 - y) ^ 4 + 240 * (y - 0) * (1 - y) ^ 3 + 2640 * (y - 0) ^ 2 * (1 - y) ^ 2 + 80 * (y - 0) ^ 3 * (1 - y) + 40 * (y - 0) ^ 4) +
        (x - (1 / 2)) ^ 5 * (8 * (1 - y) ^ 4 + 48 * (y - 0) * (1 - y) ^ 3 + 528 * (y - 0) ^ 2 * (1 - y) ^ 2 + 16 * (y - 0) ^ 3 * (1 - y) + 8 * (y - 0) ^ 4)) / 1 by ring]
  positivity


theorem stdCert43lo (x y : ℝ) (hxl : (1 / 2) ≤ x) (hxu : x ≤ 1) (hyl : 0 ≤ y) (hyu : y ≤ 1) :
    (eps0 : ℝ) < -(GroupGrad.gy (-1 / 2) 1 1 0 0 Dir.right Dir.up Dir.up Dir.up x y) := by
  apply sub_pos.mp
  rw [show -(GroupGrad.gy (-1 / 2) 1 1 0 0 Dir.right Dir.up Dir.up Dir.up x y) - (eps0 : ℝ) = 6 * x ^ 5 * y ^ 3 - 9 * x ^ 5 * y ^ 2 + 3 * x ^ 5 - (15 / 2) * x ^ 4 * y ^ 4 + 15 * x ^ 4 * y ^ 2 - (15 / 2) * x ^ 4 + 15 * x ^ 3 * y ^ 4 - 20 * x ^ 3 * y ^ 3 + 5 * x ^ 3 - 15 * x * y ^ 4 + 30 * x * y ^ 3 - 15 * x * y ^ 2 + (45 / 2) * y ^ 4 - 45 * y ^ 3 + (45 / 2) * y ^ 2 + (1 / 2) * y - (1 / 10000000000) by
    norm_num [GroupGrad.gy, GroupGrad.slope, GroupGrad.mix, GroupGrad.h,
      GroupGrad.w0, GroupGrad.w1, dirGrad, eps0, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring]
  exact stdCert43loPoly x y hxl hxu hyl hyu

private theorem stdCert43hiPoly (x y : ℝ) (hxl : (1 / 2) ≤ x) (hxu : x ≤ 1) (hyl : 0 ≤ y) (hyu : y ≤ 1) :
    0 < 6 * x ^ 5 * y ^ 3 - 9 * x ^ 5 * y ^ 2 + 3 * x ^ 5 - (15 / 2) * x ^ 4 * y ^ 4 + 15 * x ^ 4 * y ^ 2 - (15 / 2) * x ^ 4 + 15 * x ^ 3 * y ^ 4 - 20 * x ^ 3 * y ^ 3 + 5 * x ^ 3 - 15 * x * y ^ 4 + 30 * x * y ^ 3 - 15 * x * y ^ 2 + (45 / 2) * y ^ 4 - 47 * y ^ 3 + (51 / 2) * y ^ 2 - (1 / 2) * y - (1 / 10000000000) := by
  have h0 : 0 ≤ (x - (1 / 2)) := sub_nonneg.mpr hxl
  have h1 : 0 ≤ (1 - x) := sub_nonneg.mpr hxu
  have h2 : 0 ≤ (y - 0) := sub_nonneg.mpr hyl
  have h3 : 0 ≤ (1 - y) := sub_nonneg.mpr hyu
  rw [show 6 * x ^ 5 * y ^ 3 - 9 * x ^ 5 * y ^ 2 + 3 * x ^ 5 - (15 / 2) * x ^ 4 * y ^ 4 + 15 * x ^ 4 * y ^ 2 - (15 / 2) * x ^ 4 + 15 * x ^ 3 * y ^ 4 - 20 * x ^ 3 * y ^ 3 + 5 * x ^ 3 - 15 * x * y ^ 4 + 30 * x * y ^ 3 - 15 * x * y ^ 2 + (45 / 2) * y ^ 4 - 47 * y ^ 3 + (51 / 2) * y ^ 2 - (1 / 2) * y - (1 / 10000000000) = (1249999999 / 10000000000) + (
        (1 - x) ^ 5 * (4 * (1 - y) ^ 4 + 573 * (y - 0) ^ 2 * (1 - y) ^ 2 + 64 * (y - 0) ^ 3 * (1 - y) + 12 * (y - 0) ^ 4) +
        (x - (1 / 2)) * (1 - x) ^ 4 * (35 * (1 - y) ^ 4 + 60 * (y - 0) * (1 - y) ^ 3 + 2790 * (y - 0) ^ 2 * (1 - y) ^ 2 + 320 * (y - 0) ^ 3 * (1 - y) + 60 * (y - 0) ^ 4) +
        (x - (1 / 2)) ^ 2 * (1 - x) ^ 3 * (100 * (1 - y) ^ 4 + 240 * (y - 0) * (1 - y) ^ 3 + 5520 * (y - 0) ^ 2 * (1 - y) ^ 2 + 640 * (y - 0) ^ 3 * (1 - y) + 120 * (y - 0) ^ 4) +
        (x - (1 / 2)) ^ 3 * (1 - x) ^ 2 * (120 * (1 - y) ^ 4 + 320 * (y - 0) * (1 - y) ^ 3 + 5520 * (y - 0) ^ 2 * (1 - y) ^ 2 + 640 * (y - 0) ^ 3 * (1 - y) + 120 * (y - 0) ^ 4) +
        (x - (1 / 2)) ^ 4 * (1 - x) * (60 * (1 - y) ^ 4 + 160 * (y - 0) * (1 - y) ^ 3 + 2760 * (y - 0) ^ 2 * (1 - y) ^ 2 + 320 * (y - 0) ^ 3 * (1 - y) + 60 * (y - 0) ^ 4) +
        (x - (1 / 2)) ^ 5 * (12 * (1 - y) ^ 4 + 32 * (y - 0) * (1 - y) ^ 3 + 552 * (y - 0) ^ 2 * (1 - y) ^ 2 + 64 * (y - 0) ^ 3 * (1 - y) + 12 * (y - 0) ^ 4)) / 1 by ring]
  positivity


theorem stdCert43hi (x y : ℝ) (hxl : (1 / 2) ≤ x) (hxu : x ≤ 1) (hyl : 0 ≤ y) (hyu : y ≤ 1) :
    (eps0 : ℝ) < -(GroupGrad.gy (1 / 2) 1 1 0 0 Dir.right Dir.up Dir.up Dir.up x y) := by
  apply sub_pos.mp
  rw [show -(GroupGrad.gy (1 / 2) 1 1 0 0 Dir.right Dir.up Dir.up Dir.up x y) - (eps0 : ℝ) = 6 * x ^ 5 * y ^ 3 - 9 * x ^ 5 * y ^ 2 + 3 * x ^ 5 - (15 / 2) * x ^ 4 * y ^ 4 + 15 * x ^ 4 * y ^ 2 - (15 / 2) * x ^ 4 + 15 * x ^ 3 * y ^ 4 - 20 * x ^ 3 * y ^ 3 + 5 * x ^ 3 - 15 * x * y ^ 4 + 30 * x * y ^ 3 - 15 * x * y ^ 2 + (45 / 2) * y ^ 4 - 47 * y ^ 3 + (51 / 2) * y ^ 2 - (1 / 2) * y - (1 / 10000000000) by
    norm_num [GroupGrad.gy, GroupGrad.slope, GroupGrad.mix, GroupGrad.h,
      GroupGrad.w0, GroupGrad.w1, dirGrad, eps0, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring]
  exact stdCert43hiPoly x y hxl hxu hyl hyu

end ConstrSOSP

open GroupGrad

namespace ConstrSOSP

private theorem std_h_nonneg (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1) : 0 ≤ h t := by
  have hu' : 0 ≤ 1 - t := sub_nonneg.mpr hu
  rw [show h t = 10*t^3*(1-t)^2 + 5*t^4*(1-t) + t^5 by unfold h; ring]
  positivity

private theorem std_mix_mono {t u v U V : ℝ} (ht : 0 ≤ t ∧ t ≤ 1)
    (hu : u ≤ U) (hv : v ≤ V) : mix t u v ≤ mix t U V := by
  have hw : 0 ≤ h t := std_h_nonneg t ht.1 ht.2
  have hw' : 0 ≤ 1 - h t := by
    rw [show 1 - h t = h (1-t) by unfold h; ring]
    exact std_h_nonneg _ (by linarith [ht.2]) (by linarith [ht.1])
  unfold mix
  exact add_le_add (mul_le_mul_of_nonneg_left hu hw') (mul_le_mul_of_nonneg_left hv hw)

private theorem std_slope_transfer {σ t u v g0 g1 e : ℝ} (hσ : -1/2 ≤ σ ∧ σ ≤ 1/2)
    (hΔ : u ≤ v) (lo : e < -slope (-1/2) t v g0 g1)
    (hi : e < -slope (1/2) t v g0 g1) : e < -slope σ t u g0 g1 := by
  have hm : slope σ t u g0 g1 ≤ slope σ t v g0 g1 := by
    unfold GroupGrad.slope
    gcongr
  apply lt_of_lt_of_le _ (neg_le_neg hm)
  let k := t*(1-t)*(1-2*t)
  have affine (s : ℝ) : slope s t v g0 g1 = slope 0 t v g0 g1 + s*k := by
    unfold GroupGrad.slope k
    ring
  rw [affine] at lo hi ⊢
  by_cases hk : 0 ≤ k
  · linarith only [hi, mul_le_mul_of_nonneg_right hσ.2 hk]
  · linarith only [lo, mul_le_mul_of_nonpos_right hσ.1 (le_of_not_ge hk)]

private theorem std_horizontal {σ a b c d l₀ l₁ x y : ℝ} {d₁ d₂ d₃ d₄ : Dir}
    (hσ : -1/2 ≤ σ ∧ σ ≤ 1/2) (hy : 0 ≤ y ∧ y ≤ 1)
    (h₀ : l₀ ≤ c-d) (h₁ : l₁ ≤ a-b)
    (lo : (eps0 : ℝ) < -gx (-1/2) l₀ 0 l₁ 0 d₁ d₂ d₃ d₄ x y)
    (hi : (eps0 : ℝ) < -gx (1/2) l₀ 0 l₁ 0 d₁ d₂ d₃ d₄ x y) :
    GradCrit (groupPoly σ c d a b d₁ d₂ d₃ d₄) eps0 x y := by
  rw [crit_iff]
  left
  apply lt_of_lt_of_le _ (neg_le_abs _)
  unfold gx at *
  apply std_slope_transfer hσ _ lo hi
  apply add_le_add_left
  apply add_le_add_left
  exact std_mix_mono hy (by linarith) (by linarith)

private theorem std_vertical {σ a b c d x y : ℝ} {d₁ d₂ d₃ d₄ : Dir}
    (hσ : -1/2 ≤ σ ∧ σ ≤ 1/2) (hx : 0 ≤ x ∧ x ≤ 1)
    (h₀ : 1 ≤ c-a) (h₁ : 1 ≤ d-b)
    (lo : (eps0 : ℝ) < -gy (-1/2) 1 1 0 0 d₁ d₂ d₃ d₄ x y)
    (hi : (eps0 : ℝ) < -gy (1/2) 1 1 0 0 d₁ d₂ d₃ d₄ x y) :
    GradCrit (groupPoly σ c d a b d₁ d₂ d₃ d₄) eps0 x y := by
  rw [crit_iff]
  right
  apply lt_of_lt_of_le _ (neg_le_abs _)
  unfold gy at *
  apply std_slope_transfer hσ _ lo hi
  apply add_le_add_left
  apply add_le_add_left
  exact std_mix_mono hx (by linarith) (by linarith)

end ConstrSOSP

open ConstrSOSP

theorem solution (σ : ℝ) (hσ : -1 / 2 ≤ σ ∧ σ ≤ 1 / 2) (a b c d : ℝ)
    (x y : ℝ) (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1) :
    (1 ≤ c - d → 1 ≤ a - b →
      GradCrit (groupPoly σ c d a b Dir.right Dir.right Dir.right Dir.right) (eps0 : ℝ) x y) ∧
    (-1 ≤ c - d → 1 ≤ a - b → 1 ≤ c - a → 1 ≤ d - b →
      GradCrit (groupPoly σ c d a b Dir.up Dir.up Dir.right Dir.right) (eps0 : ℝ) x y) ∧
    (-1 ≤ c - d → 1 ≤ a - b → 1 ≤ c - a → 1 ≤ d - b →
      GradCrit (groupPoly σ c d a b Dir.up Dir.up Dir.right Dir.up) (eps0 : ℝ) x y) ∧
    (1 ≤ c - d → -1 ≤ a - b → 1 ≤ c - a → 1 ≤ d - b →
      GradCrit (groupPoly σ c d a b Dir.right Dir.up Dir.up Dir.up) (eps0 : ℝ) x y) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h₀ h₁
    exact std_horizontal hσ hy h₀ h₁
      (stdCert11lo x y hx.1 hx.2 hy.1 hy.2) (stdCert11hi x y hx.1 hx.2 hy.1 hy.2)
  · intro h₀ h₁ k₀ k₁
    rcases le_total y (3/4) with hB | hT
    · exact std_vertical hσ hx k₀ k₁
        (stdCert21lo x y hx.1 hx.2 hy.1 hB) (stdCert21hi x y hx.1 hx.2 hy.1 hB)
    · exact std_horizontal hσ hy h₀ h₁
        (stdCert22lo x y hx.1 hx.2 hT hy.2) (stdCert22hi x y hx.1 hx.2 hT hy.2)
  · intro h₀ h₁ k₀ k₁
    rcases le_total x (1/2) with hL | hR
    · rcases le_total y (3/4) with hB | hT
      · exact std_vertical hσ hx k₀ k₁
          (stdCert31lo x y hx.1 hL hy.1 hB) (stdCert31hi x y hx.1 hL hy.1 hB)
      · exact std_horizontal hσ hy h₀ h₁
          (stdCert32lo x y hx.1 hL hT hy.2) (stdCert32hi x y hx.1 hL hT hy.2)
    · exact std_vertical hσ hx k₀ k₁
        (stdCert33lo x y hR hx.2 hy.1 hy.2) (stdCert33hi x y hR hx.2 hy.1 hy.2)
  · intro h₀ h₁ k₀ k₁
    rcases le_total x (1/2) with hL | hR
    · rcases le_total y (1/4) with hB | hT
      · exact std_horizontal hσ hy h₀ h₁
          (stdCert41lo x y hx.1 hL hy.1 hB) (stdCert41hi x y hx.1 hL hy.1 hB)
      · exact std_vertical hσ hx k₀ k₁
          (stdCert42lo x y hx.1 hL hT hy.2) (stdCert42hi x y hx.1 hL hT hy.2)
    · exact std_vertical hσ hx k₀ k₁
        (stdCert43lo x y hR hx.2 hy.1 hy.2) (stdCert43hi x y hR hx.2 hy.1 hy.2)
