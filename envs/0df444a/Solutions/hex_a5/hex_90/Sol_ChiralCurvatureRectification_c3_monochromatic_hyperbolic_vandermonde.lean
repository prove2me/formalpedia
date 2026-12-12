-- Prove2me | solution 1 for ChiralCurvatureRectification.c3_monochromatic_hyperbolic_vandermonde
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T10:34:07.447849+00:00
-- url     : https://prove2.me/submissions/2761b2c3-3d1f-4271-aa5d-51b91e9ce2bf

import Mathlib
import Definitions.hex_ef.hex_57.Def_ChiralCurvatureRectification_8BF9FQ

open ChiralCurvatureRectification ChiralCurvatureRectification.ZOmega ZOmega

theorem amgm_aux (X Y W : Int) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hW : X + Y ≤ W) :
    (X * X + Y * Y + W * W) ^ 3 ≥ 54 * (X * X) * (Y * Y) * (W * W) := by
  have hS : 0 ≤ W := by linarith
  have hm : 0 ≤ X * Y := mul_nonneg hX hY
  have hc : (X + Y) ^ 2 ≤ W ^ 2 := pow_le_pow_left₀ (by linarith) hW 2
  have p2 : 2 * (X * Y) ≤ X * X + Y * Y := by nlinarith [sq_nonneg (X - Y)]
  have c1 : X * X + Y * Y + 2 * (X * Y) ≤ W * W := by nlinarith
  have c4 : 4 * (X * Y) ≤ W * W := by linarith
  have h1 : (2 * (X * Y) + W * W) ^ 3 ≤ (X * X + Y * Y + W * W) ^ 3 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 3
  have h2 : 54 * (X * Y) ^ 2 * (W * W) ≤ (2 * (X * Y) + W * W) ^ 3 := by
    have e : (2 * (X * Y) + W * W) ^ 3 - 54 * (X * Y) ^ 2 * (W * W)
        = (W * W - 4 * (X * Y)) * ((W * W) ^ 2 + 10 * (X * Y) * (W * W) - 2 * (X * Y) ^ 2) := by ring
    have : 0 ≤ (W * W - 4 * (X * Y)) * ((W * W) ^ 2 + 10 * (X * Y) * (W * W) - 2 * (X * Y) ^ 2) := by
      apply mul_nonneg (by linarith)
      nlinarith [mul_nonneg hm (sub_nonneg.2 c4), sq_nonneg (X*Y), mul_nonneg hm hm]
    linarith
  have e2 : 54 * (X * X) * (Y * Y) * (W * W) = 54 * (X * Y) ^ 2 * (W * W) := by ring
  rw [e2]; linarith

theorem solution (u v : Int) (hu : u ≥ 1) (hv : v ≥ 1) :
    let X := v * (u * u - 1)
    let Y := u * (v * v - 1)
    let W := u * u * v * v - 1
    W ≥ X + Y ∧ X ≥ 0 ∧ Y ≥ 0 ∧
    (X * X + Y * Y + W * W) ^ 3 ≥ 54 * (X * X) * (Y * Y) * (W * W) := by
  intro X Y W
  have hu2 : u * u - 1 ≥ 0 := by nlinarith
  have hv2 : v * v - 1 ≥ 0 := by nlinarith
  have hX : X ≥ 0 := mul_nonneg (by linarith) hu2
  have hY : Y ≥ 0 := mul_nonneg (by linarith) hv2
  have hW : W ≥ X + Y := by
    simp only [W, X, Y]
    nlinarith [mul_nonneg (sub_nonneg.2 hu) (sub_nonneg.2 hv), mul_nonneg (mul_nonneg (sub_nonneg.2 hu) (sub_nonneg.2 hv)) (by linarith : (0:Int) ≤ u + v),
      mul_nonneg hu2 hv2, mul_nonneg (sub_nonneg.2 hu) hv2, mul_nonneg (sub_nonneg.2 hv) hu2]
  exact ⟨hW, hX, hY, amgm_aux X Y W hX hY hW⟩
