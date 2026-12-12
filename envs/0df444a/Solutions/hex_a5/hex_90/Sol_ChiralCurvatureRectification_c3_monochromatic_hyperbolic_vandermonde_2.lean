-- Prove2me | solution 2 for ChiralCurvatureRectification.c3_monochromatic_hyperbolic_vandermonde
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:37:02.403247+00:00
-- url     : https://prove2.me/submissions/bbc562df-474c-4385-93b8-d7fc782b35fa

import Definitions.hex_ef.hex_57.Def_ChiralCurvatureRectification_8BF9FQ
import Theorems.hex_62.hex_3b.Thm_ChiralCurvatureRectification_poly_cube_expand
import Theorems.hex_1b.hex_fd.Thm_ChiralCurvatureRectification_poly_cube_two
import Theorems.hex_7e.hex_c4.Thm_ChiralCurvatureRectification_poly_hid3

open ChiralCurvatureRectification ChiralCurvatureRectification.ZOmega ZOmega

theorem solution (u v : Int) (hu : u ≥ 1) (hv : v ≥ 1) :
    let X := v * (u * u - 1)
    let Y := u * (v * v - 1)
    let W := u * u * v * v - 1
    W ≥ X + Y ∧ X ≥ 0 ∧ Y ≥ 0 ∧
    (X * X + Y * Y + W * W) ^ 3 ≥ 54 * (X * X) * (Y * Y) * (W * W) := by
  intro X Y W
  have hX : X ≥ 0 := by
    have h1 : u * u - 1 = (u - 1) * (u + 1) := by grind
    have h2 : (u - 1) * (u + 1) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
    exact Int.mul_nonneg (by omega) (by rw [h1]; exact h2)
  have hY : Y ≥ 0 := by
    have h1 : v * v - 1 = (v - 1) * (v + 1) := by grind
    have h2 : (v - 1) * (v + 1) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
    exact Int.mul_nonneg (by omega) (by rw [h1]; exact h2)
  have hWge : W ≥ X + Y := by
    have hid : W - (X + Y) = (u - 1) * (v - 1) * (u * v - 1) := by
      dsimp only [X, Y, W]; grind
    have huv : u * v ≥ 1 := Int.mul_le_mul hu hv (by omega) (by omega)
    have hp1 : (u - 1) * (v - 1) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
    have hp2 : (u - 1) * (v - 1) * (u * v - 1) ≥ 0 := Int.mul_nonneg hp1 (by omega)
    omega
  refine ⟨hWge, hX, hY, ?_⟩
  let s := X + Y
  have hs0 : s ≥ 0 := by dsimp only [s]; omega
  have hW0 : W ≥ 0 := by omega
  -- Step 1: 2(X^2 + Y^2) >= s^2, so 2*(X^2 + Y^2 + W^2) >= s^2 + 2 W^2
  have hsq : ∀ t : Int, t * t ≥ 0 := fun t => by
    rcases Int.le_total 0 t with h | h
    · exact Int.mul_nonneg h h
    · have hn : 0 ≤ -t := by omega
      have := Int.mul_nonneg hn hn; grind
  have hstep1 : 2 * (X * X + Y * Y + W * W) ≥ s * s + 2 * (W * W) := by
    have : 2 * (X * X + Y * Y) - s * s = (X - Y) * (X - Y) := by dsimp only [s]; grind
    have := hsq (X - Y); omega
  -- Step 2: 16 X^2 Y^2 <= s^4
  have hstep2 : 16 * (X * X) * (Y * Y) ≤ s * s * s * s := by
    have h2xy : 4 * (X * Y) ≤ s * s := by
      have : s * s - 4 * (X * Y) = (X - Y) * (X - Y) := by dsimp only [s]; grind
      have := hsq (X - Y); omega
    have h4xy0 : 4 * (X * Y) ≥ 0 := by
      have := Int.mul_nonneg hX hY; omega
    have hm := Int.mul_le_mul h2xy h2xy h4xy0 (hsq s)
    grind
  -- Step 3: (s^2 + 2 W^2)^3 - 27 s^4 W^2 = (W^2 - s^2) * (8 W^4 + 19 s^2 W^2 + s^2 (W^2 - s^2)) >= 0
  have hW2_ge_s2 : W * W ≥ s * s := Int.mul_le_mul hWge hWge hs0 hW0
  have hstep3 : (s * s + 2 * (W * W)) ^ 3 ≥ 27 * (s * s * s * s) * (W * W) := by
    have hid3 := poly_hid3 s W
    have hW2 : W * W ≥ 0 := hsq W
    have hs2 : s * s ≥ 0 := hsq s
    have hW4 : (W * W) * (W * W) ≥ 0 := Int.mul_nonneg hW2 hW2
    have hs2W2 : (s * s) * (W * W) ≥ 0 := Int.mul_nonneg hs2 hW2
    have hdiff : W * W - s * s ≥ 0 := by omega
    have hrem : (s * s) * (W * W - s * s) ≥ 0 := Int.mul_nonneg hs2 hdiff
    have hfac : 8 * ((W * W) * (W * W)) + 19 * ((s * s) * (W * W)) +
        (s * s) * (W * W - s * s) ≥ 0 := by omega
    have hprod := Int.mul_nonneg hdiff hfac
    omega
  -- Combine: 8 * (X^2 + Y^2 + W^2)^3 = (2*(X^2+Y^2+W^2))^3 >= (s^2 + 2W^2)^3 >= 27 s^4 W^2 >= 432 X^2 Y^2 W^2
  have hA0 : s * s + 2 * (W * W) ≥ 0 := by
    have := hsq s; have := hsq W; omega
  have hB0 : 2 * (X * X + Y * Y + W * W) ≥ 0 := by omega
  have hcube2 : (2 * (X * X + Y * Y + W * W)) * (2 * (X * X + Y * Y + W * W)) ≥
      (s * s + 2 * (W * W)) * (s * s + 2 * (W * W)) :=
    Int.mul_le_mul hstep1 hstep1 hA0 hB0
  have hcube3 : (2 * (X * X + Y * Y + W * W)) ^ 3 ≥ (s * s + 2 * (W * W)) ^ 3 := by
    have hm := Int.mul_le_mul hcube2 hstep1 hA0 (hsq (2 * (X * X + Y * Y + W * W)))
    have e1 := poly_cube_expand (2 * (X * X + Y * Y + W * W))
    have e2 := poly_cube_expand (s * s + 2 * (W * W))
    omega
  have hstep2_W : 27 * (16 * (X * X) * (Y * Y)) * (W * W) ≤
      27 * (s * s * s * s) * (W * W) := by
    have hW2 : W * W ≥ 0 := hsq W
    have hm := Int.mul_le_mul_of_nonneg_right hstep2 hW2
    clear hstep1 hstep2 hstep3 hcube2 hcube3 hW2_ge_s2 hA0 hB0 hWge hX hY hs0 hW0 hsq
    grind
  have e8 := poly_cube_two (X * X + Y * Y + W * W)
  have e432 : 27 * (16 * (X * X) * (Y * Y)) * (W * W) = 8 * (54 * (X * X) * (Y * Y) * (W * W)) := by
    clear hstep1 hstep2 hstep3 hcube2 hcube3 hstep2_W hW2_ge_s2 hA0 hB0 hWge hX hY hs0 hW0 hsq e8
    grind
  omega
