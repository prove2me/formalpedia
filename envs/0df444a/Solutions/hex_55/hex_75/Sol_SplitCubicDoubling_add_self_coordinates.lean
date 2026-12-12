-- Prove2me | solution 1 for SplitCubicDoubling.add_self_coordinates
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-12T16:24:55.811954+00:00
-- url     : https://prove2.me/submissions/2bd24464-8cff-434d-a2a9-598a6dba9937

import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Tactic

open WeierstrassCurve.Affine

private lemma doubling_square {F : Type*} [Field F] (a b c x y : F)
    (h : y ^ 2 = (x + a) * (x + b) * (x + c)) (hden : 2 * y ≠ 0) :
    ((3 * x ^ 2 + 2 * (a + b + c) * x + (a * b + a * c + b * c)) / (2 * y)) ^ 2 -
        (a + b + c) - x - x + a =
      (((x + a) ^ 2 - (b - a) * (c - a)) / (2 * y)) ^ 2 := by
  have htwo : (2 : F) ≠ 0 := (mul_ne_zero_iff.mp hden).1
  have hy : y ≠ 0 := (mul_ne_zero_iff.mp hden).2
  field_simp [htwo, hy]
  linear_combination -4 * (2 * x + b + c) * h

/-- All three translates of the doubled abscissa on a Weierstrass cubic with
three supplied roots are squares, with explicit square roots. -/
theorem solution {F : Type*} [Field F] [DecidableEq F]
    (a b c x y : F) (hchar : (2 : F) ≠ 0) (hy : y ≠ 0)
    (h : y ^ 2 = (x + a) * (x + b) * (x + c)) :
    let W : WeierstrassCurve.Affine F := ⟨0, a + b + c, 0, a * b + a * c + b * c, a * b * c⟩
    ∃ (hP : W.Nonsingular x y) (x₂ y₂ : F) (h₂P : W.Nonsingular x₂ y₂),
      let P : W.Point := .some x y hP
      P + P = .some x₂ y₂ h₂P ∧
      x₂ + a = (((x + a) ^ 2 - (b - a) * (c - a)) / (2 * y)) ^ 2 ∧
      x₂ + b = (((x + b) ^ 2 - (a - b) * (c - b)) / (2 * y)) ^ 2 ∧
      x₂ + c = (((x + c) ^ 2 - (a - c) * (b - c)) / (2 * y)) ^ 2 := by
  dsimp only
  let W : WeierstrassCurve.Affine F := ⟨0, a + b + c, 0, a * b + a * c + b * c, a * b * c⟩
  have hden : 2 * y ≠ 0 := mul_ne_zero hchar hy
  have hnot : y ≠ W.negY x y := by
    intro heq
    apply hden
    change y = -y - 0 * x - 0 at heq
    linear_combination heq
  have hP : W.Nonsingular x y := by
    rw [nonsingular_iff, equation_iff]
    refine ⟨?_, Or.inr hnot⟩
    dsimp [W]
    linear_combination h
  have h₂P := nonsingular_add hP hP (fun hxy => hnot hxy.2)
  have hslope := slope_of_Y_ne (W := W) rfl hnot
  have hX : W.addX x x (W.slope x x y y) =
      ((3 * x ^ 2 + 2 * (a + b + c) * x + (a * b + a * c + b * c)) / (2 * y)) ^ 2 -
        (a + b + c) - x - x := by
    rw [addX, hslope]
    dsimp [W, negY]
    congr 3
    ring
  refine ⟨hP, _, _, h₂P, Point.add_self_of_Y_ne hnot, ?_, ?_, ?_⟩
  all_goals rw [hX]
  · exact doubling_square a b c x y h hden
  · have hb := doubling_square b a c x y (by linear_combination (norm := ring_nf) h) hden
    convert hb using 3
    ring
  · have hc := doubling_square c a b x y (by linear_combination (norm := ring_nf) h) hden
    convert hc using 3
    ring
