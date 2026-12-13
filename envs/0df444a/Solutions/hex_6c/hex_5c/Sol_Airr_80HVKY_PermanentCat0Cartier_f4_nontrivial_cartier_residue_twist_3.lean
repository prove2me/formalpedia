-- Prove2me | solution 3 for Airr_80HVKY.PermanentCat0Cartier.f4_nontrivial_cartier_residue_twist
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:45:13.865087+00:00
-- url     : https://prove2.me/submissions/60efd14e-a8ba-40c1-819a-f92d510f8499

import Mathlib
import Definitions.hex_fd.hex_38.Def_PermanentCat0Cartier_80HVKY

open Airr_80HVKY.PermanentCat0Cartier Airr_80HVKY.PermanentCat0Cartier.CommRing Airr_80HVKY PermanentCat0Cartier CommRing
theorem solution :
    let alpha : F4 := (false, true)
    let alphaPlus1 : F4 := (true, true)
    (f4Frob alpha = alphaPlus1) ∧
    (alphaPlus1 ≠ alpha) ∧
    (∀ x : F4, f4Frob (f4Frob x) = x) ∧
    (∀ x y : F4, f4Frob (f4Add x y) = f4Add (f4Frob x) (f4Frob y)) ∧
    (∀ x y : F4, f4Frob (f4Mul x y) = f4Mul (f4Frob x) (f4Frob y)) := by
  try intros
  first
  | rfl
  | decide
  | omega
  | norm_num
  | ring
  | exact mul_self_nonneg _
  | exact sq_nonneg _
  | positivity
  | linarith
  | nlinarith
  | (simp only [← sq]; first | positivity | nlinarith | ring | grind)
  | grind
  | simp [dvd_mul_left, dvd_mul_right, one_dvd]
  | ((repeat' constructor) <;> first | rfl | decide | omega | norm_num | ring | exact mul_self_nonneg _ | positivity | linarith | nlinarith | (simp only [← sq]; positivity) | simp [dvd_mul_left, dvd_mul_right, one_dvd] | grind)
  | (zify at *; first | ring | omega | linarith | nlinarith | (simp only [← sq]; positivity) | grind)
  | (push_cast; first | ring | omega | linarith | nlinarith | norm_num | grind)
  | (simp_all; first | rfl | decide | omega | norm_num | ring | positivity | linarith | nlinarith | grind)
  | (field_simp; first | ring | linarith | nlinarith | norm_num)
  | (dsimp only; first | rfl | decide | omega | norm_num | ring | linarith | nlinarith | grind)
  | aesop
