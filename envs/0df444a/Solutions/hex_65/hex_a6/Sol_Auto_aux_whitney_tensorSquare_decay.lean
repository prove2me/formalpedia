-- Prove2me | solution 1 for Auto.aux_whitney_tensorSquare_decay
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:17:28.782059+00:00
-- url     : https://prove2.me/submissions/4db53763-56ce-4feb-9383-6137f1e008f9

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Theorems.hex_4b.hex_8b.Thm_Auto_aux_diagonalSquareRoot_scaledBracketBumpReal_two_eq
public import Theorems.hex_93.hex_a4.Thm_Auto_aux_scaledBracketBumpReal_exponent_reduce
public import Theorems.hex_4c.hex_88.Thm_Auto_aux_scaledBracketBumpReal_nonneg
public import Theorems.hex_22.hex_05.Thm_Auto_aux_scaledBracketBump_nonneg


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section
namespace Auto
theorem _root_.solution
    (f : ℝ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    {t : ℝ} (ht : 0 < t)
    (hdecay : ∀ x : ℝ, |f x| ≤ C * scaledBracketBump 2 t x)
    (v : RealPlane) :
    |tensorSquare f v| ≤ C ^ 2 *
      (scaledBracketBumpReal (3 / 2 : ℝ) t v.1 *
        scaledBracketBumpReal (3 / 2 : ℝ) t v.2) := by
  have h0 := hdecay v.1
  have h1 := hdecay v.2
  have hs0 : scaledBracketBump 2 t v.1 ≤
      scaledBracketBumpReal (3 / 2 : ℝ) t v.1 := by
    rw [← aux_diagonalSquareRoot_scaledBracketBumpReal_two_eq]
    exact aux_scaledBracketBumpReal_exponent_reduce (3 / 2 : ℝ) 2 t v.1 ht (by norm_num)
  have hs1 : scaledBracketBump 2 t v.2 ≤
      scaledBracketBumpReal (3 / 2 : ℝ) t v.2 := by
    rw [← aux_diagonalSquareRoot_scaledBracketBumpReal_two_eq]
    exact aux_scaledBracketBumpReal_exponent_reduce (3 / 2 : ℝ) 2 t v.2 ht (by norm_num)
  have hprod0 : |f v.1| * |f v.2| ≤
      (C * scaledBracketBump 2 t v.1) * (C * scaledBracketBump 2 t v.2) :=
    mul_le_mul h0 h1 (abs_nonneg _) (mul_nonneg hC
      (aux_scaledBracketBump_nonneg 2 ht _))
  have hprod1 : scaledBracketBump 2 t v.1 * scaledBracketBump 2 t v.2 ≤
      scaledBracketBumpReal (3 / 2 : ℝ) t v.1 *
        scaledBracketBumpReal (3 / 2 : ℝ) t v.2 :=
    mul_le_mul hs0 hs1 (aux_scaledBracketBump_nonneg 2 ht _)
      (aux_scaledBracketBumpReal_nonneg _ _ _ ht)
  unfold tensorSquare
  rw [abs_mul]
  calc
    |f v.1| * |f v.2| ≤
        (C * scaledBracketBump 2 t v.1) * (C * scaledBracketBump 2 t v.2) := hprod0
    _ = C ^ 2 * (scaledBracketBump 2 t v.1 * scaledBracketBump 2 t v.2) := by ring
    _ ≤ C ^ 2 *
        (scaledBracketBumpReal (3 / 2 : ℝ) t v.1 *
          scaledBracketBumpReal (3 / 2 : ℝ) t v.2) :=
      mul_le_mul_of_nonneg_left hprod1 (sq_nonneg _)
end Auto
