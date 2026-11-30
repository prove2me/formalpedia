-- Prove2me | solution 1 for Auto.aux_caseOne_min_split
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:12:10.067865+00:00
-- url     : https://prove2.me/submissions/b9e7f6fd-095f-4118-8daa-1811105f8b62

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_7a.hex_c7.Thm_Auto_aux_caseOne_min_one_subadd

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
namespace Auto
theorem _root_.solution (lam p w1 : ℝ) (hlam : 0 < lam) :
    min 1 (lam⁻¹ * |p|) ≤
      min 1 ((2 * lam)⁻¹ * |-w1 - p|) +
        min 1 ((2 * lam)⁻¹ * |w1 - p|) := by
  let a : ℝ := (2 * lam)⁻¹ * |-w1 - p|
  let b : ℝ := (2 * lam)⁻¹ * |w1 - p|
  have hfactor : 0 ≤ (2 * lam)⁻¹ := inv_nonneg.mpr (by positivity)
  have ha : 0 ≤ a := mul_nonneg hfactor (abs_nonneg _)
  have hb : 0 ≤ b := mul_nonneg hfactor (abs_nonneg _)
  have habs : 2 * |p| ≤ |-w1 - p| + |w1 - p| := by
    calc
      2 * |p| = |(-2 : ℝ) * p| := by rw [abs_mul]; norm_num
      _ = |(-w1 - p) + (w1 - p)| := by congr 1; ring
      _ ≤ |-w1 - p| + |w1 - p| := abs_add_le _ _
  have hlin := mul_le_mul_of_nonneg_left habs hfactor
  have hlin' : lam⁻¹ * |p| ≤ a + b := by
    dsimp [a, b]
    calc
      lam⁻¹ * |p| = (2 * lam)⁻¹ * (2 * |p|) := by
        field_simp [ne_of_gt hlam]
      _ ≤ (2 * lam)⁻¹ * (|-w1 - p| + |w1 - p|) := hlin
      _ = (2 * lam)⁻¹ * |-w1 - p| + (2 * lam)⁻¹ * |w1 - p| := by ring
  calc
    min 1 (lam⁻¹ * |p|) ≤ min 1 (a + b) := min_le_min_left _ hlin'
    _ ≤ min 1 a + min 1 b := aux_caseOne_min_one_subadd a b ha hb
    _ = min 1 ((2 * lam)⁻¹ * |-w1 - p|) +
        min 1 ((2 * lam)⁻¹ * |w1 - p|) := by rfl
end Auto
