-- Prove2me | solution 1 for Auto.aux_caseOne_u0_min_product
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:13:31.041797+00:00
-- url     : https://prove2.me/submissions/7311ce29-4f4e-47d7-ae7c-30314233ef0d

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_60.hex_67.Thm_Auto_aux_caseOne_scaledBracketBump_two_sqrt_eq_threeHalves
public import Theorems.hex_f8.hex_01.Thm_Auto_aux_caseOne_min_scale_half_le
public import Theorems.hex_71.hex_ab.Thm_Auto_aux_caseOne_min_split
public import Theorems.hex_4b.hex_8b.Thm_Auto_aux_diagonalSquareRoot_scaledBracketBumpReal_two_eq
public import Theorems.hex_93.hex_a4.Thm_Auto_aux_scaledBracketBumpReal_exponent_reduce
public import Theorems.hex_4c.hex_88.Thm_Auto_aux_scaledBracketBumpReal_nonneg
public import Theorems.hex_22.hex_05.Thm_Auto_aux_scaledBracketBump_nonneg


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
namespace Auto
theorem _root_.solution (d : ℕ) (lam t0 t1 p w1 : ℝ)
    (hlam : 0 < lam) (ht0 : 0 < t0) (ht1 : 0 < t1)
    (hscale0 : t0 / (2 * lam) ≤ Real.rpow 2 (-(d : ℝ)))
    (hscale1 : t1 / (2 * lam) ≤ Real.rpow 2 (-(d : ℝ))) :
    min 1 (lam⁻¹ * |p|) *
        scaledBracketBump 2 t0 (-w1 - p) * scaledBracketBump 2 t1 (w1 - p) ≤
      2 * Real.rpow 2 (-((d : ℝ) / 2)) *
        scaledBracketBumpReal (3 / 2 : ℝ) t0 (-w1 - p) *
          scaledBracketBumpReal (3 / 2 : ℝ) t1 (w1 - p) := by
  let r : ℝ := Real.rpow 2 (-((d : ℝ) / 2))
  let z0 : ℝ := 1 + t0⁻¹ * |-w1 - p|
  let z1 : ℝ := 1 + t1⁻¹ * |w1 - p|
  have hlam2 : 0 < 2 * lam := by positivity
  have hsplit := aux_caseOne_min_split lam p w1 hlam
  have hmin0 := aux_caseOne_min_scale_half_le ht0 hlam2 hscale0 (-w1 - p)
  have hmin1 := aux_caseOne_min_scale_half_le ht1 hlam2 hscale1 (w1 - p)
  have hmin : min 1 (lam⁻¹ * |p|) ≤ r * Real.sqrt z0 + r * Real.sqrt z1 := by
    calc
      min 1 (lam⁻¹ * |p|) ≤
          min 1 ((2 * lam)⁻¹ * |-w1 - p|) +
            min 1 ((2 * lam)⁻¹ * |w1 - p|) := hsplit
      _ ≤ r * Real.sqrt z0 + r * Real.sqrt z1 := by
        dsimp [r, z0, z1]
        exact add_le_add hmin0 hmin1
  have hB0 : 0 ≤ scaledBracketBump 2 t0 (-w1 - p) :=
    aux_scaledBracketBump_nonneg 2 ht0 _
  have hB1 : 0 ≤ scaledBracketBump 2 t1 (w1 - p) :=
    aux_scaledBracketBump_nonneg 2 ht1 _
  have hprod : 0 ≤ scaledBracketBump 2 t0 (-w1 - p) *
      scaledBracketBump 2 t1 (w1 - p) := mul_nonneg hB0 hB1
  have hfirst := mul_le_mul_of_nonneg_right hmin hprod
  have hred0 : scaledBracketBump 2 t0 (-w1 - p) ≤
      scaledBracketBumpReal (3 / 2 : ℝ) t0 (-w1 - p) := by
    rw [← aux_diagonalSquareRoot_scaledBracketBumpReal_two_eq]
    exact aux_scaledBracketBumpReal_exponent_reduce (3 / 2 : ℝ) 2 t0 (-w1 - p)
      ht0 (by norm_num)
  have hred1 : scaledBracketBump 2 t1 (w1 - p) ≤
      scaledBracketBumpReal (3 / 2 : ℝ) t1 (w1 - p) := by
    rw [← aux_diagonalSquareRoot_scaledBracketBumpReal_two_eq]
    exact aux_scaledBracketBumpReal_exponent_reduce (3 / 2 : ℝ) 2 t1 (w1 - p)
      ht1 (by norm_num)
  have hreal0 := aux_caseOne_scaledBracketBump_two_sqrt_eq_threeHalves t0 (-w1 - p) ht0
  have hreal1 := aux_caseOne_scaledBracketBump_two_sqrt_eq_threeHalves t1 (w1 - p) ht1
  have hreal0' : Real.sqrt z0 * scaledBracketBump 2 t0 (-w1 - p) =
      scaledBracketBumpReal (3 / 2 : ℝ) t0 (-w1 - p) := by
    dsimp [z0]
    rw [Real.sqrt_eq_rpow]
    exact hreal0
  have hreal1' : Real.sqrt z1 * scaledBracketBump 2 t1 (w1 - p) =
      scaledBracketBumpReal (3 / 2 : ℝ) t1 (w1 - p) := by
    dsimp [z1]
    rw [Real.sqrt_eq_rpow]
    exact hreal1
  have hr : 0 ≤ r := by
    dsimp [r]
    exact Real.rpow_nonneg (by norm_num) _
  have hR0 : r * Real.sqrt z0 * scaledBracketBump 2 t0 (-w1 - p) *
      scaledBracketBump 2 t1 (w1 - p) ≤
        r * scaledBracketBumpReal (3 / 2 : ℝ) t0 (-w1 - p) *
          scaledBracketBumpReal (3 / 2 : ℝ) t1 (w1 - p) := by
    calc
      r * Real.sqrt z0 * scaledBracketBump 2 t0 (-w1 - p) *
          scaledBracketBump 2 t1 (w1 - p) =
          r * (Real.sqrt z0 * scaledBracketBump 2 t0 (-w1 - p)) *
            scaledBracketBump 2 t1 (w1 - p) := by ring
      _ = r * scaledBracketBumpReal (3 / 2 : ℝ) t0 (-w1 - p) *
            scaledBracketBump 2 t1 (w1 - p) := by
          rw [hreal0']
      _ ≤ r * scaledBracketBumpReal (3 / 2 : ℝ) t0 (-w1 - p) *
            scaledBracketBumpReal (3 / 2 : ℝ) t1 (w1 - p) := by
          exact mul_le_mul_of_nonneg_left hred1
            (mul_nonneg hr (aux_scaledBracketBumpReal_nonneg _ _ _ ht0))
  have hR1 : r * Real.sqrt z1 * scaledBracketBump 2 t0 (-w1 - p) *
      scaledBracketBump 2 t1 (w1 - p) ≤
        r * scaledBracketBumpReal (3 / 2 : ℝ) t0 (-w1 - p) *
          scaledBracketBumpReal (3 / 2 : ℝ) t1 (w1 - p) := by
    calc
      r * Real.sqrt z1 * scaledBracketBump 2 t0 (-w1 - p) *
          scaledBracketBump 2 t1 (w1 - p) =
          r * scaledBracketBump 2 t0 (-w1 - p) *
            (Real.sqrt z1 * scaledBracketBump 2 t1 (w1 - p)) := by ring
      _ = r * scaledBracketBump 2 t0 (-w1 - p) *
            scaledBracketBumpReal (3 / 2 : ℝ) t1 (w1 - p) := by
          rw [hreal1']
      _ ≤ r * scaledBracketBumpReal (3 / 2 : ℝ) t0 (-w1 - p) *
            scaledBracketBumpReal (3 / 2 : ℝ) t1 (w1 - p) := by
          calc
            r * scaledBracketBump 2 t0 (-w1 - p) *
                scaledBracketBumpReal (3 / 2 : ℝ) t1 (w1 - p) =
                (r * scaledBracketBumpReal (3 / 2 : ℝ) t1 (w1 - p)) *
                  scaledBracketBump 2 t0 (-w1 - p) := by ring
            _ ≤ (r * scaledBracketBumpReal (3 / 2 : ℝ) t1 (w1 - p)) *
                  scaledBracketBumpReal (3 / 2 : ℝ) t0 (-w1 - p) :=
              mul_le_mul_of_nonneg_left hred0
                (mul_nonneg hr (aux_scaledBracketBumpReal_nonneg _ _ _ ht1))
            _ = r * scaledBracketBumpReal (3 / 2 : ℝ) t0 (-w1 - p) *
                  scaledBracketBumpReal (3 / 2 : ℝ) t1 (w1 - p) := by ring
  calc
    min 1 (lam⁻¹ * |p|) * scaledBracketBump 2 t0 (-w1 - p) *
        scaledBracketBump 2 t1 (w1 - p) ≤
        (r * Real.sqrt z0 + r * Real.sqrt z1) *
          (scaledBracketBump 2 t0 (-w1 - p) * scaledBracketBump 2 t1 (w1 - p)) := by
      simpa only [mul_assoc] using hfirst
    _ = r * Real.sqrt z0 * scaledBracketBump 2 t0 (-w1 - p) *
          scaledBracketBump 2 t1 (w1 - p) +
        r * Real.sqrt z1 * scaledBracketBump 2 t0 (-w1 - p) *
          scaledBracketBump 2 t1 (w1 - p) := by ring
    _ ≤ r * scaledBracketBumpReal (3 / 2 : ℝ) t0 (-w1 - p) *
          scaledBracketBumpReal (3 / 2 : ℝ) t1 (w1 - p) +
        r * scaledBracketBumpReal (3 / 2 : ℝ) t0 (-w1 - p) *
          scaledBracketBumpReal (3 / 2 : ℝ) t1 (w1 - p) :=
      add_le_add hR0 hR1
    _ = 2 * r * scaledBracketBumpReal (3 / 2 : ℝ) t0 (-w1 - p) *
          scaledBracketBumpReal (3 / 2 : ℝ) t1 (w1 - p) := by ring
    _ = 2 * Real.rpow 2 (-((d : ℝ) / 2)) *
        scaledBracketBumpReal (3 / 2 : ℝ) t0 (-w1 - p) *
          scaledBracketBumpReal (3 / 2 : ℝ) t1 (w1 - p) := by rfl
end Auto
