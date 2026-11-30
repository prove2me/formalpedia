-- Prove2me | solution 1 for Auto.aux_gaussianDomination_weight_summable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:56:32.298134+00:00
-- url     : https://prove2.me/submissions/046862d6-862c-4fe1-93da-b7b510a1f927

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_23.hex_2f.Thm_Auto_aux_gaussianDomination_gaussianRescale_nonneg
public import Theorems.hex_a4.hex_7a.Thm_Auto_aux_gaussianDomination_gaussianRescale_le_inv

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (N s x : ℝ) (hN : 1 < N) (hs : 0 < s) :
    Summable (fun m : ℕ =>
      Real.rpow 2 ((1 - N) * (m : ℝ)) * gaussianRescale ((2 : ℝ) ^ m * s) x) := by
  let r : ℝ := Real.rpow 2 (1 - N)
  have hrpos : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hrlt : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hgeom : Summable (fun m : ℕ => r ^ m) :=
    summable_geometric_of_norm_lt_one (by
      rw [Real.norm_eq_abs, abs_of_pos hrpos]
      exact hrlt)
  have hmajor : Summable (fun m : ℕ => s⁻¹ * r ^ m) := hgeom.mul_left _
  apply Summable.of_nonneg_of_le (f := fun m : ℕ => s⁻¹ * r ^ m)
  · intro m
    exact mul_nonneg (Real.rpow_nonneg (by norm_num) _)
      (aux_gaussianDomination_gaussianRescale_nonneg (mul_pos (pow_pos (by norm_num) _) hs) x)
  · intro m
    have hscale : s ≤ (2 : ℝ) ^ m * s := by
      rw [← one_mul s]
      simpa only [one_mul] using
        (mul_le_mul_of_nonneg_right
          (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) hs.le)
    have hscalePos : 0 < (2 : ℝ) ^ m * s := mul_pos (pow_pos (by norm_num) _) hs
    have hinv : ((2 : ℝ) ^ m * s)⁻¹ ≤ s⁻¹ := (inv_le_inv₀ hscalePos hs).2 hscale
    calc
      Real.rpow 2 ((1 - N) * (m : ℝ)) * gaussianRescale ((2 : ℝ) ^ m * s) x ≤
          Real.rpow 2 ((1 - N) * (m : ℝ)) * s⁻¹ :=
        mul_le_mul_of_nonneg_left
          ((aux_gaussianDomination_gaussianRescale_le_inv hscalePos x).trans hinv)
          (Real.rpow_nonneg (by norm_num) _)
      _ = s⁻¹ * r ^ m := by
        dsimp [r]
        rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
        ring
  · exact hmajor
end Auto
