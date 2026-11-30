-- Prove2me | solution 1 for Auto.aux_mean_profile_comp_two_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T19:20:52.087569+00:00
-- url     : https://prove2.me/submissions/3ace0705-38d1-419d-8a29-08fdd2eba2e7

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_d2.hex_8f.Thm_Auto_aux_hasCompactSupport_iteratedDeriv
public import Theorems.hex_5b.hex_e2.Thm_Auto_aux_mean_profile_sSup_le

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (n : ℕ) (F : ℝ → ℂ)
    (hF : ContDiff ℝ n F) (hFcompact : HasCompactSupport F) (A : ℝ)
    (h : ((2 * Real.pi)⁻¹ : ℝ) ^ n *
      sSup (Set.range fun xi : ℝ => ‖iteratedDeriv n F xi‖) ≤ A) :
    ((2 * Real.pi)⁻¹ : ℝ) ^ n *
      sSup (Set.range fun xi : ℝ => ‖iteratedDeriv n (fun xi : ℝ => F (2 * xi)) xi‖) ≤
        (2 : ℝ) ^ n * A := by
  have hFbdd : BddAbove (Set.range fun xi : ℝ => ‖iteratedDeriv n F xi‖) :=
    (hF.continuous_iteratedDeriv n (by simp)).norm.bddAbove_range_of_hasCompactSupport
      (aux_hasCompactSupport_iteratedDeriv F hFcompact n).norm
  apply aux_mean_profile_sSup_le
  intro xi
  have hmem : ‖iteratedDeriv n F (2 * xi)‖ ≤
      sSup (Set.range fun z : ℝ => ‖iteratedDeriv n F z‖) :=
    le_csSup hFbdd ⟨2 * xi, rfl⟩
  have hderiv := congrFun (iteratedDeriv_comp_const_smul hF 2) xi
  rw [hderiv, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc
    ((2 * Real.pi)⁻¹ : ℝ) ^ n *
        ((2 : ℝ) ^ n * ‖iteratedDeriv n F (2 * xi)‖) =
      (2 : ℝ) ^ n *
        (((2 * Real.pi)⁻¹ : ℝ) ^ n * ‖iteratedDeriv n F (2 * xi)‖) := by ring
    _ ≤ (2 : ℝ) ^ n *
        (((2 * Real.pi)⁻¹ : ℝ) ^ n *
          sSup (Set.range fun z : ℝ => ‖iteratedDeriv n F z‖)) := by
          gcongr
    _ ≤ (2 : ℝ) ^ n * A := mul_le_mul_of_nonneg_left h (by positivity)
end Auto
