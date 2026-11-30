-- Prove2me | solution 1 for Auto.aux_faaDiBruno_scaledGaussian_range
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:30:13.657403+00:00
-- url     : https://prove2.me/submissions/20db45d1-9e32-45c6-89a5-459a5d8c09ea

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_9f.hex_40.Thm_Auto_aux_gaussian_pos


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution {t xi : ℝ}
    (ht : Real.sqrt 3 / 2 ≤ t) (hxi : 1 / 2 ≤ |xi|) :
    Auto.gaussian (t * xi) ∈ Set.Icc (0 : ℝ) (Real.exp (-3 * Real.pi / 16)) := by
  have htpos : 0 < t := by
    have hsqrt : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
    linarith
  have htxabs : Real.sqrt 3 / 4 ≤ |t * xi| := by
    rw [abs_mul, abs_of_nonneg htpos.le]
    calc
      Real.sqrt 3 / 4 = (Real.sqrt 3 / 2) * (1 / 2) := by ring
      _ ≤ t * |xi| := mul_le_mul ht hxi (by positivity) (by positivity)
  have hsq : (3 : ℝ) / 16 ≤ (t * xi) ^ 2 := by
    calc
      (3 : ℝ) / 16 = (Real.sqrt 3 / 4) ^ 2 := by
        rw [div_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      _ ≤ |t * xi| ^ 2 := (sq_le_sq₀ (by positivity) (abs_nonneg _)).2 htxabs
      _ = (t * xi) ^ 2 := sq_abs _
  constructor
  · exact (aux_gaussian_pos _).le
  · change Real.exp (-Real.pi * (t * xi) ^ 2) ≤ Real.exp (-3 * Real.pi / 16)
    apply Real.exp_le_exp.mpr
    nlinarith [Real.pi_pos]
end Auto
