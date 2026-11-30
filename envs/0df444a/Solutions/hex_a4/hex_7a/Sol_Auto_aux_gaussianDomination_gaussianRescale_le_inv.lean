-- Prove2me | solution 1 for Auto.aux_gaussianDomination_gaussianRescale_le_inv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:55:22.625309+00:00
-- url     : https://prove2.me/submissions/8b5b9dd9-2237-4a3c-aec0-1ff36c0acc80

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_e4.hex_84.Thm_Auto_aux_gaussian_le_one


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution {t : ℝ} (ht : 0 < t) (x : ℝ) :
    gaussianRescale t x ≤ t⁻¹ := by
  unfold gaussianRescale
  calc
    t⁻¹ * Auto.gaussian (t⁻¹ * x) ≤ t⁻¹ * 1 :=
      mul_le_mul_of_nonneg_left (aux_gaussian_le_one _) (inv_nonneg.mpr ht.le)
    _ = t⁻¹ := by ring
end Auto
