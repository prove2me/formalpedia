-- Prove2me | solution 1 for Auto.aux_standardBumpFiniteDensity_le_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:23:10.370246+00:00
-- url     : https://prove2.me/submissions/9cddf881-424c-4af2-b2fc-5b82a499eb97

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_6f.hex_9c.Thm_Auto_aux_standardBumpRadius_pos
public import Theorems.hex_61.hex_c3.Thm_Auto_aux_standardBumpRadius_nonneg
public import Theorems.hex_61.hex_14.Thm_Auto_aux_standardBumpBaseDensity_le_one
public import Theorems.hex_52.hex_10.Thm_Auto_aux_standardBumpIntervalDensity_nonneg
public import Theorems.hex_68.hex_f3.Thm_Auto_aux_standardBumpIntervalDensity_integrable
public import Theorems.hex_a1.hex_6a.Thm_Auto_aux_standardBumpIntervalDensity_integral_one
public import Theorems.hex_1e.hex_6d.Thm_Auto_aux_standardBumpConvolution_le_one
public import Theorems.hex_f8.hex_38.Thm_Auto_aux_standardBumpFiniteDensity_integrable
public import Theorems.hex_c1.hex_0d.Thm_Auto_aux_standardBumpFiniteDensity_nonneg

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (n : ℕ) (x : ℝ) :
    aux_standardBumpFiniteDensity n x ≤ 1 := by
  induction n generalizing x with
  | zero => simpa [aux_standardBumpFiniteDensity] using aux_standardBumpBaseDensity_le_one x
  | succ n ih =>
      rw [aux_standardBumpFiniteDensity]
      exact aux_standardBumpConvolution_le_one _ _ (aux_standardBumpFiniteDensity_integrable n)
        (aux_standardBumpIntervalDensity_integrable _) (aux_standardBumpFiniteDensity_nonneg n)
        (fun y => ih y)
        (aux_standardBumpIntervalDensity_nonneg _ (aux_standardBumpRadius_nonneg _))
        (aux_standardBumpIntervalDensity_integral_one _ (aux_standardBumpRadius_pos _)) x
end Auto
