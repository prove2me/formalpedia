-- Prove2me | solution 1 for Auto.aux_standardBumpFiniteDensity_integral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:37:07.948068+00:00
-- url     : https://prove2.me/submissions/786f392b-c0da-4ca3-ac7c-1f8fc52933cb

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_6f.hex_9c.Thm_Auto_aux_standardBumpRadius_pos
public import Theorems.hex_90.hex_89.Thm_Auto_aux_standardBumpBaseDensity_integral
public import Theorems.hex_68.hex_f3.Thm_Auto_aux_standardBumpIntervalDensity_integrable
public import Theorems.hex_a1.hex_6a.Thm_Auto_aux_standardBumpIntervalDensity_integral_one
public import Theorems.hex_fd.hex_52.Thm_Auto_aux_standardBump_integral_convolution
public import Theorems.hex_f8.hex_38.Thm_Auto_aux_standardBumpFiniteDensity_integrable

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (n : ℕ) :
    ∫ x : ℝ, aux_standardBumpFiniteDensity n x = 3 / 2 := by
  induction n with
  | zero => simpa [aux_standardBumpFiniteDensity] using aux_standardBumpBaseDensity_integral
  | succ n ih =>
      rw [aux_standardBumpFiniteDensity, aux_standardBump_integral_convolution _ _
        (aux_standardBumpFiniteDensity_integrable n)
        (aux_standardBumpIntervalDensity_integrable _), ih,
        aux_standardBumpIntervalDensity_integral_one _ (aux_standardBumpRadius_pos _), mul_one]
end Auto
