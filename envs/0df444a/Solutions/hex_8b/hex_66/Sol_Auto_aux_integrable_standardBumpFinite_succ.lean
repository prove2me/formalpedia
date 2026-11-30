-- Prove2me | solution 1 for Auto.aux_integrable_standardBumpFinite_succ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T17:54:46.114226+00:00
-- url     : https://prove2.me/submissions/fbf1f3da-8c0b-4a7c-a596-3c10ac48c165

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_40.hex_0e.Thm_Auto_aux_standardBumpFinite_succ_abs_le_majorant
public import Theorems.hex_4b.hex_38.Thm_Auto_aux_continuous_standardBumpFinite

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
    Integrable (standardBumpFinite (n + 1)) := by
  apply (integrable_inv_one_add_sq.const_mul 12).mono'
    (aux_continuous_standardBumpFinite _).aestronglyMeasurable
  filter_upwards [] with x
  simpa only [Real.norm_eq_abs] using aux_standardBumpFinite_succ_abs_le_majorant n x
end Auto
