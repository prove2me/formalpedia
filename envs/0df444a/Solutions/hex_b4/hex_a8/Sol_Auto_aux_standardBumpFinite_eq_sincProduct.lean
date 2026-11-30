-- Prove2me | solution 1 for Auto.aux_standardBumpFinite_eq_sincProduct
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:15:29.785095+00:00
-- url     : https://prove2.me/submissions/74c10b89-a17d-4175-aa0e-4dfe9bda519c

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_16.hex_20.Thm_Auto_aux_standardBump_small_factor_eq_sinc

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (l : ℕ) (x : ℝ) :
    standardBumpFinite l x =
      aux_intervalIndicatorFourier (3 / 4) x *
        ∏ i ∈ Finset.range l,
          Real.sinc ((Real.pi / 4) * x * ((2 : ℝ)⁻¹) ^ i) := by
  rw [standardBumpFinite]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  exact aux_standardBump_small_factor_eq_sinc i x
end Auto
