-- Prove2me | solution 1 for Auto.aux_standardBump_eq_sincTprod
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:19:43.360138+00:00
-- url     : https://prove2.me/submissions/07a838ba-48de-4629-b757-f7843a6b50be

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_9b.hex_07.Thm_Auto_aux_standardBumpFinite_tendsto_sincProduct

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (x : ℝ) :
    standardBump x =
      aux_intervalIndicatorFourier (3 / 4) x *
        ∏' (i : ℕ), Real.sinc ((Real.pi / 4) * x * ((2 : ℝ)⁻¹) ^ i) := by
  have hlim := aux_standardBumpFinite_tendsto_sincProduct x
  unfold standardBump
  exact hlim.limUnder_eq
end Auto
