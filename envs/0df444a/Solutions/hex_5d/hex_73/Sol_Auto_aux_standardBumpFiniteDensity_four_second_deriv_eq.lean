-- Prove2me | solution 1 for Auto.aux_standardBumpFiniteDensity_four_second_deriv_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:10:56.474129+00:00
-- url     : https://prove2.me/submissions/368afb4f-0806-473f-8c48-2b2a5c9a85fa

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_87.hex_30.Thm_Auto_aux_standardBumpFiniteDensity_four_second_hasDerivAt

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
    deriv (deriv (aux_standardBumpFiniteDensity 4)) x =
      (deriv (aux_standardBumpFiniteDensity 3) (x + aux_standardBumpRadius 3) -
        deriv (aux_standardBumpFiniteDensity 3) (x - aux_standardBumpRadius 3)) /
        (2 * aux_standardBumpRadius 3) :=
  (aux_standardBumpFiniteDensity_four_second_hasDerivAt x).deriv
end Auto
