-- Prove2me | solution 1 for Auto.aux_standardBumpFiniteDensity_succ_hasDerivAt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:01:20.287604+00:00
-- url     : https://prove2.me/submissions/1d9af6cc-820d-4fc1-bf88-0057fde157df

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_6f.hex_9c.Thm_Auto_aux_standardBumpRadius_pos
public import Theorems.hex_aa.hex_51.Thm_Auto_aux_intervalDensity_convolution_hasDerivAt
public import Theorems.hex_2b.hex_c0.Thm_Auto_aux_continuous_standardBumpFiniteDensity_succ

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
    HasDerivAt (aux_standardBumpFiniteDensity (n + 2))
      ((aux_standardBumpFiniteDensity (n + 1) (x + aux_standardBumpRadius (n + 1)) -
        aux_standardBumpFiniteDensity (n + 1) (x - aux_standardBumpRadius (n + 1))) /
        (2 * aux_standardBumpRadius (n + 1))) x := by
  change HasDerivAt
    (fun y : ℝ => (aux_standardBumpFiniteDensity (n + 1) ⋆[
      ContinuousLinearMap.mul ℝ ℝ, volume]
      aux_standardBumpIntervalDensity (aux_standardBumpRadius (n + 1))) y)
    ((aux_standardBumpFiniteDensity (n + 1) (x + aux_standardBumpRadius (n + 1)) -
      aux_standardBumpFiniteDensity (n + 1) (x - aux_standardBumpRadius (n + 1))) /
      (2 * aux_standardBumpRadius (n + 1))) x
  exact aux_intervalDensity_convolution_hasDerivAt
    (aux_standardBumpFiniteDensity (n + 1))
    (aux_continuous_standardBumpFiniteDensity_succ n)
    (aux_standardBumpRadius (n + 1)) x (aux_standardBumpRadius_pos _)
end Auto
