-- Prove2me | solution 1 for Auto.aux_standardBump_aestronglyMeasurable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T17:54:06.387165+00:00
-- url     : https://prove2.me/submissions/d967b2e5-a18b-44e3-8409-2aeca0208673

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_4b.hex_38.Thm_Auto_aux_continuous_standardBumpFinite
public import Theorems.hex_ed.hex_e5.Thm_Auto_aux_standardBumpFinite_tendsto

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution :
    AEStronglyMeasurable standardBump volume := by
  apply aestronglyMeasurable_of_tendsto_ae atTop
    (fun n => (aux_continuous_standardBumpFinite n).aestronglyMeasurable)
  filter_upwards [] with x
  exact aux_standardBumpFinite_tendsto x
end Auto
