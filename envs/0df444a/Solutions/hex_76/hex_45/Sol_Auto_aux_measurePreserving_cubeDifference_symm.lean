-- Prove2me | solution 1 for Auto.aux_measurePreserving_cubeDifference_symm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:58:23.860439+00:00
-- url     : https://prove2.me/submissions/32d2d088-6a0c-46a1-b50d-fe2019bdd3f5

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (d : ℕ) :
    MeasurePreserving
      (fun y : RealVector d × RealVector d => (y.1, y.1 + y.2))
      ((volume : Measure (RealVector d)).prod (volume : Measure (RealVector d)))
      ((volume : Measure (RealVector d)).prod (volume : Measure (RealVector d))) := by
  simpa [add_comm] using
    (measurePreserving_prod_add_right (volume : Measure (RealVector d))
      (volume : Measure (RealVector d)))
end Auto
