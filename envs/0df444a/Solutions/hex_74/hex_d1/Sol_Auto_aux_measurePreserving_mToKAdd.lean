-- Prove2me | solution 1 for Auto.aux_measurePreserving_mToKAdd
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T16:34:01.364601+00:00
-- url     : https://prove2.me/submissions/7fd92db4-cd71-4a31-bfbb-2769cf481102

module
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (d : ℕ) :
    MeasurePreserving (aux_mToKAdd d) volume volume := by
  change MeasurePreserving (aux_mToKAdd d)
    ((volume : Measure (RealVector (d + 1))).prod
      (volume : Measure (RealVector (d + 1))))
    ((volume : Measure (RealVector (d + 1))).prod
      (volume : Measure (RealVector (d + 1))))
  convert measurePreserving_add_prod (volume : Measure (RealVector (d + 1)))
    (volume : Measure (RealVector (d + 1))) using 1; rfl
end Auto
