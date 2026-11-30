-- Prove2me | solution 1 for Auto.aux_measurePreserving_mToKSumShear_volume
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T16:41:14.102579+00:00
-- url     : https://prove2.me/submissions/e11914c8-88ab-49c8-a137-80becc28ac01

module
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Theorems.hex_b5.hex_7a.Thm_Auto_aux_measurePreserving_mToKSumShear

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (k : ℕ) :
    MeasurePreserving (aux_mToKSumShear k) volume volume := by
  change MeasurePreserving (aux_mToKSumShear k)
    ((volume : Measure (RealVector k)).prod
      ((volume : Measure (RealVector (k - 1))).prod (volume : Measure ℝ)))
    ((volume : Measure (RealVector k)).prod
      ((volume : Measure (RealVector (k - 1))).prod (volume : Measure ℝ)))
  exact aux_measurePreserving_mToKSumShear k
end Auto
