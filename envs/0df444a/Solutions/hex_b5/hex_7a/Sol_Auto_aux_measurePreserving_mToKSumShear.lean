-- Prove2me | solution 1 for Auto.aux_measurePreserving_mToKSumShear
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T16:32:58.581532+00:00
-- url     : https://prove2.me/submissions/29743c3d-b243-4a82-aedb-602ce7036b36

module
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Theorems.hex_ef.hex_ec.Thm_Auto_aux_measurePreserving_coordinateSumShear

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (k : ℕ) :
    MeasurePreserving (aux_mToKSumShear k)
    ((volume : Measure (RealVector k)).prod
      ((volume : Measure (RealVector (k - 1))).prod (volume : Measure ℝ)))
    ((volume : Measure (RealVector k)).prod
      ((volume : Measure (RealVector (k - 1))).prod (volume : Measure ℝ))) := by
  have hprod := (MeasurePreserving.id (volume : Measure (RealVector k))).prod
    (aux_measurePreserving_coordinateSumShear (k - 1))
  convert hprod using 1; rfl
end Auto
