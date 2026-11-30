-- Prove2me | solution 1 for Auto.aux_singlyCancellativeLiftA2_coordinateSum_newPrismTailEquiv_symm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:11:24.904287+00:00
-- url     : https://prove2.me/submissions/c3839459-5d69-47fd-a433-0139a902bc37

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_21.hex_eb.Thm_Auto_aux_singlyCancellativeLiftA2_newPrismTailEquiv_apply
public import Theorems.hex_06.hex_10.Thm_Auto_aux_singlyCancellativeLiftA2_coordinateSum_newPrismFiber

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution
    (k d : ℕ) (x : RealVector (k + 1 + d - (k + 1) + 1)) :
    coordinateSum ((aux_singlyCancellativeLiftA2_newPrismTailEquiv k d).symm x) =
      coordinateSum x := by
  rw [← aux_singlyCancellativeLiftA2_coordinateSum_newPrismFiber k d
    ((aux_singlyCancellativeLiftA2_newPrismTailEquiv k d).symm x)]
  rw [← aux_singlyCancellativeLiftA2_newPrismTailEquiv_apply]
  congr 1
end Auto
