-- Prove2me | solution 2 for Auto.aux_oldPrismTailEquiv_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:57:12.173802+00:00
-- url     : https://prove2.me/submissions/6e184279-662d-430e-86e9-61cc7d7ffd06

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
theorem solution (k d : ℕ) (x : RealVector (d + 1)) :
    aux_oldPrismTailEquiv k d x = aux_oldPrismTail k d x := by 
  rfl
