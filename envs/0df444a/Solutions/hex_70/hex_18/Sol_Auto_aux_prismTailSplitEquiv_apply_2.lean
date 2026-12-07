-- Prove2me | solution 2 for Auto.aux_prismTailSplitEquiv_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:22:42.448711+00:00
-- url     : https://prove2.me/submissions/7dce4036-62ec-494f-824f-53cef4bffa2d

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
theorem solution (d : ℕ) (j : Fin (d + 1))
    (t : RealVector (d + 1)) :
    aux_prismTailSplitEquiv d j t = (t j, eraseVector j t) := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)
