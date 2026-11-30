-- Prove2me | solution 1 for Auto.aux_continuous_coordinateSum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:35:50.051611+00:00
-- url     : https://prove2.me/submissions/36cee71a-a486-4c54-95bd-9c44d902a055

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
theorem _root_.solution (d : ℕ) : Continuous (@coordinateSum d) := by
  unfold coordinateSum
  fun_prop
end Auto
