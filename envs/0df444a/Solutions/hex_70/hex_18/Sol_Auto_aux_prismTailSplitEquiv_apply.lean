-- Prove2me | solution 1 for Auto.aux_prismTailSplitEquiv_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T15:27:22.270283+00:00
-- url     : https://prove2.me/submissions/e44a0adb-0351-4414-b70e-bfcfecd2dcad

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
theorem _root_.solution (d : ℕ) (j : Fin (d + 1))
    (t : RealVector (d + 1)) :
    aux_prismTailSplitEquiv d j t = (t j, eraseVector j t) := rfl
end Auto
