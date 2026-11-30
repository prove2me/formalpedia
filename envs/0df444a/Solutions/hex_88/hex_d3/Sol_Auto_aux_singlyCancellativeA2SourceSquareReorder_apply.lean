-- Prove2me | solution 1 for Auto.aux_singlyCancellativeA2SourceSquareReorder_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:10:43.827667+00:00
-- url     : https://prove2.me/submissions/e74f8a64-071e-429f-b974-6b56bae01652

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_a2.hex_28.Thm_Auto_aux_oldPrismTailEquiv_apply

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (k d : ℕ)
    (y0 y1 : RealVector k) (r0 r1 t : ℝ) (x : RealVector (d + 1)) :
    aux_singlyCancellativeA2SourceSquareReorder k d ((((y0, r0), (y1, r1)), x), t) =
      (((y0, y1), (t, aux_oldPrismTail k d x)), (r0, r1)) := by
  change (((y0, y1), (t, aux_oldPrismTailEquiv k d x)), (r0, r1)) = _
  rw [aux_oldPrismTailEquiv_apply]
end Auto
