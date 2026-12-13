-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_handler_core_bounded_layout
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T21:31:04.740885+00:00
-- url     : https://prove2.me/submissions/c2df81fa-dc5b-4a95-86d5-1ba8842b43a7

import Definitions.hex_00.hex_d5.Def_DynApproxIdx_Main_NativeGoodHandlerCoreBoundedLayout
import Theorems.hex_a2.hex_5a.Thm_DynApproxIdx_Main_native_bounded_fixed_scale_residual_dispatch

open DynApproxIdx.Main
open DynApproxIdx.Main.NativeGoodHandlerCoreBoundedLayout

theorem solution : Spec := by
  intro levels power goodEdit goodQuery
  let next:=FixedScaleDispatch.startPc levels power
  let update:=FixedScaleDispatch.endPc next
  let updates : ℕ→DynBrooks.Program := fun _ =>
    NativeBoundedInstallUpdateHandlers.updates (FixedScaleDispatch.commitPc next) goodEdit update
  change NativeBoundedFixedScaleResidualDispatch.Code
    (NativeBoundedFixedScaleResidualDispatch.program levels power NativeFallbackEditFrame.base updates goodQuery)
    (update+(updates update).length)
    (NativeBoundedFixedScaleResidualDispatch.rejected (update+(updates update).length) goodQuery)
    (FixedScaleDispatch.commitPc next) next NativeFallbackEditFrame.base
  exact native_bounded_fixed_scale_residual_dispatch levels power NativeFallbackEditFrame.base updates goodQuery
