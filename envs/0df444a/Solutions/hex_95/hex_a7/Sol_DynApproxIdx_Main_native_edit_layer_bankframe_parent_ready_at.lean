-- Prove2me | solution 1 for DynApproxIdx.Main.native_edit_layer_bankframe_parent_ready_at
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T20:13:31.577689+00:00
-- url     : https://prove2.me/submissions/7fe47062-9ade-45d3-a8b1-757c948d3f72

import Definitions.hex_21.hex_86.Def_DynApproxIdx_Main_NativeEditLayerBankFrameParentReadyAt
import Theorems.hex_85.hex_d4.Thm_DynApproxIdx_Main_native_edit_layer_bankframe_fringe_input
import Theorems.hex_ad.hex_94.Thm_DynApproxIdx_Main_native_edit_layer_origin_fit

open DynApproxIdx.Main.NativeEditLayerBankFrameParentReadyAt
open DynApproxIdx.Main.NativeExecuteEditLayer
open DynApproxIdx.Main.NativeExecuteEditLayerOrigin
open DynApproxIdx.Main.NativePrepareEditPatchBuffers
open DynApproxIdx.Main.NativeExecutePatchPair
open DynApproxIdx.Main.NativeExecutePatchPairOrigin
open DynApproxIdx.Main.NativeEditFringes

theorem solution : DynApproxIdx.Main.NativeEditLayerBankFrameParentReadyAt.Spec := by
  intro w σ p c u htable hhigh hin hdegree hwidth hprepared hframe
  have hinput := DynApproxIdx.Main.native_edit_layer_bankframe_fringe_input p c u htable hhigh hin hframe
  have horigin : DynApproxIdx.Main.NativePrepareEditPatchBuffers.origin p.op p.current.original p.decode p.current.cut <
      p.current.arena.R := by
    simpa [DynApproxIdx.Main.NativePrepareEditPatchBuffers.origin] using
      DynApproxIdx.Main.native_edit_layer_origin_fit p.op
        (DynApproxIdx.Main.NativeEditFringes.sequence p.decode
          (DynApproxIdx.Main.DualPatchFringes.form p.current.original)) p.current.cut p.current.arena.R hin.levelFit
  exact ⟨hinput, horigin, hdegree, hwidth, fun d hd => hprepared d hd⟩
