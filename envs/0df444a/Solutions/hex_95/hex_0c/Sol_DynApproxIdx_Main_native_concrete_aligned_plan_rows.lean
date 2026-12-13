-- Prove2me | solution 1 for DynApproxIdx.Main.native_concrete_aligned_plan_rows
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T02:48:20.15856+00:00
-- url     : https://prove2.me/submissions/e2321f2a-8fb1-4ce8-97a8-fa1b0242f775

import Definitions.hex_75.hex_c7.Def_DynApproxIdx_Main_NativeConcreteAlignedPlanRows
import Theorems.hex_44.hex_21.Thm_DynApproxIdx_Main_native_concrete_published_plan_rows
import Theorems.hex_22.hex_98.Thm_DynApproxIdx_Main_native_identify_measured_edit_layer

open DynApproxIdx.Main
open NativeConcreteAlignedPlanRows NativeConcretePublishedPlanRows
open NativeConcretePlanPatchRows NativeExecuteEditLayer NativeFinishEditPatch
open NativeEditLayerMeaning NativeFaithfulExtend LocalParseSplice

theorem solution : NativeConcreteAlignedPlanRows.Spec := by
  intro bits p edit so sn wo wn root Lmid Lnew s d haligned hemitted
  let tree := asMeasured p p.current.original
  let step := LocalParseSplice.levelStep p.op tree edit
  have hmeaning := native_identify_measured_edit_layer p edit haligned
  have holdTarget : p.patch.old = p.left.target p.edges := by
    cases hOp : p.op <;> simp [hOp, NativeExecuteEditLayer.Plan.patch, NativeExecuteEditLayer.Plan.left,
      NativeExecuteEditLayer.Plan.edges, NativeEmitParentPatch.window,
      NativeExecutePatchPair.WindowData.target, NativeEmitParentPatch.edges,
      NativePatchEmission.op, NativeParseInfo.kind, LocalParseSplice.lift]
  have hnewTarget : p.patch.new = p.right.target p.edges := by
    cases hOp : p.op <;> simp [hOp, NativeExecuteEditLayer.Plan.patch, NativeExecuteEditLayer.Plan.right,
      NativeExecuteEditLayer.Plan.edges, NativeEmitParentPatch.window,
      NativeExecutePatchPair.WindowData.target, NativeEmitParentPatch.edges,
      NativePatchEmission.op, NativeParseInfo.kind, LocalParseSplice.lift]
  have hrows := native_concrete_published_plan_rows p so sn wo wn root Lmid Lnew s d
    holdTarget hnewTarget hemitted
  have hpatch : p.patch = step.2 := by simpa [tree, step] using hmeaning.1
  rw [hpatch] at hrows
  simpa [tree, step] using hrows

