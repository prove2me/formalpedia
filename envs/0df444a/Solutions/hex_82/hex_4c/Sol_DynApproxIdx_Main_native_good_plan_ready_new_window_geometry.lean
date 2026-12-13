-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_plan_ready_new_window_geometry
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T01:51:48.010226+00:00
-- url     : https://prove2.me/submissions/31f73c4f-e6ee-4828-aa08-9f9994261389

import Definitions.hex_64.hex_7d.Def_DynApproxIdx_Main_NativeGoodPlanReadyNewWindowGeometry
import Theorems.hex_72.hex_3b.Thm_DynApproxIdx_Main_native_good_fallback_patch_bank_window
import Theorems.hex_6f.hex_ef.Thm_DynApproxIdx_Main_native_good_prepared_new_span_after_old_separated

open DynApproxIdx.Main NativeGoodPlanReadyNewWindowGeometry NativeExecuteEditLayer NativeExecutePatchPair
open NativePatchWindowLoad NativeGoodFallbackPatchBankWindow NativeGoodPreparedNewSpanAfterOldSeparated
open NativeAdvanceEditPatchHeader NativeRunBoundaries DualPatchFringes NativeEnterRejectedMode SignatureArena

theorem solution : NativeGoodPlanReadyNewWindowGeometry.Spec := by
  intro bits σ B top words start parseU fallbackU phase n p w side before after
    hU hphase hbank hmiddle hframe hspan hn hscale hparse hlower hsize halloc htop hstart
  have hbankWindow := native_good_fallback_patch_bank_window parseU fallbackU phase n p.edges.lower
    hscale hlower hsize
  have hleft : p.left.limit = oldEnd
      (NativeGoodFallbackPatchBankWindow.bank parseU fallbackU phase) parseU phase := by
    simp [NativeExecuteEditLayer.Plan.left, NativeEmitParentPatch.window,
      NativeAdvanceEditPatchHeader.oldEnd, hU, hphase, hbank]
  have hsource : p.right.source =
      NativeEnterRejectedMode.middle fallbackU - 3*p.edges.lower.toList.length := by
    simp [NativeExecuteEditLayer.Plan.right, NativeEmitParentPatch.window, hmiddle]
  have hmidr : p.right.middle = NativeEnterRejectedMode.middle fallbackU := by
    simp [NativeExecuteEditLayer.Plan.right, NativeEmitParentPatch.window, hmiddle]
  have hysrc : p.right.source = p.right.middle - 3*p.edges.lower.toList.length := by
    rw [hmidr]
    exact hsource
  have hlimit : p.right.limit = newEnd
      (NativeGoodFallbackPatchBankWindow.bank parseU fallbackU phase) parseU phase := by
    simp [NativeExecuteEditLayer.Plan.right, NativeEmitParentPatch.window,
      NativeAdvanceEditPatchHeader.newEnd, hU, hphase, hbank]
  have hspan' : DualPatchFringes.span (SignatureArena.observe before).mem
      (NativePatchWindowLoad.startField .new) p.right.middle w side p.edges.lower p.edges.upper p.right.ids := by
    simpa [hmidr, NativeExecuteEditLayer.Plan.right, NativeEmitParentPatch.window] using hspan
  have hspanAfter := native_good_prepared_new_span_after_old_separated σ B top words start
    parseU fallbackU p.edges p.left p.right w side before after hframe hspan'
    (Or.inl (by rw [hleft, hsource]; exact hbankWindow.1)) hysrc hscale hparse hlower
    halloc (by simpa [hmidr]) htop hstart
  refine ⟨by simpa [NativeExecuteEditLayer.Plan.right, NativeEmitParentPatch.window] using hspanAfter,
    ?_, ?_⟩
  · rw [hleft, hsource]
    exact hbankWindow.1
  · rw [hsource, hlimit]
    exact hbankWindow.2
