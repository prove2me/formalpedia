-- Prove2me | solution 1 for DynApproxIdx.Main.native_parse_levels_compiler_plan_bank_ready_no_letter
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T22:13:14.613793+00:00
-- url     : https://prove2.me/submissions/60aab389-2aac-43e7-a56d-8f716534544b

import Definitions.hex_fb.hex_6d.Def_DynApproxIdx_Main_NativeParseLevelsCompilerPlanBankReadyNoLetter
import Theorems.hex_e8.hex_d8.Thm_DynApproxIdx_Main_native_parse_levels_compiler_plan_bank_ready

open DynApproxIdx.Main
open FixedScaleController TemporarySideJournal DirectoryParseRepair NativeParseLevels
open NativeParseLevelsNoLetter NativeEditLayerNoLetter OrderedNameTable NativeCompanionReplay
  NativeParseLevelsCompilerInputNoLetter
  NativeParseLevelsCompilerPlanBankReadyNoLetter
open NativeEditDirectoryStep NativeExecuteEditLayer NativeFinishEditPatch NativeNumericFormation
open NativeAdvanceEditPatchHeader DualPatchFringes NativePrepareEditPatchBuffers NativeExecutePatchPair
open NativeEditLayerBankFrameParentReady DynBrooks RangeTree.RAM NativeMeasuredSplice MeasuredParseEndpoints

theorem solution : NativeParseLevelsCompilerPlanBankReadyNoLetter.Spec := by
  intro w σ ops arenas D H top U rows xs dones decs names j op a q bitBase row x i n width side rs old c
    radix root bank decode name oldMiddle newMiddle before after beforeTokens afterTokens dictionary vocabulary edit
    image hj hop ha hrow hx hold hdecode hcontrol hhigh hjobs hbit hphysical hcut hbeforeTokens hafterTokens
    hbeforeLen hn hrows hR hbank hw h2j h2H hcursor hmode hbankWidth hpatch u plan
    hfringe hdegree hword hwidth hprepared
  have hsource : NativeEditLayerNoLetter.NoLetter x := by
    rw [hx]
    exact image.2 j hj
  have hcompiled := hphysical.toCompiled hsource
  exact native_parse_levels_compiler_plan_bank_ready σ ops arenas D H top U rows xs dones decs names
    j op a q bitBase row x i n width side rs old c radix root bank decode name oldMiddle newMiddle before after
    beforeTokens afterTokens dictionary vocabulary edit image.1 hj hop ha hrow hx hold hdecode hcontrol hhigh hjobs
    hbit hcompiled hcut hbeforeTokens hafterTokens hbeforeLen hn hrows hR hbank hw h2j h2H hcursor hmode
    hbankWidth hpatch u hfringe hdegree hword hwidth hprepared
