-- Prove2me | solution 1 for DynApproxIdx.Main.native_parse_levels_compiler_plan_origin_ready
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T20:20:43.80881+00:00
-- url     : https://prove2.me/submissions/6a4dfe3c-f092-47db-98a2-b153cd8ca32f

import Definitions.hex_3b.hex_a7.Def_DynApproxIdx_Main_NativeParseLevelsCompilerPlanOriginReady
import Theorems.hex_0c.hex_20.Thm_DynApproxIdx_Main_native_parse_levels_compiler_input
import Theorems.hex_7a.hex_3d.Thm_DynApproxIdx_Main_native_parse_levels_plan_bank_ready
import Theorems.hex_95.hex_a7.Thm_DynApproxIdx_Main_native_edit_layer_bankframe_parent_ready_at

namespace DynApproxIdx.Main
open FixedScaleController TemporarySideJournal DirectoryParseRepair NativeParseLevels
open NativeParseLevelsSoundAdvance NativeParseLevelsCompilerInput NativeParseLevelsPlanSeed
open NativeParseLevelsPlanBankReady NativeParseLevelsCompilerPlanBankReady
open NativeEditDirectoryStep NativeExecuteEditLayer NativeExecuteEditLayerOrigin NativeFinishEditPatch NativeNumericFormation
open NativeAdvanceEditPatchHeader DualPatchFringes NativePrepareEditPatchBuffers NativeExecutePatchPair NativeExecutePatchPairOrigin
open NativeEditLayerBankFrameParentReadyAt DynBrooks RangeTree.RAM NativeMeasuredSplice MeasuredParseEndpoints

theorem native_parse_levels_compiler_plan_origin_ready :
    NativeParseLevelsCompilerPlanOriginReady.Spec := by
  intro w σ ops arenas D H top U rows xs dones decs names j op a q bitBase row x i n width side rs old c
    radix root bank decode name oldMiddle newMiddle before after beforeTokens afterTokens dictionary vocabulary edit
    image hj hop ha hrow hx hold hdecode hcontrol hhigh hjobs hbit hcompiled hcut hbeforeTokens hafterTokens
    hbeforeLen hn hrows hR hbank hw h2j h2H hcursor hmode hbankWidth hpatch u plan
    hfringe hdegree hword hwidth hprepared hpreparedOrigin
  have hinput : DirectoryParseRepair.Input (NativeParseInfo.kind op) a j H D top U q row x i n width side rs old
      (TemporarySideJournal.observe c) :=
    native_parse_levels_compiler_input ops arenas D H top U rows xs dones decs names
      (TemporarySideJournal.observe c) j op a row x q bitBase i n width side rs old image hj hop ha hrow hx hold
      hcontrol hhigh hjobs hbit hcompiled
  obtain ⟨p, hp, haligned, hguard, hbankReady⟩ :=
    native_parse_levels_plan_bank_ready σ ops arenas D H top U rows xs dones decs names j op a q row x i n
      width side rs old c radix root bank decode name oldMiddle newMiddle before after beforeTokens afterTokens
      dictionary vocabulary edit image hinput hj hop ha hrow hx hold hdecode hcut hbeforeTokens hafterTokens
      hbeforeLen hn hrows hR hbank hw h2j h2H hcursor hmode hbankWidth hpatch
  subst p
  have hparent := native_edit_layer_bankframe_parent_ready_at σ plan c u image.1.directory
    hhigh hfringe hdegree hword (fun d hd => by
      rcases hwidth d hd with ⟨hready, _⟩
      rcases hprepared d hd with ⟨horiginReady, hfloor⟩
      exact ⟨hready, horiginReady, hfloor⟩) hpreparedOrigin
  exact ⟨plan, rfl, haligned, hguard, hbankReady, hparent⟩

end DynApproxIdx.Main

theorem solution : DynApproxIdx.Main.NativeParseLevelsCompilerPlanOriginReady.Spec := by
  exact DynApproxIdx.Main.native_parse_levels_compiler_plan_origin_ready
