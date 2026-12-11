-- Prove2me | solution 1 for DynApproxIdx.Main.native_parse_levels_compiler_plan_no_letter
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T22:04:41.381645+00:00
-- url     : https://prove2.me/submissions/f1403c44-9582-496b-b9ed-080327261491

import Definitions.hex_28.hex_43.Def_DynApproxIdx_Main_NativeParseLevelsCompilerPlanNoLetter
import Theorems.hex_79.hex_ec.Thm_DynApproxIdx_Main_native_parse_levels_compiler_input_no_letter
import Theorems.hex_57.hex_69.Thm_DynApproxIdx_Main_native_parse_levels_plan_seed

open DynApproxIdx.Main
open DirectoryParseRepair NativeParseLevels NativeParseLevelsNoLetter
open NativeParseLevelsPlanSeed NativeParseLevelsCompilerInputNoLetter NativeParseLevelsCompilerPlanNoLetter
open NativeEditDirectoryStep NativeExecuteEditLayer NativeFinishEditPatch NativeNumericFormation
open NativeMeasuredSplice OrderedNameTable RangeTree.RAM MeasuredParseEndpoints

theorem solution : NativeParseLevelsCompilerPlanNoLetter.Spec := by
  intro ops arenas D H top U rows xs dones decs names state j op a q row x i n bitBase width side rs old
    radix root bank decode name oldMiddle newMiddle before after beforeTokens afterTokens dictionary vocabulary edit
    himage hj hop ha hrow hx hold hdecode hcontrol hhigh hjobs hbit hphysical hcut hbeforeTokens hafterTokens
    hbeforeLen hn hrows
  have hinput := native_parse_levels_compiler_input_no_letter ops arenas D H top U rows xs dones decs names state
    j op a row x q bitBase i n width side rs old himage hj hop ha hrow hx hold hcontrol hhigh hjobs hbit hphysical
  obtain ⟨p, hp, _, _, _, _, _, _, _, _, _, _, _, haligned, hdir⟩ :=
    native_parse_levels_plan_seed ops arenas D H top U rows xs dones decs names state j op a q row x i n
      width side rs old state radix root bank decode name oldMiddle newMiddle before after beforeTokens afterTokens
      dictionary vocabulary edit himage.1 hinput hj hop ha hrow hx hold hdecode hcut hbeforeTokens hafterTokens
      hbeforeLen hn hrows
  exact ⟨p, hp, haligned, hdir⟩
