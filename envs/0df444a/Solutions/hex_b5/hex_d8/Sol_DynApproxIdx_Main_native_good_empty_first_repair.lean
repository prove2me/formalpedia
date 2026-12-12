-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_empty_first_repair
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-12T16:42:12.05501+00:00
-- url     : https://prove2.me/submissions/fef95623-c6cc-4267-a542-ace183cbb6eb

import Definitions.hex_ce.hex_53.Def_DynApproxIdx_Main_NativeGoodEmptyFirstRepair
import Theorems.hex_9b.hex_42.Thm_DynApproxIdx_Main_native_good_empty_first_edit_parse_image
import Theorems.hex_c5.hex_8c.Thm_DynApproxIdx_Main_native_good_empty_canonical_window
import Theorems.hex_4e.hex_65.Thm_DynApproxIdx_Main_native_good_empty_compiler_mode_input

open DynApproxIdx.Main
open NativeGoodEmptyFirstRepair NativeGoodEmptyFirstEditParseImage
open NativeGoodEmptyCanonicalWindow NativeGoodEmptyCompilerModeInput
open NativeGoodCanonicalEditStartPrepared NativeParseLevelsNoLetter NativeParseLevels
open NativeParseLevelsInit NativeGoodTextImage NativeStartEditDirectory NativeGoodEditIngressProgram
open NativeGoodEmptyLiveSeed NativeEnterRejectedMode NativeLetterIngress
open NativeNumericFormation NativeMeasuredSplice DirectoryParseRepair MeasuredSpliceCompanion
open NativePatchRelay DualPatchFringes
open FixedScaleController (PassRow header)
open OrderedNameTable RangeTree.RAM

theorem solution : NativeGoodEmptyFirstRepair.Spec := by
  intro w sc M X E N C D H parseU ops arenas coins m textImage
  intro R B jobs parseTop rows xs dones decs names parseNames initial high fallbackU inv top i e s0 raw final words L'
  intro image hx hParseU hArenas hTop hFallback hInv hH ingress prepared
  intro hD hHmem hFBmem hsum hzero hmid hR hsep hUFit a hiFit holdFit hnewFit hArenaRoom
  have imageFinal := native_good_empty_first_edit_parse_image R B jobs parseU H ops arenas
    D parseTop rows xs dones decs names initial high fallbackU inv top i e s0 raw final words L'
    image hParseU hArenas hTop hFallback hInv hH ingress prepared
  have window := native_good_empty_canonical_window w sc M X E N C D H parseU ops arenas
    coins m textImage R B top (NativeEnterRejectedMode.width fallbackU)
    (NativeEnterRejectedMode.middle fallbackU) (NativeEnterRejectedMode.middle fallbackU)
    (NativeEnterRejectedMode.descriptor fallbackU) inv i e s0 raw final words L' prepared parseNames
  exact native_good_empty_compiler_mode_input ops parseNames e i
    (NativeEnterRejectedMode.middle fallbackU) raw final L' window
    R B top (NativeEnterRejectedMode.width fallbackU)
    (NativeEnterRejectedMode.descriptor fallbackU) inv [] s0 words prepared
    arenas D H parseTop parseU fallbackU rows xs dones decs names imageFinal high hH hx hParseU
    hUFit hD hHmem hFBmem hsum hzero hmid hR hsep hiFit holdFit hnewFit hArenaRoom

