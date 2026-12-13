-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_prepared_origin_floor_from_bank_frame
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T05:54:24.864661+00:00
-- url     : https://prove2.me/submissions/10e1ef7d-edc6-4fa2-a8f6-fb2899cb9c11

import Definitions.hex_49.hex_d0.Def_DynApproxIdx_Main_NativeGoodPreparedOriginFloorFromBankFrame
import Theorems.hex_95.hex_d5.Thm_DynApproxIdx_Main_native_good_bank_frame_preserves_parse_image
import Theorems.hex_62.hex_e4.Thm_DynApproxIdx_Main_native_good_prepared_image_origin_floor

open DynApproxIdx.Main
open DynBrooks TemporarySideJournal FixedScaleController DirectoryParseRepair
open NativeParseLevels NativeParseLevelsNoLetter NativeParseLevelsInit
open NativeExecuteEditLayer NativeGoodBankFramePreservesParseImage NativeGoodPreparedImageOriginFloor
open NativeGoodPreparedOriginFloorFromBankFrame NativePrepareEditPatchBuffers
open NativeNumericFormation NativeMeasuredSplice OrderedNameTable DualPatchFringes RangeTree.RAM
open SignatureArena SignatureProvenance

theorem solution :
    NativeGoodPreparedOriginFloorFromBankFrame.Spec := by
  intro w R B jobs U H ops arenas c d v z p D top rows xs dones decs names j op i bo bn root dictionary
    before after width side hArenas image hhigh hU htop hj hStable hBank hbo hbn hResult hDictionary hRoot
  have imageAtV := native_good_bank_frame_preserves_parse_image
    R B jobs U H ops arenas c d v p D top rows xs dones decs names hArenas image hhigh hU hStable hBank
  exact native_good_prepared_image_origin_floor R B jobs U H ops arenas hArenas D top rows xs dones decs names
    (TemporarySideJournal.observe v) (TemporarySideJournal.observe z) j op i bo bn root dictionary
    before after width side imageAtV hj hhigh imageAtV.1.1.directory hU htop hbo hbn hResult hDictionary hRoot

