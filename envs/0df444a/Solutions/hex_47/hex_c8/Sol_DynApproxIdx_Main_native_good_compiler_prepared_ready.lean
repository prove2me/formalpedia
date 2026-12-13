-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_compiler_prepared_ready
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T06:03:28.423813+00:00
-- url     : https://prove2.me/submissions/749f08d8-37e5-489c-aec2-d8cc028a0f76

import Definitions.hex_ab.hex_c0.Def_DynApproxIdx_Main_NativeGoodCompilerPreparedReady
import Theorems.hex_6d.hex_de.Thm_DynApproxIdx_Main_native_good_prepared_origin_floor_from_bank_frame
import Theorems.hex_ea.hex_06.Thm_DynApproxIdx_Main_native_good_prepared_ready_from_facts

open DynApproxIdx.Main
open DynBrooks TemporarySideJournal FixedScaleController DirectoryParseRepair
open NativeParseLevels NativeParseLevelsNoLetter NativeParseLevelsInit
open NativeExecuteEditLayer NativeParseLevelsCompilerScheduleReadyNoLetter
open NativeGoodPreparedOriginFloorFromBankFrame NativeGoodPreparedReadyFromFacts NativeGoodCompilerPreparedReady
open NativePrepareEditPatchBuffers NativeExecutePatchPair NativeExecutePatchPairOrigin
open NativeNumericFormation NativeMeasuredSplice OrderedNameTable DualPatchFringes RangeTree.RAM
open SignatureArena SignatureProvenance

theorem solution : NativeGoodCompilerPreparedReady.Spec := by
  intro w σ R B jobs U H ops arenas c p D top rows xs dones decs names j op i bo bn before after width side
    hArenas image hhigh hU htop hj hOp hUeq hCut hBo hBn hOriginal hDecode hName hBefore hAfter hWidth hSide
    hDictionary hRoot hbo hbn hPair
  intro d hStable hCoin v hBank z hResult
  have hPrep : NativePrepareEditPatchBuffers.Result p.op U i bo bn (xs j) (decs j) (names j)
      before after width side (TemporarySideJournal.observe v) (TemporarySideJournal.observe z) := by
    simpa [hUeq, hCut, hBo, hBn, hOriginal, hDecode, hName, hBefore, hAfter, hWidth, hSide] using hResult
  have hFloor := native_good_prepared_origin_floor_from_bank_frame
    R B jobs U H ops arenas c d v z p D top rows xs dones decs names j p.op i bo bn p.root p.dictionary
    before after width side hArenas image hhigh hU htop hj hStable hBank hbo hbn hPrep hDictionary (hRoot z)
  have hReady := hPair d hStable hCoin v hBank z hResult
  exact (native_good_prepared_ready_from_facts σ p v z hResult hReady hFloor) hResult

