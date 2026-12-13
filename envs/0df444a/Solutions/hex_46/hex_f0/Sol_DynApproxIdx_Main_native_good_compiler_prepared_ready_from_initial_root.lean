-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_compiler_prepared_ready_from_initial_root
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T06:14:37.701675+00:00
-- url     : https://prove2.me/submissions/8bb9cdb9-9008-458f-8581-a866521c6366

import Definitions.hex_12.hex_93.Def_DynApproxIdx_Main_NativeGoodCompilerPreparedReadyFromInitialRoot
import Theorems.hex_6d.hex_de.Thm_DynApproxIdx_Main_native_good_prepared_origin_floor_from_bank_frame
import Theorems.hex_ea.hex_06.Thm_DynApproxIdx_Main_native_good_prepared_ready_from_facts
import Theorems.hex_7a.hex_00.Thm_DynApproxIdx_Main_native_good_prepared_root_stable

open DynApproxIdx.Main
open DynBrooks TemporarySideJournal FixedScaleController DirectoryParseRepair
open NativeParseLevels NativeParseLevelsNoLetter NativeParseLevelsInit
open NativeExecuteEditLayer NativeParseLevelsCompilerScheduleReadyNoLetter
open NativeGoodPreparedOriginFloorFromBankFrame NativeGoodPreparedReadyFromFacts NativeGoodCompilerPreparedReadyFromInitialRoot
open NativeGoodPreparedRootStable
open NativePrepareEditPatchBuffers NativeExecutePatchPair NativeExecutePatchPairOrigin
open NativeNumericFormation NativeMeasuredSplice OrderedNameTable DualPatchFringes RangeTree.RAM
open SignatureArena SignatureProvenance

theorem solution : NativeGoodCompilerPreparedReadyFromInitialRoot.Spec := by
  intro w σ R B jobs U H ops arenas c p D top rows xs dones decs names j op i bo bn before after width side
    hArenas image hhigh hU htop hj hOp hUeq hCut hBo hBn hOriginal hDecode hName hBefore hAfter hWidth hSide
    hDictionary hRoot hbo hbn hPair
  intro d hStable hCoin v hBank z hResult
  have hPrep : NativePrepareEditPatchBuffers.Result p.op U i bo bn (xs j) (decs j) (names j)
      before after width side (TemporarySideJournal.observe v) (TemporarySideJournal.observe z) := by
    simpa [hUeq, hCut, hBo, hBn, hOriginal, hDecode, hName, hBefore, hAfter, hWidth, hSide] using hResult
  have hRootZ := native_good_prepared_root_stable H D top U j ops arenas c d v z p rows xs dones decs names
    p.op i bo bn p.root before after width side image hj htop hStable hBank hbo hbn hPrep hRoot
  have hFloor := native_good_prepared_origin_floor_from_bank_frame
    R B jobs U H ops arenas c d v z p D top rows xs dones decs names j p.op i bo bn p.root p.dictionary
    before after width side hArenas image hhigh hU htop hj hStable hBank hbo hbn hPrep hDictionary hRootZ
  have hReady := hPair d hStable hCoin v hBank z hResult
  exact (native_good_prepared_ready_from_facts σ p v z hResult hReady hFloor) hResult

