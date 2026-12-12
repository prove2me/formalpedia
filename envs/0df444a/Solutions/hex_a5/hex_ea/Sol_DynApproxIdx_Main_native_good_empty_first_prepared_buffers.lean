-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_empty_first_prepared_buffers
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-12T17:10:44.948991+00:00
-- url     : https://prove2.me/submissions/24e9b5e8-6950-4490-a877-ddb7a7688e99

import Definitions.hex_f6.hex_b0.Def_DynApproxIdx_Main_NativeGoodEmptyFirstPreparedBuffers
import Theorems.hex_b5.hex_d8.Thm_DynApproxIdx_Main_native_good_empty_first_repair
import Theorems.hex_4d.hex_37.Thm_DynApproxIdx_Main_native_prepare_edit_patch_buffers
import Theorems.hex_ad.hex_94.Thm_DynApproxIdx_Main_native_edit_layer_origin_fit


open DynApproxIdx.Main
open NativeGoodEmptyFirstPreparedBuffers NativeGoodEmptyFirstRepair
open NativeGoodEmptyCanonicalWindow NativeGoodEmptyCompilerModeInput
open NativeGoodCanonicalEditStartPrepared NativeParseLevelsNoLetter NativeParseLevels NativeParseLevelsInit
open NativeGoodTextImage NativeStartEditDirectory NativeGoodEditIngressProgram
open NativeGoodEmptyLiveSeed NativeEnterRejectedMode NativeLetterIngress
open NativeNumericFormation NativeMeasuredSplice DirectoryParseRepair MeasuredSpliceCompanion
open NativePatchRelay DualPatchFringes NativePrepareEditPatchBuffers NativeEditLayerOriginFit
open FixedScaleController (PassRow header)
open OrderedNameTable RangeTree.RAM

theorem solution : NativeGoodEmptyFirstPreparedBuffers.Spec := by
  intro w sc M X E N C D H parseU ops arenas coins m textImage
  intro R B jobs parseTop rows xs dones decs names parseNames initial high fallbackU inv top i e s0 raw final words L'
  intro image hx hParseU hArenas hTop hFallback hInv hH ingress prepared
  intro hD hHmem hFBmem hsum hzero hmid hR hsep hUFit a hiFit holdFit hnewFit hArenaRoom
  rcases native_good_empty_first_repair w sc M X E N C D H parseU ops arenas coins m textImage
      R B jobs parseTop rows xs dones decs names parseNames initial high fallbackU inv top i e s0 raw final words L'
      image hx hParseU hArenas hTop hFallback hInv hH ingress prepared
      hD hHmem hFBmem hsum hzero hmid hR hsep hUFit hiFit holdFit hnewFit hArenaRoom with
    ⟨bo, bn, d', hloc, hsetup, input⟩
  have origin : NativePrepareEditPatchBuffers.origin (ops 0) (none : Table) (decs 0) i < a.R := by
    simpa [NativePrepareEditPatchBuffers.origin, NativeEditFringes.origin, NativeEditFringes.sequence, DualPatchFringes.form] using
      native_edit_layer_origin_fit (ops 0) [] i a.R hiFit
  rcases native_prepare_edit_patch_buffers (ops 0) a D 0 H parseTop parseU (rows 0) none
      (NativeParseLevels.doneAt ops dones 0) (decs 0) (names 0) i bo bn
      (List.replicate e.oldLength (raw.mem 56)) (List.replicate e.newLength (raw.mem 56))
      (NativePatchRelay.spelling L') (fun _ => false) d' input origin with
    ⟨room, k, dOut, hbound, hrun, hresult⟩
  exact ⟨bo, bn, d', k, dOut, hloc, hsetup, hbound, hrun, hresult⟩
