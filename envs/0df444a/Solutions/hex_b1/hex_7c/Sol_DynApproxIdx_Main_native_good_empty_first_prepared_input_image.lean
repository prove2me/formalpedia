-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_empty_first_prepared_input_image
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-12T18:10:33.34693+00:00
-- url     : https://prove2.me/submissions/9738c828-0eeb-47e2-b9cf-1c67e4c7bbee

import Definitions.hex_3b.hex_db.Def_DynApproxIdx_Main_NativeGoodEmptyFirstPreparedInputImage
import Theorems.hex_b5.hex_d8.Thm_DynApproxIdx_Main_native_good_empty_first_repair
import Theorems.hex_4d.hex_37.Thm_DynApproxIdx_Main_native_prepare_edit_patch_buffers
import Theorems.hex_ad.hex_94.Thm_DynApproxIdx_Main_native_edit_layer_origin_fit
import Theorems.hex_9b.hex_42.Thm_DynApproxIdx_Main_native_good_empty_first_edit_parse_image
import Theorems.hex_c5.hex_75.Thm_DynApproxIdx_Main_native_good_prepared_setup_buffers_preserve_image

open DynApproxIdx.Main
open NativeGoodEmptyFirstPreparedInputImage NativeGoodEmptyFirstRepair
open NativeGoodEmptyFirstEditParseImage NativeGoodPreparedSetupBuffersPreserveImage
open NativeGoodEmptyCanonicalWindow NativeGoodEmptyCompilerModeInput
open NativeGoodCanonicalEditStartPrepared NativeParseLevelsNoLetter NativeParseLevels
open NativeParseLevelsInit NativeGoodTextImage NativeStartEditDirectory NativeGoodEditIngressProgram
open NativeGoodEmptyLiveSeed NativeEnterRejectedMode NativeLetterIngress
open NativeNumericFormation NativeMeasuredSplice DirectoryParseRepair MeasuredSpliceCompanion
open NativePatchRelay DualPatchFringes NativePrepareEditPatchBuffers NativeEditLayerOriginFit
open FixedScaleController (PassRow header)
open OrderedNameTable RangeTree.RAM

theorem solution : DynApproxIdx.Main.NativeGoodEmptyFirstPreparedInputImage.Spec := by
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
    simpa [NativePrepareEditPatchBuffers.origin, NativeEditFringes.origin, NativeEditFringes.sequence,
      DualPatchFringes.form] using native_edit_layer_origin_fit (ops 0) [] i a.R hiFit
  rcases native_prepare_edit_patch_buffers (ops 0) a D 0 H parseTop parseU (rows 0) none
      (NativeParseLevels.doneAt ops dones 0) (decs 0) (names 0) i bo bn
      (List.replicate e.oldLength (raw.mem 56)) (List.replicate e.newLength (raw.mem 56))
      (NativePatchRelay.spelling L') (fun _ => false) d' input origin with
    ⟨room, k, dOut, hbound, hrun, hresult⟩
  have imageFinal := native_good_empty_first_edit_parse_image R B jobs parseU H ops arenas
    D parseTop rows xs dones decs names initial high fallbackU inv top i e s0 raw final words L'
    image hParseU hArenas hTop hFallback hInv hH ingress prepared
  have hbo : DualPatchFringes.scratch parseU + 67 ≤ bo - 3 := by
    rcases hloc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have hbn : DualPatchFringes.scratch parseU + 67 ≤ bn - 3 := by
    rcases hloc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  rcases imageFinal.1.1.levels 0 hH with ⟨_, htopArena, hlimit, _, _, _, _, _, _, _, _, _, _, _, _⟩
  have htopU : parseTop ≤ parseU := by rw [← hlimit]; exact htopArena
  have imageOut := native_good_prepared_setup_buffers_preserve_image R B jobs parseU H ops arenas
    hArenas D parseTop rows xs dones decs names final d' dOut (ops 0) i bo bn
    (List.replicate e.oldLength (raw.mem 56)) (List.replicate e.newLength (raw.mem 56))
    (NativePatchRelay.spelling L') (fun _ => false) imageFinal high imageFinal.1.1.directory
    hParseU htopU hsetup hbo hbn (by simpa [hx] using hresult)
  exact ⟨bo, bn, d', k, dOut, hloc, hsetup, input, hbound, hrun, hresult, imageOut⟩

