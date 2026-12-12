-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_empty_first_prepared_buffers_constant_bound
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-12T17:19:55.860512+00:00
-- url     : https://prove2.me/submissions/53047507-428e-4fcf-961f-99b852ea0a5c

import Definitions.hex_a1.hex_2c.Def_DynApproxIdx_Main_NativeGoodEmptyFirstPreparedBuffersConstantBound
import Theorems.hex_a5.hex_ea.Thm_DynApproxIdx_Main_native_good_empty_first_prepared_buffers


open DynApproxIdx.Main
open NativeGoodEmptyFirstPreparedBuffersConstantBound NativeGoodEmptyFirstPreparedBuffers
open NativeGoodEmptyCanonicalWindow NativeGoodEmptyCompilerModeInput
open NativeParseLevelsNoLetter NativeParseLevels NativeParseLevelsInit
open NativeGoodTextImage NativeStartEditDirectory NativeGoodEditIngressProgram
open NativeGoodEmptyLiveSeed NativeEnterRejectedMode NativeLetterIngress
open NativeNumericFormation NativeMeasuredSplice DirectoryParseRepair MeasuredSpliceCompanion
open NativePatchRelay DualPatchFringes NativePrepareEditPatchBuffers NativeEditLayerOriginFit
open FixedScaleController (PassRow header)
open OrderedNameTable RangeTree.RAM

theorem solution : NativeGoodEmptyFirstPreparedBuffersConstantBound.Spec := by
  intro w sc M X E N C D H parseU ops arenas coins m textImage
  intro R B jobs parseTop rows xs dones decs names parseNames initial high fallbackU inv top i e s0 raw final words L'
  intro image hx hParseU hArenas hTop hFallback hInv hH ingress prepared
  intro hD hHmem hFBmem hsum hzero hmid hR hsep hUFit a hiFit holdFit hnewFit hArenaRoom
  rcases native_good_empty_first_prepared_buffers w sc M X E N C D H parseU ops arenas coins m textImage
      R B jobs parseTop rows xs dones decs names parseNames initial high fallbackU inv top i e s0 raw final words L'
      image hx hParseU hArenas hTop hFallback hInv hH ingress prepared
      hD hHmem hFBmem hsum hzero hmid hR hsep hUFit hiFit holdFit hnewFit hArenaRoom with
    ⟨bo, bn, d', k, dOut, hloc, hsetup, hbound, hrun, hresult⟩
  refine ⟨bo, bn, d', k, dOut, hloc, hsetup, ?_, hrun, hresult⟩
  simpa [NativePrepareEditPatchBuffers.budget, NativeEditFringes.levels, DualPatchFringes.form] using hbound
