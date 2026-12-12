-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_empty_first_prepared_buffers_total_bound
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-12T17:25:39.605088+00:00
-- url     : https://prove2.me/submissions/856d30a3-1854-4e9e-854f-66b70f7d10f8

import Definitions.hex_a6.hex_11.Def_DynApproxIdx_Main_NativeGoodEmptyFirstPreparedBuffersTotalBound
import Theorems.hex_60.hex_ab.Thm_DynApproxIdx_Main_native_good_empty_first_prepared_buffers_constant_bound


open DynApproxIdx.Main
open NativeGoodEmptyFirstPreparedBuffersTotalBound NativeGoodEmptyFirstPreparedBuffersConstantBound
open NativeGoodEmptyCanonicalWindow NativeGoodEmptyCompilerModeInput
open NativeParseLevelsNoLetter NativeParseLevels NativeParseLevelsInit
open NativeGoodTextImage NativeStartEditDirectory NativeGoodEditIngressProgram
open NativeGoodEmptyLiveSeed NativeEnterRejectedMode NativeLetterIngress
open NativeNumericFormation NativeMeasuredSplice DirectoryParseRepair MeasuredSpliceCompanion
open NativePatchRelay DualPatchFringes NativePrepareEditPatchBuffers NativeEditLayerOriginFit
open FixedScaleController (PassRow header)
open OrderedNameTable RangeTree.RAM

theorem solution : NativeGoodEmptyFirstPreparedBuffersTotalBound.Spec := by
  intro w sc M X E N C D H parseU ops arenas coins m textImage
  intro R B jobs parseTop rows xs dones decs names parseNames initial high fallbackU inv top i e s0 raw final words L'
  intro image hx hParseU hArenas hTop hFallback hInv hH ingress prepared
  intro hD hHmem hFBmem hsum hzero hmid hR hsep hUFit a hiFit holdFit hnewFit hArenaRoom
  rcases native_good_empty_first_prepared_buffers_constant_bound w sc M X E N C D H parseU ops arenas coins m textImage
      R B jobs parseTop rows xs dones decs names parseNames initial high fallbackU inv top i e s0 raw final words L'
      image hx hParseU hArenas hTop hFallback hInv hH ingress prepared
      hD hHmem hFBmem hsum hzero hmid hR hsep hUFit hiFit holdFit hnewFit hArenaRoom with
    ⟨bo, bn, d', k, dOut, hloc, hsetup, hbound, hprep, hresult⟩
  have arenaEq : a.R = R := by
    change (NativeParseLevels.arenaAt ops arenas 0).R = R
    cases hk : NativeParseInfo.kind (ops 0) <;> simp [NativeParseLevels.arenaAt, hArenas, NativeParseLevelsInit.arenas, hk]
  have hprepR : BEval R (NativePrepareEditPatchBuffers.program (ops 0)) d' k dOut := by
    rw [← arenaEq]
    exact hprep
  have hcombined : BEval R (Cmd.seq
      (Cmd.seq (NativeGoodDistinctPointerInstall.program bo bn)
        (.store (.lit (header + 7)) (.lit parseU)))
      (NativePrepareEditPatchBuffers.program (ops 0))) final (3 + k) dOut :=
    .seq hsetup hprepR
  have htotal : 3 + k ≤ 182 := by omega
  exact ⟨bo, bn, d', k, dOut, hloc, hsetup, hbound, hprep, hcombined, htotal, hresult⟩
