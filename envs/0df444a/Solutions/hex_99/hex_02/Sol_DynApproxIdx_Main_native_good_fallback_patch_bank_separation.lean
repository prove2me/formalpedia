-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_fallback_patch_bank_separation
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T01:43:24.078342+00:00
-- url     : https://prove2.me/submissions/bbbbef5c-91d4-490f-aef3-7d31a7fd731f

import Definitions.hex_ba.hex_6b.Def_DynApproxIdx_Main_NativeGoodFallbackPatchBankSeparation

open DynApproxIdx.Main NativeGoodFallbackPatchBankSeparation NativeAdvanceEditPatchHeader
open NativeEnterRejectedMode NativeRunBoundaries

theorem solution : NativeGoodFallbackPatchBankSeparation.Spec := by
  intro parseU fallbackU phase lower hscale hlower
  have hmod : phase % 2 ≤ 1 := by
    have h := Nat.mod_lt phase (by omega : 0 < 2)
    omega
  have hsub : 2*parseU ≤ NativeEnterRejectedMode.width fallbackU := by
    dsimp [NativeEnterRejectedMode.width]
    omega
  have hprod : 2*parseU*(phase % 2) ≤ 2*parseU := by
    simpa using Nat.mul_le_mul_left (2*parseU) hmod
  have hleft : oldEnd (bank parseU fallbackU) parseU phase ≤
      NativeEnterRejectedMode.width fallbackU + parseU := by
    dsimp [oldEnd, bankBase, bank, NativeEnterRejectedMode.width]
    omega
  have hright : NativeEnterRejectedMode.width fallbackU + parseU ≤
      NativeEnterRejectedMode.middle fallbackU - 3*lower.toList.length := by
    dsimp [NativeEnterRejectedMode.width, NativeEnterRejectedMode.middle]
    omega
  exact le_trans hleft hright
