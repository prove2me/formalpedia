-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_fallback_patch_bank_window
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T01:48:10.281512+00:00
-- url     : https://prove2.me/submissions/90b96d27-4993-4c65-89dd-64c0e5f019a2

import Definitions.hex_98.hex_54.Def_DynApproxIdx_Main_NativeGoodFallbackPatchBankWindow

open DynApproxIdx.Main NativeGoodFallbackPatchBankWindow NativeAdvanceEditPatchHeader
open NativeEnterRejectedMode NativeRunBoundaries

theorem solution : NativeGoodFallbackPatchBankWindow.Spec := by
  intro parseU fallbackU phase n lower hscale hlower hsize
  have hmod : phase % 2 ≤ 1 := by
    have h := Nat.mod_lt phase (by omega : 0 < 2)
    omega
  have hprod : 2*parseU*(phase % 2) ≤ 2*parseU := by
    simpa using Nat.mul_le_mul_left (2*parseU) hmod
  have hlarge : parseU + 4 + 2*parseU*(phase%2) ≤ middle fallbackU := by
    dsimp [middle]
    omega
  have hbankBase : bank parseU fallbackU phase + 2*parseU*(phase%2) =
      middle fallbackU - parseU - 4 := by
    dsimp [bank]
    omega
  have hold : oldEnd (bank parseU fallbackU phase) parseU phase =
      middle fallbackU - 4 := by
    simp [oldEnd, bankBase, hbankBase]
    omega
  have hnew : newEnd (bank parseU fallbackU phase) parseU phase =
      middle fallbackU + parseU - 4 := by
    simp [newEnd, bankBase, hbankBase]
    omega
  constructor
  · rw [hold]
    omega
  · rw [hnew]
    omega
