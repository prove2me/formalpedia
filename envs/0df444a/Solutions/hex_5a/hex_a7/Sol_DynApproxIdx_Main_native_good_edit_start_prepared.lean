-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_edit_start_prepared
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-12T01:36:50.821335+00:00
-- url     : https://prove2.me/submissions/d7a9950d-a626-4972-a72b-105006d2137d

import Definitions.hex_aa.hex_60.Def_DynApproxIdx_Main_NativeGoodEditStartPrepared
import Theorems.hex_d7.hex_29.Thm_DynApproxIdx_Main_native_good_edit_letter_start
import Theorems.hex_29.hex_cb.Thm_DynApproxIdx_Main_native_start_measured_edit_directory

open DynApproxIdx.Main
open RangeTree.RAM NativeLetterIngress NativeGoodEditIngress NativeRawBaseEdit
open NativeGoodEditLetterStart NativeGoodEditStartPrepared NativeGoodEditIngressProgram
open NativeRejectedHardQuery NativeEnterRejectedMode DualPatchFringes NativeStartEditDirectory
open FixedScaleController (directory)

theorem solution : NativeGoodEditStartPrepared.Spec := by
  intro R U inv B top i t L old T e s hgood valid radixFit roomBound reserve
    s' sTag sPos sRaw oldPtr newPtr
  obtain ⟨s₀, ingressRun, setup, oldMid, newMid, middleEq⟩ :=
    native_good_edit_letter_start R U inv B top i t L old T e s hgood valid radixFit
      roomBound reserve sTag sPos sRaw oldPtr newPtr
  have ingressInput : NativeLetterIngress.Input R B top (width U)
      (NativeStartEditDirectory.middle e (middle U) (middle U)) (descriptor U) inv
      (s'.mem directory) i t L e (old.map SignatureArena.encode) T s₀ := by
    simpa [middleEq, s'] using setup.ingress
  have prepared := native_start_measured_edit_directory.1 R B top (width U)
    (middle U) (middle U) (descriptor U) inv (s'.mem directory) i t L e
    (old.map SignatureArena.encode) T s₀ ingressInput oldMid newMid
  obtain ⟨cost, words, u, d, L', costBound, wordBound, startRun,
    inputEq, outputEq, result⟩ := prepared
  refine ⟨cost, words, s₀, u, d, L', costBound, wordBound, ?_, result⟩
  exact Executes.seq ingressRun startRun
