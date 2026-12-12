-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_edit_ingress
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T23:33:08.340707+00:00
-- url     : https://prove2.me/submissions/36ecf754-a3ed-4cb9-b74f-d5e61d506096

import Theorems.hex_d3.hex_26.Thm_DynApproxIdx_Main_native_rejected_live_edit_ready
import Definitions.hex_d9.hex_cb.Def_DynApproxIdx_Main_NativeGoodEditIngress

open DynApproxIdx.Main
open RangeTree.RAM NativeLetterIngress NativeRawBaseEdit NativeRejectedLive
open NativeGoodEditIngress NativeRejectedHardQuery NativeFallbackEditFrame
open NativeRunRejectedEdit
open NativeEnterRejectedMode (width middle descriptor)

theorem solution : NativeGoodEditIngress.Spec := by
  intro R U inv B top i t L old T e s hgood valid radixFit roomBound reserve
    s' sTag sPos sRaw
  have hLive : NativeRejectedLive.Live R U inv B top t L old T s' := by
    simpa [GoodLive, s', flagCell] using hgood.2
  have hready := native_rejected_live_edit_ready R U inv B top i t L old T e s'
    hLive valid radixFit roomBound reserve sTag sPos sRaw
  let u := (((s'.put 48 inv).put 47 (width U)).put 58 (middle U)).put 59 (descriptor U)
  have u48 : u.mem 48 = inv := by simp [u, NatState.put]
  have u47 : u.mem 47 = width U := by simp [u, NatState.put]
  have u58 : u.mem 58 = middle U := by simp [u, NatState.put]
  have u59 : u.mem 59 = descriptor U := by simp [u, NatState.put]
  have uframe : ∀ j, j ∉ 63 :: editRegisters → u.mem j = s'.mem j := by
    intro j hj
    have hregs : j ∉ editRegisters := by
      intro hm
      apply hj
      simp [hm]
    simp [editRegisters] at hregs
    simp [u, NatState.put, Function.update_of_ne hregs.1, Function.update_of_ne hregs.2.1,
      Function.update_of_ne hregs.2.2.1, Function.update_of_ne hregs.2.2.2]
  have hsetup := hready.setup u u48 u47 u58 u59 uframe
  exact ⟨u, u48, u47, u58, u59, uframe, hsetup⟩

