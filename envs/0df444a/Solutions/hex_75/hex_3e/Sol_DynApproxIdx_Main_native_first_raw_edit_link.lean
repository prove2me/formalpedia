-- Prove2me | solution 1 for DynApproxIdx.Main.native_first_raw_edit_link
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-14T14:51:00.746516+00:00
-- url     : https://prove2.me/submissions/7f6a2e44-2c86-4733-8e70-ad62ea518a72

import Definitions.hex_32.hex_c7.Def_DynApproxIdx_Main_NativeFirstRawEditLink
import Theorems.hex_ea.hex_3e.Thm_DynApproxIdx_Main_native_first_raw_edit_run
import Theorems.hex_22.hex_ef.Thm_DynApproxIdx_Main_native_command_link

open DynApproxIdx.Main
open DynBrooks RangeTree.RAM
open NativeFirstRawEditLink
open FixedScaleController (observe header)
open NativeLetterIngress (Edit duration)
open NativeRawBaseEditMeaning (replacement)
open SignatureArena (spliceTicks)

theorem solution : NativeFirstRawEditLink.Spec := by
  intro s sc M N a w P η pc c e U inv top room hN hLetter hScale ready fits entry placed
  let source := observe c
  obtain ⟨cost,endAt,id,z,L,trace,budget,endBound,endWidth,len,root,live,inp,out,frame⟩ :=
    native_first_raw_edit_run.1 s sc M N a source room hN hLetter ready.scale hScale
      ready.dictionary ready.root ready.length ready.flag ready.tag ready.position ready.letter
  obtain ⟨ticks,tickBound,hPc,endpoint,early,peak⟩ :=
    native_command_link command native_first_raw_edit_run.2 sc w fits source z cost trace P η pc c entry
      placed ⟨fun _ _=>rfl,rfl,rfl⟩
  have costConstant : cost ≤
      14+(duration none none (.insertion 0)+35+spliceTicks none (replacement (.insertion 0) 0) 0 0) := by
    change cost ≤ 14+(duration none none e + 35 + spliceTicks none (replacement e id) 0 0) at budget
    exact budget
  have workBound : ticks ≤ work := tickBound.trans (Nat.mul_le_mul_left _ costConstant)
  have root' : 0 < ((DynBrooks.run P η c ticks).mem (header+9)).toNat := by
    change 0 < ((view (DynBrooks.run P η c ticks)).mem (header+9)).toNat
    rw [endpoint.mem (header+9) (Or.inr (by decide))]
    exact root
  exact ⟨ticks,endAt,id,z,L,workBound,hPc,endpoint,endBound,endWidth,len,root',live,
    endpoint.input.trans (inp.trans ready.input),endpoint.output.trans out,frame,early,peak⟩
