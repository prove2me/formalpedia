-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_handler_core_bounded_edit_code
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T21:50:15.870678+00:00
-- url     : https://prove2.me/submissions/c6e682e1-1cf6-4070-9c32-94df5c88eb3a

import Definitions.hex_25.hex_1e.Def_DynApproxIdx_Main_NativeGoodHandlerCoreBoundedEditCode
import Theorems.hex_3f.hex_76.Thm_DynApproxIdx_Main_native_good_handler_core_bounded_update_layout
import Theorems.hex_63.hex_7c.Thm_DynApproxIdx_Main_native_good_handler_core_bounded_layout

open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.FixedScaleDispatch (startPc endPc commitPc)
open DynApproxIdx.Main.NativeGoodHandlerCoreBounded (machineOf)
open DynApproxIdx.Main.NativeBoundedInstallUpdateHandlers (updates goodEntry rejectedEntry)
open DynApproxIdx.Main.NativeBoundedFixedScaleResidualDispatch (Code)
open DynApproxIdx.Main.NativeFallbackEditFrame (base)
open DynApproxIdx.Main.NativeRejectedHardQuery (flagCell)

private theorem lengthCode (b : Block) (pc : ℕ) : (b.code pc).length=b.size := by
  induction b generalizing pc <;> simp [Block.code,Block.size, *] <;> omega

private theorem atMiddle {P : Program} {pc : ℕ} {a b c : Program}
    (h : At P pc (a++b++c)) : At P (pc+a.length) b := by
  intro i hi
  have h' := h (a.length+i) (by simp only [List.length_append]; omega)
  rw [List.append_assoc,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
    List.getElem?_append_left hi] at h'
  simpa [Nat.add_assoc] using h'

private theorem atPrefix {P : Program} {pc : ℕ} {a b : Program}
    (h : At P pc (a++b)) : At P pc a := by
  intro i hi
  have h' := h i (by simp only [List.length_append]; omega)
  rw [List.getElem?_append_left hi] at h'
  exact h'

theorem solution : NativeGoodHandlerCoreBoundedEditCode.Spec := by
  intro levels power goodEdit goodQuery
  dsimp [NativeGoodHandlerCoreBoundedEditCode.Spec]
  let next:=startPc levels power
  let entry:=endPc next
  let ret:=commitPc next
  let rej:=rejectedEntry entry goodEdit
  let R:=machineOf levels power goodEdit goodQuery
  let good:=goodEdit (goodEntry entry)
  let gate:=NativeFallbackGate.code flagCell entry rej
  let up:=NativeBoundedInstallUpdateHandlers.updates ret goodEdit entry
  let raw:=NativeRunRejectedEdit.program.emit.code rej
  have hUpdate:=native_good_handler_core_bounded_update_layout levels power goodEdit goodQuery
  change At R entry up at hUpdate
  dsimp [up, updates, goodEntry, rejectedEntry] at hUpdate
  have hU : At R entry (gate ++ (good ++ NativeCommitRejectedEdit.code rej ret)) := by
    simpa [gate, good, rej, goodEntry, rejectedEntry, List.append_assoc] using hUpdate
  have hGate : At R entry gate := atPrefix (by
    simpa only [List.append_assoc] using hU)
  have gateLen : entry+gate.length=goodEntry entry := by
    simp [gate, NativeFallbackGate.code, NativeFallbackGate.loadFlag,
      NativeFallbackGate.accepted, NativeFallbackGate.branchCode, lengthCode,
      NativeBoundedInstallUpdateHandlers.goodEntry]
    omega
  have goodLen : good.length=(goodEdit (goodEntry entry)).length := by
    change (goodEdit (NativeBoundedInstallUpdateHandlers.goodEntry entry)).length = _
    rfl
  have hU' : At R entry ((gate++good)++NativeCommitRejectedEdit.code rej ret) := by
    simpa [List.append_assoc] using hU
  have hU'' : At R entry (((gate++good)++NativeCommitRejectedEdit.code rej ret)++[]) := by
    simpa using hU'
  have hCommit := atMiddle (a := gate++good)
    (b := NativeCommitRejectedEdit.code rej ret) (c := []) hU''
  change At R (entry+(gate++good).length) (NativeCommitRejectedEdit.code rej ret) at hCommit
  simp only [List.length_append] at hCommit
  rw [← Nat.add_assoc] at hCommit
  rw [gateLen, goodLen] at hCommit
  change At R rej (NativeCommitRejectedEdit.code rej ret) at hCommit
  have rawLen : raw.length=NativeRunRejectedEdit.program.emit.size := lengthCode _ _
  have hRaw : At R rej raw := atPrefix (by
    change At R rej (raw++[.jmp ret])
    exact hCommit)
  have hJump : R[NativeCommitRejectedEdit.bodyEnd rej]?=some (.jmp ret) := by
    have h := hCommit raw.length (by simp [NativeCommitRejectedEdit.code,raw,rawLen])
    simpa [NativeCommitRejectedEdit.bodyEnd,NativeCommitRejectedEdit.code,raw,rawLen] using h
  have hLayout := native_good_handler_core_bounded_layout levels power goodEdit goodQuery
  exact ⟨hGate,⟨hRaw,hJump,hLayout.commit,hLayout.next⟩⟩
