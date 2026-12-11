-- Prove2me | solution 1 for DynApproxIdx.Main.native_rejected_live_query_ready
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T08:17:00.850606+00:00
-- url     : https://prove2.me/submissions/cff15fb2-d88b-409c-872a-5f12e3f2aaae

import Definitions.hex_f5.hex_e8.Def_DynApproxIdx_Main_NativeRejectedLiveQuery
import Theorems.hex_99.hex_86.Thm_DynApproxIdx_Main_native_prepare_exact_rejected_query_from_live_image
import Theorems.hex_8c.hex_50.Thm_DynApproxIdx_Main_native_preserve_signature_heap_frame

open DynApproxIdx.Main DynApproxIdx.Main.RangeTree.RAM DynApproxIdx.Main.NativeRejectedLiveQuery
open DynApproxIdx.Main.SignatureArena
open DynApproxIdx.Main.NativeLetterIngress (rootAt highAt)
open DynApproxIdx.Main.NativeEnterRejectedMode (width middle descriptor scratch pattern snapshot)

private theorem rootMove {B R top p : ℕ} {s u : NatState} {x : Option Bin}
    (same : ∀j,161 ≤ j → j < top → u.mem j=s.mem j) (r : rootAt B R top s p x) (h : highAt s p x) :
    rootAt B R top u p x ∧ highAt u p x := by
  cases x with
  | none => exact ⟨r,trivial⟩
  | some b =>
    have moved := native_preserve_signature_heap_frame B R top 161 B top p s u b r le_rfl le_rfl
      (fun j hj => by have := h j hj;omega) same
    refine ⟨moved.1,?_⟩
    intro j hj
    change j∈SignatureProvenance.roots u.mem p b at hj
    exact h j (by rw [←moved.2];exact hj)

private theorem rootBelow {B R top p : ℕ} {s : NatState} {x : Option Bin} (r : rootAt B R top s p x) :
    p ≤ top := by
  cases x with
  | none => change p=0 at r;omega
  | some b => unfold rootAt placed at r;have := r.2.1;omega

theorem solution : NativeRejectedLiveQuery.Spec := by
  intro σ U inv B top k count t L old P T κ s u live topInv pLen tLen kFit pathFit pRaw countAt countFit
    uIn u0 u4 u5 u6 heap
  have descInv := live.scale.2.1
  have scratchR := live.scale.2.2
  have namesU := live.arena.2.2
  unfold descriptor at descInv
  unfold scratch at scratchR
  have rootLe := rootBelow live.tree.1
  refine {
    rejection := (heap _ (by simp [NativeRejectedHardQuery.flagCell,FixedScaleController.header])).trans live.flag
    countAt := (heap _ (by simp [NativeRejectedHardQuery.commitCell,NativeCommitFixedScaleOperation.cell,
      FixedScaleController.header])).trans countAt
    preserved := by
      simp [NativeRejectedHardQuery.Protected,NativeRejectedHardQuery.commitCell,NativeCommitFixedScaleOperation.cell,
        FixedScaleController.header,pattern,snapshot,scratch,NativeRawSearchSpace.workspace]
      omega
    countFit := countFit
    cellsFit := by
      simp [NativeRejectedHardQuery.flagCell,NativeRejectedHardQuery.commitCell,NativeCommitFixedScaleOperation.cell,
        FixedScaleController.header];omega
    fallback := ?_ }
  intro u' sameIn sameOut
  have up (j : ℕ) (lo : 128 ≤ j) : u'.mem j=s.mem j :=
    (sameOut j (.inr lo) (by omega) (by omega)).trans (heap j lo)
  have tree := rootMove (fun j lo _ => up j (by omega)) live.tree.1 live.tree.2
  apply native_prepare_exact_rejected_query_from_live_image
  exact {
    layout := ⟨live.scale.1,by omega,topInv,by omega,pLen,tLen,by unfold scratch;omega⟩
    fits := ⟨by omega,kFit,pathFit⟩
    configWords := fun j hj => by
      have j8 : j < 8 := by simpa [NativeEnterRejectedMode.config] using hj
      rw [up _ (by simp [NativeFallbackEditFrame.base];omega)];exact live.config j hj
    tree := tree.1
    treeHigh := tree.2
    spellsText := live.text
    inverse := fun id a h => by
      have := live.model.2.2.1
      have bound : id < L.length := (List.getElem?_eq_some_iff.mp h).1
      rw [up _ (by omega)];exact live.inverse id a h
    rawWords := ⟨pRaw,live.raw.1⟩
    registers := ⟨(sameOut 0 (.inl (by omega)) (by omega) (by omega)).trans u0,
      (sameOut 4 (.inl (by omega)) (by omega) (by omega)).trans u4,
      (sameOut 5 (.inl (by omega)) (by omega) (by omega)).trans u5,
      (sameOut 6 (.inl (by omega)) (by omega) (by omega)).trans u6⟩
    supplied := by rw [sameIn,uIn,List.append_nil] }
