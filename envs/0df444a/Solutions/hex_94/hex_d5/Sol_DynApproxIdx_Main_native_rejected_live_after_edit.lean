-- Prove2me | solution 1 for DynApproxIdx.Main.native_rejected_live_after_edit
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T08:14:49.023191+00:00
-- url     : https://prove2.me/submissions/82b487fd-918c-48d5-b03c-ee213f5df2ee

import Definitions.hex_b2.hex_37.Def_DynApproxIdx_Main_NativeRejectedLiveStep
import Theorems.hex_26.hex_51.Thm_DynApproxIdx_Main_native_raw_tree_count_from_spelling

open DynApproxIdx.Main DynApproxIdx.Main.RangeTree.RAM DynApproxIdx.Main.NativeRejectedLiveStep
open DynApproxIdx.Main.SignatureArena DynApproxIdx.Main.OrderedNameTable
open DynApproxIdx.Main.NativeLetterIngress (Edit rootAt highAt)

private theorem rootMem (m : ℕ→ℕ) (p : ℕ) (b : Bin) : p∈SignatureProvenance.roots m p b := by
  cases b <;> simp [SignatureProvenance.roots]

theorem solution : NativeRejectedLiveStep.Spec := by
  intro R U inv B top endAt i id t L L' old T e s d live nonempty ext image config flag arena T' rawT lenR namesU invR
  obtain ⟨c136,c131,c138,tree,treeHigh,sound,spelled,model,inv',widths,dict,dictHigh⟩:=image
  have namesLe := ext.length_le
  have countPos : 0 < count (e.dictionary t) := by rw [←model.2.2.1];omega
  have cursorBig : 160 < endAt := by
    cases hd : e.dictionary t with
    | none => rw [hd] at countPos;simp [count] at countPos
    | some n =>
      rw [hd] at dict dictHigh
      have pl : placed _ R endAt d.mem _ (encode n) := dict
      have hi := dictHigh _ (rootMem d.mem _ (encode n))
      unfold placed at pl
      have := pl.2.1
      omega
  have radixBig : 3 ≤ e.radix B := by
    have := live.arena.2.1
    cases e <;> simp [Edit.radix] <;> omega
  refine ⟨{
    scale := live.scale
    arena := ⟨cursorBig,radixBig,namesU⟩
    config := config
    flag := flag
    cursor := ⟨c136,c138,c131,arena⟩
    dict := ⟨dict,dictHigh⟩
    model := model
    tree := ⟨tree,treeHigh⟩
    sound := ⟨sound,native_raw_tree_count_from_spelling _ _ _ sound spelled⟩
    text := spelled
    inverse := inv'
    widths := widths
    raw := ⟨rawT,lenR,invR⟩ },by omega⟩
