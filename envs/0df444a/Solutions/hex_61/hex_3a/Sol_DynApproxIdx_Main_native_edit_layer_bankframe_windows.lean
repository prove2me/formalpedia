-- Prove2me | solution 1 for DynApproxIdx.Main.native_edit_layer_bankframe_windows
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T18:46:41.975555+00:00
-- url     : https://prove2.me/submissions/4c8709f6-37fa-4548-8fa3-117473e177e3

import Definitions.hex_b9.hex_f1.Def_DynApproxIdx_Main_NativeEditLayerBankFrameWindows

open DynApproxIdx.Main
open DynBrooks TemporarySideJournal FixedScaleController DirectoryParseRepair DualPatchFringes
open NativeExecuteEditLayer NativePatchWindowLoad NativeEditLayerBankFrameWindows
open NativeNumericFormation (wordsAt source)

theorem solution : NativeEditLayerBankFrameWindows.Spec := by
  intro w p c u htable hin hframe
  rcases hframe with ⟨_, _, _, hmem⟩
  have keep (i : ℕ) (hi : 128 ≤ i) (ho : i ≠ limitField .old) (hn : i ≠ limitField .new) :
      (TemporarySideJournal.observe u).mem i = (TemporarySideJournal.observe c).mem i := by
    change (u.mem i).toNat = (c.mem i).toNat
    exact congrArg BitVec.toNat (hmem i (Or.inr hi) (by simpa [limitField] using ho)
      (by simpa [limitField] using hn))
  have Ulo : 192 ≤ p.current.U := by
    have hfloor := hin.sourceFloor
    have hcapacity := hin.sourceCapacity
    have hheap := hin.heapLimit
    have hdir := hin.directory
    simp [DirectoryParseRepair.minSource] at hfloor
    omega
  have oldHigh : 157 < p.oldMiddle := by
    have h := hin.oldBeyond
    unfold DualPatchFringes.scratch at h
    omega
  have newHigh : 157 < p.newMiddle := by
    have h := hin.newBeyond
    unfold DualPatchFringes.scratch at h
    omega
  have windowU : windowData p.current.U p.current.row p.current.table p.current.pass p.current.layers
      p.current.cut p.before.length p.after.length p.oldMiddle p.newMiddle
      (TemporarySideJournal.observe u).mem := by
    rcases hin.control with ⟨hD,hH,hU,hpass,hcut,hremove,hlen,hold,hnew,hrow⟩
    refine ⟨(keep _ (by decide) (by decide) (by decide)).trans hD,
      (keep _ (by decide) (by decide) (by decide)).trans hH,
      (keep _ (by decide) (by decide) (by decide)).trans hU,
      (keep _ (by decide) (by decide) (by decide)).trans hpass,
      (keep _ (by decide) (by decide) (by decide)).trans hcut,
      (keep _ (by decide) (by decide) (by decide)).trans hremove,
      (keep _ (by decide) (by decide) (by decide)).trans hlen,
      (keep _ (by decide) (by decide) (by decide)).trans hold,
      (keep _ (by decide) (by decide) (by decide)).trans hnew, ?_⟩
    intro i
    have haddr : 128 ≤ FixedScaleController.rowAddress p.current.table p.current.pass + ↑i := by
      simp [FixedScaleController.rowAddress]
      omega
    have hneqOld : FixedScaleController.rowAddress p.current.table p.current.pass + ↑i ≠ limitField .old := by
      simp [FixedScaleController.rowAddress, limitField]
      omega
    have hneqNew : FixedScaleController.rowAddress p.current.table p.current.pass + ↑i ≠ limitField .new := by
      simp [FixedScaleController.rowAddress, limitField]
      omega
    exact (keep _ haddr hneqOld hneqNew).trans (hrow i)
  have oldWords : wordsAt (TemporarySideJournal.observe u).mem p.oldMiddle
      (source p.current.widths p.current.sides p.before) := by
    intro i hi
    have eq := keep (p.oldMiddle+i) (by omega) (by simp [limitField]; omega) (by simp [limitField]; omega)
    exact eq.trans (hin.oldWords i hi)
  have newWords : wordsAt (TemporarySideJournal.observe u).mem p.newMiddle
      (source p.current.widths p.current.sides p.after) := by
    intro i hi
    have eq := keep (p.newMiddle+i) (by omega) (by simp [limitField]; omega) (by simp [limitField]; omega)
    exact eq.trans (hin.newWords i hi)
  obtain ⟨edgeOld, edgeNew, hwidths⟩ := hin.controls
  let xs := NativeEditFringes.sequence p.decode (DualPatchFringes.form p.current.original)
  let l := NativeEditFringes.left p.op p.name (xs.take p.current.cut)
  let r := NativeEditFringes.right p.op p.name (xs.drop (p.current.cut+p.before.length))
  have edgeTransfer (ix m : ℕ) (l r : NativeRunBoundaries.Edge)
      (h : edgeCells p.current.arena.R (DualPatchFringes.widths p.current.U)
        (sideBase p.current.U p.current.layers p.current.row) ix m p.current.widths p.current.sides
        (TemporarySideJournal.observe c) l r) :
      edgeCells p.current.arena.R (DualPatchFringes.widths p.current.U)
        (sideBase p.current.U p.current.layers p.current.row) ix m p.current.widths p.current.sides
        (TemporarySideJournal.observe u) l r := by
    intro id hid
    obtain ⟨a,b,d,e,f,g,hwb,hsb⟩ := h id hid
    have eqw := keep (DualPatchFringes.widths p.current.U+id) (by unfold DualPatchFringes.widths; omega)
      (by simp [limitField, DualPatchFringes.widths]; omega) (by simp [limitField, DualPatchFringes.widths]; omega)
    have eqs := keep (sideBase p.current.U p.current.layers p.current.row+id)
      (by have hb := hin.bottomBits; unfold DualPatchFringes.scratch at hb; omega)
      (by simp [limitField]; have hb := hin.bottomBits; unfold DualPatchFringes.scratch at hb; omega)
      (by simp [limitField]; have hb := hin.bottomBits; unfold DualPatchFringes.scratch at hb; omega)
    exact ⟨a,b,d,e,f,g,eqw.trans hwb,eqs.trans hsb⟩
  exact ⟨windowU, oldWords, newWords,
    ⟨edgeTransfer p.oldMiddle p.before.length l r edgeOld,
      edgeTransfer p.newMiddle p.after.length l r edgeNew, hwidths⟩⟩
