-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_empty_compiler_mode_input
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-12T16:36:05.367797+00:00
-- url     : https://prove2.me/submissions/7d7ae1e3-7779-4565-8949-5777ff8d8f76

import Definitions.hex_9e.hex_47.Def_DynApproxIdx_Main_NativeGoodEmptyCompilerModeInput
import Theorems.hex_67.hex_4c.Thm_DynApproxIdx_Main_native_good_distinct_patch_windows
import Theorems.hex_fc.hex_6f.Thm_DynApproxIdx_Main_native_good_distinct_pointer_install
import Theorems.hex_b3.hex_cf.Thm_DynApproxIdx_Main_native_good_parse_image_pointer_frame
import Theorems.hex_22.hex_bd.Thm_DynApproxIdx_Main_native_good_parse_image_header_update_frame
import Theorems.hex_e0.hex_d7.Thm_DynApproxIdx_Main_native_good_canonical_prepared_empty_context_input

open DynApproxIdx.Main
open NativeGoodEmptyCompilerModeInput NativeGoodCanonicalEditStartPrepared
open NativeParseLevelsNoLetter NativeParseLevels NativeStartEditDirectory
open NativeGoodDistinctPatchWindows NativeGoodDistinctPointerInstall
open NativeGoodParseImagePointerFrame NativeGoodParseImageHeaderUpdateFrame
open NativeGoodCanonicalPreparedEmptyContextInput NativeGoodCanonicalPreparedPatchInput
open NativeNumericFormation NativeMeasuredSplice DirectoryParseRepair MeasuredSpliceCompanion
open NativeLetterIngress NativePatchRelay NativeEditFringes DualPatchFringes
open FixedScaleController (PassRow rowAddress)
open OrderedNameTable SignatureArena PreparedParseContexts RangeTree.RAM

theorem solution :
    NativeGoodEmptyCompilerModeInput.Spec := by
  intro ops parseNames e i mid u d L' window
  intro R B top wb rawRow rb T s words prepared
  intro arenas D H parseTop U fallbackU rows xs dones decs names image high hH hx hU hUlt hD hHmem hFBmem
    hsum hzero hmid hR hsep a hiFit holdFit hnewFit hArenaRoom
  let baseBefore := List.replicate e.oldLength (u.mem 56)
  let baseAfter := List.replicate e.newLength (u.mem 56)
  rcases native_good_distinct_patch_windows R B top wb mid rawRow rb i U none [] e T
      s u d words L' hmid hR hsep hsum hzero prepared with
    ⟨bo, bn, hloc, hOldBand, hNewBand, hOldAway, hNewAway,
      hOldWords, hNewWords, hDisjoint⟩
  rcases window with ⟨texts, name', stable, canonical, named, _, _⟩
  let char := ParseSymbol.letter (NativeLetterIngress.editLetter e [] i)
  have hnamed : name' char = u.mem 56 := named
  have oldWords' : wordsAt d.mem bo
      (source (spelling L') (fun _ => false)
        (List.map name' (List.replicate e.oldLength char))) := by
    simpa [NativeStartEditDirectory.before, hnamed] using hOldWords
  have newWords' : wordsAt d.mem bn
      (source (spelling L') (fun _ => false)
        (List.map name' (List.replicate e.newLength char))) := by
    simpa [NativeStartEditDirectory.after, hnamed] using hNewWords
  have relocated : NativeGoodCanonicalEditStartPrepared.WindowResult ops [] [] parseNames e i bo bn u d L' :=
    ⟨texts, name', stable, canonical, hnamed, oldWords', newWords'⟩
  have hbo160 : 160 ≤ bo - 3 := by
    rcases hloc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      dsimp [DualPatchFringes.scratch] at hsep ⊢ <;> omega
  have hbn160 : 160 ≤ bn - 3 := by
    rcases hloc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      dsimp [DualPatchFringes.scratch] at hsep ⊢ <;> omega
  have hboR : bo < R := by
    rcases hloc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have hbnR : bn < R := by
    rcases hloc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  obtain ⟨d₁, redirect, oldPtr, newPtr, relocated₁, pointerFrame⟩ :=
    native_good_distinct_pointer_install R ops [] [] parseNames e i bo bn u d L'
      relocated hbo160 hbn160 hboR hbnR
  have image₁ : ImageWithNoLetter ops arenas D H parseTop U rows xs dones decs names d₁ :=
    native_good_parse_image_pointer_frame ops arenas D H parseTop U rows xs dones decs names
      d d₁ image hU high pointerFrame
  let d₂ := d₁.put (FixedScaleController.header + 7) U
  have hHeaderAddr : FixedScaleController.header + 7 < R := by
    norm_num [FixedScaleController.header]
    omega
  have hHeaderValue : 128 ≤ U := by omega
  have headerRun : BEval R
      (.store (.lit (FixedScaleController.header + 7)) (.lit U)) d₁ 1 d₂ := by
    change BEval R (.store (.lit (FixedScaleController.header + 7)) (.lit U)) d₁ 1
      (d₁.put (FixedScaleController.header + 7) U)
    exact .store
      (by simpa [Expr.small, FixedScaleController.header] using hHeaderAddr)
      (.inr (by norm_num [Expr.eval, FixedScaleController.header])) hUlt
  have headerFrame (c : ℕ) (hc : c ≠ FixedScaleController.header + 7) : d₂.mem c = d₁.mem c := by
    change Function.update d₁.mem (FixedScaleController.header + 7) U c = d₁.mem c
    rw [Function.update_of_ne hc]
  have image₂ : ImageWithNoLetter ops arenas D H parseTop U rows xs dones decs names d₂ :=
    native_good_parse_image_header_update_frame ops arenas D H parseTop U rows xs dones decs names
      d₁ U image₁ hU high
  rcases relocated₁ with ⟨texts₁, name₁, stable₁, canonical₁, named₁, oldWords₁, newWords₁⟩
  have oldWords₂ : wordsAt d₂.mem bo
      (source (spelling L') (fun _ => false)
        (List.map name₁ (List.replicate e.oldLength char))) := by
    intro k hk
    rw [headerFrame (bo + k) (by norm_num [FixedScaleController.header]; omega)]
    exact oldWords₁ k hk
  have newWords₂ : wordsAt d₂.mem bn
      (source (spelling L') (fun _ => false)
        (List.map name₁ (List.replicate e.newLength char))) := by
    intro k hk
    rw [headerFrame (bn + k) (by norm_num [FixedScaleController.header]; omega)]
    exact newWords₁ k hk
  have relocated₂ : NativeGoodCanonicalEditStartPrepared.WindowResult ops [] [] parseNames e i bo bn u d₂ L' :=
    ⟨texts₁, name₁, stable₁, canonical₁, named₁, oldWords₂, newWords₂⟩
  have memFrame (c : ℕ) (hOld : c ≠ DualPatchFringes.oldMiddle)
      (hNew : c ≠ DualPatchFringes.newMiddle)
      (hHeader : c ≠ FixedScaleController.header + 7) : d₂.mem c = d.mem c := by
    exact (headerFrame c hHeader).trans (pointerFrame c hOld hNew)
  have hD' : d₂.mem (FixedScaleController.header + 4) = D := by
    rw [memFrame _ (by norm_num [DualPatchFringes.oldMiddle, FixedScaleController.header])
      (by norm_num [DualPatchFringes.newMiddle, FixedScaleController.header])
      (by norm_num [FixedScaleController.header])]
    exact hD
  have hH' : d₂.mem (FixedScaleController.header + 5) = H := by
    rw [memFrame _ (by norm_num [DualPatchFringes.oldMiddle, FixedScaleController.header])
      (by norm_num [DualPatchFringes.newMiddle, FixedScaleController.header])
      (by norm_num [FixedScaleController.header])]
    exact hHmem
  have hU' : d₂.mem (FixedScaleController.header + 7) = U := by
    simp [d₂, NatState.put]
  let row := rows 0
  let done := doneAt ops dones 0
  have hl : 0 < H := hH
  rcases image₂.1.1.levels 0 hl with
    ⟨enough, cap, lim, height, extent, gap, plane, upper, bottom,
      stored, dictionary, tree, ready, measured, faithful⟩
  have control : windowData U row D 0 H i e.oldLength e.newLength bo bn d₂.mem := by
    refine ⟨hD', hH', hU', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [memFrame _ (by norm_num [DualPatchFringes.oldMiddle, DirectoryParseRepair.passCell])
        (by norm_num [DualPatchFringes.newMiddle, DirectoryParseRepair.passCell])
        (by norm_num [FixedScaleController.header, DirectoryParseRepair.passCell])]
      exact prepared.controls.1
    · rw [memFrame _ (by norm_num [DualPatchFringes.oldMiddle, DirectoryParseRepair.cutCell])
        (by norm_num [DualPatchFringes.newMiddle, DirectoryParseRepair.cutCell])
        (by norm_num [FixedScaleController.header, DirectoryParseRepair.cutCell])]
      exact prepared.controls.2.1
    · rw [memFrame _ (by norm_num [DualPatchFringes.oldMiddle, DirectoryParseRepair.removeCell])
        (by norm_num [DualPatchFringes.newMiddle, DirectoryParseRepair.removeCell])
        (by norm_num [FixedScaleController.header, DirectoryParseRepair.removeCell])]
      exact prepared.controls.2.2.1
    · rw [memFrame _ (by norm_num [DualPatchFringes.oldMiddle, DirectoryParseRepair.lengthCell])
        (by norm_num [DualPatchFringes.newMiddle, DirectoryParseRepair.lengthCell])
        (by norm_num [FixedScaleController.header, DirectoryParseRepair.lengthCell])]
      exact prepared.controls.2.2.2.2
    · have hp : d₂.mem DualPatchFringes.oldMiddle = d₁.mem DualPatchFringes.oldMiddle :=
        headerFrame _ (by norm_num [DualPatchFringes.oldMiddle, FixedScaleController.header])
      exact hp.trans oldPtr
    · have hp : d₂.mem DualPatchFringes.newMiddle = d₁.mem DualPatchFringes.newMiddle :=
        headerFrame _ (by norm_num [DualPatchFringes.newMiddle, FixedScaleController.header])
      exact hp.trans newPtr
    · simpa [row, done] using stored
  let layout : NativeGoodCanonicalPreparedEmptyContextInput.Layout
      (ops 0) a D 0 H parseTop U row none done (decs 0) (names 0)
      i bo bn baseBefore baseAfter (spelling L') (fun _ => false) d₂ := {
    control := by simpa [baseBefore, baseAfter] using control
    arena := enough
    ordinal := hl
    directory := image₂.1.1.directory
    sourceFloor := image₂.1.1.sourceFloor
    sourceCapacity := cap
    heapLimit := lim
    height := height
    plane := plane
    levelFit := hiFit
    oldFit := by simpa [baseBefore] using holdFit
    newFit := by simpa [baseAfter] using hnewFit
    extent := extent
    planeGap := gap
    upperBits := upper
    bottomBits := bottom
    dictionary := by simpa [a, row, done, hx] using dictionary
    tree := by simpa [a, row, done, hx] using tree
    ready := by simpa [a, row, done, hx] using ready
    measured := by simpa [a, row, done, hx] using measured
    faithful := by simpa [hx] using faithful
    oldWindow := by
      rcases hloc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp only [baseBefore, NativeStartEditDirectory.before] at * <;>
        unfold DualPatchFringes.Band <;> simp only [List.length_replicate] <;> omega
    newWindow := by
      rcases hloc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp only [baseAfter, NativeStartEditDirectory.after] at * <;>
        unfold DualPatchFringes.Band <;> simp only [List.length_replicate] <;> omega
    oldBeyond := hOldAway
    newBeyond := hNewAway
    disjoint := by
      intro z hz
      exact hDisjoint z (by simpa [baseBefore, NativeStartEditDirectory.before] using hz)
  }
  have bothRuns := redirect.seq headerRun
  have evalBoth : BEval R (Cmd.seq (NativeGoodDistinctPointerInstall.program bo bn)
      (.store (.lit (FixedScaleController.header + 7)) (.lit U))) d 3 d₂ := by
    simpa [d₂] using bothRuns
  refine ⟨bo, bn, d₂, hloc, evalBoth, ?_⟩
  exact native_good_canonical_prepared_empty_context_input ops [] [] parseNames e i bo bn u d₂ L'
    relocated₂ (ops 0) a D 0 H parseTop U row none done (decs 0) (names 0)
    baseBefore baseAfter rfl rfl rfl layout

