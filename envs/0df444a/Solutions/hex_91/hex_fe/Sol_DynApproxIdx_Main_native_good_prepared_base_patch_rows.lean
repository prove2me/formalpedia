-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_prepared_base_patch_rows
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T00:08:47.304897+00:00
-- url     : https://prove2.me/submissions/0d8ce686-cd3c-4a65-b10d-73b270cce5ab

import Definitions.hex_91.hex_76.Def_DynApproxIdx_Main_NativeGoodPreparedBasePatchRows
import Theorems.hex_7a.hex_19.Thm_DynApproxIdx_Main_native_good_prepared_patch_schedule_bounds

open DynApproxIdx.Main
open DynApproxIdx.Main.NativeGoodPreparedBasePatchRows
open DynApproxIdx.Main.NativeGoodPreparedPatchScheduleBounds
open DynApproxIdx.Main.NativeGoodTextImage DynApproxIdx.Main.NativeParseLevelsNoLetter
  DynApproxIdx.Main.NativeGoodPairedImage
open DynApproxIdx.Main.NativeLetterIngress DynApproxIdx.Main.NativeStartEditDirectory
  DynApproxIdx.Main.NativeParsePatchSchedule
open DynApproxIdx.Main.NativeNumericFormation DynApproxIdx.Main.NativeReplacementTree
  DynApproxIdx.Main.OrderedNameTable
open DynApproxIdx.Main.FixedScaleController (PassRow)

theorem solution : NativeGoodPreparedBasePatchRows.Spec := by
  intro w sc M X E N C D H U ops arenas es ts coins m image
  intro R B top wb bo bn row rb i t L e s u d words L' prepared hH oldRows newRows
  obtain ⟨parseTop, rows, xs, dones, decs, names, hImage, hPatch⟩ :=
    native_good_prepared_patch_schedule_bounds w sc M X E N C D H U ops arenas es ts coins m
      image R B top wb bo bn row rb i t L e s u d words L' prepared
  refine ⟨parseTop, rows, xs, dones, decs, names, hImage, ?_⟩
  intro hRows
  let initial := NativeLetterIngress.Cut e i (NativeLetterIngress.editLetter e ts i)
  have hSchedule := hPatch.2 0 (by omega)
  have hOldLen := congrArg List.length (hRows 0 (by omega)).1
  have hNewLen := congrArg List.length (hRows 0 (by omega)).2
  have hOldEq : (oldRows 0).length =
      (NativeParsePatchSchedule.patchAt ops
        (NativeGoodTextPatchSchedule.measuredAt ops D H parseTop U rows xs decs names)
        initial 0).old.length := by simpa using hOldLen
  have hNewEq : (newRows 0).length =
      (NativeParsePatchSchedule.patchAt ops
        (NativeGoodTextPatchSchedule.measuredAt ops D H parseTop U rows xs decs names)
        initial 0).new.length := by simpa using hNewLen
  have hOldBound : (NativeParsePatchSchedule.patchAt ops
      (NativeGoodTextPatchSchedule.measuredAt ops D H parseTop U rows xs decs names)
      initial 0).old.length ≤ initial.old.length := by
    simpa [initial] using hSchedule.2.1
  have hNewBound : (NativeParsePatchSchedule.patchAt ops
      (NativeGoodTextPatchSchedule.measuredAt ops D H parseTop U rows xs decs names)
      initial 0).new.length ≤ initial.new.length := by
    simpa [initial] using hSchedule.2.2
  have hsum : (oldRows 0).length + (newRows 0).length ≤ initial.old.length + initial.new.length := by
    rw [hOldEq, hNewEq]
    exact Nat.add_le_add hOldBound hNewBound
  cases e <;> simp [NativeLetterIngress.Cut, NativeLetterIngress.Edit.oldLength,
    NativeLetterIngress.Edit.newLength, initial] at hsum ⊢ <;> omega
