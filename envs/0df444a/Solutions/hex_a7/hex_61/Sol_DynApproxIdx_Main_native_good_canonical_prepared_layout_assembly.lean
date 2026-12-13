-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_canonical_prepared_layout_assembly
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T12:08:58.221531+00:00
-- url     : https://prove2.me/submissions/ec785bed-4e6c-4879-a206-cb5f40180465

import Definitions.hex_00.hex_87.Def_DynApproxIdx_Main_NativeGoodCanonicalPreparedLayoutAssembly
import Theorems.hex_35.hex_9f.Thm_DynApproxIdx_Main_native_good_canonical_edge_cells

open DynApproxIdx.Main
open NativeGoodCanonicalPreparedLayoutAssembly NativeGoodCanonicalPreparedPatchInput
open NativeParseLevelsNoLetter NativeParseLevels NativeGoodCanonicalEdgeCells
open NativeEditFringes DualPatchFringes NativePatchRelay NativeNumericFormation
open NativeMeasuredSplice OrderedNameTable
open FixedScaleController (PassRow)
open NativeRunBoundaries
open DirectoryParseRepair SignatureArena RangeTree.RAM

theorem solution : NativeGoodCanonicalPreparedLayoutAssembly.Spec := by
  intro ops arenas D H top U rows xs dones decs names s j i bo bn before after L
    himage hj hcontrol hi hbefore hafter hBandOld hBandNew hOldBeyond hNewBeyond hdisjoint
    hsymbols hplane hzero hfit hcontextFloor hseparate
  rcases himage with ⟨⟨hphysical, _⟩, _⟩
  let a := arenaAt ops arenas j
  let row := rows j
  let x := xs j
  let done := doneAt ops dones j
  let left := NativeEditFringes.left (ops j) (names j)
    ((NativeEditFringes.sequence (decs j) (DualPatchFringes.form (xs j))).take i)
  let right := NativeEditFringes.right (ops j) (names j)
    ((NativeEditFringes.sequence (decs j) (DualPatchFringes.form (xs j))).drop (i + before.length))
  rcases hphysical.levels j hj with
    ⟨ha, htop, hlim, hheight, hextent, hgap, hcompanion, hside, hbottom,
      hrow, hplaced, hhealthy, hroot, hlookup, hfaithful⟩
  have hCells := native_good_canonical_edge_cells a.R (widths U)
    (sideBase U H row) bo bn before.length after.length L s left right
    (by simpa [left, right] using hsymbols) (by simpa using hplane)
    (by simpa using hzero) (by simpa using hfit) (by simpa using hseparate)
  have hControls : edgeCells a.R (widths U) (sideBase U H row) bo before.length
        (NativePatchRelay.spelling L) (fun _ => false) s left right ∧
      edgeCells a.R (widths U) (sideBase U H row) bn after.length
        (NativePatchRelay.spelling L) (fun _ => false) s left right ∧
      ∀ id, id ∈ one left ++ one right → widths U + id < scratch U := by
    exact ⟨hCells.1, hCells.2, fun id hid => hcontextFloor id hid⟩
  refine ⟨hcontrol, ha, hj, hphysical.directory, hphysical.sourceFloor,
    ?_, hlim, hheight, hcompanion, hi, hbefore, hafter, hextent, hgap,
    hside, hbottom, ?_, hhealthy, hroot, hlookup, ?_, hBandOld, hBandNew,
    hOldBeyond, hNewBeyond, hdisjoint, ?_⟩
  · simpa [a] using htop
  · simpa [a, row, x] using hplaced
  · simpa [x] using hfaithful
  · simpa [left, right] using hControls
