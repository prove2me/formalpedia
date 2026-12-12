-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_parse_image_pointer_frame
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-12T15:19:48.188111+00:00
-- url     : https://prove2.me/submissions/4056fc9e-46a5-4f3d-8822-a02d0c056211

import Definitions.hex_47.hex_c8.Def_DynApproxIdx_Main_NativeGoodParseImagePointerFrame
import Theorems.hex_33.hex_27.Thm_DynApproxIdx_Main_native_good_parse_image_memory_frame

open DynApproxIdx.Main
open NativeGoodParseImagePointerFrame NativeGoodParseImageMemoryFrame
open NativeParseLevelsNoLetter NativeParseLevels NativeMeasuredSplice
open DirectoryParseRepair MeasuredSpliceCompanion
open NativeNumericFormation (Pass)
open FixedScaleController (PassRow)
open DualPatchFringes (oldMiddle newMiddle)
open RangeTree.RAM

theorem solution : NativeGoodParseImagePointerFrame.Spec := by
  intro ops arenas D H top U rows xs dones decs names s d image hU high frame
  have low (c : ℕ) (hcD : D ≤ c) (hctop : c < top) : d.mem c = s.mem c := by
    have hD : 160 ≤ D := image.1.1.directory
    have hnotOld : c ≠ oldMiddle := by
      simp [DualPatchFringes.oldMiddle]
      omega
    have hnotNew : c ≠ newMiddle := by
      simp [DualPatchFringes.newMiddle]
      omega
    exact frame c hnotOld hnotNew
  have comp (l : ℕ) (hl : l < H) (q : ℕ) (hq : q < (arenaAt ops arenas l).limit)
      (k : ℕ) (hk : k < 32) :
      d.mem (base (arenaAt ops arenas l).C q + k) =
        s.mem (base (arenaAt ops arenas l).C q + k) := by
    obtain ⟨enough, cap, lim, height, extent, gap, plane, upper, bottom,
      stored, dictionary, tree, ready, measured, faithful⟩ := image.1.1.levels l hl
    have cLow : U ≤ (arenaAt ops arenas l).C := by
      exact lim ▸ enough.2.2.1
    have hnotOld : base (arenaAt ops arenas l).C q + k ≠ oldMiddle := by
      simp [DualPatchFringes.oldMiddle, MeasuredSpliceCompanion.base]
      omega
    have hnotNew : base (arenaAt ops arenas l).C q + k ≠ newMiddle := by
      simp [DualPatchFringes.newMiddle, MeasuredSpliceCompanion.base]
      omega
    exact frame _ hnotOld hnotNew
  exact native_good_parse_image_memory_frame ops arenas D H top U rows xs dones decs names s d
    image high low comp
