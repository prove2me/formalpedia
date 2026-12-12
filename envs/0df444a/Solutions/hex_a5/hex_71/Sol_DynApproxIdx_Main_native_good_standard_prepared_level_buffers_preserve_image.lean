-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_standard_prepared_level_buffers_preserve_image
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-12T21:21:08.011589+00:00
-- url     : https://prove2.me/submissions/ed91b82b-18f5-4a7e-acb6-0b7805278fb2

import Definitions.hex_23.hex_4a.Def_DynApproxIdx_Main_NativeGoodStandardPreparedLevelBuffersPreserveImage
import Theorems.hex_a1.hex_2c.Thm_DynApproxIdx_Main_native_good_prepared_level_buffers_preserve_image
import Theorems.hex_02.hex_b8.Thm_DynApproxIdx_Main_native_standard_companions_below_edit_scratch

open DynApproxIdx.Main
open NativeGoodStandardPreparedLevelBuffersPreserveImage NativeParseLevels NativeParseLevelsInit
open NativeGoodPreparedLevelBuffersPreserveImage NativeStandardCompanionsBelowEditScratch
open NativeNumericFormation NativeMeasuredSplice FixedScaleController DirectoryParseRepair
open NativeParseLevelsNoLetter OrderedNameTable NativePrepareEditPatchBuffers RangeTree.RAM
open MeasuredSpliceCompanion DualPatchFringes

theorem solution : NativeGoodStandardPreparedLevelBuffersPreserveImage.Spec := by
  intro R B jobs U H ops arenas harenas D top rows xs dones decs names s d j op i bo bn before after w side
  intro image hj hhigh hD hU htop hbo hbn hresult
  have hcomp : ∀ l < H, ∀ q < (arenaAt ops arenas l).limit, ∀ k < 32,
      U ≤ base (arenaAt ops arenas l).C q + k ∧
      base (arenaAt ops arenas l).C q + k < scratch U + 26 := by
    intro l hl q hq k hk
    rcases image.1.1.levels l hl with ⟨_, _, hlimit, _, _, _, _, _, _, _, _, _, _, _, _⟩
    have hqU : q < U := by simpa [hlimit] using hq
    exact native_standard_companions_below_edit_scratch R B jobs U H ops arenas harenas hU l hl q hqU k hk
  exact native_good_prepared_level_buffers_preserve_image ops arenas D H top U rows xs dones decs names
    s d j op i bo bn before after w side image hj hhigh hD hU htop hcomp hbo hbn hresult
