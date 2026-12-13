-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_canonical_snapshot_init
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T14:40:46.905378+00:00
-- url     : https://prove2.me/submissions/5d34ff7a-115e-421e-8659-ae290363f474

import Definitions.hex_72.hex_93.Def_DynApproxIdx_Main_NativeGoodCanonicalSnapshotInit
import Theorems.hex_c3.hex_e4.Thm_DynApproxIdx_Main_native_good_paired_text_image_init
import Theorems.hex_be.hex_9f.Thm_DynApproxIdx_Main_native_parse_levels_no_letter_empty_map_change
import Theorems.hex_e9.hex_0a.Thm_DynApproxIdx_Main_native_parse_level_canonical_vocabulary_snapshots_init

open DynApproxIdx.Main
open DynApproxIdx.Main.NativeGoodCanonicalSnapshotInit
open DynApproxIdx.Main.NativeGoodPairedTextImageInit
open DynApproxIdx.Main.NativeGoodPairedImage
open DynApproxIdx.Main.NativeParseLevelsNoLetter
open DynApproxIdx.Main.NativeParseLevelsInit
open DynApproxIdx.Main.NativeParseLevelCanonicalVocabularySnapshots
open DynApproxIdx.Main.NativeParseLevelsNoLetterEmptyMapChange
open DynApproxIdx.Main.NativeGoodTextImage
open DynApproxIdx.Main.FixedScaleController
open DynApproxIdx.Main.DirectoryParseRepair
open DynApproxIdx.Main.NativeNumericFormation
open DynApproxIdx.Main.NativeFaithfulExtend
open DynApproxIdx.Main.NativeEditFringes
open DynApproxIdx.Main.DualPatchFringes
open DynApproxIdx.Main.OrderedNameTable

theorem solution : NativeGoodCanonicalSnapshotInit.Spec := by
  intro w sc M X E N C b power k scale R B jobs ops z U H initialized zero modes radix arena jobsFit rowFit levels sourceFit totalFit coins
  rcases native_good_paired_text_image_init w sc M X E N C b power k scale R B jobs ops z
      initialized zero modes radix arena jobsFit rowFit levels sourceFit totalFit coins with
    ⟨paired, rows, dones, decs0, names0, hrows, hdones, hdecs, himage, high, hrepresents⟩
  let decs : ℕ → ℕ → ParseSymbol := fun _ q => vocDec [] q
  let names : ParseSymbol → ℕ := vocName []
  have himageCanonical : ImageWithNoLetter ops (NativeParseLevelsInit.arenas R B jobs U H)
      FixedScaleController.directory H (FixedScaleController.firstSource b scale) U rows
      (fun _ => none) dones decs (fun _ => names) (NativeGoodPairedImage.state z.mem) := by
    have h := native_parse_levels_no_letter_empty_map_change ops
      (NativeParseLevelsInit.arenas R B jobs U H) FixedScaleController.directory H
      (FixedScaleController.firstSource b scale) U rows dones decs0 names0
      (NativeGoodPairedImage.state z.mem) (by simpa [hrows, hdones, hdecs] using himage)
    simpa [decs, names] using h
  have textEq : ∀ j, NativeGoodTextImage.levelText ops [] j =
      NativeParseLevelsTextInit.emptyTextAt ops j := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih => simp [NativeGoodTextImage.levelText, NativeParseLevelsTextInit.emptyTextAt, ih]
  have emptyText : ∀ j, j < H → NativeParseLevelsTextInit.emptyTextAt ops j = [] := by
    intro j hj
    have h := hrepresents j hj
    have h' : [] = NativeParseLevelsTextInit.emptyTextAt ops j := by
      simpa [NativeEditFringes.sequence, DualPatchFringes.form] using h
    exact h'.symm
  have hlevelText : ∀ j, j < H → NativeGoodTextImage.levelText ops [] j = [] := by
    intro j hj
    rw [textEq j]
    exact emptyText j hj
  refine ⟨paired, rows, dones, decs, names, himageCanonical, ?_, ?_, ?_⟩
  · simpa [hrows, hdones] using high
  · intro j hj
    simpa [decs, NativeEditFringes.sequence, DualPatchFringes.form] using (hlevelText j hj).symm
  · exact native_parse_level_canonical_vocabulary_snapshots_init H
