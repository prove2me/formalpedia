-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_bank_frame_preserves_parse_image
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T05:51:00.981717+00:00
-- url     : https://prove2.me/submissions/10001e76-1e05-4914-a04c-f314b729fc90

import Definitions.hex_82.hex_1d.Def_DynApproxIdx_Main_NativeGoodBankFramePreservesParseImage
import Theorems.hex_c4.hex_4a.Thm_DynApproxIdx_Main_native_parse_levels_no_letter_frame
import Theorems.hex_02.hex_b8.Thm_DynApproxIdx_Main_native_standard_companions_below_edit_scratch

open DynApproxIdx.Main
open DynBrooks TemporarySideJournal FixedScaleController DirectoryParseRepair
open NativeParseLevels NativeParseLevelsNoLetter NativeParseLevelsNoLetterFrame
open NativeParseLevelsInit NativeExecuteEditLayer NativeStandardCompanionsBelowEditScratch
open NativeNumericFormation NativeMeasuredSplice OrderedNameTable MeasuredSpliceCompanion DualPatchFringes
open NativePatchWindowLoad RangeTree.RAM

theorem solution :
    NativeGoodBankFramePreservesParseImage.Spec := by
  intro w R B jobs U H ops arenas c d v p D top rows xs dones decs names hArenas image hhigh hU hStable hBank
  have hD : 160 ≤ D := image.1.1.directory
  have hcomp : ∀ l < H, ∀ q < (arenaAt ops arenas l).limit, ∀ k < 32,
      U ≤ base (arenaAt ops arenas l).C q + k ∧
      base (arenaAt ops arenas l).C q + k < scratch U + 26 := by
    intro l hl q hq k hk
    rcases image.1.1.levels l hl with ⟨_, _, hlimit, _, _, _, _, _, _, _, _, _, _, _, _⟩
    have hqU : q < U := by simpa [hlimit] using hq
    exact native_standard_companions_below_edit_scratch R B jobs U H ops arenas hArenas hU l hl q hqU k hk
  have hcd : ImageWithNoLetter ops arenas D H top U rows xs dones decs names
      (TemporarySideJournal.observe d) := by
    apply native_parse_levels_no_letter_frame ops arenas D H top U rows xs dones decs names
      (TemporarySideJournal.observe c) (TemporarySideJournal.observe d) image hhigh
    · intro addr hlo hhi
      have h := hStable addr (by omega)
      simpa [TemporarySideJournal.observe] using congrArg (fun x : BitVec w => x.toNat) h
    · intro l hl q hq k hk
      have h := hcomp l hl q hq k hk
      have hEq := hStable (base (arenaAt ops arenas l).C q + k) (by omega)
      simpa [TemporarySideJournal.observe] using congrArg (fun x : BitVec w => x.toNat) hEq
  have hdv : ImageWithNoLetter ops arenas D H top U rows xs dones decs names
      (TemporarySideJournal.observe v) := by
    apply native_parse_levels_no_letter_frame ops arenas D H top U rows xs dones decs names
      (TemporarySideJournal.observe d) (TemporarySideJournal.observe v) hcd hhigh
    · intro addr hlo hhi
      rcases hBank with ⟨_, _, _, hmem⟩
      have hneqOld : addr ≠ limitField .old := by simp [limitField]; omega
      have hneqNew : addr ≠ limitField .new := by simp [limitField]; omega
      have h := hmem addr (Or.inr (by omega)) hneqOld hneqNew
      simpa [TemporarySideJournal.observe] using congrArg (fun x : BitVec w => x.toNat) h
    · intro l hl q hq k hk
      have h := hcomp l hl q hq k hk
      rcases h with ⟨hFloor, _⟩
      rcases hBank with ⟨_, _, _, hmem⟩
      have hneqOld : base (arenaAt ops arenas l).C q + k ≠ limitField .old := by
        simp [limitField]; omega
      have hneqNew : base (arenaAt ops arenas l).C q + k ≠ limitField .new := by
        simp [limitField]; omega
      have hmem' := hmem (base (arenaAt ops arenas l).C q + k)
        (Or.inr (by omega)) hneqOld hneqNew
      simpa [TemporarySideJournal.observe] using congrArg (fun x : BitVec w => x.toNat) hmem'
  exact hdv

