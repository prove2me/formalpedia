-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_distinct_patch_windows
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-12T14:06:36.218121+00:00
-- url     : https://prove2.me/submissions/317fd8dc-e720-4172-b72d-7c5f58ae92a2

import Definitions.hex_08.hex_e0.Def_DynApproxIdx_Main_NativeGoodDistinctPatchWindows

open DynApproxIdx.Main
open DynApproxIdx.Main.NativeGoodDistinctPatchWindows
open DynApproxIdx.Main.NativeLetterIngress
open DynApproxIdx.Main.NativeStartEditDirectory
open DynApproxIdx.Main.DualPatchFringes
open DynApproxIdx.Main.NativeNumericFormation
open DynApproxIdx.Main.NativePatchRelay
open DynApproxIdx.Main.RangeTree.RAM

theorem solution : NativeGoodDistinctPatchWindows.Spec := by
  intro R B top wb mid row rb i parseU t L e T s u d words L' hmid hR hsep hsum hzero prepared
  let id := u.mem 56
  rcases prepared.buffers with ⟨_, _, hOld, hNew⟩
  rcases hzero with hOldEmpty | hNewEmpty
  · have hNewOne : e.newLength = 1 := by omega
    have hOldWords : wordsAt d.mem (mid + 10)
        (source (NativePatchRelay.spelling L') (fun _ => false) (before e id)) := by
      simp [NativeStartEditDirectory.before, hOldEmpty, NativeNumericFormation.source,
        NativeNumericFormation.wordsAt]
    have hNewWords : wordsAt d.mem mid
        (source (NativePatchRelay.spelling L') (fun _ => false) (after e id)) := by
      simpa [NativeStartEditDirectory.after] using hNew
    refine ⟨mid + 10, mid, Or.inr ⟨rfl, rfl⟩, ?_, ?_, ?_, ?_, hOldWords, hNewWords, ?_⟩
    · simp [DualPatchFringes.Band, NativeStartEditDirectory.before, hOldEmpty]
      omega
    · simp [DualPatchFringes.Band, NativeStartEditDirectory.after, hNewOne]
      omega
    · dsimp [DualPatchFringes.scratch] at hsep ⊢
      omega
    · dsimp [DualPatchFringes.scratch] at hsep ⊢
      omega
    · intro z hold hnew
      simp [DualPatchFringes.active, NativeStartEditDirectory.before,
        NativeStartEditDirectory.after, hOldEmpty, hNewOne] at hold hnew
      omega
  · have hOldOne : e.oldLength = 1 := by omega
    have hOldWords : wordsAt d.mem mid
        (source (NativePatchRelay.spelling L') (fun _ => false) (before e id)) := by
      simpa [NativeStartEditDirectory.before] using hOld
    have hNewWords : wordsAt d.mem (mid + 10)
        (source (NativePatchRelay.spelling L') (fun _ => false) (after e id)) := by
      simp [NativeStartEditDirectory.after, hNewEmpty, NativeNumericFormation.source,
        NativeNumericFormation.wordsAt]
    refine ⟨mid, mid + 10, Or.inl ⟨rfl, rfl⟩, ?_, ?_, ?_, ?_, hOldWords, hNewWords, ?_⟩
    · simp [DualPatchFringes.Band, NativeStartEditDirectory.before, hOldOne]
      omega
    · simp [DualPatchFringes.Band, NativeStartEditDirectory.after, hNewEmpty]
      omega
    · dsimp [DualPatchFringes.scratch] at hsep ⊢
      omega
    · dsimp [DualPatchFringes.scratch] at hsep ⊢
      omega
    · intro z hold hnew
      simp [DualPatchFringes.active, NativeStartEditDirectory.before,
        NativeStartEditDirectory.after, hOldOne, hNewEmpty] at hold hnew
      omega
