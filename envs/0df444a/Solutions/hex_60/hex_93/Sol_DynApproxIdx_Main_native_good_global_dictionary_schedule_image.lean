-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_global_dictionary_schedule_image
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T07:37:57.528331+00:00
-- url     : https://prove2.me/submissions/f0d74e73-45c7-402d-82ea-4e93663d8a35

import Definitions.hex_d1.hex_f0.Def_DynApproxIdx_Main_NativeGoodGlobalDictionaryScheduleImage
import Theorems.hex_0d.hex_d4.Thm_DynApproxIdx_Main_native_good_global_dictionary_exact_plan_transition

open DynApproxIdx.Main
open NativeGoodGlobalDictionaryScheduleImage NativeGoodGlobalDictionaryExactPlanTransition
open NativeGoodGlobalDictionaryImage NativeExecuteEditLayer NativeExecuteEditLayerOrigin
open NativePatchWindowCommit NativePatchWindowLoad NativePatchRelay NativeFinishEditPatch
open NumericParsePass NativeRunBoundaries NativePatchEmission FixedScaleController
open SignatureProvenance SignatureArena RangeTree.RAM

theorem solution : NativeGoodGlobalDictionaryScheduleImage.Spec := by
  intro bits σ H p wo wn root so sn L' L'' s ids text lower upper left right hH hInit hSeed hSteps
  have hChain : ∀ n, n < H →
      Holds σ (p n).radix (p n).current.top (SignatureArena.observe (s n)) ∧
      optionPlaced (p n).radix (RangeTree.RAM.cap σ) (p n).current.top
        (SignatureArena.observe (s n)) (header + 9) (p n).dictionary ∧
      models (p n).dictionary (p n).vocabulary ∧
      (∀ i ∈ SignatureProvenance.optional (SignatureArena.observe (s n)) (header + 9) (p n).dictionary,
        160 ≤ i) ∧
      spells (p n).vocabulary ids text ∧ edgeMatches (p n).vocabulary lower left ∧
        edgeMatches (p n).vocabulary upper right := by
    intro n
    induction n with
    | zero =>
        intro hn
        exact ⟨hInit, hSeed.1, hSeed.2.1, hSeed.2.2.1, hSeed.2.2.2.1, hSeed.2.2.2.2.1, hSeed.2.2.2.2.2⟩
    | succ n ih =>
        intro hn
        have hnlt : n < H := by omega
        have hprev := ih hnlt
        have hstep := hSteps n (by omega)
        rcases hstep with ⟨hEmitted, hPublished, hRoot, hDict, hVocab, hRadix, hTop⟩
        rcases hprev with ⟨hHolds, hPlaced, hModel, hFloor, hspells, hleft, hright⟩
        have hnext := native_good_global_dictionary_exact_plan_transition σ (p n) (p (n + 1))
          (wo n) (wn n) (root n) (so n) (sn n) (L' n) (L'' n) (s n) (s (n + 1))
          ids text lower upper left right hHolds ⟨hPlaced, hModel, hFloor⟩
          hRoot hEmitted hPublished hDict hVocab hspells hleft hright
        rcases hnext with ⟨hHolds', hPlaced', hModel', hFloor', hspells', hleft', hright'⟩
        simpa [hRadix, hTop] using ⟨hHolds', hPlaced', hModel', hFloor', hspells', hleft', hright'⟩
  intro j hj
  exact hChain j hj
