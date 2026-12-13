-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_global_dictionary_plan_transition
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T07:30:23.503679+00:00
-- url     : https://prove2.me/submissions/b6d3480a-0904-46a7-ae09-c09b5ab37019

import Definitions.hex_c2.hex_a4.Def_DynApproxIdx_Main_NativeGoodGlobalDictionaryPlanTransition
import Theorems.hex_ac.hex_23.Thm_DynApproxIdx_Main_native_good_global_dictionary_image
import Theorems.hex_b0.hex_4e.Thm_DynApproxIdx_Main_native_good_global_dictionary_successor_plan

open DynApproxIdx.Main
open NativeGoodGlobalDictionaryPlanTransition NativeGoodGlobalDictionaryImage
open NativeGoodGlobalDictionarySuccessorPlan NativeExecuteEditLayer NativeExecuteEditLayerOrigin
open NativePatchWindowCommit NativePatchRelay NativeFinishEditPatch NumericParsePass NativeRunBoundaries
open NativePatchEmission FixedScaleController SignatureProvenance SignatureArena RangeTree.RAM

theorem solution : NativeGoodGlobalDictionaryPlanTransition.Spec := by
  intro bits σ p next wo wn root so sn L' L'' u v ids text lower upper left right hImage hTable
    hRoot hEmitted hPublished hNextDictionary hNextVocabulary hspells hleft hright
  rcases hTable with ⟨hPlaced, hModel, hFloor⟩
  have hGlobal := native_good_global_dictionary_image.2 σ p wo wn root so sn L' L'' u v
    hImage ⟨p.vocabulary, hPlaced, hModel, hFloor⟩ hRoot hEmitted hPublished
  have hNext := native_good_global_dictionary_successor_plan p next (p.relay so sn L' L'')
    wo wn root u v ids text lower upper left right hEmitted hNextDictionary hNextVocabulary
    hspells hleft hright
  exact ⟨hGlobal, hNext⟩
