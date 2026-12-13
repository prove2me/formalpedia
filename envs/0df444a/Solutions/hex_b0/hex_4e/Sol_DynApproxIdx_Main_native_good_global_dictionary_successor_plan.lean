-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_global_dictionary_successor_plan
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T07:24:13.583354+00:00
-- url     : https://prove2.me/submissions/08dfdbc1-ee9a-4a51-b51e-0ae4f1861738

import Definitions.hex_ec.hex_4b.Def_DynApproxIdx_Main_NativeGoodGlobalDictionarySuccessorPlan
import Theorems.hex_5c.hex_f6.Thm_DynApproxIdx_Main_native_good_global_dictionary_emitted_semantics

open DynApproxIdx.Main
open NativeGoodGlobalDictionarySuccessorPlan NativeGoodGlobalDictionaryEmittedSemantics
open NativeExecuteEditLayer NativePatchRelay NativeFinishEditPatch NumericParsePass NativeRunBoundaries NativePatchEmission

theorem solution : NativeGoodGlobalDictionarySuccessorPlan.Spec := by
  intro bits p next b wo wn root s d ids text lower upper left right hemitted hdict hvocab
    hspells hleft hright
  have hEmit := hemitted
  rcases hemitted with ⟨_, _, _, _, _, hmodelFinal, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  have hsem := native_good_global_dictionary_emitted_semantics p b wo wn root s d ids text
    lower upper left right hEmit hspells hleft hright
  rw [hdict, hvocab]
  exact ⟨hmodelFinal, hsem⟩
