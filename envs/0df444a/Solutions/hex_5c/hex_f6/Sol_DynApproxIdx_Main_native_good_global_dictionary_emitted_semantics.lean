-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_global_dictionary_emitted_semantics
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T07:16:42.547817+00:00
-- url     : https://prove2.me/submissions/20677f42-2d49-48c7-bfda-c87b252a33a1

import Definitions.hex_67.hex_34.Def_DynApproxIdx_Main_NativeGoodGlobalDictionaryEmittedSemantics
import Theorems.hex_e1.hex_ff.Thm_DynApproxIdx_Main_native_good_global_dictionary_prefix_semantics

open DynApproxIdx.Main
open NativeGoodGlobalDictionaryEmittedSemantics NativeGoodGlobalDictionaryPrefixSemantics
open NativeExecuteEditLayer NativePatchRelay NativeFinishEditPatch NumericParsePass NativeRunBoundaries NativePatchEmission

theorem solution : NativeGoodGlobalDictionaryEmittedSemantics.Spec := by
  intro bits p b wo wn root s d ids text lower upper left right hemitted hspells hleft hright
  rcases hemitted with ⟨_, _, hprefix1, hprefix2, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  have hprefix : p.vocabulary <+: b.L'' := hprefix1.trans hprefix2
  exact native_good_global_dictionary_prefix_semantics p.vocabulary b.L'' ids text
      lower upper left right hprefix hspells hleft hright
