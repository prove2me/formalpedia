-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_global_dictionary_schedule_semantics
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T07:28:00.607481+00:00
-- url     : https://prove2.me/submissions/41979d3e-a198-4849-9fb2-9a8df9cfcbb0

import Definitions.hex_26.hex_0e.Def_DynApproxIdx_Main_NativeGoodGlobalDictionaryScheduleSemantics
import Theorems.hex_b0.hex_4e.Thm_DynApproxIdx_Main_native_good_global_dictionary_successor_plan

open DynApproxIdx.Main
open NativeGoodGlobalDictionaryScheduleSemantics NativeGoodGlobalDictionarySuccessorPlan
open NativeExecuteEditLayer NativePatchRelay NativeFinishEditPatch NumericParsePass NativeRunBoundaries NativePatchEmission

theorem solution : NativeGoodGlobalDictionaryScheduleSemantics.Spec := by
  intro bits H p b wo wn root s d ids text lower upper left right hH hInit hStep
  have hChain : ∀ n, n < H →
      models (p n).dictionary (p n).vocabulary ∧
      spells (p n).vocabulary ids text ∧
      edgeMatches (p n).vocabulary lower left ∧ edgeMatches (p n).vocabulary upper right := by
    intro n
    induction n with
    | zero =>
        intro hn
        exact hInit
    | succ n ih =>
        intro hn
        have hnlt : n < H := by omega
        have hprev := ih hnlt
        have hstep := hStep n (by omega)
        rcases hstep with ⟨hemitted, hdict, hvocab⟩
        rcases hprev with ⟨_, hspells, hleft, hright⟩
        exact native_good_global_dictionary_successor_plan (p n) (p (n + 1)) (b n)
          (wo n) (wn n) (root n) (s n) (d n) ids text lower upper left right
          hemitted hdict hvocab hspells hleft hright
  intro j hj
  exact hChain j hj
