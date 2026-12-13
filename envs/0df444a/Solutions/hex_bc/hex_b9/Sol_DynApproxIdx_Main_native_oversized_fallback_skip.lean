-- Prove2me | solution 1 for DynApproxIdx.Main.native_oversized_fallback_skip
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T16:41:25.974784+00:00
-- url     : https://prove2.me/submissions/0b3a8c52-8a47-4f66-a1a9-854f65cb2bb6

import Definitions.hex_c8.hex_38.Def_DynApproxIdx_Main_NativeOversizedFallbackSkip
import Theorems.hex_bd.hex_fa.Thm_DynApproxIdx_Main_native_oversized_query_answer_empty
import Theorems.hex_50.hex_43.Thm_DynApproxIdx_Main_native_exact_query_from_live_text_snapshot
import Theorems.hex_38.hex_72.Thm_DynApproxIdx_Main_native_materialize_raw_text_snapshot
import Theorems.hex_81.hex_eb.Thm_DynApproxIdx_Main_native_exact_raw_query_search

open DynApproxIdx.Main
open DynApproxIdx.Main.NativeOversizedFallbackSkip
open DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)

theorem solution : NativeOversizedFallbackSkip.Spec := by
  constructor
  · intro R k P T κ s input
    have answer : AnswerOK k P T [] κ := by
      apply native_oversized_query_answer_empty
      · intro kind
        have long := input.cutoff
        cases κ with
        | oneH => simpa [cutoff,ShortWindow.canEdit] using long
        | allH => simpa [cutoff,ShortWindow.canEdit] using long
        | oneE => simp at kind
        | allE => simp at kind
      · intro kind
        have long := input.cutoff
        cases κ with
        | oneH => simp at kind
        | allH => simp at kind
        | oneE => simpa [cutoff,ShortWindow.canEdit] using long
        | allE => simpa [cutoff,ShortWindow.canEdit] using long
    have test : (reg 58).eval s.mem=1 := input.oversized
    have smallFlag : (reg 58).small R s.mem := ⟨Or.inl (by decide),by have hR:=input.registers; rw [input.oversized]; omega⟩
    have smallZero : (0:Expr).small R s.mem := by have hR:=input.registers; change 0<R; omega
    have run : BEval R program s 1 s := by
      exact .yes ⟨smallZero,smallFlag⟩ (by simp [Expr.eval,input.oversized]) (.skip s)
    exact ⟨s,run,answer,rfl⟩
  · dsimp [program,Cmd.room,Expr.need,NativeSnapshotFallback.program]
    exact ⟨⟨by decide,by decide⟩,trivial,⟨native_materialize_raw_text_snapshot.2,native_exact_raw_query_search.1.2⟩⟩
