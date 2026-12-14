-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_emitted_compiler_buffer
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-14T01:02:54.837794+00:00
-- url     : https://prove2.me/submissions/9a869601-d4d0-4f52-a993-8e98ac9e48f1

import Definitions.hex_f1.hex_f7.Def_DynApproxIdx_Main_NativeGoodEmittedCompilerBuffer

open DynApproxIdx.Main DynBrooks NativeExecuteEditLayer NativeFinishEditPatch
open NativeNumericFormation NativeReplacementTree NativeConcretePlanPatchRows
open TemporarySideJournal

private theorem bufferNamed (width : ℕ → ℕ) (t : OrderedNameTable.Table)
    (rs : List DynApproxIdx.Main.NumericParsePass.Item) :
    DynApproxIdx.Main.NativeReplacementTree.buffer width
      (DynApproxIdx.Main.NativeReplacementTree.namedRows t rs) =
      DynApproxIdx.Main.NativeNumericBatch.named width t rs := by
  induction rs generalizing t with
  | nil => rfl
  | cons x xs ih =>
      simp [DynApproxIdx.Main.NativeReplacementTree.buffer,
        DynApproxIdx.Main.NativeReplacementTree.namedRows,
        DynApproxIdx.Main.NativeNumericBatch.named,
        DynApproxIdx.Main.NativeReplacementTree.rowWords] at ih ⊢
      rw [ih]

theorem solution : DynApproxIdx.Main.NativeGoodEmittedCompilerBuffer.Spec := by
  intro bits p so sn wo wn root L' L'' u v b hem
  rcases hem with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hnew, _, _, _, _, _, _⟩
  have htable : b.newTable = p.middleTable := by
    simp [b, DynApproxIdx.Main.NativeExecuteEditLayer.Plan.relay,
      DynApproxIdx.Main.NativeFinishEditPatch.RelayData.newTable,
      DynApproxIdx.Main.NativeExecuteEditLayer.Plan.middleTable]
  rw [bufferNamed, htable]
  exact hnew
