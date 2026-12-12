-- Prove2me | solution 1 for DynApproxIdx.Main.native_prepared_new_window_separated_span
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-12T22:11:29.957315+00:00
-- url     : https://prove2.me/submissions/e68f2922-f1b0-49d8-abd2-94a694a0f327

import Definitions.hex_2a.hex_56.Def_DynApproxIdx_Main_NativePreparedNewWindowSeparatedSpan
import Theorems.hex_25.hex_aa.Thm_DynApproxIdx_Main_native_prepared_new_window_span_frame

open DynApproxIdx.Main NativePreparedNewWindowSpanFrame NativePreparedNewWindowSeparatedSpan
open NativeExecutePatchPair NativePatchWindowLoad DualPatchFringes NativeNumericFormation
open RangeTree.RAM SignatureArena NativeRunBoundaries NativeInternedParsePass

theorem solution : NativePreparedNewWindowSeparatedSpan.Spec := by
  intro bits top words start oldLast middle w side lower upper xs s d hframe hspan htop hstart
    hsrc halloc hsep
  have hlen : (NativeNumericFormation.source w side
      (NativeRunBoundaries.narrow lower upper xs)).length =
      3 * (NativeRunBoundaries.narrow lower upper xs).length := by
    simp [NativeNumericFormation.source, NativeNumericFormation.triple, List.length_flatMap,
      Nat.mul_comm]
  have hnarrow : (NativeRunBoundaries.narrow lower upper xs).length =
      lower.toList.length + xs.length + upper.toList.length := by
    simp [NativeRunBoundaries.narrow, NativeRunBoundaries.one] <;> omega
  have hwithin : middle - 3 * lower.toList.length +
      (NativeNumericFormation.source w side
        (NativeRunBoundaries.narrow lower upper xs)).length ≤
      middle + 3 * xs.length + 3 * upper.toList.length := by
    rw [hlen, hnarrow]
    omega
  have hfield : Protected top words start oldLast (NativePatchWindowLoad.startField .new) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · norm_num [RangeTree.RAM.Outside, NativePatchWindowLoad.startField, DualPatchFringes.newSpan]
    · norm_num [NativePatchWindowLoad.changed, NativePatchWindowLoad.startField, DualPatchFringes.newSpan]
    · norm_num [NativeInternedParsePass.registers, NativeNumericBatch.fillRegs, SignatureArena.internRegs,
        SignatureArena.spliceRegisters, SignatureArena.splitRegisters, SignatureArena.joinWorkRegs,
        NativePatchWindowLoad.startField,
        DualPatchFringes.newSpan]
    · exact Or.inl (by norm_num [NativePatchWindowLoad.startField, DualPatchFringes.newSpan]; omega)
    · exact Or.inl (by norm_num [NativePatchWindowLoad.startField, DualPatchFringes.newSpan]; omega)
    · norm_num [NativePatchWindowCommit.topField, FixedScaleController.header,
        NativePatchWindowLoad.startField, DualPatchFringes.newSpan]
    · norm_num [NativePatchWindowCommit.rootField, FixedScaleController.header,
        NativePatchWindowLoad.startField, DualPatchFringes.newSpan]
    · norm_num [NativePatchWindowLoad.startField, DualPatchFringes.oldSpan, DualPatchFringes.newSpan]
    · norm_num [NativePatchWindowLoad.startField, DualPatchFringes.oldSpan, DualPatchFringes.newSpan]
  have hfieldNext : Protected top words start oldLast (NativePatchWindowLoad.startField .new + 1) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · norm_num [RangeTree.RAM.Outside, NativePatchWindowLoad.startField, DualPatchFringes.newSpan]
    · norm_num [NativePatchWindowLoad.changed, NativePatchWindowLoad.startField, DualPatchFringes.newSpan]
    · norm_num [NativeInternedParsePass.registers, NativeNumericBatch.fillRegs, SignatureArena.internRegs,
        SignatureArena.spliceRegisters, SignatureArena.splitRegisters, SignatureArena.joinWorkRegs,
        NativePatchWindowLoad.startField,
        DualPatchFringes.newSpan]
    · exact Or.inl (by norm_num [NativePatchWindowLoad.startField, DualPatchFringes.newSpan]; omega)
    · exact Or.inl (by norm_num [NativePatchWindowLoad.startField, DualPatchFringes.newSpan]; omega)
    · norm_num [NativePatchWindowCommit.topField, FixedScaleController.header,
        NativePatchWindowLoad.startField, DualPatchFringes.newSpan]
    · norm_num [NativePatchWindowCommit.rootField, FixedScaleController.header,
        NativePatchWindowLoad.startField, DualPatchFringes.newSpan]
    · norm_num [NativePatchWindowLoad.startField, DualPatchFringes.oldSpan, DualPatchFringes.newSpan]
    · norm_num [NativePatchWindowLoad.startField, DualPatchFringes.oldSpan, DualPatchFringes.newSpan]
  have hsource : ∀ j < (NativeNumericFormation.source w side
      (NativeRunBoundaries.narrow lower upper xs)).length,
      Protected top words start oldLast (middle - 3 * lower.toList.length + j) := by
    intro j hj
    have hreg : middle - 3 * lower.toList.length + j ∉ NativeInternedParsePass.registers := by
      intro hm
      simp [NativeInternedParsePass.registers, NativeNumericBatch.fillRegs,
        SignatureArena.internRegs, SignatureArena.spliceRegisters,
        SignatureArena.splitRegisters, SignatureArena.joinWorkRegs] at hm
      omega
    refine ⟨?_, ?_, hreg, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact Or.inr (by omega)
    · intro hm
      simp [NativePatchWindowLoad.changed] at hm
      omega
    · exact Or.inr (by omega)
    · by_cases hold : oldLast ≤ middle - 3 * lower.toList.length
      · exact Or.inr (by omega)
      · have hend := hwithin
        have hsep' := hsep
        rcases hsep' with hold' | hnew'
        · omega
        · exact Or.inl (by omega)
    · norm_num [NativePatchWindowCommit.topField, FixedScaleController.header]
      omega
    · norm_num [NativePatchWindowCommit.rootField, FixedScaleController.header]
      omega
    · norm_num [NativePatchWindowLoad.startField, DualPatchFringes.oldSpan,
        DualPatchFringes.newSpan]
      omega
    · norm_num [NativePatchWindowLoad.startField, DualPatchFringes.oldSpan,
        DualPatchFringes.newSpan]
      omega
  exact native_prepared_new_window_span_frame top words start oldLast middle w side lower upper xs s d
    hframe hspan hfield hfieldNext hsource
