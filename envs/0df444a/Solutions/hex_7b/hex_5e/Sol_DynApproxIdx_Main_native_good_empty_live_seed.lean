-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_empty_live_seed
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-12T08:14:23.748485+00:00
-- url     : https://prove2.me/submissions/57095043-07c7-49c6-ab38-30ba21ff1245

import Definitions.hex_dd.hex_75.Def_DynApproxIdx_Main_NativeGoodEmptyLiveSeed

open DynApproxIdx.Main
open DynApproxIdx.Main.NativeGoodEmptyLiveSeed

theorem solution : DynApproxIdx.Main.NativeGoodEmptyLiveSeed.Spec := by
  intro R U inv B top s hU hinv hscratch htop hB hroom hR hinvR hdir hlen hhigh hflag
  constructor
  · simpa [seed, RangeTree.RAM.NatState.put, NativeRejectedHardQuery.flagCell,
      FixedScaleController.header] using hflag
  · refine {
      scale := ⟨hU, hinv, hscratch⟩
      arena := ⟨htop, hB, by simpa using hroom⟩
      config := ?_
      flag := ?_
      cursor := ?_
      dict := ?_
      model := ?_
      tree := ?_
      sound := ?_
      text := ?_
      inverse := ?_
      widths := ?_
      raw := ?_ }
    · intro i hi
      change i < 8 at hi
      interval_cases i <;>
        simp [seed, RangeTree.RAM.NatState.put, NativeEnterRejectedMode.config,
          NativeEnterRejectedMode.pattern, NativeEnterRejectedMode.snapshot,
          NativeEnterRejectedMode.scratch, NativeEnterRejectedMode.width,
          NativeEnterRejectedMode.middle, NativeEnterRejectedMode.descriptor,
          NativeRejectedHardQuery.flagCell, FixedScaleController.header,
          FixedScaleController.directory, NativeFallbackEditFrame.base]
    · simp [seed, RangeTree.RAM.NatState.put, NativeRejectedHardQuery.flagCell,
        FixedScaleController.header]
    · refine ⟨?_, ?_, ?_, ?_⟩
      · simpa [seed, RangeTree.RAM.NatState.put, NativeRejectedHardQuery.flagCell,
          FixedScaleController.header] using rfl
      · simpa [seed, RangeTree.RAM.NatState.put, NativeRejectedHardQuery.flagCell,
          FixedScaleController.header] using rfl
      · simpa [seed, RangeTree.RAM.NatState.put, NativeRejectedHardQuery.flagCell,
          FixedScaleController.header] using hlen
      · simpa [seed, RangeTree.RAM.NatState.put, NativeRejectedHardQuery.flagCell,
          FixedScaleController.header] using hhigh
    · simp [seed, RangeTree.RAM.NatState.put, NativeLetterIngress.rootAt,
        NativeLetterIngress.highAt, SignatureArena.encode, NativeRejectedHardQuery.flagCell,
        FixedScaleController.header]
    · simp [NumericParsePass.models, OrderedNameTable.valid, OrderedNameTable.count,
        OrderedNameTable.sorted, OrderedNameTable.Names, MeasuredSequence.Sound,
        MeasuredSequence.flatten]
    · constructor
      · simpa [seed, RangeTree.RAM.NatState.put, NativeLetterIngress.rootAt,
          NativeLetterIngress.highAt, FixedScaleController.directory,
          NativeRejectedHardQuery.flagCell, FixedScaleController.header] using hdir
      · simp [NativeLetterIngress.highAt]
    · constructor
      · simp [MeasuredSequence.Sound]
      · simp [SignatureArena.optCount]
    · simp [NumericParsePass.spells, NativeLetterIngress.entries]
    · simp [NativeLetterIngress.inverseAt]
    · simp [NativePatchRelay.widthPlane]
    · constructor
      · simp
      · constructor
        · have hsmall : 1 < R := by omega
          simpa using hsmall
        · simpa using hinvR

