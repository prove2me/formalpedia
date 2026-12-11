-- Prove2me | solution 1 for DynApproxIdx.Main.native_parse_levels_plan_bank_ready
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T16:44:00.481727+00:00
-- url     : https://prove2.me/submissions/315d4692-68c4-4beb-ac3b-d42ed006ecd8

import Definitions.hex_39.hex_d9.Def_DynApproxIdx_Main_NativeParseLevelsPlanBankReady
import Theorems.hex_57.hex_69.Thm_DynApproxIdx_Main_native_parse_levels_plan_seed

open DynApproxIdx.Main
open FixedScaleController TemporarySideJournal DirectoryParseRepair NativeParseLevels
open NativeParseLevelsSoundAdvance NativeParseLevelsPlanSeed NativeEditDirectoryStep
open NativeExecuteEditLayer NativeFinishEditPatch NativeNumericFormation NativeAdvanceEditPatchHeader
open DynBrooks RangeTree.RAM NativeMeasuredSplice MeasuredParseEndpoints
theorem solution : NativeParseLevelsPlanBankReady.Spec := by
  intro w σ ops arenas D H top U rows xs dones decs names j op a q row x i n width side rs old c
    radix root bank decode name oldMiddle newMiddle before after beforeTokens afterTokens dictionary vocabulary edit
    image hinput hj hop harena hrow hx hold hdecode hcut hbeforeTokens hafterTokens hbeforeLen hn hrows hR hbank
    hw h2j h2H hcursor hmode hbankWidth hpatch
  obtain ⟨p, hp, hpArena, hpTable, hpPass, hpLayers, hpTop, hpU, hpRow, hpOriginal, hpOld,
      hpDecode, hpOp, hpAligned, hpRunnable⟩ :=
    native_parse_levels_plan_seed ops arenas D H top U rows xs dones decs names
      (TemporarySideJournal.observe c) j op a q row x i n width side rs old
      (TemporarySideJournal.observe c) radix root bank decode name oldMiddle newMiddle before after
      beforeTokens afterTokens dictionary vocabulary edit image hinput hj hop harena hrow hx hold hdecode
      hcut hbeforeTokens hafterTokens hbeforeLen hn hrows
  have level := image.1.levels j hj
  rcases level with ⟨enough, topLimit, limitU, height, scratchRoom, planes, storedRow,
    placed, healthy, rootReady, lookupReady, faithful⟩
  rcases enough with ⟨_, limitLow, limitC, jobsRoom, arenaRoom, heightRoom⟩
  have ctrl := hinput.control
  rcases ctrl with ⟨passValue, layersValue, tableValue, topValue, uValue, cutValue,
    removeValue, arrayValue, lengthValue, rowValue⟩
  have memPass : (c.mem passCell).toNat = j := by simpa [TemporarySideJournal.observe] using passValue
  have memLayers : (c.mem (header+5)).toNat = H := by simpa [TemporarySideJournal.observe] using layersValue
  have memTable : (c.mem (header+4)).toNat = D := by simpa [TemporarySideJournal.observe] using tableValue
  have memU : (c.mem (header+7)).toNat = U := by simpa [TemporarySideJournal.observe] using uValue
  have floor := image.1.sourceFloor
  have uLow : 128 ≤ U := by rw [← limitU]; exact limitLow
  have Ult : U < (arenaAt ops arenas j).R := by
    have ule : U ≤ DualPatchFringes.scratch U + 67 := by
      simp [DualPatchFringes.scratch]
      omega
    exact lt_of_le_of_lt ule scratchRoom
  have Droom : D+5*H < (arenaAt ops arenas j).R := by
    simp [DirectoryParseRepair.minSource] at floor
    omega
  have Hlt : H < (arenaAt ops arenas j).R := by
    rw [height]
    omega
  have jlt : j < (arenaAt ops arenas j).R := lt_trans hj Hlt
  have big159 : 159 < (arenaAt ops arenas j).R := by
    have h159 : 159 < DualPatchFringes.scratch U + 67 := by
      simp [DualPatchFringes.scratch]
      omega
    exact lt_trans h159 scratchRoom
  have hR' : (arenaAt ops arenas j).R = cap σ := by simpa [harena] using hR
  have hBankPtr : p.bank = bank := by simp [hp, NativeParseLevelsPlanSeed.make]
  have Dcap : D+5*H < cap σ := by simpa [hR'] using Droom
  have jcap : j < cap σ := by simpa [hR'] using jlt
  have Hcap : H < cap σ := by simpa [hR'] using Hlt
  have big159cap : 159 < cap σ := by simpa [hR'] using big159
  have hpatch' : (c.mem NativeAdvanceEditPatchHeader.patchBase).toNat = p.bank := by
    simpa [hBankPtr] using hpatch
  have guard : NativeEditDirectoryStep.Guard σ D j H row c := by
    refine ⟨hw, image.1.directory, ?_, h2j, h2H, ?_, ?_, memTable, memLayers, memPass,
      ?_, hcursor, hmode⟩
    · exact Dcap
    · exact jcap
    · exact Hcap
    · intro _
      exact rowValue
  have bankReady : NativeExecuteEditLayer.BankReady σ p c := by
    simp only [NativeExecuteEditLayer.BankReady]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hpatch', ?_, ?_, hbankWidth⟩
    · rw [hpArena]
      exact hR'
    · simp [hp, NativeParseLevelsPlanSeed.make, hop]
    · exact big159cap
    · simpa [hBankPtr] using hbank
    · have hUcap : U < cap σ := by simpa [hR'] using Ult
      simpa [hpU] using hUcap
    · simpa [hpPass] using jcap
    · simpa [hpU] using memU
    · simpa [hpPass] using memPass
  exact ⟨p, hp, hpAligned, guard, bankReady⟩
