-- Prove2me | solution 2 for DynApproxIdx.Main.native_good_prepared_parse_frame_standard
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T04:30:03.417173+00:00
-- url     : https://prove2.me/submissions/c093ec60-3c52-4b4a-adc0-e95e6cc133d8

import Definitions.hex_a6.hex_75.Def_DynApproxIdx_Main_NativeGoodPreparedParseFrameStandard

open DynApproxIdx.Main
open NativeGoodPreparedParseFrameStandard NativeGoodPreparedParseFrame
open NativeParseLevels NativeMeasuredSplice NativeNumericFormation
open NativeEnterRejectedMode NativeStartEditDirectory
open MeasuredSpliceCompanion (base)

theorem solution :
    NativeGoodPreparedParseFrameStandard.Spec := by
  intro R B jobs U H ops D parseTop top fwU wb bo bn row rb i e words arenas d
    hstd enough hD hU hparse htop hgap hrb hwb hbo hbn hrow
  have hwidth : 66 * U + 32 ≤ width fwU := by
    rw [NativeEnterRejectedMode.width]
    nlinarith
  have hmiddle : 66 * U + 32 ≤ middle fwU := by
    rw [NativeEnterRejectedMode.middle]
    nlinarith
  have hwindow : 66 * U + 32 ≤ middle e bo bn := by
    rw [hbo, hbn]
    cases e <;> simp [NativeStartEditDirectory.middle, NativeEnterRejectedMode.middle] <;> nlinarith
  have hrowBound : 66 * U + 32 ≤ row := by
    rw [hrow]
    simp only [NativeEnterRejectedMode.descriptor, NativeEnterRejectedMode.middle]
    nlinarith
  have hbounds : ∀ j,
      (D ≤ j ∧ j < parseTop ∨
        ∃ l, l < H ∧ ∃ q, q < (arenaAt ops arenas l).limit ∧ ∃ k, k < 32 ∧
          j = base (arenaAt ops arenas l).C q + k) →
      160 ≤ j ∧ j < 66 * U + 32 := by
    intro j hprotected
    rcases hprotected with hdir | ⟨l, hl, q, hq, k, hk, hj⟩
    · exact ⟨by omega, by omega⟩
    · subst j
      have hEnough := enough l hl
      cases hkind : NativeParseInfo.kind (ops l) with
      | runs =>
          have hqU : q < U := by
            simpa [arenaAt, hstd, NativeParseLevelsInit.arenas, hkind] using hq
          have hCU : U ≤ (arenaAt ops arenas l).C := by
            simpa [arenaAt, hstd, NativeParseLevelsInit.arenas, hkind] using hEnough.2.2.1
          have hlo : 160 ≤ base (arenaAt ops arenas l).C q + k := by
            dsimp [base]
            omega
          have hhi : base (arenaAt ops arenas l).C q + k < 66 * U + 32 := by
            simp only [arenaAt, hstd, NativeParseLevelsInit.arenas, hkind]
            dsimp [base]
            omega
          exact ⟨hlo, hhi⟩
      | pairs =>
          have hqU : q < U := by
            simpa [arenaAt, hstd, NativeParseLevelsInit.arenas, hkind] using hq
          have hCU : 34 * U ≤ (arenaAt ops arenas l).C := by
            simpa [arenaAt, hstd, NativeParseLevelsInit.arenas, hkind] using hEnough.2.2.1
          have hlo : 160 ≤ base (arenaAt ops arenas l).C q + k := by
            dsimp [base]
            omega
          have hhi : base (arenaAt ops arenas l).C q + k < 66 * U + 32 := by
            simp only [arenaAt, hstd, NativeParseLevelsInit.arenas, hkind]
            dsimp [base]
            omega
          exact ⟨hlo, hhi⟩
  intro j hprotected
  rcases hbounds j hprotected with ⟨h160, hlt⟩
  refine ⟨by omega, by omega, by omega, by omega, ?_, ?_, Or.inl (by omega),
    Or.inl (by omega), Or.inl (by omega), ?_⟩
  · intro heq
    have hwb' : 66 * U + 32 ≤ wb := by simpa [hwb] using hwidth
    omega
  · intro heq
    have : j < rb := by omega
    omega
  · intro hw
    simp [NativeStartEditDirectory.writes, DirectoryParseRepair.passCell,
      DirectoryParseRepair.cutCell, DirectoryParseRepair.removeCell,
      DirectoryParseRepair.arrayCell, DirectoryParseRepair.lengthCell] at hw
    omega
