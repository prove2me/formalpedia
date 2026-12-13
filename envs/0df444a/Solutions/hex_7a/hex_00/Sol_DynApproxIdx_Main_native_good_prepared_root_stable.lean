-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_prepared_root_stable
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T06:11:05.177657+00:00
-- url     : https://prove2.me/submissions/2a393794-d9a1-47eb-89c0-88b6e42599d6

import Definitions.hex_c9.hex_d1.Def_DynApproxIdx_Main_NativeGoodPreparedRootStable

open DynApproxIdx.Main
open DynBrooks TemporarySideJournal FixedScaleController DirectoryParseRepair
open NativeParseLevels NativeParseLevelsNoLetter NativeExecuteEditLayer NativePrepareEditPatchBuffers
open NativeGoodPreparedRootStable NativeNumericFormation NativeMeasuredSplice OrderedNameTable
open DualPatchFringes NativePatchWindowLoad RangeTree.RAM

theorem solution : NativeGoodPreparedRootStable.Spec := by
  intro w H D top U j ops arenas c d v z p rows xs dones decs names op i bo bn root
    before after width side image hj htop hStable hBank hbo hbn hResult hRoot
  let addr := rowAddress D j
  have hD : 160 ≤ D := image.1.1.directory
  have hAddrFloor : 160 ≤ addr := by dsimp [addr, rowAddress]; omega
  have hAddrSource : addr < minSource D H := by
    dsimp [addr, rowAddress, minSource]
    omega
  have hAddrTop : addr < top := lt_of_lt_of_le hAddrSource image.1.1.sourceFloor
  have hAddrU : addr < U := lt_of_lt_of_le hAddrTop htop
  have hAddrOld : addr < bo - 3 := by
    unfold DualPatchFringes.scratch at hbo
    dsimp [addr]
    omega
  have hAddrNew : addr < bn - 3 := by
    unfold DualPatchFringes.scratch at hbn
    dsimp [addr]
    omega
  have hKept : DualPatchFringes.kept U bo bn before.length after.length addr := by
    refine ⟨by omega, Or.inr (by norm_num [DualPatchFringes.newSpan]; omega),
      Or.inl (by unfold DualPatchFringes.scratch; omega),
      Or.inl (by unfold DualPatchFringes.scratch; omega), ?_, ?_⟩
    · intro hActive
      dsimp [DualPatchFringes.active] at hActive
      omega
    · intro hActive
      dsimp [DualPatchFringes.active] at hActive
      omega
  have hNotSaved : addr ≠ NativePatchWindowLoad.savedOrigin := by
    simp [addr, rowAddress, NativePatchWindowLoad.savedOrigin]
    omega
  rcases hResult with ⟨_, _, _, _, _, _, hFrame⟩
  have hVzNat : (TemporarySideJournal.observe z).mem addr =
      (TemporarySideJournal.observe v).mem addr := hFrame addr hKept hNotSaved
  rcases hBank with ⟨_, _, _, hBankMem⟩
  have hNotOld : addr ≠ NativePatchWindowLoad.limitField .old := by
    simp [addr, rowAddress, NativePatchWindowLoad.limitField]
    omega
  have hNotNew : addr ≠ NativePatchWindowLoad.limitField .new := by
    simp [addr, rowAddress, NativePatchWindowLoad.limitField]
    omega
  have hDv := hBankMem addr (Or.inr (by omega)) hNotOld hNotNew
  calc
    root = (TemporarySideJournal.observe c).mem addr := hRoot
    _ = (d.mem addr).toNat := by
      simpa [TemporarySideJournal.observe, addr] using
        (congrArg (fun x : BitVec w => x.toNat) (hStable addr (by omega))).symm
    _ = (v.mem addr).toNat := by
      exact congrArg (fun x : BitVec w => x.toNat) hDv.symm
    _ = (TemporarySideJournal.observe v).mem addr := by rfl
    _ = (TemporarySideJournal.observe z).mem addr := hVzNat.symm

