-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_compiler_buffer_scratch_layout
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-14T01:26:41.301595+00:00
-- url     : https://prove2.me/submissions/8c364f98-172a-4c78-9535-2838b6790669

import Definitions.hex_03.hex_d1.Def_DynApproxIdx_Main_NativeGoodCompilerBufferScratchLayout

open DynApproxIdx.Main

theorem solution : NativeGoodCompilerBufferScratchLayout.Spec := by
  intro a D j top words U q width rs henough hlimit hjobs htop hgap hrow hq i hi
  have hU : 128 ≤ U := by rw [← hlimit]; exact henough.2.1
  have hs : DualPatchFringes.scratch U = 69*U := rfl
  have haddr : 69*U ≤ q+i := by rw [← hs]; omega
  have hbase : MeasuredSpliceCompanion.base a.C U < DualPatchFringes.scratch U := by
    rw [hs] at hgap ⊢
    omega
  have hword : words ≤ U := by omega
  have hcomp : MeasuredSpliceCompanion.base a.C (top+words) < DualPatchFringes.scratch U := by
    rw [hs] at hgap ⊢
    unfold MeasuredSpliceCompanion.base at *
    omega
  have hjobsEnd : a.jobs+words ≤ DualPatchFringes.scratch U := by
    rw [hjobs]
    rw [hs]
    omega
  have hlow : ∀ x, x ∈ NativeMeasuredSplice.registers → x < 128 := by
    intro x hx
    simp [NativeMeasuredSplice.registers, SignatureArena.spliceRegisters,
      SignatureArena.splitRegisters, SignatureArena.joinWorkRegs] at hx
    omega
  have htree : ∀ x, x ∈ NativeReplacementTree.regs → x < 128 := by
    intro x hx
    simp [NativeReplacementTree.regs, SignatureArena.spliceRegisters,
      SignatureArena.splitRegisters, SignatureArena.joinWorkRegs] at hx
    omega
  refine ⟨by omega, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have hpass : q+i = 142 := by simpa [DirectoryParseRepair.passCell] using h
    omega
  · intro h
    have hheader : q+i = 136 := by simpa [FixedScaleController.header] using h
    omega
  · intro h
    rw [hs] at hrow
    have hrow' : D+5*j+1 < 69*U := by
      simpa [FixedScaleController.rowAddress] using hrow
    omega
  · intro h
    rw [hs] at hrow
    have hrow' : D+5*j+1 < 69*U := by
      simpa [FixedScaleController.rowAddress] using hrow
    omega
  · intro hchanged
    rcases hchanged with htouched | hrest
    · rcases htouched with hreg | htouched
      · have := hlow (q+i) hreg; omega
      · rcases htouched with ⟨hlo, hhi⟩ | hrest
        · omega
        · rcases hrest with ⟨hlo, hhi⟩ | hjob
          · omega
          · rcases hjob with ⟨hlo, hhi⟩
            have := hjobsEnd
            omega
    · rcases hrest with htreeRegs | hfixed
      · have := htree (q+i) htreeRegs; omega
      · simp at hfixed
        omega
