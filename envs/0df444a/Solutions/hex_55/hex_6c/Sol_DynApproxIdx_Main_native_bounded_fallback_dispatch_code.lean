-- Prove2me | solution 1 for DynApproxIdx.Main.native_bounded_fallback_dispatch_code
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T19:48:49.688231+00:00
-- url     : https://prove2.me/submissions/3a4cb32d-b3ec-4105-bd35-752a5000aaa6

import Definitions.hex_61.hex_44.Def_DynApproxIdx_Main_NativeBoundedFallbackDispatchCode
open DynApproxIdx.Main
open DynApproxIdx.Main.NativeBoundedFallbackDispatchCode
open DynApproxIdx.Main.RangeTree.RAM
open DynBrooks

private theorem lengthCode (b : Block) (pc : ℕ) : (b.code pc).length=b.size := by
  induction b generalizing pc <;> simp [Block.code,Block.size, *] <;> omega

private theorem partAt (left body right : Program) : At (left++body++right) left.length body := by
  intro i hi
  rw [List.append_assoc,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
    List.getElem?_append_left hi]

theorem solution : NativeBoundedFallbackDispatchCode.Spec := by
  intro frame pc commit
  let pre := NativeQueryPatternCutoff.program.emit.code pc
  let branch := NativeBranchBoundedUnsigned.code 8 7 0 (longPc pc) (shortPc frame pc)
  let long := longCommand.emit.code (longPc pc)
  let short := (shortCommand frame).emit.code (shortPc frame pc)
  have hpre : pre.length=NativeQueryPatternCutoff.program.emit.size := by
    exact lengthCode _ _
  have hbranch : branch.length=3 := by simp [branch,NativeBranchBoundedUnsigned.code]
  have hlonglen : long.length=longCommand.emit.size := by exact lengthCode _ _
  have hoff : longOffset=NativeQueryPatternCutoff.program.emit.size+3 := by
    simp [longOffset,NativeBranchBoundedUnsigned.code]
  have h1 : At (code frame pc commit) NativeQueryPatternCutoff.program.emit.size branch := by
    change At (pre++branch++long++[.jmp commit]++short++[.jmp commit]) _ branch
    have h := partAt pre branch (long++Instr.jmp commit::(short++[.jmp commit]))
    simpa [hpre] using h
  have h2 : At (code frame pc commit) longOffset long := by
    change At (pre++branch++long++[.jmp commit]++short++[.jmp commit]) _ long
    have h := partAt (pre++branch) long ([.jmp commit]++short++[.jmp commit])
    rw [hoff]
    simpa [List.length_append,hpre,hbranch] using h
  have h3 : At (code frame pc commit) shortOffset short := by
    change At (pre++branch++long++[.jmp commit]++short++[.jmp commit]) _ short
    have h := partAt (pre++branch++long++[.jmp commit]) short [.jmp commit]
    have hs : (pre++branch++long++[Instr.jmp commit]).length=shortOffset := by
      simp [List.length_append,hpre,hbranch,hlonglen,shortOffset,hoff,
        longCommand,shortCommand] <;> omega
    rw [← hs]
    exact h
  exact ⟨h1,h2,h3⟩
