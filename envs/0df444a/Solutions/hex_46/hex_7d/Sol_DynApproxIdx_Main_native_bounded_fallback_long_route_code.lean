-- Prove2me | solution 1 for DynApproxIdx.Main.native_bounded_fallback_long_route_code
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T19:34:46.169285+00:00
-- url     : https://prove2.me/submissions/560512c6-3d4b-4150-9b5f-3cd28a150eea

import Definitions.hex_0d.hex_04.Def_DynApproxIdx_Main_NativeBoundedFallbackLongRouteCode
open DynApproxIdx.Main
open DynApproxIdx.Main.NativeBoundedFallbackLongRouteCode
open DynApproxIdx.Main.NativeBoundedFallbackQueryInput
open DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
open DynBrooks

private theorem lengthCode (b : Block) (pc : ℕ) : (b.code pc).length=b.size := by
  induction b generalizing pc <;> simp [Block.code,Block.size, *] <;> omega

private theorem partAt (left body right : Program) : At (left++body++right) left.length body := by
  intro i hi
  rw [List.append_assoc,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
    List.getElem?_append_left hi]

private theorem appendAt {left right : Program} {off : ℕ} {body : Program}
    (h : At right off body) : At (left++right) (left.length+off) body := by
  intro i hi
  rw [List.getElem?_append_right (by omega)]
  simpa [Nat.add_assoc] using h i hi

theorem solution : NativeBoundedFallbackLongRouteCode.Spec := by
  intro frame pc
  let short := (NativeBoundedFallbackQueryInput.shortRoute frame).emit
  let long := NativeBoundedFallbackQueryInput.longRoute.emit
  let test := testCode (reg 7) (reg 0)
  let branchPc := pc+NativeQueryPatternCutoff.program.emit.size+test.size
  let branchCode := (Block.branch 64 long short).code branchPc
  let shortCode := short.code (branchPc+1)
  let longCode := long.code (branchPc+2+short.size)
  let branchPrefix : Program := [.bltz 64 (branchPc+2+short.size)]++shortCode++
    [.jmp (branchPc+(2+long.size+short.size))]
  have hprefix : branchPrefix.length=2+short.size := by
    have hl := lengthCode short (branchPc+1)
    simp [branchPrefix,shortCode,hl]
    omega
  have branchEq : branchCode=branchPrefix++longCode := by
    simp [branchCode,Block.code,branchPrefix,shortCode,longCode,short,long,
      NativeBoundedFallbackQueryInput.shortRoute,NativeBoundedFallbackQueryInput.longRoute]
  have hp := partAt branchPrefix longCode []
  have hbranch : At branchCode (2+short.size) longCode := by
    have hp' : At (branchPrefix++longCode) branchPrefix.length longCode := by simpa using hp
    rw [branchEq,←hprefix]
    exact hp'
  have hroute : At (test.code (pc+NativeQueryPatternCutoff.program.emit.size)++branchCode)
      (test.size+2+short.size) longCode := by
    have htest := lengthCode test (pc+NativeQueryPatternCutoff.program.emit.size)
    have h := appendAt (left:=test.code (pc+NativeQueryPatternCutoff.program.emit.size)) hbranch
    rw [htest] at h
    convert h using 1 <;> omega
  have hinput : At (NativeQueryPatternCutoff.program.emit.code pc++
      (test.code (pc+NativeQueryPatternCutoff.program.emit.size)++branchCode))
      (NativeQueryPatternCutoff.program.emit.size+test.size+2+short.size) longCode := by
    have hcut := lengthCode NativeQueryPatternCutoff.program.emit pc
    have h := appendAt (left:=NativeQueryPatternCutoff.program.emit.code pc) hroute
    rw [hcut] at h
    convert h using 1 <;> omega
  have codeEq : (NativeBoundedFallbackQueryInput.program frame).emit.code pc =
      NativeQueryPatternCutoff.program.emit.code pc++
        (test.code (pc+NativeQueryPatternCutoff.program.emit.size)++branchCode) := by
    simp [NativeBoundedFallbackQueryInput.program,NativeBoundedFallbackQueryInput.route,
      NativeBoundedFallbackQueryInput.shortRoute,NativeBoundedFallbackQueryInput.longRoute,
      NativeQueryPatternCutoff.program,Cmd.emit,Block.code,branchCode,test,branchPc,short,long,
      shortCode,longCode]
  have offEq : longOffset frame=NativeQueryPatternCutoff.program.emit.size+test.size+2+short.size := by
    simp [longOffset,short,test,NativeBoundedFallbackQueryInput.shortRoute,
      NativeQueryPatternCutoff.program]
    omega
  have fragEq : longCode=NativeBoundedFallbackQueryInput.longRoute.emit.code (longPc frame pc) := by
    simp [longCode,long,longPc,longOffset,short,test,branchPc,
      NativeBoundedFallbackQueryInput.shortRoute,NativeBoundedFallbackQueryInput.longRoute,
      Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  change At ((NativeBoundedFallbackQueryInput.program frame).emit.code pc)
    (longOffset frame) (NativeBoundedFallbackQueryInput.longRoute.emit.code (longPc frame pc))
  rw [codeEq,offEq,←fragEq]
  exact hinput
