-- Prove2me | solution 1 for DynApproxIdx.Main.native_bounded_install_update_handlers
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T18:31:24.036958+00:00
-- url     : https://prove2.me/submissions/7ff29824-ad5a-4d63-a2ed-27abbdc629cb

import Definitions.hex_e7.hex_4c.Def_DynApproxIdx_Main_NativeBoundedInstallUpdateHandlers
import Theorems.hex_9e.hex_dc.Thm_DynApproxIdx_Main_native_bounded_fixed_scale_residual_handler

open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.NativeBoundedInstallUpdateHandlers DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.FixedScaleDispatch (startPc endPc commitPc increment decode frontPc routine machine)
open DynApproxIdx.Main.FixedScaleController (initProgram)
open DynApproxIdx.Main.NativeRejectedHardQuery (flagCell)
open DynApproxIdx.Main.NativeFallbackEditFrame (base)
set_option maxHeartbeats 1500000

private theorem lengthCode (b : Block) (pc : ℕ) : (b.code pc).length=b.size := by
  induction b generalizing pc <;> simp [Block.code,Block.size, *] <;> omega
private theorem partAt (left body right : Program) : At (left++body++right) left.length body := by
  intro i ib
  rw [List.append_assoc,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,List.getElem?_append_left ib]

theorem solution : NativeBoundedInstallUpdateHandlers.Spec := by
  intro prob arena goodEdit goodQuery
  let next:=startPc prob arena
  let ret:=commitPc next
  let entry:=endPc next
  let rejected:=rejectedEntry entry goodEdit
  let P:=program prob arena goodEdit goodQuery
  let U:=updates ret goodEdit
  let hard:=entry+(U entry).length
  let routinePrefix:=(initProgram prob arena).emit.code 0++routine next entry hard
  let query:=NativeBoundedFixedScaleResidualHandler.handler base hard ret goodQuery
  let gate:=NativeFallbackGate.code flagCell entry rejected
  let good:=goodEdit (goodEntry entry)
  let raw:=(NativeRunRejectedEdit.program.emit.code rejected)
  let jump : Program := [.jmp ret]
  have preLen : routinePrefix.length=entry := by
    simp only [routinePrefix,routine,List.length_append,lengthCode,List.length_cons,List.length_nil,startPc,entry,next]
    change (initProgram prob arena).emit.size+(_+2+34+increment.emit.size+1)=_
    unfold endPc commitPc frontPc
    omega
  have gateLen : (routinePrefix++gate).length=goodEntry entry := by
    simp [gate,NativeFallbackGate.code,NativeFallbackGate.branchCode,NativeFallbackGate.accepted,goodEntry,lengthCode,preLen,Nat.add_assoc]
  have goodLen : (routinePrefix++gate++good).length=rejected := by rw [List.length_append,gateLen];rfl
  have rawLen : (routinePrefix++gate++good++raw).length=NativeCommitRejectedEdit.bodyEnd rejected := by
    rw [List.length_append,goodLen]
    simp [raw,lengthCode,NativeCommitRejectedEdit.bodyEnd]
  have actual : P=routinePrefix++gate++good++raw++jump++query := by
    simp only [P,program,NativeBoundedFixedScaleResidualHandler.program,machine,routinePrefix,gate,good,raw,jump,query,NativeCommitRejectedEdit.code,
      U,updates,ret,entry,hard,rejected,next,List.append_assoc]
  have gateAt := partAt routinePrefix gate (good++raw++jump++query)
  rw [preLen] at gateAt
  have bodyAt := partAt (routinePrefix++gate++good) raw (jump++query)
  rw [goodLen] at bodyAt
  have jumpAt := partAt (routinePrefix++gate++good++raw) jump query 0 (by change 0<1;decide)
  rw [rawLen,Nat.add_zero] at jumpAt
  have pair := native_bounded_fixed_scale_residual_handler prob arena base U goodQuery
  change At P entry (NativeFallbackGate.code flagCell entry rejected) ∧
    NativeCommitRejectedEdit.Code P rejected ret next
  exact ⟨by simpa only [actual,gate,List.append_assoc] using gateAt,
    ⟨by simpa only [actual,raw,List.append_assoc] using bodyAt,
      by simpa only [actual,jump,List.getElem?_cons_zero,List.append_assoc] using jumpAt,pair.commit,pair.next⟩⟩
