-- Prove2me | solution 1 for DynApproxIdx.Main.native_bounded_fixed_scale_residual_dispatch
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T20:14:34.348418+00:00
-- url     : https://prove2.me/submissions/abdfc5ee-914c-4400-8a49-f510c7f71314

import Definitions.hex_5c.hex_0c.Def_DynApproxIdx_Main_NativeBoundedFixedScaleResidualDispatch
import Theorems.hex_55.hex_6c.Thm_DynApproxIdx_Main_native_bounded_fallback_dispatch_code
open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.NativeBoundedFixedScaleResidualDispatch DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.NativeRejectedHardQuery (flagCell)
open DynApproxIdx.Main.FixedScaleDispatch (startPc endPc commitPc increment decode frontPc routine machine)
open DynApproxIdx.Main.FixedScaleController (initProgram)
set_option maxHeartbeats 1500000

private theorem lengthCode (b : Block) (pc : ℕ) : (b.code pc).length=b.size := by
  induction b generalizing pc <;> simp [Block.code,Block.size, *] <;> omega

private theorem partAt (left body right : Program) : At (left++body++right) left.length body := by
  intro i ib
  rw [List.append_assoc,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,List.getElem?_append_left ib]

theorem solution : NativeBoundedFixedScaleResidualDispatch.Spec := by
  intro b power frame updates fast next update hard
  let e:=next
  let pre:=(initProgram b power).emit.code 0
  let decoder:=decode.emit.code e
  let bridge : Program := [.sub 7 2 1,.bltz 7 update]
  let direct:=directQueryFront (frontPc e) hard
  let commit:=NativeCommitFixedScaleOperation.code (commitPc e) e
  let mid:=pre++decoder++bridge++direct
  let priorCode:=mid++commit++updates update
  let atFast:=NativeFallbackGate.accepted flagCell hard
  let atFallback:=rejected hard fast
  let gate:=NativeFallbackGate.code flagCell hard atFallback
  let good:=fast atFast
  let fallback:=NativeBoundedFallbackDispatchCode.code frame atFallback (commitPc e)
  have lenPre : pre.length=e := by dsimp [pre,e,next,startPc];rw [lengthCode]
  have lenDecoder : decoder.length=decode.emit.size := lengthCode _ _
  have lenDirect : direct.length=34 := by rfl
  have midLength : mid.length=commitPc e := by
    simp only [mid,List.length_append,lenPre,lenDecoder,lenDirect,bridge,List.length_cons,List.length_nil,commitPc,frontPc]
  have endCommit : (mid++commit).length=update := by
    simp only [List.length_append,midLength,commit,NativeCommitFixedScaleOperation.code,lengthCode,List.length_cons,List.length_nil]
    rfl
  have prefixLength : priorCode.length=hard := by simp only [priorCode,List.length_append,endCommit,hard]
  have prefixGate : (priorCode++gate).length=atFast := by
    simp only [List.length_append,prefixLength,gate,NativeFallbackGate.code,NativeFallbackGate.branchCode,
      lengthCode,List.length_cons,List.length_nil,atFast,NativeFallbackGate.accepted]
    omega
  have prefixGood : (priorCode++gate++good).length=atFallback := by
    simp only [List.length_append,prefixGate,atFallback,rejected,good,atFast]
  have installed : program b power frame updates fast=priorCode++gate++good++fallback := by
    simp only [program,FixedScaleDispatch.machine,routine,handler,e,next,update,hard,pre,decoder,bridge,direct,mid,commit,priorCode,
      NativeCommitFixedScaleOperation.code,gate,good,atFast,atFallback,fallback,List.append_assoc]
  refine ⟨?_,?_,?_,?_⟩
  · have act:=partAt priorCode gate (good++fallback)
    rw [prefixLength] at act
    simpa only [installed,gate,List.append_assoc] using act
  · have act:=partAt (priorCode++gate++good) fallback []
    rw [prefixGood] at act
    simpa [installed,fallback,atFallback,e] using act
  · have act:=partAt mid commit (updates update++gate++good++fallback)
    rw [midLength] at act
    simpa only [installed,priorCode,List.append_assoc] using act
  · have first : decoder[0]?=some (.read 0) := rfl
    have act:=partAt pre decoder (bridge++direct++commit++updates update++gate++good++fallback) 0
      (by change 0<decoder.length;rw [lenDecoder];decide)
    rw [lenPre,Nat.add_zero,first] at act
    simpa only [installed,priorCode,mid,List.append_assoc] using act
