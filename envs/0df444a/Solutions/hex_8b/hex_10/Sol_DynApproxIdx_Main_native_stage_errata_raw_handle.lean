-- Prove2me | solution 1 for DynApproxIdx.Main.native_stage_errata_raw_handle
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T20:47:04.302664+00:00
-- url     : https://prove2.me/submissions/1a3c4828-3d65-4b5e-b04a-e4829ee95c31

import Definitions.hex_27.hex_b4.Def_DynApproxIdx_Main_NativeErrataStageRawHandle
import Theorems.hex_19.hex_f2.Thm_DynApproxIdx_Main_native_select_and_finish_errata_staging_queue
import Theorems.hex_9f.hex_90.Thm_DynApproxIdx_Main_native_queue_errata_raw_handle

open DynApproxIdx.Main DynApproxIdx.Main.NativeErrataStageRawHandle DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.NativeErrataTaskStackIO (slot)
open DynApproxIdx.Main.NativeErrataQueuePayload (result)
set_option maxHeartbeats 1500000

theorem solution : NativeErrataStageRawHandle.Spec := by
  constructor
  · intro R frame offset cursor parent ranks queue refs ids old x s ready
    obtain ⟨floor,fit,active⟩:=ready.limits
    obtain ⟨u,select,frameU,params,ui,uo,heapU⟩:=native_select_and_finish_errata_staging_queue.1 R frame offset
      (NativeErrataQueuePayload.parameters (NativeErrataResidentTaskStack.descriptor x) queue old.length)
      s floor fit active ready.ptr rfl ready.values ready.config
    have input:=ready.decode u frameU params heapU
    obtain ⟨a,v,ab,queueRun,frameV,cursorV,rows,stored,count,vi,vo,heapV⟩:=native_queue_errata_raw_handle.1
      R frame cursor parent ranks queue refs ids old x u input
    obtain ⟨d,finish,frameD,total,di,doo,heapD⟩:=native_select_and_finish_errata_staging_queue.2.1
      R frame offset (result old x).length v floor fit active frameV ready.total count
    have stagingAfter := ready.stagingAfter
    have before := ready.cursorBounds
    have queueSafe := ready.queueApart
    have qLo := ready.queueLow
    have entriesLE : (result old x).length ≤ old.length+1 := by unfold result;split <;> simp
    have same (j : ℕ) (low : 128 ≤ j) (apart : j≠frame+offset+5) : d.mem j=v.mem j :=
      heapD j (by omega) apart
    refine ⟨12+(a+2),d,by omega,.seq select (.seq queueRun finish),frameD,?_,?_,?_,total,
      di.trans (vi.trans ui),doo.trans (vo.trans uo),?_⟩
    · exact (same _ (by omega) (by omega)).trans cursorV
    · intro j jb
      exact (same _ (by have := input.bounds.2.2.1;omega) (by omega)).trans (rows j jb)
    · intro i y ix j jb
      have iBound:= (List.getElem?_eq_some_iff.mp ix).choose
      have l : j < 6 := jb
      have lower : queue ≤ slot queue i+j := by unfold slot;omega
      have upper : slot queue i+j < slot queue (old.length+1) := by unfold slot;omega
      have outside : slot queue i+j≠frame+offset+5 := by omega
      exact (same _ (by omega) outside).trans (stored i y ix j jb)
    · intro j low safe
      obtain ⟨head,countSafe,rowsSafe,atQueue⟩:=safe
      exact (same _ low countSafe).trans ((heapV _ low (by omega) (by omega) rowsSafe atQueue).trans
        (heapU _ (by simp [NativeErrataStageQueue.registers];omega) (by omega)))
  · intro offset
    exact native_select_and_finish_errata_staging_queue.2.2 offset _ native_queue_errata_raw_handle.2
