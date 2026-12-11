-- Prove2me | solution 1 for DynApproxIdx.Main.native_queue_errata_tail_handle
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T20:48:06.065296+00:00
-- url     : https://prove2.me/submissions/07c75708-df45-428c-b63f-adcb0f0ea37c

import Definitions.hex_e6.hex_ef.Def_DynApproxIdx_Main_NativeErrataQueueTailHandle
import Theorems.hex_5e.hex_f0.Thm_DynApproxIdx_Main_native_allocate_errata_payload_slab
import Theorems.hex_39.hex_82.Thm_DynApproxIdx_Main_native_build_errata_tail_output_span
import Theorems.hex_47.hex_ea.Thm_DynApproxIdx_Main_native_queue_errata_payload

open DynApproxIdx.Main DynApproxIdx.Main.NativeErrataQueueTailHandle DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.NativeErrataAllocatePayload (Allocated limit rows links vectors)
open DynApproxIdx.Main.NativeErrataDivergenceEntries (rowAt vectorAt)
set_option maxHeartbeats 1500000

theorem solution : NativeErrataQueueTailHandle.Spec := by
  constructor
  · intro back R frame start ordered tag queue h ref db old x I s ready cfg out
    obtain ⟨floor,frameFit,beyond⟩:=ready.frameFit
    obtain ⟨cap,strideFit⟩:=ready.allocation
    obtain ⟨base,count,atCursor⟩:=ready.regs
    obtain ⟨u,allocate,header,endU,baseU,numU,ui,uo,heapU⟩:=native_allocate_errata_payload_slab.1 R frame start db.length h s
      floor frameFit beyond cap strideFit base count atCursor ready.stored
    have after := ready.build u baseU numU header endU heapU
    obtain ⟨a,v,ab,tail,ptr,size,baseV,refs,records,meaning,vi,vo,heapV⟩:=native_build_errata_tail_output_span.1
      back R frame ordered tag cfg ref db I u after
    have area : NativeErrataTransformDepthBucket.Apart (frame+52) cfg.rows cfg.links cfg.vectors h.stride h.scratch db.length := by
      refine ⟨Or.inl ?_,Or.inl ?_,Or.inl ?_,ready.scratchAway⟩
      · change frame+52 < start
        omega
      · change frame+52 < start+12*db.length
        omega
      · change frame+52 < start+15*db.length
        omega
    have stable (j : ℕ) (lo : 128 ≤ j) (apart : NativeErrataTransformDepthBucket.Apart j cfg.rows cfg.links cfg.vectors h.stride h.scratch db.length) :
        v.mem j=u.mem j := heapV j lo apart
    have endV := (stable _ (by omega) area).trans endU
    obtain ⟨b,d,bb,emit,baseD,atQueue,endQ,di,doo,heapD⟩:=native_queue_errata_payload.1 R frame queue old x v
      (ready.emit u v baseV ptr size refs endV heapU stable)
    have endD := (heapD _ (by omega) (by omega) ready.cursorAway).trans endV
    have front := ready.queueBelow
    change a ≤ (3*(18*h.stride+64)+12)*db.length+21 at ab
    have keep (j : ℕ) (lo : start ≤ j) : d.mem j=v.mem j :=
      heapD j (by omega) (by omega) (Or.inr (by omega))
    refine ⟨10+(a+b),d,by omega,.seq allocate (.seq tail emit),baseD,endD,atQueue,endQ,?_,?_,meaning,
      di.trans (vi.trans ui),doo.trans (vo.trans uo),?_⟩
    · intro j jb
      exact (keep _ (by change start ≤ start+12*db.length+j;omega)).trans (refs j jb)
    · intro i y f atRow
      obtain ⟨p,r,x⟩:=records i y f atRow
      refine ⟨(keep _ (by change start ≤ start+12*db.length+i;omega)).trans p,?_,?_⟩
      · intro j jb
        exact (keep _ (by change start ≤ start+4*i+j;omega)).trans (r j jb)
      · intro j jb
        exact (keep _ (by change start ≤ start+15*db.length+h.stride*i+j;omega)).trans (x j jb)
    · intro j low off
      obtain ⟨a16,a17,a18,a20,a51,a52,source,queueSafe⟩:=off
      refine (heapD _ low a51 queueSafe).trans ((stable _ low source).trans (heapU _ ?_ a16 a17 a18 a20 a52))
      simp [NativeErrataAllocatePayload.scratch]
      omega
  · intro back
    exact ⟨native_allocate_errata_payload_slab.2,native_build_errata_tail_output_span.2 back,native_queue_errata_payload.2⟩
