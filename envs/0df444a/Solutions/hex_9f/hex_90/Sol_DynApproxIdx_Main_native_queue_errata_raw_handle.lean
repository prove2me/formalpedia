-- Prove2me | solution 1 for DynApproxIdx.Main.native_queue_errata_raw_handle
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T20:45:53.139722+00:00
-- url     : https://prove2.me/submissions/5592db3b-fb2c-4d5d-961c-5ee08d02c35f

import Definitions.hex_58.hex_6d.Def_DynApproxIdx_Main_NativeErrataQueueRawHandle
import Theorems.hex_0b.hex_45.Thm_DynApproxIdx_Main_native_reserve_errata_reference_words
import Theorems.hex_9d.hex_47.Thm_DynApproxIdx_Main_native_project_errata_handle_with_span
import Theorems.hex_47.hex_ea.Thm_DynApproxIdx_Main_native_queue_errata_payload

open DynApproxIdx.Main DynApproxIdx.Main.NativeErrataQueueRawHandle DynApproxIdx.Main.RangeTree.RAM

theorem solution : NativeErrataQueueRawHandle.Spec := by
  constructor
  · intro R frame cursor parent ranks queue refs ids old x s ready
    obtain ⟨floor,frameFit,cLow,cFit⟩:=ready.bounds
    obtain ⟨base,count,atCursor⟩:=ready.regs
    obtain ⟨u,reserve,dest,next,ui,uo,heapU⟩:=native_reserve_errata_reference_words.1 R frame cursor ids.length s
      floor frameFit cLow cFit base count atCursor
    obtain ⟨a,v,ab,gather,packed,ptr,n,frameV,vi,vo,heapV⟩:=native_project_errata_handle_with_span.1
      R frame parent ranks cursor refs ids u (ready.project u dest next heapU)
    have cursorV : v.mem (frame+52)=cursor+ids.length :=
      (heapV _ (by omega) ready.cursorApart.1).trans next
    have after (j : ℕ) (lo : 128 ≤ j) (ne : j≠frame+52) (out : j < cursor ∨ cursor+ids.length ≤ j) : v.mem j=s.mem j :=
      (heapV j lo out).trans (heapU j (by omega) ne)
    obtain ⟨b,d,bb,emit,frameD,atQueue,endAt,di,doo,heapD⟩:=native_queue_errata_payload.1 R frame queue old x v
      (ready.emit v frameV ptr n packed cursorV after)
    have cursorD := (heapD _ (by omega) (by omega) ready.cursorApart.2).trans cursorV
    have keep := ready.outputsSeparate
    have beyond := ready.cursorBefore
    refine ⟨2+(a+b),d,by omega,.seq reserve (.seq gather emit),frameD,cursorD,?_,atQueue,endAt,
      di.trans (vi.trans ui),doo.trans (vo.trans uo),?_⟩
    · intro j jb
      have bound : j < ids.length := by simpa [NativeTagProjection.values] using jb
      exact (heapD _ (by omega) (by omega) (by omega)).trans (packed j jb)
    · intro j lo no51 no52 out queueOff
      exact (heapD _ lo no51 queueOff).trans (after _ lo no52 out)
  · exact ⟨native_reserve_errata_reference_words.2,native_project_errata_handle_with_span.2,native_queue_errata_payload.2⟩
