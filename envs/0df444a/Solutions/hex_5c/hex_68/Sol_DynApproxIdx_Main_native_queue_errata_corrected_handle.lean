-- Prove2me | solution 1 for DynApproxIdx.Main.native_queue_errata_corrected_handle
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T20:45:50.217568+00:00
-- url     : https://prove2.me/submissions/b89c955b-80b8-4a82-bb07-fd85bea37815

import Definitions.hex_0f.hex_8c.Def_DynApproxIdx_Main_NativeErrataQueueCorrectedHandle
import Theorems.hex_c3.hex_1f.Thm_DynApproxIdx_Main_native_load_errata_corrected_handle
import Theorems.hex_47.hex_ea.Thm_DynApproxIdx_Main_native_queue_errata_payload

open DynApproxIdx.Main DynApproxIdx.Main.NativeErrataQueueCorrectedHandle DynApproxIdx.Main.RangeTree.RAM

theorem solution : NativeErrataQueueCorrectedHandle.Spec := by
  refine ⟨?_,?_,?_⟩
  · intro R frame table start bank logBase j queue bs ids trace job old x s ready decode record
    obtain ⟨a,u,ab,load,base,ptr,num,_,_,ui,uo,heapU⟩:=native_load_errata_corrected_handle.1
      R frame table start bank logBase j bs ids trace job s ready decode
    obtain ⟨b,d,bb,write,frameD,atQueue,endAt,di,doo,heapD⟩:=native_queue_errata_payload.1 R frame queue old x u
      (record u base ptr num heapU)
    exact ⟨a+b,d,by omega,.seq load write,frameD,atQueue,endAt,di.trans ui,doo.trans uo,
      fun j low no outside=>(heapD j low no outside).trans (heapU j low)⟩
  · intro R frame table start bank i queue bs ids old x s ready decode record
    obtain ⟨u,load,base,ptr,num,_,_,_,ui,uo,heapU⟩:=native_load_errata_corrected_handle.2.1
      R frame table start bank i bs ids s ready decode
    obtain ⟨b,d,bb,write,frameD,atQueue,endAt,di,doo,heapD⟩:=native_queue_errata_payload.1 R frame queue old x u
      (record u base ptr num heapU)
    exact ⟨7+b,d,by omega,.seq load write,frameD,atQueue,endAt,di.trans ui,doo.trans uo,
      fun j low no outside=>(heapD j low no outside).trans (heapU j low)⟩
  · intro pivot
    exact ⟨native_load_errata_corrected_handle.2.2 pivot,native_queue_errata_payload.2⟩
