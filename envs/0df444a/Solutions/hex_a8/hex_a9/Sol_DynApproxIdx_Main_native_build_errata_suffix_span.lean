-- Prove2me | solution 1 for DynApproxIdx.Main.native_build_errata_suffix_span
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T20:43:17.684928+00:00
-- url     : https://prove2.me/submissions/44b52d09-a2a8-46be-ad85-1ac68835bf5f

import Definitions.hex_5b.hex_eb.Def_DynApproxIdx_Main_NativeErrataSuffixSpan
import Theorems.hex_ac.hex_94.Thm_DynApproxIdx_Main_native_prepare_errata_payload_call
import Theorems.hex_1a.hex_be.Thm_DynApproxIdx_Main_native_materialize_errata_suffix_group

open DynApproxIdx.Main DynApproxIdx.Main.NativeErrataSuffixSpan DynApproxIdx.Main.RangeTree.RAM

private theorem highOutside {j : ℕ} (hj : 128 ≤ j) : j∉NativeErrataBucketCopies.scratch := by
  simp [NativeErrataBucketCopies.scratch,NativeErrataPayloadRowInput.scratch,NativeErrataDivergenceEntries.scratch,
    NativeConstructErrataEntry.scratch,NativeCatalogSliceBatch.scratch,NativeCatalogSliceWindow.scratch]
  omega

theorem solution : NativeErrataSuffixSpan.Spec := by
  constructor
  · intro back R frame ordered depth h ref db I s ready rows links vectors
    obtain ⟨floor,space⟩:=ready.frameFit
    obtain ⟨frameR,rankR,countR,depthR⟩:=ready.regs
    obtain ⟨rankFit,countFit,depthFit⟩:=ready.sizes
    obtain ⟨u,start,regs,ui,uo,preserve⟩:=native_prepare_errata_payload_call.1 R frame ordered db.length depth h s
      floor space frameR rankR countR depthR rankFit countFit depthFit ready.values ready.arguments
    have core := ready.decode u regs preserve
    obtain ⟨cost,d,cb,run,final,refs,records,valid,di,doo,done⟩:=native_materialize_errata_suffix_group.1
      back false R ordered h.parent rows links vectors h.stride h.scratch depth ref db I u core
    obtain ⟨rowsLo,linksLo,vectorsLo,tableLo⟩:=core.layout.low
    have frame : d.mem 63=frame := (done 63 (by decide) (Or.inl (by change 63 < NativeErrataDivergenceEntries.rowAt h.rows h.written;omega))
      (Or.inl (by omega)) (Or.inl (by change 63 < NativeErrataDivergenceEntries.vectorAt h.vectors h.stride h.written;omega)) (Or.inl (by omega))).trans regs.1
    refine ⟨15+cost,d,by omega,.seq start run,final,frame,refs,?_,valid,di.trans ui,doo.trans uo,?_⟩
    · intro i x h
      simpa [NativeErrataSuffixRows.form] using records i x h
    · intro j low safe
      exact (done j (highOutside low) safe.1 safe.2.1 safe.2.2.1 safe.2.2.2).trans (preserve j low)
  · intro back
    exact ⟨native_prepare_errata_payload_call.2,native_materialize_errata_suffix_group.2 back false 0⟩
