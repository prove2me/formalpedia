-- Prove2me | solution 1 for DynApproxIdx.Main.native_build_errata_tail_span
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T20:44:32.475569+00:00
-- url     : https://prove2.me/submissions/30562629-e91f-4bb2-8fbc-df36720ab309

import Definitions.hex_bf.hex_c6.Def_DynApproxIdx_Main_NativeErrataTailSpan
import Theorems.hex_ac.hex_94.Thm_DynApproxIdx_Main_native_prepare_errata_payload_call
import Theorems.hex_51.hex_e4.Thm_DynApproxIdx_Main_native_emit_packed_errata_tail_group

open DynApproxIdx.Main DynApproxIdx.Main.NativeErrataTailSpan DynApproxIdx.Main.RangeTree.RAM

private theorem highOutside {j : ℕ} (hj : 128 ≤ j) : j∉NativeErrataBucketCopies.scratch := by
  simp [NativeErrataBucketCopies.scratch,NativeErrataPayloadRowInput.scratch,NativeErrataDivergenceEntries.scratch,
    NativeConstructErrataEntry.scratch,NativeCatalogSliceBatch.scratch,NativeCatalogSliceWindow.scratch]
  omega

theorem solution : NativeErrataTailSpan.Spec := by
  constructor
  · intro back R frame ordered tag h ref db I s ready rows links vectors out
    obtain ⟨floor,space⟩:=ready.frameFit
    obtain ⟨frameR,rankR,countR,tagR⟩:=ready.regs
    obtain ⟨rankFit,countFit,tagFit⟩:=ready.sizes
    obtain ⟨u,start,regs,ui,uo,preserve⟩:=native_prepare_errata_payload_call.1 R frame ordered db.length tag h s
      floor space frameR rankR countR tagR rankFit countFit tagFit ready.values ready.arguments
    let v:=u.put 34 0
    have zero : BEval R (.set 34 0) u 1 v := .set (by change 0 < R;omega)
    have core := ready.decode u regs preserve
    obtain ⟨cost,d,cb,run,final,refs,records,meaning,valid,di,doo,done⟩:=native_emit_packed_errata_tail_group.1
      back R ordered h.parent rows links vectors h.stride h.scratch ref db I v core
    obtain ⟨rowsLo,linksLo,vectorsLo,tableLo⟩:=core.layout.low
    have held (j : ℕ) (ne : j≠34) : v.mem j=u.mem j := by simp [v,NatState.put,Function.update_of_ne ne]
    have frame : d.mem 63=frame := (done 63 (by decide) (Or.inl (by change 63 < NativeErrataDivergenceEntries.rowAt h.rows h.written;omega))
      (Or.inl (by omega)) (Or.inl (by change 63 < NativeErrataDivergenceEntries.vectorAt h.vectors h.stride h.written;omega)) (Or.inl (by omega))).trans ((held 63 (by decide)).trans regs.1)
    refine ⟨15+(1+cost),d,by omega,.seq start (.seq zero run),final,frame,refs,records,meaning,valid,
      di.trans ui,doo.trans uo,?_⟩
    intro j low safe
    exact (done j (highOutside low) safe.1 safe.2.1 safe.2.2.1 safe.2.2.2).trans ((held j (by omega)).trans (preserve j low))
  · intro back
    have one : (Cmd.set 34 0).room := by dsimp [Cmd.room,Expr.need];decide
    exact ⟨native_prepare_errata_payload_call.2,one,native_emit_packed_errata_tail_group.2 back⟩
