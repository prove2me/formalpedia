-- Prove2me | solution 1 for DynApproxIdx.Main.native_publish_errata_suffix_catalog
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T22:48:40.541082+00:00
-- url     : https://prove2.me/submissions/f7698065-c267-4139-80f8-c7eb134c1b76

import Definitions.hex_82.hex_3a.Def_DynApproxIdx_Main_NativeErrataPublishSuffix
import Theorems.hex_f2.hex_0e.Thm_DynApproxIdx_Main_native_save_and_restore_errata_call_frame
import Theorems.hex_38.hex_c9.Thm_DynApproxIdx_Main_native_publish_errata_catalog_at_cursor

open DynApproxIdx.Main DynApproxIdx.Main.NativeErrataPublishSuffix DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.NativeNumericFormation (wordsAt)

private theorem loadWord {R frame off r x : ℕ} (u : NatState)
    (floor : 128 ≤ frame) (fit : frame+off+1<R) (regFits : r<63) (wordFits : x<R)
    (ptr : u.mem 63=frame) (stored : u.mem (frame+off)=x) :
    ∃ d,BEval R (NativeErrataCallFrame.restore off [r]) u 1 d ∧ d.mem 63=frame ∧ d.mem r=x ∧
      d.input=u.input ∧ d.output=u.output ∧ ∀j,j≠r → d.mem j=u.mem j := by
  have dataAt : wordsAt u.mem (frame+off) [x] := by
    intro i ib
    have iz : i=0 := by simp at ib;omega
    subst i
    simpa using stored
  have small (q : ℕ) (mem : q∈[r]) : q<63 := by simp at mem;omega
  have vals (q : ℕ) (mem : q∈[x]) : q<R := by simp at mem;omega
  obtain ⟨d,run,hit,d63,di,doo,heap⟩:=native_save_and_restore_errata_call_frame.2.1 R frame off [r] [x] u
    floor fit ptr rfl (by simp) small vals dataAt
  exact ⟨d,run,d63,hit 0 r x rfl rfl,di,doo,fun j apart=>heap j (by simpa using apart)⟩

theorem solution : NativeErrataPublishSuffix.Spec := by
  constructor
  · intro back R frame input a prior xs s ready
    obtain ⟨floor,fit,pFit,nFit⟩:=ready.limits
    obtain ⟨u,first,u63,u38,ui,uo,heapU⟩:=loadWord (R:=R) (r:=38) (off:=41) s floor fit (by decide)
      pFit ready.frameReg ready.source.1
    have size : u.mem (frame+34)=xs.length := (heapU _ (by omega)).trans ready.source.2
    obtain ⟨v,second,v63,v39,vi,vo,heapV⟩:=loadWord (R:=R) (r:=39) (off:=34) u floor (by omega) (by decide)
      nFit u63 size
    have v38 : v.mem 38=input := (heapV _ (by decide)).trans u38
    have same (j : ℕ) (lo : 128 ≤ j) : v.mem j=s.mem j :=
      (heapV _ (by omega)).trans (heapU _ (by omega))
    obtain ⟨d,emit,d63,rows,posts,count,di,doo,heapD⟩:=native_publish_errata_catalog_at_cursor.1 back R frame input a
      prior xs v (ready.decode v v63 v38 v39 same)
    have run : BEval R program s ((1+1)+(14*xs.length+15)) d := .seq (.seq first second) emit
    exact ⟨d,by simpa only [show (1+1)+(14*xs.length+15)=14*xs.length+17 by omega] using run,d63,rows,posts,count,
      di.trans (vi.trans ui),doo.trans (vo.trans uo),fun j lo no off outside=>(heapD _ lo no off outside).trans (same _ lo)⟩
  · exact ⟨⟨(native_save_and_restore_errata_call_frame.2.2 41 [38] (by intro j b;simp at b;omega)).2,
      (native_save_and_restore_errata_call_frame.2.2 34 [39] (by intro j b;simp at b;omega)).2⟩,
      native_publish_errata_catalog_at_cursor.2⟩
