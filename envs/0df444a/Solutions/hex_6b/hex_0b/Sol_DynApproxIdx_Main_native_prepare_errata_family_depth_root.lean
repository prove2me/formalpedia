-- Prove2me | solution 1 for DynApproxIdx.Main.native_prepare_errata_family_depth_root
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T20:49:10.207813+00:00
-- url     : https://prove2.me/submissions/f4b45997-8f49-4586-aeea-882760478691

import Definitions.hex_52.hex_38.Def_DynApproxIdx_Main_NativeErrataPreparedFamilyRoot
import Theorems.hex_a1.hex_88.Thm_DynApproxIdx_Main_native_build_errata_root_from_references
import Theorems.hex_07.hex_c5.Thm_DynApproxIdx_Main_native_correct_errata_depth_root
import Theorems.hex_9a.hex_7c.Thm_DynApproxIdx_Main_native_retain_errata_frame_pointer

open DynApproxIdx.Main DynApproxIdx.Main.NativeErrataPreparedFamilyRoot DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.NativeErrataWithFrame (save recover)
set_option maxHeartbeats 1500000

theorem solution : NativeErrataPreparedFamilyRoot.Spec := by
  constructor
  · intro back edit x lex name inv xs decode h dbs V s ready
    obtain ⟨floor,spillFit⟩:=(show 128 ≤ x.spill ∧ x.spill < cap x.σ from ⟨ready.spill.2.1,ready.spill.1⟩)
    obtain ⟨t,tSave,spillT,_,ti,to_,saveHeap⟩:=native_retain_errata_frame_pointer.1 (cap x.σ) x.spill x.frame s
      floor spillFit ready.frame.1 ready.frame.2
    obtain ⟨a,bank,rank,keep,key,ys,v,ids,log,ac,build,_,_,prefixEq,pop,len,table,whereBank,bankV,perm,ord,stored,good,tagged,
      records,tree,visits,logLength,logPerm,logWords,shape,vi,vo,heap⟩:=
      native_build_errata_root_from_references.1 back x.σ x.g x.h x.q x.src x.dst x.table x.pieces x.depth
        x.allowance x.parts lex name inv xs decode t (ready.route t spillT saveHeap)
    have rootHeap (j : ℕ) (held : Held x lex xs.length j) : v.mem j=t.mem j := by
      obtain ⟨lo,off,hold,keep,ne24,ne25,ne20,noEnd,lexical⟩:=held
      exact heap j lo off hold keep ne24 ne25 ne20 noEnd lexical
    obtain ⟨u,uRestore,frameU,ui,uo,memory⟩:=native_retain_errata_frame_pointer.2.1 (cap x.σ) x.spill x.frame v
      floor spillFit ready.frame.1 ((rootHeap _ ready.spill.2).trans spillT)
    have atHeap (j : ℕ) (lo : 128 ≤ j) : u.mem j=v.mem j := memory j (by omega)
    have gLo : 128 ≤ x.g := ready.gLow
    let bs:=NativeGroupNumericTags.buckets (NativeTagProjection.values (depths back xs) ids)
    let im : Image back x xs u := {
      tableBank:=bank,keep:=keep,key:=key,order:=ids,trace:=log,bucketsOf:=bs
      majorityKey:=prefixEq,tagsExact:=ord,tagBuckets:=rfl,bucketValid:=good
      controls:=⟨(atHeap _ (by omega)).trans pop,(atHeap _ (by omega)).trans len,(atHeap _ (by omega)).trans table,
        (atHeap _ (by omega)).trans bankV⟩
      bankChoice:=whereBank,stableOrder:=perm
      sortedIndices:=fun i hi=>(atHeap _ (by rcases whereBank with eq|eq <;> rw [eq] <;> simp only [NativePackedSymbolRouting.ranks,NativePackedSymbolRouting.other,NativePackedSymbolRouting.tags] <;> omega)).trans (stored i hi)
      tagged:=tagged
      records:=fun i hi=>(atHeap _ (by unfold NativePackedSymbolRouting.buckets NativePackedSymbolRouting.projection NativePackedSymbolRouting.other NativePackedSymbolRouting.ranks NativePackedSymbolRouting.tags;omega)).trans (records i hi)
      tree:=fun i hi=>(atHeap _ (by unfold NativePackedSymbolRouting.nodes NativePackedSymbolRouting.queue NativePackedSymbolRouting.buckets NativePackedSymbolRouting.projection NativePackedSymbolRouting.other NativePackedSymbolRouting.ranks NativePackedSymbolRouting.tags;omega)).trans (tree i hi)
      visits:=visits,traceLength:=logLength,tracePerm:=logPerm
      traceWords:=fun i hi=>(atHeap _ (by unfold NativePackedSymbolRouting.queue NativePackedSymbolRouting.buckets NativePackedSymbolRouting.projection NativePackedSymbolRouting.other NativePackedSymbolRouting.ranks NativePackedSymbolRouting.tags;omega)).trans (logWords i hi)
      shapes:=shape }
    have keepHeap (j : ℕ) (held : Held x lex xs.length j) (apart : j≠x.spill) : u.mem j=s.mem j :=
      (atHeap j held.1).trans ((rootHeap j held).trans (saveHeap j apart))
    obtain ⟨b,d,bc,correct,refText,refLen,material,valid,tags,rows,refs,population,di,doo⟩:=
      native_correct_errata_depth_root.1 back edit (cap x.σ) x.frame x.g xs.length bank x.table xs.length
        keep x.refVector x.refRow x.refLink x.correctedTable bs log ids key h (dbs im) (V u im) u
        (ready.correct u im frameU keepHeap)
    change a ≤ rootWork back x lex xs at ac
    refine ⟨(1+(a+1))+b,u,d,im,by change (1+(a+1))+b ≤ rootWork back x lex xs+2+(18*key.slices.length+32+((dbs im).map (NativeErrataBucketPass.budget h)).sum); omega,.seq (.seq tSave (.seq build uRestore)) correct,
      frameU,refText.trans prefixEq,refLen,material,valid,tags,rows,refs,population,
      di.trans (ui.trans (vi.trans ti)),doo.trans (uo.trans (vo.trans to_))⟩
  · intro back x cmp room
    exact ⟨native_retain_errata_frame_pointer.2.2 x.spill _ (native_build_errata_root_from_references.2 back cmp room),
      native_correct_errata_depth_root.2 back⟩
