-- Prove2me | solution 1 for DynApproxIdx.Main.native_build_errata_root_from_references
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T20:43:15.951907+00:00
-- url     : https://prove2.me/submissions/d0e07420-eefe-4ea9-b5b6-08917ba09a84

import Definitions.hex_33.hex_7e.Def_DynApproxIdx_Main_NativeErrataRootFromReferences
import Theorems.hex_76.hex_a2.Thm_DynApproxIdx_Main_native_build_errata_lexical_view
import Theorems.hex_18.hex_be.Thm_DynApproxIdx_Main_native_build_errata_root_in_original_order

open DynApproxIdx.Main DynApproxIdx.Main.NativeErrataRootFromReferences DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.NativeCompactMajorityStep (rawKeys)
open DynApproxIdx.Main.NativeNumericFormation (wordsAt)
open DynApproxIdx.Main.NativeLexCatalogOrder (Key)
open DynApproxIdx.Main.NativePackedSymbolRouting (model)
set_option maxHeartbeats 1500000

private theorem toSorted (back : Bool) (ys : List Key) (order : (ys.map (Key.text back)).Pairwise (·≤·)) :
    AbsoluteMajorityWindow.sorted (rawKeys back ys) := by
  intro i j ij limit
  have jValid : j < (ys.map (Key.text back)).length := by simpa [rawKeys] using limit
  have iValid : i < (ys.map (Key.text back)).length := ij.trans_lt jValid
  have atWord (k : ℕ) (fit : k < (ys.map (Key.text back)).length) :
      AbsoluteMajorityWindow.raw (rawKeys back ys) k=(ys.map (Key.text back))[k] := by
    change ((ys.map (Key.text back)).toArray[k]?).getD [] = _
    rw [List.getElem?_toArray,List.getElem?_eq_getElem fit]
    rfl
  rw [atWord i iValid,atWord j jValid]
  rcases Nat.eq_or_lt_of_le ij with rfl | lt
  · exact le_rfl
  · exact List.pairwise_iff_getElem.mp order _ _ iValid jValid lt

theorem solution : NativeErrataRootFromReferences.Spec := by
  constructor
  · intro back σ g h q src dst table pieces depth allowance parts lex name inv xs decode s ready n r ts m
    let refs:=references xs
    obtain ⟨a,sorted,u,ord,ab,sort,ug,up,un,uorig,side,perm,sortedOrd,_ ,ordAt,origAt,ui,uo,heapU⟩:=
      native_build_errata_lexical_view.1 lex table src dst refs s ready.view
    let ys:=ord.map decode
    have project (p : ℕ) (inside : p∈ord) : (decode p).descriptor=p := by
      obtain ⟨x,mem,rfl⟩:=List.mem_map.mp (perm.mem_iff.mp inside)
      rw [ready.inverse x mem]
    have stored : references ys=ord := by
      change (ord.map decode).map Key.descriptor=ord
      rw [List.map_map]
      exact (List.map_congr_left (g:=id) project).trans (List.map_id _)
    have decoded : refs.map decode=xs := by
      unfold refs references
      rw [List.map_map]
      exact (List.map_congr_left (g:=id) ready.inverse).trans (List.map_id _)
    have same : xs.Perm ys := by
      have use := perm.symm.map decode
      rwa [decoded] at use
    have ascending : (ys.map (Key.text back)).Pairwise (·≤·) := by
      unfold ys
      rw [List.map_map,List.pairwise_map]
      apply sortedOrd.imp_of_mem
      intro i j ith jth h
      change (decode i).text back ≤ (decode j).text back
      rwa [ready.keys _ (perm.mem_iff.mp ith),ready.keys _ (perm.mem_iff.mp jth)]
    have refSize : refs.length=n := List.length_map _
    have frameG : lex.g=g := ready.base
    rw [frameG,refSize] at heapU
    have view : SortedView back g table sorted xs ys u :=
      ⟨same,toSorted back ys ascending,ug.trans frameG,by simpa only [frameG] using up,by simpa only [frameG,refSize] using un,
        by simpa only [frameG] using uorig,by rwa [stored],origAt⟩
    obtain ⟨I,go⟩:=ready.next sorted ys u view heapU
    obtain ⟨b,base,rank,keep,key,d,ids,trace,bb,build,selected,reference,d20,d22,d24,bank,chosen,orderPerm,orderEq,indices,
      good,tags,records,tree,visits,visited,tracePerm,traceData,shapes,di,doo,done⟩:=
      native_build_errata_root_in_original_order.1 back σ g h q sorted table pieces depth allowance parts name inv xs ys I u go
    have wordSize := ready.wordSize
    rw [wordSize] at sort
    rw [refSize] at ab
    change b ≤ NativeCompactMajorityControl.work n pieces parts allowance+4+NativeErrataDepthTags.work n pieces parts+
      28+6*n+NativeSortCatalog.Rate m n*Nat.clog 2 (max 1 n)+NativeGroupAndRouteNumericTags.work n at bb
    refine ⟨a+b,base,rank,keep,key,ys,d,ids,trace,by omega,.seq sort build,same,selected,reference,d20,d22,d24,
      bank,chosen,orderPerm,orderEq,indices,good,tags,records,tree,visits,visited,tracePerm,traceData,shapes,di.trans ui,doo.trans uo,?_⟩
    intro j low off first second ne24 ne25 ne20 noEnd shape
    exact (done j low off first second ne24 ne20 noEnd).trans (heapU j low ne24 ne25 shape)
  · intro back cmp room
    exact ⟨native_build_errata_lexical_view.2 cmp room,native_build_errata_root_in_original_order.2 back⟩
