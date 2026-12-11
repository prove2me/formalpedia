-- Prove2me | solution 1 for DynApproxIdx.Main.native_build_errata_depth_suffix_symbols
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T20:44:33.957164+00:00
-- url     : https://prove2.me/submissions/61e07c76-5cf3-459c-81f0-70c6bdc727c6

import Definitions.hex_6a.hex_1f.Def_DynApproxIdx_Main_NativeErrataDepthSuffixSymbols
import Theorems.hex_ed.hex_59.Thm_DynApproxIdx_Main_native_load_errata_rank_bucket
import Theorems.hex_a8.hex_a9.Thm_DynApproxIdx_Main_native_build_errata_suffix_span
import Theorems.hex_c4.hex_13.Thm_DynApproxIdx_Main_native_route_errata_suffix_symbols

open DynApproxIdx.Main DynApproxIdx.Main.NativeErrataDepthSuffixSymbols DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.NativePackedSymbolRouting (arenaEnd model)
set_option maxHeartbeats 1500000

theorem solution : NativeErrataDepthSuffixSymbols.Spec := by
  constructor
  · intro back σ frame g q tmp height parts bucketTable start bank index bs ids h ref db I s ready n ks ts m
    let R:=cap σ
    let depth:=bs[index]!.1
    let beginAt:=bank+WeightedGroups.mass (bs.take index)
    obtain ⟨u,fetch,tag,count,ptr,_,len,ui,uo,heapU⟩:=native_load_errata_rank_bucket.1 R bucketTable start bank index bs ids s ready.bucket
    have after:=ready.afterBucket u ptr (count.trans len) tag heapU
    obtain ⟨a,v,ab,suffix,amount,v63,refs,records,valid,vi,vo,heapV⟩:=native_build_errata_suffix_span.1
      back R frame beginAt depth h ref db I u after
    have shape : Rows back ref depth h db v := ⟨refs,records⟩
    have unchanged (j : ℕ) (lo : 128 ≤ j) (absent : j∉NativeErrataBucketInput.scratch) : u.mem j=s.mem j := heapU j absent
    have keepOther (j : ℕ) (lo : 128 ≤ j) : j∉NativeErrataBucketInput.scratch := by
      simp [NativeErrataBucketInput.scratch];omega
    have afterHeap (j : ℕ) (lo : 128 ≤ j) (safe : NativeErrataTransformDepthBucket.Apart j
        (NativeErrataDivergenceEntries.rowAt h.rows h.written) (h.links+h.written)
        (NativeErrataDivergenceEntries.vectorAt h.vectors h.stride h.written) h.stride h.scratch n) : v.mem j=s.mem j :=
      (heapV j lo safe).trans (unchanged j lo (keepOther j lo))
    have symReady := ready.afterSuffix v amount v63 valid shape afterHeap
    obtain ⟨b,base,d,order,trace,bb,route,fromBank,chosen,perm,exactOrder,words,good,kEq,rows,tree,visits,visited,
      tracePerm,traceData,shapes,di,doo,done⟩:=native_route_errata_suffix_symbols.1 back σ frame g q
        (h.links+h.written) tmp height parts ks v symReady
    have nLen : ks.length=n := by simp [ks,keys,n]
    rw [nLen] at bb fromBank perm rows tree visits tracePerm traceData shapes done
    change b ≤ (15*parts+4*height+31)*n+39+NativeSortCatalog.Rate m n*Nat.clog 2 (max 1 n)+NativeGroupAndRouteNumericTags.work n at bb
    change a ≤ (3*(18*h.stride+64)+12)*n+18 at ab
    have rowsD : Rows back ref depth h db d := by
      refine ⟨?_,?_⟩
      · intro j jb
        have lim : j < db.length := by simpa using jb
        obtain ⟨lo,within⟩:=ready.preserveRefs j lim
        exact (done _ lo within.1 within.2).trans (refs j jb)
      · intro i x atRow
        obtain ⟨a,b,c,e⟩:=records i x atRow
        obtain ⟨p,q⟩:=ready.preserveRows i x atRow
        refine ⟨?_,?_,c,e⟩
        · intro j jb
          obtain ⟨low,within⟩:=p j jb
          exact (done _ low within.1 within.2).trans (a j jb)
        · intro j jb
          obtain ⟨low,within⟩:=q j jb
          exact (done _ low within.1 within.2).trans (b j jb)
    refine ⟨4+(a+b),base,d,order,trace,?_,.seq fetch (.seq suffix route),fromBank,chosen,perm,exactOrder,words,good,kEq,
      rows,tree,visits,visited,tracePerm,traceData,shapes,rowsD,di.trans (vi.trans ui),doo.trans (vo.trans uo),?_⟩
    · rw [show (3*(18*h.stride+64)+12+15*parts+4*height+31)*n=
          (3*(18*h.stride+64)+12)*n+(15*parts+4*height+31)*n by ring]
      omega
    · intro j lo outside tmpOff safe
      exact (done j lo outside tmpOff).trans (afterHeap j lo safe)
  · intro back
    exact ⟨native_load_errata_rank_bucket.2,native_build_errata_suffix_span.2 back,native_route_errata_suffix_symbols.2 back⟩
