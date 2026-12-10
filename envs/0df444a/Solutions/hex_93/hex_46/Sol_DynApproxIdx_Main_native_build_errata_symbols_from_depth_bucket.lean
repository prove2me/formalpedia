-- Prove2me | solution 1 for DynApproxIdx.Main.native_build_errata_symbols_from_depth_bucket
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T18:16:36.46707+00:00
-- url     : https://prove2.me/submissions/fe84ea0b-4cd6-4d06-8e4a-914bf735bb6d

import Definitions.hex_02.hex_e8.Def_DynApproxIdx_Main_NativeDepthBucketSymbols
import Theorems.hex_ed.hex_59.Thm_DynApproxIdx_Main_native_load_errata_rank_bucket
import Theorems.hex_05.hex_5d.Thm_DynApproxIdx_Main_native_initialize_packed_routing_header
import Theorems.hex_c1.hex_61.Thm_DynApproxIdx_Main_native_build_errata_symbol_routing_from_group

open DynApproxIdx.Main DynApproxIdx.Main.NativeDepthBucketSymbols DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.NativePackedSymbolRouting (arenaEnd model)
open DynApproxIdx.Main.WeightedGroups (mass)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem solution : NativeDepthBucketSymbols.Spec := by
  constructor
  · intro back σ g q parent tmp height parts bucketTable start bank i bs ids group s ready n ts m
    let R:=cap σ
    let bucket:=bs[i]!
    let off:=mass (bs.take i)
    let rs:=(ids.drop off).take bucket.2
    have low:=ready.gLo
    have fit:=ready.gFit
    obtain ⟨u,fetch,depthU,countU,startU,rankWords,rsSize,ip,ot,preserve⟩:=
      native_load_errata_rank_bucket.1 R bucketTable start bank i bs ids s ready.bucket
    have count : u.mem 9=bucket.2 := countU.trans rsSize
    have gReg : u.mem 47=g := (preserve 47 (by decide)).trans ready.gReg
    obtain ⟨v,startup,layout,vi,vo,headerFrame,_⟩:=native_initialize_packed_routing_header.1
      R g bucket.2 u low fit gReg count
    have keepRegs (j : ℕ) (lo : j < 128) : v.mem j=u.mem j :=
      headerFrame j (Or.inl (by omega))
    have stored : NativeNumericFormation.wordsAt v.mem (bank+off) rs := by
      intro j jb
      have reach : off+j < ids.length := by
        change j < ((ids.drop off).take bucket.2).length at jb
        simp only [List.length_take,List.length_drop] at jb
        omega
      have apart:=ready.ranksApart
      exact (headerFrame _ (by omega)).trans (rankWords j jb)
    have bridge : BeforeRouting R g bank i bs ids s v := by
      refine ⟨(keepRegs 8 (by decide)).trans startU,(keepRegs 9 (by decide)).trans countU,
        (keepRegs 11 (by decide)).trans depthU,(keepRegs 47 (by decide)).trans gReg,?_,stored,?_⟩
      · rw [rsSize]
        exact layout
      · intro j no off
        exact (headerFrame j off).trans (preserve j no)
    obtain ⟨c,base,d,order,cb,run,fromBank,chosen,perm,sorted,good,tagEq,rows,tree,di,doo,done⟩:=
      native_build_errata_symbol_routing_from_group.1 back σ g q (bank+off) parent tmp bucket.1 height parts group v (ready.ready v bridge)
    change c ≤ (15*parts+4*height+30)*n+20+NativeSortCatalog.Rate m n*Nat.clog 2 (max 1 n)+
      NativeGroupAndRouteNumericTags.work n at cb
    refine ⟨4+(10+c),base,d,order,by omega,.seq fetch (.seq startup run),fromBank,chosen,perm,sorted,
      good,tagEq,rows,tree,di.trans (vi.trans ip),doo.trans (vo.trans ot),?_⟩
    intro j lowj out t
    have enough : g+36 ≤ arenaEnd g n := by
      unfold arenaEnd NativePackedSymbolRouting.nodes NativePackedSymbolRouting.queue NativePackedSymbolRouting.buckets
        NativePackedSymbolRouting.projection NativePackedSymbolRouting.other NativePackedSymbolRouting.ranks
        NativePackedSymbolRouting.tags NativeGroupAndRouteNumericTags.queueWords NativeGroupAndRouteNumericTags.nodeWords
      omega
    have safe : j∉NativeErrataBucketInput.scratch := by simp [NativeErrataBucketInput.scratch];omega
    exact (done j lowj out t).trans ((headerFrame j (by omega)).trans (preserve j safe))
  · intro back
    exact ⟨native_load_errata_rank_bucket.2,native_initialize_packed_routing_header.2,
      native_build_errata_symbol_routing_from_group.2 back⟩
