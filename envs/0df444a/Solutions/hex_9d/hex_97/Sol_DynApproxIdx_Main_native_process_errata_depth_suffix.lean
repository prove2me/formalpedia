-- Prove2me | solution 1 for DynApproxIdx.Main.native_process_errata_depth_suffix
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T22:52:29.709454+00:00
-- url     : https://prove2.me/submissions/16be39bd-9c13-47d7-9fca-bdf0e84fa7e6

import Definitions.hex_fb.hex_59.Def_DynApproxIdx_Main_NativeErrataProcessDepthSuffix
import Theorems.hex_37.hex_b0.Thm_DynApproxIdx_Main_native_allocate_and_route_errata_depth_suffix
import Theorems.hex_a1.hex_73.Thm_DynApproxIdx_Main_native_publish_errata_suffix_catalog
import Theorems.hex_4d.hex_fc.Thm_DynApproxIdx_Main_native_build_errata_symbol_handle_children

open DynApproxIdx.Main DynApproxIdx.Main.NativeErrataProcessDepthSuffix DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.NativeErrataAllocatePayload (Allocated)
set_option maxHeartbeats 1500000

theorem solution : NativeErrataProcessDepthSuffix.Spec := by
  refine ⟨?_,?_,?_⟩
  · intro back edit x stage bs ids h ref db a prior I s A V W Z ready
    obtain ⟨p,u,pb,allocate,⟨im⟩,ui,uo⟩:=native_allocate_and_route_errata_depth_suffix.1 back x bs ids h ref db I s ready.alloc
    let xs:=entries back x h ref bs[x.index]!.1 db
    obtain ⟨v,publish,v63,rows,posts,count,vi,vo,heapV⟩:=native_publish_errata_suffix_catalog.1 back (cap x.σ) x.frame
      (Allocated h x.start db.length).links a prior xs u (ready.publish u im)
    have size : xs.length=db.length := by simp [xs,entries]
    have postsReady : Posted back x.frame a prior xs v := ⟨v63,rows,posts,count⟩
    have frameV (j : ℕ) (lo : 128 ≤ j) (valid : NativeErrataPublishRawHandle.Updating x.frame a prior db.length j) : v.mem j=u.mem j :=
      heapV _ lo valid.1 (by simpa only [size] using valid.2.1) valid.2.2
    obtain ⟨b,d,bb,build,_,done,di,doo⟩:=native_build_errata_symbol_handle_children.1 back edit (cap x.σ) x.frame
      x.g db.length im.bank stage.preorder h.stride stage.raw stage.lower stage.same im.symbols im.order im.trace
      A V W Z v (ready.build u im v postsReady frameV)
    exact ⟨p+((14*xs.length+17)+b),u,d,im,by omega,.seq allocate (.seq publish build),done,di.trans (vi.trans ui),
      doo.trans (vo.trans uo)⟩
  · intro back x h ref depth db u physical
    apply List.ext_getElem?
    intro i
    by_cases inRange : i < db.length
    · have rangeValid : i < (List.range db.length).length := by simpa using inRange
      have stored : db[i]?=some db[i] := List.getElem?_eq_getElem inRange
      have picked : NativeErrataPhysicalBucketContents.pick db i=db[i] := by
        unfold NativeErrataPhysicalBucketContents.pick
        rw [stored]
        rfl
      obtain ⟨_,_,word,owner⟩:=physical.2 i db[i] stored
      unfold NativeBuildTerminalCatalog.abstractEntries entries
      rw [List.getElem?_map,List.getElem?_map,List.getElem?_eq_getElem rangeValid,List.getElem_range,
        List.getElem?_map,stored]
      simp only [Option.map_some]
      rw [picked,owner,word]
    · have rowNone : (List.range db.length)[i]?=none := List.getElem?_eq_none (by simpa using inRange)
      unfold NativeBuildTerminalCatalog.abstractEntries entries
      rw [List.getElem?_map,List.getElem?_map,rowNone,List.getElem?_map,List.getElem?_eq_none (by omega)]
      rfl
  · intro back edit x stage
    exact ⟨native_allocate_and_route_errata_depth_suffix.2 back x,native_publish_errata_suffix_catalog.2,
      native_build_errata_symbol_handle_children.2 back edit stage.raw stage.lower stage.same⟩
