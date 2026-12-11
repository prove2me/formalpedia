-- Prove2me | solution 1 for DynApproxIdx.Main.native_errata_corrected_weights_match_transforms
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T20:48:04.132907+00:00
-- url     : https://prove2.me/submissions/fa9393a4-62c2-42f2-9dd8-d24f2afea3d3

import Definitions.hex_f8.hex_1f.Def_DynApproxIdx_Main_NativeErrataCorrectedBucketMeaning
import Theorems.hex_03.hex_54.Thm_DynApproxIdx_Main_native_emit_packed_errata_bucket_copies

open DynApproxIdx.Main DynApproxIdx.Main.NativeErrataCorrectedBucketMeaning
open DynApproxIdx.Main.NativeErrataPhysicalBucketContents (label)
open DynApproxIdx.Main.NativeErrataPackedCorrectedBank (items)
open DynApproxIdx.Main.NativeErrataBucketPass (out)
open DynApproxIdx.Main.ErrataBuckets (weights)
open DynApproxIdx.Main.NativeErrataTransformBuckets (rows)

theorem solution : NativeErrataCorrectedBucketMeaning.Spec := by
  intro back edit ref groups bs count keyOK rowOK source
  apply List.ext_get
  · simp [items,weights,rows]
  · intro j jb jd
    have bound : j < bs.length := by simpa [weights,rows] using jd
    have range : j < groups.length := by omega
    have edge : j < (weights bs).length := by simpa [weights] using bound
    have lookup : groups[j]! = groups[j] := List.getElem!_of_getElem? (List.getElem?_eq_getElem range)
    have use := native_emit_packed_errata_bucket_copies.1 back edit ref groups[j] keyOK
      (rowOK _ (List.getElem_mem range))
    have choose : (groups[j].map (label back))=bs[j].2 := by simpa only [lookup] using source j bound
    change (NativeErrataBucketCopies.contents back edit ref groups[j]).map _ =
      BatchedErrata.transform (transform back edit ref) (groups[j].map (label back)) at use
    rw [choose] at use
    have size : (out back edit ref groups j).length=(BatchedErrata.transform (transform back edit ref) bs[j].2).length := by
      simpa [out,lookup] using congrArg List.length use
    have key : (weights bs)[j]!.1=bs[j].1 := by
      rw [List.getElem!_of_getElem? (List.getElem?_eq_getElem edge)]
      simp [weights]
    unfold items at jb ⊢
    change ((List.range (weights bs).length).map
      (fun i=>((weights bs)[i]!.1,(out back edit ref groups i).length)))[j] = (weights (rows (transform back edit ref) bs))[j]
    rw [List.getElem_map,List.getElem_range,key,size]
    unfold weights rows at jd ⊢
    rw [List.getElem_map,List.getElem_map]
