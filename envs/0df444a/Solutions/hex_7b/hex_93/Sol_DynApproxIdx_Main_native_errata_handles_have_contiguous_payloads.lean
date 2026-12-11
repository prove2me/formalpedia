-- Prove2me | solution 1 for DynApproxIdx.Main.native_errata_handles_have_contiguous_payloads
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T20:36:48.320422+00:00
-- url     : https://prove2.me/submissions/e1810ede-f51a-45de-b494-bb736f75f647

import Definitions.hex_16.hex_ef.Def_DynApproxIdx_Main_NativeErrataHandleContents
import Theorems.hex_66.hex_01.Thm_DynApproxIdx_Main_native_errata_bucket_payload_rank_intervals
import Theorems.hex_b8.hex_54.Thm_DynApproxIdx_Main_native_errata_routing_tree_shape

open DynApproxIdx.Main DynApproxIdx.Main.NativeErrataHandleContents
open DynApproxIdx.Main.ErrataBuckets (Bucket weights contentsOf grouped)
open DynApproxIdx.Main.NativeErrataSubtreeRanks (offset width)
open DynApproxIdx.Main.WeightedGroups (mass contents)

theorem solution : NativeErrataHandleContents.Spec := by
  constructor
  · intro bs start t tree good shape
    obtain ⟨le,view,_,_⟩:=native_errata_routing_tree_shape.2.1 start (weights bs) t tree shape
    have lengths : (weights bs).length=bs.length := List.length_map _
    rw [lengths] at le
    rw [view]
    by_cases empty : t.count=0
    · simp [NativeErrataRoutingShape.segment,empty,grouped,width]
    · simp only [offset,empty,if_false,width]
      exact native_errata_bucket_payload_rank_intervals.2 bs t.low t.count good le
  · intro bs start t i good lim pivot item
    have inRange : i < (weights bs).length := pivot.2.1.trans_le lim
    have lengths : (weights bs).length=bs.length := List.length_map _
    have takeOne : ((weights bs).drop i).take 1=[item] := by
      rw [List.take_one_drop_eq_of_lt_length inRange]
      simp [item,List.getElem?_eq_getElem inRange]
    have w : mass ((weights bs).take (i+1))-mass ((weights bs).take i)=item.2 := by
      rw [List.take_add,takeOne]
      simp [mass,List.map_append,List.sum_append]
    have sub := native_errata_bucket_payload_rank_intervals.2 bs i 1 good (by omega)
    dsimp only at sub
    rw [takeOne,w] at sub
    simpa [grouped] using sub
