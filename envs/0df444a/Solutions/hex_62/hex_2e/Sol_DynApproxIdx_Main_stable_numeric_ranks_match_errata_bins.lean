-- Prove2me | solution 1 for DynApproxIdx.Main.stable_numeric_ranks_match_errata_bins
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T20:36:40.935719+00:00
-- url     : https://prove2.me/submissions/3f288c91-291f-40d4-b64e-639cc57bc86c

import Definitions.hex_44.hex_98.Def_DynApproxIdx_Main_NativeStableTagRanks
import Theorems.hex_66.hex_01.Thm_DynApproxIdx_Main_native_errata_bucket_payload_rank_intervals

open DynApproxIdx.Main DynApproxIdx.Main.NativeStableTagRanks
open DynApproxIdx.Main.ErrataBuckets (Entry)
set_option maxHeartbeats 1500000

private theorem restore (xs : List Entry) :
    (List.range xs.length).map (fun i=>xs[i]!)=xs := by
  apply List.ext_get
  · simp
  · intro j h jb
    simp [List.getElem?_eq_getElem jb]

theorem solution : NativeStableTagRanks.Spec := by
  intro tag xs ts ids ys
  have n : ts.length=xs.length := by simp [ts]
  have entry (i : ℕ) (h : i < xs.length) : ts[i]! = tag xs[i]! := by
    have can : i < ts.length := by rw [n];exact h
    rw [getElem!_pos ts i can,getElem!_pos xs i h]
    change (xs.map tag)[i]=tag xs[i]
    rw [List.getElem_map]
  have trans : ids.map (fun i=>xs[i]!)=ys := by
    have law (a : ℕ) (ha : a∈List.range ts.length) (b : ℕ) (hb : b∈List.range ts.length) :
        decide (ts[a%ts.length]! ≤ ts[b%ts.length]!)=decide (tag xs[a]! ≤ tag xs[b]!) := by
      have ap:=List.mem_range.mp ha
      have bp:=List.mem_range.mp hb
      rw [Nat.mod_eq_of_lt ap,Nat.mod_eq_of_lt bp,entry a (by rwa [n] at ap),entry b (by rwa [n] at bp)]
    change ((List.range ts.length).mergeSort (fun a b=>decide (ts[a%ts.length]! ≤ ts[b%ts.length]!))).map (fun i=>xs[i]!)=ys
    rw [List.map_mergeSort (s:=fun a b : Entry=>decide (tag a ≤ tag b)) law,n,restore]
  have serial : NativeTagProjection.values ts ids=ys.map tag := by
    rw [←trans,List.map_map]
    apply List.map_congr_left
    intro i hit
    have inside : i∈List.range ts.length := (List.mergeSort_perm _ _).mem_iff.mp hit
    exact entry i (by rw [←n];exact List.mem_range.mp inside)
  refine ⟨trans,serial,?_⟩
  rw [serial]
  exact ((native_errata_bucket_payload_rank_intervals.1 tag ys).1).symm
