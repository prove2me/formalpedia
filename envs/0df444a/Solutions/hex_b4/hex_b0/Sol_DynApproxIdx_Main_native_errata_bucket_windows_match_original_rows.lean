-- Prove2me | solution 1 for DynApproxIdx.Main.native_errata_bucket_windows_match_original_rows
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T20:38:54.837883+00:00
-- url     : https://prove2.me/submissions/c4cbe701-ad3f-4269-ab2c-4ade8d818ce5

import Definitions.hex_7a.hex_94.Def_DynApproxIdx_Main_NativeErrataPhysicalBucketContents
import Theorems.hex_66.hex_01.Thm_DynApproxIdx_Main_native_errata_bucket_payload_rank_intervals
import Theorems.hex_62.hex_2e.Thm_DynApproxIdx_Main_stable_numeric_ranks_match_errata_bins
import Theorems.hex_99.hex_11.Thm_DynApproxIdx_Main_native_errata_bucket_members_have_their_tag

open DynApproxIdx.Main DynApproxIdx.Main.NativeErrataPhysicalBucketContents
open DynApproxIdx.Main.ErrataBuckets (Bucket bins weights contentsOf grouped)
open DynApproxIdx.Main.NativeErrataPayloadRanks (extent)
open DynApproxIdx.Main.WeightedGroups (mass)
set_option maxHeartbeats 1500000

private theorem byMass (xs : List Bucket) : (extent xs).length=mass (weights xs) := by
  induction xs with
  | nil => rfl
  | cons b tail ih =>
    change (b.2++extent tail).length=b.2.length+mass (weights tail)
    rw [List.length_append,ih]

private theorem atKey {xs : List Bucket} {b : Bucket}
    (ordered : xs.Pairwise (fun a c=>a.1≠c.1)) (present : b∈xs) : contentsOf xs b.1=b.2 := by
  induction xs with
  | nil => cases present
  | cons row rest ih =>
    obtain ⟨head,tail⟩:=List.pairwise_cons.mp ordered
    rcases List.mem_cons.mp present with hyp | h
    · subst b
      simp [contentsOf,List.lookup]
    · have diff : row.1≠b.1 := head b h
      have bne : (b.1 == row.1)=false := by simpa using Ne.symm diff
      simpa [contentsOf,List.lookup,bne] using ih tail h

theorem solution : NativeErrataPhysicalBucketContents.Spec := by
  intro back tag xs source keys ids abs bs dbs good
  have weightsLen : bs.length=abs.length := by simp [bs,weights]
  have dbLength : dbs.length=bs.length := by simp [dbs,groups]
  have idBound (i : ℕ) (h : i∈ids) : i < xs.length := by
    change i ∈ (List.range keys.length).mergeSort _ at h
    have inside := List.mem_range.mp ((List.mergeSort_perm _ _).mem_iff.mp h)
    simpa [keys,source] using inside
  have projected := (stable_numeric_ranks_match_errata_bins tag source).1
  have sorted : extent abs=source.mergeSort (fun a b=>decide (tag a ≤ tag b)) :=
    (native_errata_bucket_payload_rank_intervals.1 tag _).2
  have through : (ids.map (pick xs)).map (label back)=extent abs := by
    rw [sorted,←projected,List.map_map]
    apply List.map_congr_left
    intro i hi
    have inRange := idBound i hi
    have element : (source[i]!)=label back xs[i] := by
      have p : i < source.length := by simpa [source] using inRange
      rw [List.getElem!_of_getElem? (List.getElem?_eq_getElem p)]
      exact List.getElem_map _
    have pickEq : pick xs i=xs[i] := by
      unfold pick
      rw [List.getElem?_eq_getElem inRange]
      rfl
    exact (congrArg (label back) pickEq).trans element.symm
  have ord : abs.Pairwise (fun a b=>a.1≠b.1) :=
    (List.pairwise_map.mp good.2).imp (fun h=>ne_of_lt h)
  have each (i : ℕ) (bound : i < abs.length) :
      let db:=window xs ids bs i
      db.map (label back)=abs[i].2 ∧ db.length=bs[i]!.2 ∧ ∀ x∈db,tag (label back x)=bs[i]!.1 := by
    let db:=window xs ids bs i
    let b:=abs[i]
    have range : i < bs.length := by omega
    have weightEq : bs[i]! =(b.1,b.2.length) := by
      rw [List.getElem!_of_getElem? (List.getElem?_eq_getElem range)]
      exact List.getElem_map _
    have sub : (bs.drop i).take 1=[bs[i]!] := by
      rw [List.take_one_drop_eq_of_lt_length range,List.getElem!_of_getElem? (List.getElem?_eq_getElem range)]
      rfl
    have count : mass (bs.take (i+1))-mass (bs.take i)=bs[i]!.2 := by
      rw [List.take_add,sub]
      simp [mass,List.map_append,List.sum_append]
    have sourceSlice := native_errata_bucket_payload_rank_intervals.2 abs i 1 good (by omega)
    change grouped abs ((bs.drop i).take 1) = ((extent abs).drop (mass (bs.take i))).take
      (mass (bs.take (i+1))-mass (bs.take i)) at sourceSlice
    rw [sub,count] at sourceSlice
    have thisBucket : contentsOf abs bs[i]!.1=b.2 := by
      rw [weightEq]
      exact atKey ord (List.getElem_mem bound)
    have payload : ((extent abs).drop (mass (bs.take i))).take bs[i]!.2=b.2 := by
      have shape : grouped abs [bs[i]!]=contentsOf abs bs[i]!.1 := by simp [grouped]
      rw [shape,thisBucket] at sourceSlice
      exact sourceSlice.symm
    have labels : db.map (label back)=b.2 := by
      have select := congrArg (fun entries : List ErrataBuckets.Entry=>
        (entries.drop (mass (bs.take i))).take bs[i]!.2) through
      have selectEq : db.map (label back)=((extent abs).drop (mass (bs.take i))).take bs[i]!.2 := by
        simpa [db,window,List.map_take,List.map_drop,List.map_map] using select
      exact selectEq.trans payload
    refine ⟨labels,?_,?_⟩
    · have countEq := congrArg List.length labels
      simpa [weightEq] using countEq
    · intro x found
      have hx : label back x∈b.2 := labels ▸ List.mem_map.mpr ⟨x,found,rfl⟩
      have bIn : b∈abs := List.getElem_mem bound
      simpa only [weightEq] using native_errata_bucket_members_have_their_tag tag source b bIn (label back x) hx
  have sameWeights : dbs.map List.length=bs.map Prod.snd := by
    apply List.ext_get
    · simp [dbLength]
    · intro i ai bi
      have ir : i < bs.length := by simpa using bi
      have bound : i < abs.length := by omega
      have length := (each i bound).2.1
      simpa [dbs,groups,List.getElem!_of_getElem? (List.getElem?_eq_getElem ir)] using length
  refine ⟨dbLength,each,?_⟩
  rw [sameWeights,show (bs.map Prod.snd).sum=mass bs from rfl,←byMass abs,sorted,List.length_mergeSort]
  simp [source]
