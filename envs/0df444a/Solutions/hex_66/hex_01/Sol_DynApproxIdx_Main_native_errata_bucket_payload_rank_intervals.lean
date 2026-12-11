-- Prove2me | solution 1 for DynApproxIdx.Main.native_errata_bucket_payload_rank_intervals
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T20:34:58.67841+00:00
-- url     : https://prove2.me/submissions/97242f0c-ea25-41eb-a753-1ba1245da6b5

import Definitions.hex_27.hex_c7.Def_DynApproxIdx_Main_NativeErrataPayloadRanks

open DynApproxIdx.Main DynApproxIdx.Main.NativeErrataPayloadRanks
open DynApproxIdx.Main.ErrataBuckets (Entry Bucket gather weights contentsOf grouped)
open DynApproxIdx.Main.WeightedGroups (mass)
set_option maxHeartbeats 1500000

private theorem matching (tag : Entry→ℕ) (xs : List Entry) :
    weights (gather tag xs)=NativeGroupNumericTags.buckets (xs.map tag) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    let ys:=NativeGroupNumericTags.entries (xs.map tag)
    change weights (gather tag xs)=weights (gather NativeGroupNumericTags.key ys) at ih
    change weights (gather tag (x::xs))=weights (gather NativeGroupNumericTags.key ((tag x,[])::ys))
    cases left : gather tag xs with
    | nil =>
      cases right : gather NativeGroupNumericTags.key ys with
      | nil => simp [gather,left,right,weights,NativeGroupNumericTags.key]
      | cons a rest => simp [left,right,weights] at ih
    | cons first tail =>
      obtain ⟨k,list⟩:=first
      cases right : gather NativeGroupNumericTags.key ys with
      | nil => simp [left,right,weights] at ih
      | cons first' tail' =>
        obtain ⟨key,list'⟩:=first'
        have h : (k,list.length)::weights tail=(key,list'.length)::weights tail' := by
          simpa [left,right,weights] using ih
        obtain ⟨same,tailEq⟩:=List.cons.inj h
        have keyEq : k=key := congrArg Prod.fst same
        have lengthEq : list.length=list'.length := congrArg Prod.snd same
        subst key
        by_cases hit : tag x=k <;> simp [gather,left,right,weights,NativeGroupNumericTags.key,hit,lengthEq,
          show List.map (fun b : Bucket=>(b.1,b.2.length)) tail=List.map (fun b : Bucket=>(b.1,b.2.length)) tail' from tailEq]

private theorem flatten (tag : Entry→ℕ) (xs : List Entry) : extent (gather tag xs)=xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [gather]
    cases h : gather tag xs with
    | nil =>
      rw [h] at ih
      change []=xs at ih
      exact congrArg (List.cons x) ih
    | cons pair tail =>
      obtain ⟨key,ys⟩:=pair
      rw [h] at ih
      have eq : ys++extent tail=xs := ih
      change extent (if tag x=key then (key,x::ys)::tail else (tag x,[x])::(key,ys)::tail)=x::xs
      by_cases good : tag x=key
      · rw [if_pos good]
        exact congrArg (List.cons x) eq
      · rw [if_neg good]
        exact congrArg (List.cons x) eq

private theorem extentLen (bs : List Bucket) :
    (extent bs).length=mass (weights bs) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    change (b.2++extent bs).length=b.2.length+mass (weights bs)
    rw [List.length_append,ih]

private theorem uniqueKey {bs : List Bucket} (ordered : (weights bs).Pairwise fun a b=>a.1 < b.1) :
    bs.Pairwise (fun a b=>a.1≠b.1) :=
  (List.pairwise_map.mp ordered).imp (fun h=>ne_of_lt h)

private theorem lookupHere {bs : List Bucket} {b : Bucket}
    (ordered : bs.Pairwise (fun a c=>a.1≠c.1)) (present : b∈bs) : contentsOf bs b.1=b.2 := by
  induction bs with
  | nil => cases present
  | cons row rest ih =>
    obtain ⟨head,tail⟩:=List.pairwise_cons.mp ordered
    rcases List.mem_cons.mp present with hyp | h
    · subst b
      simp [contentsOf,List.lookup]
    · have diff : row.1≠b.1 := head b h
      have bne : (b.1 == row.1)=false := by simpa using Ne.symm diff
      simpa [contentsOf,List.lookup,bne] using ih tail h

private theorem payload (bs : List Bucket) (ls : List Bucket) (order : bs.Pairwise (fun a b=>a.1≠b.1))
    (subset : ∀ x∈ls,x∈bs) : grouped bs (weights ls)=extent ls := by
  induction ls with
  | nil => rfl
  | cons b ls ih =>
    change contentsOf bs b.1++grouped bs (weights ls)=b.2++extent ls
    rw [lookupHere order (subset b (List.mem_cons_self ..)),ih (fun x mem=>subset x (List.mem_cons_of_mem _ mem))]

private theorem ranges (bs : List Bucket) (lo width : ℕ) (good : NativeErrataBuckets.Good (weights bs))
    (_ : lo+width ≤ bs.length) :
    let part:=((weights bs).drop lo).take width
    let shift:=mass ((weights bs).take lo)
    let size:=mass ((weights bs).take (lo+width))-shift
    grouped bs part=((extent bs).drop shift).take size := by
  intro part shift size
  let before:=bs.take lo
  let middle:=(bs.drop lo).take width
  let after:=bs.drop (lo+width)
  have pick : part=weights middle := by simp [part,middle,weights,List.map_take,List.map_drop]
  have initial : shift=(extent before).length := by simp [shift,before,extentLen,weights,List.map_take]
  have join : before++middle++after=bs := by
    rw [List.append_assoc]
    have eq : after=(bs.drop lo).drop width := by simp [after,List.drop_drop]
    unfold before middle
    rw [eq,List.take_append_drop,List.take_append_drop]
  have prefixJoin : before++middle=bs.take (lo+width) := by
    dsimp [before,middle]
    rw [List.take_add]
  have sizeEq : size=(extent middle).length := by
    unfold size
    rw [initial,show (weights bs).take (lo+width)=weights (before++middle) from by
      rw [prefixJoin];simp [weights,List.map_take],←extentLen]
    simp [extent,List.flatMap_append]
  have correct := payload bs middle (uniqueKey good.2) (fun x h=>List.mem_of_mem_drop (List.mem_of_mem_take h))
  rw [pick,correct,initial,sizeEq,←join]
  simp only [extent,List.flatMap_append,List.append_assoc]
  rw [List.drop_left,List.take_left]
 
theorem solution : NativeErrataPayloadRanks.Spec := by
  exact ⟨fun tag xs=>⟨matching tag xs,flatten tag xs⟩,ranges⟩
