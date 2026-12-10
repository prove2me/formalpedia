-- Prove2me | solution 1 for DynApproxIdx.Main.native_errata_routing_tree_shape
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T17:39:38.400025+00:00
-- url     : https://prove2.me/submissions/d850e0da-b0c5-41aa-933e-3f525add1a2c

import Definitions.hex_d9.hex_e4.Def_DynApproxIdx_Main_NativeErrataRoutingShape
open DynBrooks DynApproxIdx.Main WeightedGroups NativeErrataWeightSplit NativeErrataRoutingNode NativeErrataRouting NativeErrataRoutingShape
set_option maxHeartbeats 3200000

private theorem weightCat (xs ys : List Item) : mass (xs++ys)=mass xs+mass ys := by simp [mass]
private theorem weightCons (x : Item) (xs : List Item) : mass (x::xs)=x.2+mass xs := rfl
private theorem prefixDiff (bs : List Item) (start lo n : ℕ) :
    prefixWeight start bs (lo+n)=prefixWeight start bs lo+mass ((bs.drop lo).take n) := by
  simp only [prefixWeight,List.take_add,weightCat,Nat.add_assoc]
private theorem prefixMono (bs : List Item) (start i j : ℕ) (le : i ≤ j) : prefixWeight start bs i ≤ prefixWeight start bs j := by
  rw [show j=i+(j-i) by omega,prefixDiff];omega
private theorem prefixOne (bs : List Item) (start i : ℕ) (hi : i < bs.length) :
    prefixWeight start bs (i+1)=prefixWeight start bs i+bs[i].2 := by
  unfold prefixWeight
  rw [List.take_succ_eq_append_getElem hi,weightCat]
  simp [mass,Nat.add_assoc]
private theorem segmentLen (bs : List Item) (t : Task) (fits : t.low+t.count ≤ bs.length) : (segment bs t).length=t.count := by
  simp [NativeErrataRoutingShape.segment,Nat.min_eq_left (show t.count ≤ bs.length-t.low by omega)]
private theorem segmentItem (bs : List Item) (t : Task) (i : ℕ) (fits : t.low+t.count ≤ bs.length)
    (li : t.low ≤ i) (ih : i < t.low+t.count) (h : i-t.low < (segment bs t).length) : (segment bs t)[i-t.low]=bs[i]'(by omega) := by
  simp [NativeErrataRoutingShape.segment,List.getElem_take,List.getElem_drop,show t.low+(i-t.low)=i by omega]

private theorem segmentTake (bs : List Item) (t : Task) (i : ℕ) (li : t.low ≤ i) (ih : i < t.low+t.count) :
    (segment bs t).take (i-t.low)=segment bs (t.left i) := by
  simp [NativeErrataRoutingShape.segment,Task.left,List.take_take,Nat.min_eq_left (show i-t.low ≤ t.count by omega)]
private theorem segmentDrop (bs : List Item) (t : Task) (i : ℕ) (li : t.low ≤ i) :
    (segment bs t).drop (i-t.low+1)=segment bs (t.right i) := by
  simp [NativeErrataRoutingShape.segment,Task.right,List.drop_take,List.drop_drop,show t.low+(i-t.low+1)=i+1 by omega,
    show t.count-(i-t.low+1)=t.low+t.count-(i+1) by omega]
private theorem segmentParts (bs : List Item) (t : Task) (i : ℕ) (fits : t.low+t.count ≤ bs.length)
    (li : t.low ≤ i) (ih : i < t.low+t.count) : segment bs t=segment bs (t.left i)++bs[i]'(by omega)::segment bs (t.right i) := by
  let sel:=segment bs t
  have j : i-t.low < sel.length := by dsimp [sel];rw [segmentLen _ _ fits];omega
  have whole : sel=sel.take (i-t.low)++sel[i-t.low]::sel.drop (i-t.low+1) := by
    rw [List.getElem_cons_drop j,List.take_append_drop]
  rw [segmentTake bs t i li ih,segmentItem bs t i fits li ih j,segmentDrop bs t i li] at whole
  exact whole

private theorem splitOK (xs : List Item) (q : ℕ) (hq : q < mass xs) :
    ∃ a t b,split xs q=(a,some t,b) ∧ xs=a++t::b ∧ mass a ≤ q ∧ q < mass a+t.2 := by
  induction xs generalizing q with
  | nil => simp [mass] at hq
  | cons x xs ih =>
    rw [weightCons] at hq
    by_cases h : q < x.2
    · exact ⟨[],x,xs,by simp [split,h],rfl,by simp [mass],by simpa [mass] using h⟩
    · obtain ⟨a,t,b,e,parts,le,lt⟩:=ih (q-x.2) (by omega)
      exact ⟨x::a,t,b,by simp [split,h,e],by rw [parts];rfl,by rw [weightCons];omega,by rw [weightCons];omega⟩

private theorem segmentPos (bs : List Item) (t : Task) (fits : t.low+t.count ≤ bs.length)
    (pos : ∀ b∈bs,0 < b.2) (n : 0 < t.count) : 0 < mass (segment bs t) := by
  have h := segmentParts bs t t.low fits le_rfl (by omega)
  rw [h,weightCat,weightCons]
  have low : t.low < bs.length := by omega
  have keyPos : 0 < bs[t.low].2 := pos _ (List.getElem_mem low)
  omega

private theorem construct (start : ℕ) (bs : List Item) (t : Task) (fuel : ℕ)
    (fits : t.low+t.count ≤ bs.length) (pos : ∀ b∈bs,0 < b.2) (cap : mass (segment bs t) < 2^fuel) :
    Shape start bs t (build fuel (segment bs t)) := by
  induction fuel generalizing t with
  | zero =>
    have e : t.count=0 := by
      by_contra! h
      have hp := segmentPos bs t fits pos (by omega)
      simp only [pow_zero] at cap
      omega
    exact .leaf t (by omega) e
  | succ f ih =>
    by_cases zero : t.count=0
    · have h : segment bs t=[] := by simp [NativeErrataRoutingShape.segment,zero]
      simpa [h,build,split] using (Shape.leaf (start:=start) (bs:=bs) t (by omega) zero)
    · let all:=segment bs t
      have allLen : all.length=t.count := segmentLen bs t fits
      have positive : 0 < mass all := segmentPos bs t fits pos (by omega)
      obtain ⟨l,key,r,cut,parts,lw,ke⟩:=splitOK all (mass all/2) (by omega)
      let i:=t.low+l.length
      have lenParts : l.length+1+r.length=t.count := by
        have q:=congrArg List.length parts
        simp only [List.length_append,List.length_cons,allLen] at q
        omega
      have li : t.low ≤ i := by dsimp [i];omega
      have ir : i < t.low+t.count := by dsimp [i];omega
      have hi : i < bs.length := by omega
      have diff : i-t.low=l.length := by dsimp [i];omega
      have left : segment bs (t.left i)=l := by
        rw [←segmentTake bs t i li ir,←show all=segment bs t by rfl,diff,parts]
        exact List.take_left
      have right : segment bs (t.right i)=r := by
        rw [←segmentDrop bs t i li,←show all=segment bs t by rfl,diff,parts]
        rw [show l.length+1=(l++[key]).length by simp]
        change List.drop (l++[key]).length (l++([key]++r))=r
        rw [←List.append_assoc]
        exact List.drop_left
      have label : bs[i]=key := by
        have idx : i-t.low < (segment bs t).length := by rw [←show all=segment bs t by rfl,allLen,diff];omega
        rw [←segmentItem bs t i fits li ir idx]
        simp [←show all=segment bs t by rfl,diff,parts,List.getElem_append_right]
      have massEq : mass all=mass l+key.2+mass r := by rw [parts,weightCat,weightCons];omega
      have last := prefixDiff bs start t.low t.count
      have leftW : prefixWeight start bs i=prefixWeight start bs t.low+mass l := by
        have eq := prefixDiff bs start t.low l.length
        have eq' : (bs.drop t.low).take l.length=l := by simpa [NativeErrataRoutingShape.segment,Task.left,diff] using left
        rwa [eq'] at eq
      have pivotEq : pivot start bs t=prefixWeight start bs t.low+mass all/2 := by
        unfold pivot
        rw [last]
        change prefixWeight start bs t.low+(prefixWeight start bs t.low+mass all-prefixWeight start bs t.low)/2=_
        congr 1;omega
      have onRank : AtRank start bs t i := by
        refine ⟨li,ir,?_,?_⟩
        · rw [leftW,pivotEq];omega
        · rw [prefixOne _ _ _ hi,leftW,pivotEq,label];omega
      have lfit : (t.left i).low+(t.left i).count ≤ bs.length := by simp [Task.left];omega
      have rfit : (t.right i).low+(t.right i).count ≤ bs.length := by simp [Task.right];omega
      have lc : mass (segment bs (t.left i)) < 2^f := by
        rw [left]
        rw [pow_succ] at cap
        change mass all < 2^f*2 at cap
        omega
      have rc : mass (segment bs (t.right i)) < 2^f := by
        rw [right]
        rw [pow_succ] at cap
        change mass all < 2^f*2 at cap
        omega
      have shapeL:=ih (t.left i) lfit lc
      have shapeR:=ih (t.right i) rfit rc
      have eq : build (f+1) (segment bs t)=.node (build f (segment bs (t.left i))) bs[i] (build f (segment bs (t.right i))) := by
        change build (f+1) all=_
        simp only [build,cut,left,right,label]
      rw [eq]
      exact Shape.fork i hi fits onRank shapeL shapeR

private theorem imageLength (t : Tree) (base : ℕ) : (image base t).length=words t := by
  induction t generalizing base with
  | empty => rfl
  | node l x r il ir => simp [image,words,il,ir];omega

private theorem shapeMeasure (start : ℕ) (bs : List Item) (t : Task) (tree : Tree) (s : Shape start bs t tree) :
    t.low+t.count ≤ bs.length ∧ contents tree=segment bs t ∧ words tree=8*t.count+4 ∧ (image t.node tree).length=words tree := by
  induction s with
  | leaf t fit z =>
    simp [z,NativeErrataRoutingShape.segment,contents,words,image,fit]
  | @fork t l r i hi fit rank left right il ir =>
    obtain ⟨li,iu,_,_⟩:=rank
    have wl := il.2.2.1
    have wr := ir.2.2.1
    have lengths : (t.left i).count+(t.right i).count+1=t.count := by simp [Task.left,Task.right];omega
    refine ⟨fit,?_,?_,?_⟩
    · rw [segmentParts bs t i fit li iu]
      simp [contents,il.2.1,ir.2.1]
    · change 4+words l+words r=8*t.count+4
      rw [wl,wr];omega
    · exact imageLength _ _

theorem solution : NativeErrataRoutingShape.Spec := by
  refine ⟨construct,shapeMeasure,?_,?_⟩
  · intro start bs t i j ai aj
    obtain ⟨_,_,li,ri⟩:=ai
    obtain ⟨_,_,lj,rj⟩:=aj
    by_contra! ne
    rcases lt_or_gt_of_ne ne with ij|ji
    · have m:=prefixMono bs start (i+1) j (by omega)
      omega
    · have m:=prefixMono bs start (j+1) i (by omega)
      omega
  · intro start bs t i hi l r pos left right
    have size := (shapeMeasure start bs _ _ left).2.2.1
    refine ⟨?_,rfl,?_⟩
    · simp [image,Task.header,Task.left,Task.right,Task.endAt,size,Nat.add_assoc]
    · have a:=pos.1
      have b:=pos.2.1
      simp [Task.endAt,Task.right,Task.left]
      omega
