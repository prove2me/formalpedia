-- Prove2me | solution 1 for DynApproxIdx.Main.batched_errata_light_call_halving
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T16:32:40.19755+00:00
-- url     : https://prove2.me/submissions/bad70db8-298d-4618-90b5-4c81e4136693

import Definitions.hex_74.hex_01.Def_DynApproxIdx_Main_ErrataLightCalls
import Theorems.hex_73.hex_92.Thm_DynApproxIdx_Main_static_errata_bucket_partition
import Theorems.hex_30.hex_d4.Thm_DynApproxIdx_Main_errata_light_child_halving
open DynApproxIdx.Main ErrataDivergence BatchedErrata ErrataBuckets MajorityReference ErrataLightCalls GroupRouting WeightedGroups
private theorem equal_key (d : ℕ) (tr : DynApproxIdx.Main.WeightedGroups.Tree) :
    ∀ a∈(route d tr).equal.toList, a.1=d := by
  induction tr with
  | empty => simp [route]
  | node l x r il ir =>
    by_cases h : d < x.1
    · simpa [route,h] using il
    · by_cases j : x.1 < d
      · simpa [route,h,j] using ir
      · have eq : x.1=d := by omega
        intro a ha
        obtain rfl : a=x := by simpa [route,h,j] using ha
        exact eq
private theorem common (r p : Word) : (r.take (lcp r p)) = p.take (lcp r p) := by
  induction r generalizing p with
  | nil => simp [lcp]
  | cons x r ih =>
    cases p with
    | nil => simp [lcp]
    | cons y p =>
      by_cases h : x=y
      · subst y;simpa [lcp,Nat.add_comm 1] using ih p
      · simp [lcp,h]

private theorem equal_bucket (xs : List Entry) (tag : Entry → ℕ) (d : ℕ) (i : Item)
    (hi : i∈(splitAt (bins tag xs) d).equal.toList) :
    (contentsOf (bins tag xs) i.1).Perm (xs.filter fun e => tag e=d) := by
  let bs := bins tag xs
  let h := splitAt bs d
  change i∈h.equal.toList at hi
  obtain ⟨parts,lo,mid,up,_⟩ := static_errata_bucket_partition xs tag d
  change (grouped bs (h.lower.flatMap members) ++ grouped bs h.equal.toList ++ grouped bs (h.upper.flatMap members)).Perm xs at parts
  cases eq : h.equal with
  | none => simp [eq] at hi
  | some a =>
    obtain rfl : i=a := by simpa [eq] using hi
    have low : (grouped bs (h.lower.flatMap members)).filter (fun e => decide (tag e=d))=[] := by
      apply List.filter_eq_nil_iff.mpr
      intro e he
      have := lo e he
      simp;omega
    have high : (grouped bs (h.upper.flatMap members)).filter (fun e => decide (tag e=d))=[] := by
      apply List.filter_eq_nil_iff.mpr
      intro e he
      have := up e he
      simp;omega
    have middle : (grouped bs h.equal.toList).filter (fun e => decide (tag e=d))=grouped bs h.equal.toList := by
      apply List.filter_eq_self.mpr
      intro e he
      simpa using mid e he
    have pf := parts.filter (fun e => decide (tag e=d))
    simp only [List.filter_append,low,high,middle,List.nil_append,List.append_nil] at pf
    simpa only [eq,Option.toList_some,grouped,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.nil_append] using pf

private theorem follow_count (keys : List Word) (u : Word) :
    (follow keys u).length = keys.countP (fun w => decide (u<+:w)) := by
  induction u generalizing keys with
  | nil => simp [follow]
  | cons c cs ih =>
    rw [follow,ih]
    induction keys with
    | nil => simp [child]
    | cons w ws iw =>
      cases w with
      | nil => simpa [child] using iw
      | cons x xs =>
        by_cases e : c=x
        · subst x;simpa [child,List.countP_cons] using iw
        · simpa [child,e,List.countP_cons] using iw

private theorem tail_length (db : List Entry) : (transform tails db).length ≤ db.length := by
  induction db with
  | nil => simp [transform]
  | cons e es ih =>
    cases h : e.2 <;> simp [transform,tails,h] at ih ⊢ <;> omega

private theorem longer_prefix (d x : ℕ) (p w ps : Word)
    (ht : p.take d = w.take d) (hp : p.drop d=x::ps) (hw : nextKey (w.drop d)=x+1) :
    p.take (d+1)<+:w := by
  induction d generalizing p w with
  | zero =>
    simp only [List.drop_zero] at hp hw
    subst p
    cases w with
    | nil => simp [nextKey] at hw
    | cons y ys =>
      have : y=x := Nat.add_right_cancel hw
      subst y;simp
  | succ d ih =>
    cases p with
    | nil => simp at hp
    | cons a p =>
      cases w with
      | nil => simp at ht
      | cons b w =>
        simp only [List.take_succ_cons,List.cons.injEq] at ht
        rcases ht with ⟨rfl,ht⟩
        simpa using ih p w ht hp hw

private theorem matching_population (r p : Word) (db : List Entry) (d x : ℕ) (ps : Word)
    (hd : d=lcp r p) (hp : p.drop d=x::ps) (i j : Item)
    (hi : i∈(splitAt (bins (fun e => lcp r e.2) db) d).equal.toList)
    (hj : let ys := suffixes i.1 (contentsOf (bins (fun e => lcp r e.2) db) i.1)
          j∈(splitAt (bins (fun e => nextKey e.2) ys) (x+1)).equal.toList) :
    let ys := suffixes i.1 (contentsOf (bins (fun e => lcp r e.2) db) i.1)
    (transform tails (contentsOf (bins (fun e => nextKey e.2) ys) j.1)).length ≤ population r p db := by
  let bs := bins (fun e => lcp r e.2) db
  let src := contentsOf bs i.1
  let ys := suffixes i.1 src
  let sy := bins (fun e => nextKey e.2) ys
  have key := equal_key d _ i hi
  have p1 := equal_bucket db (fun e => lcp r e.2) d i hi
  have p2 := equal_bucket ys (fun e => nextKey e.2) (x+1) j hj
  change src.Perm _ at p1
  change (contentsOf sy j.1).Perm _ at p2
  change (transform tails (contentsOf sy j.1)).length ≤ _
  apply le_trans (tail_length _)
  rw [p2.length_eq,←List.countP_eq_length_filter]
  change ((src.map (fun e : Entry => ((e.1,e.2.drop i.1) : Entry))).countP (fun e => decide (nextKey e.2=x+1))) ≤ _
  rw [List.countP_map,key]
  let keep := fun e : Entry => decide (nextKey (e.2.drop d)=x+1)
  change src.countP keep ≤ _
  rw [p1.countP_congr (p':=keep) (by simp),List.countP_filter]
  unfold population
  rw [follow_count,List.countP_map,←hd]
  apply List.countP_mono_left
  intro e _ hh
  simp only [keep,Bool.and_eq_true,decide_eq_true_eq] at hh
  have h1 := common r p
  have h2 := common r e.2
  rw [←hd] at h1
  rw [show lcp r e.2=d from hh.2] at h2
  exact decide_eq_true (longer_prefix d x p e.2 ps (h1.symm.trans h2) hp hh.1)

theorem solution (p : Word) (db : List Entry) (q : Word) (sub : List Entry)
    (mem : Call.same q sub ∈ batch (heavy (db.map Prod.snd)) p db) :
    sub.length ≤ population (heavy (db.map Prod.snd)) p db ∧
    2*sub.length ≤ db.length ∧ q.length < p.length := by
  let r := heavy (db.map Prod.snd)
  let d := lcp r p
  let bs := bins (fun e => lcp r e.2) db
  let h := splitAt bs d
  rcases List.mem_append.mp mem with m|m
  · rcases List.mem_append.mp m with m|m
    · obtain ⟨_,_,abs⟩ := List.mem_map.mp m
      contradiction
    · obtain ⟨ys,_,mc⟩ := List.mem_flatMap.mp m
      unfold late at mc
      split at mc <;> simp_all
  · obtain ⟨i,hi,mc⟩ := List.mem_flatMap.mp m
    let ys := suffixes i.1 (contentsOf bs i.1)
    change Call.same q sub∈sameDepth (p.drop d) ys at mc
    cases ep : p.drop d with
    | nil => simp [ep,sameDepth] at mc
    | cons x ps =>
      rw [ep] at mc
      rcases List.mem_append.mp mc with mc|mc
      · obtain ⟨_,_,mm⟩ := List.mem_flatMap.mp mc
        simp [other] at mm
      · obtain ⟨j,hj,he⟩ := List.mem_map.mp mc
        injection he with pq subeq
        subst q;subst sub
        have bound := matching_population r p db d x ps rfl ep i j hi hj
        have hp := congrArg List.length ep
        simp only [List.length_drop,List.length_cons] at hp
        have hh := (errata_light_child_halving (db.map Prod.snd)).2 p (show d<p.length by omega)
        change 2*population r p db ≤ _ at hh
        exact ⟨bound,by simpa using (le_trans (Nat.mul_le_mul_left 2 bound) hh),by omega⟩
