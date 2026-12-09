-- Prove2me | solution 1 for DynApproxIdx.Main.batched_errata_edit_query
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T16:06:55.473797+00:00
-- url     : https://prove2.me/submissions/0251f95b-e19f-4a5a-9810-61afaaa7788c

import Definitions.hex_e3.hex_ff.Def_DynApproxIdx_Main_BatchedErrataSearch
import Theorems.hex_73.hex_92.Thm_DynApproxIdx_Main_static_errata_bucket_partition
import Theorems.hex_ac.hex_a0.Thm_DynApproxIdx_Main_errata_divergence_dispatch
open DynApproxIdx.Main DynApproxIdx.Main.ErrataDivergence DynApproxIdx.Main.ErrataBuckets
open DynApproxIdx.Main.GreedyPrefix DynApproxIdx.Main.BatchedErrata DynApproxIdx.Main.GroupRouting

private theorem score_cons (f : Word → ℕ) (id : ℕ) (e : Entry) (es : List Entry) :
    tally f id (e::es) = value f id e+tally f id es := rfl
private theorem score_cat (f : Word → ℕ) (id : ℕ) (as bs : List Entry) :
    tally f id (as++bs)=tally f id as + tally f id bs := by simp [tally]

private theorem tally_congr (f g : Word → ℕ) (id : ℕ) (xs : List Entry)
    (h : ∀ e∈xs,f e.2=g e.2) : tally f id xs=tally g id xs := by
  apply congrArg List.sum
  apply List.map_congr_left
  intro e he
  simp [value,h e he]

private theorem tally_perm (f : Word → ℕ) (id : ℕ) {xs ys : List Entry} (perm : xs.Perm ys) :
    tally f id xs=tally f id ys := (perm.map _).sum_eq

private theorem tally_add (f g : Word → ℕ) (id : ℕ) (xs : List Entry) :
    tally (fun w => f w+g w) id xs=tally f id xs+tally g id xs := by
  induction xs with
  | nil => simp [tally]
  | cons e es ih =>
    simp only [score_cons,ih]
    by_cases h : e.1=id <;> simp [value,h] <;> omega

private theorem change_keys (f : Word → ℕ) (changeKey : Word → List Word) (id : ℕ) (xs : List Entry) :
    tally f id (transform changeKey xs)=tally (fun w => ((changeKey w).map f).sum) id xs := by
  induction xs with
  | nil => rfl
  | cons e es ih =>
    rw [score_cons]
    change tally f id (((changeKey e.2).map fun w => (e.1,w)) ++ transform changeKey es) = _
    rw [score_cat,ih]
    congr 1
    by_cases eq : e.1=id <;> simp [value,tally,List.map_map,Function.comp_def,eq]

private theorem shorten (f : Word → ℕ) (id d : ℕ) (xs : List Entry) :
    tally f id (suffixes d xs)=tally (fun w => f (w.drop d)) id xs := by
  simp [tally,value,suffixes,List.map_map,Function.comp_def];rfl

private theorem commute (pats : List Word) (k id : ℕ) (xs : List Entry) :
    (pats.map (fun p => tally (reports k p) id xs)).sum =
      tally (fun w => (pats.map (fun p => reports k p w)).sum) id xs := by
  induction pats with
  | nil =>
    change 0 = (xs.map (fun e => if e.1=id then 0 else 0)).sum
    simp
  | cons p pats ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    symm;exact tally_add .. 

private theorem collect {α : Type} (gs : List α) (db : α → List Entry) (work : α → List Call)
    (k id : ℕ) (f : Word → ℕ) (spec : ∀ g∈gs, ((work g).map (result k id)).sum=tally f id (db g)) :
    ((gs.flatMap work).map (result k id)).sum=tally f id (gs.flatMap db) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rw [List.flatMap_cons,List.map_append,List.sum_append,List.flatMap_cons,score_cat]
    rw [spec g (.head _),ih (fun g h => spec g (.tail _ h))]

private theorem flatten_payload (bs : List Bucket) (refs : List Piece) :
    (payloads bs refs).flatten=grouped bs (refs.flatMap members) := by
  simp [payloads,grouped,List.flatMap_def,List.map_flatten,List.flatten_flatten,List.map_map,Function.comp_def]
private theorem distribute (dbs : List (List Entry)) (f : Word → ℕ) (work : List Entry → List Call) (k id : ℕ)
    (h : ∀ db∈dbs, ((work db).map (result k id)).sum=tally f id db) :
    ((dbs.flatMap work).map (result k id)).sum=tally f id dbs.flatten := by
  simpa only [List.flatMap_id] using collect dbs _root_.id work k id f h

private theorem each (bs : List Bucket) (refs : List Piece) (P : Entry → Prop)
    (H : ∀ e∈grouped bs (refs.flatMap members), P e) :
    ∀ db∈payloads bs refs, ∀ e∈db, P e := by
  intro db hb e he
  apply H
  rw [←flatten_payload]
  exact List.mem_flatten.mpr ⟨db,hb,he⟩

private theorem other_ok (x : ℕ) (ps : Word) (db : List Entry) (k id : ℕ)
    (ne : ∀ e∈db, nextKey e.2 ≠ x+1) :
    ((other x ps db).map (result k id)).sum=tally (tied k (x::ps)) id db := by
  simp only [other,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,result,change_keys,
    ←tally_add]
  apply tally_congr
  intro e he
  have n := ne e he
  cases eq : e.2 with
  | nil => simp [tied,tails]
  | cons y ys =>
    have diff : x≠y := by intro h;apply n;simp [eq,nextKey,h]
    simp [tied,tails,diff,Nat.add_assoc]

private theorem same_ok (p : Word) (db : List Entry) (k id : ℕ) :
    ((sameDepth p db).map (result k id)).sum = tally (tied k p) id db := by
  cases p with
  | nil => simp [sameDepth,result];rfl
  | cons x ps =>
    let bs := bins (fun e => nextKey e.2) db
    let r := splitAt bs (x+1)
    obtain ⟨perm,lo,eq,hi,_⟩ := static_errata_bucket_partition db (fun e => nextKey e.2) (x+1)
    change ((grouped bs (r.lower.flatMap members) ++ grouped bs r.equal.toList ++ grouped bs (r.upper.flatMap members)).Perm db) at perm
    let f := tied k (x::ps)
    let L := payloads bs r.lower
    let U := payloads bs r.upper
    have left := distribute L f (other x ps) k id (fun db hb =>
      other_ok x ps db k id (fun e he => (each bs r.lower (fun e => nextKey e.2 < x+1) lo db hb e he).ne))
    have right := distribute U f (other x ps) k id (fun db hb =>
      other_ok x ps db k id (fun e he => (each bs r.upper (fun e => x+1 < nextKey e.2) hi db hb e he).ne'))
    have mid :
        ((r.equal.toList.map (fun i => Call.same ps (transform tails (contentsOf bs i.1)))).map (result k id)).sum =
          tally f id (grouped bs r.equal.toList) := by
      have tag : ∀ e∈grouped bs r.equal.toList, nextKey e.2=x+1 := eq
      cases E : r.equal with
      | none => simp [E,grouped,tally]
      | some a =>
        simp only [E,Option.toList_some,grouped,List.flatMap_cons,List.flatMap_nil,List.append_nil] at tag ⊢
        simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,result,change_keys]
        apply tally_congr
        intro e he
        have v := tag e he
        cases w : e.2 with
        | nil => simp [w,nextKey] at v
        | cons y ys =>
          have same : y=x := Nat.succ.inj (by simpa [w,nextKey] using v)
          simp [f,tied,tails,same]
    have sum := tally_perm f id perm
    simp only [score_cat] at sum
    change (((L++U).flatMap (other x ps) ++ _).map _).sum = _
    rw [List.flatMap_append,List.map_append,List.map_append,List.sum_append,List.sum_append,left,right,mid]
    dsimp only [L,U]
    rw [flatten_payload,flatten_payload]
    change _ = tally f id db
    rw [←sum];ac_rfl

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
theorem solution (r p : Word) (db : List Entry) (k id : ℕ) :
    ((batch r p db).map (result k id)).sum=tally (reports (k+1) p) id db := by
  let d := lcp r p
  let bs := bins (fun e => lcp r e.2) db
  let h := splitAt bs d
  let f := reports (k+1) p
  let L := payloads bs h.lower
  let U := payloads bs h.upper
  obtain ⟨perm,low,equ,high,_⟩ := static_errata_bucket_partition db (fun e => lcp r e.2) d
  change (grouped bs (h.lower.flatMap members) ++ grouped bs h.equal.toList ++ grouped bs (h.upper.flatMap members)).Perm db at perm
  obtain ⟨_,vertical,horizontal,_⟩ := errata_divergence_dispatch r p [] k
  have E (w : Word) (e : lcp r w=d) : tied k (p.drop d) (w.drop d)=f w := by
    have eq := (errata_divergence_dispatch r p [(0,w)] k).1
    have match' : dispatch k r p w=f w := by simpa [f] using eq
    simpa [dispatch,e,d] using match'
  have left : ((L.map (early r p)).map (result k id)).sum=tally f id L.flatten := by
    have aux := distribute L f (fun db => [early r p db]) k id (by
      intro block hb
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,early,result,change_keys]
      apply tally_congr
      intro e he
      exact vertical _ (each bs h.lower (fun e => lcp r e.2 < d) low block hb e he))
    rwa [←List.map_eq_flatMap] at aux
  have right := distribute U f (late r p) k id (by
    intro block hb
    have H := each bs h.upper (fun e => d < lcp r e.2) high block hb
    by_cases empty : lcp r p=p.length
    · simp [late,empty,result]
      apply tally_congr
      intro e he
      simpa only [empty,if_true] using horizontal e.2 (H e he)
    · simp only [late,empty,if_false,List.map_map,Function.comp_def,result,commute]
      apply tally_congr
      intro e he
      simpa only [empty,if_false] using horizontal e.2 (H e he))
  have mid :
      ((h.equal.toList.flatMap (fun i => sameDepth (p.drop d) (suffixes i.1 (contentsOf bs i.1)))).map (result k id)).sum=
      tally f id (grouped bs h.equal.toList) := by
    have tag : ∀ e∈grouped bs h.equal.toList, lcp r e.2=d := equ
    have groupkey : ∀ a∈h.equal.toList, a.1=d := by
      change ∀ a∈(route d _).equal.toList, a.1=d
      apply equal_key
    cases H : h.equal with
    | none => simp [H,grouped,tally]
    | some a =>
      have key : a.1=d := groupkey a (by change a∈h.equal.toList; simp [H])
      simp only [H,Option.toList_some,grouped,List.flatMap_cons,List.flatMap_nil,List.append_nil] at tag ⊢
      rw [same_ok,shorten]
      apply tally_congr
      intro e he
      simpa only [key] using E e.2 (tag e he)
  change (((L.map (early r p) ++ U.flatMap (late r p) ++ _).map _).sum)=_
  rw [List.map_append,List.map_append,List.sum_append,List.sum_append,left,right,mid]
  dsimp only [L,U]
  rw [flatten_payload,flatten_payload]
  have sum := tally_perm f id perm
  simp only [score_cat] at sum
  change _=tally f id db
  rw [←sum];ac_rfl
