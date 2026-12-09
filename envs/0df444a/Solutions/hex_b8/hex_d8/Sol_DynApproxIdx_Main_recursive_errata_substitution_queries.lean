-- Prove2me | solution 1 for DynApproxIdx.Main.recursive_errata_substitution_queries
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T16:23:07.550877+00:00
-- url     : https://prove2.me/submissions/56672e0d-2e75-4d57-bc02-1d4e5c6202d5

import Definitions.hex_71.hex_89.Def_DynApproxIdx_Main_SubstitutionErrata
import Theorems.hex_73.hex_92.Thm_DynApproxIdx_Main_static_errata_bucket_partition
import Theorems.hex_c2.hex_95.Thm_DynApproxIdx_Main_recursive_errata_terminal_queries
open DynApproxIdx.Main DynApproxIdx.Main.ErrataDivergence DynApproxIdx.Main.ErrataBuckets
open DynApproxIdx.Main.BatchedErrata DynApproxIdx.Main.GroupRouting DynApproxIdx.Main.SubstitutionErrata
open HammingSumset729.Approximation

private theorem match_spec (p s : Word) (k : ℕ) :
    hits k p s=if p.length ≤ s.length ∧ distance p (s.take p.length) ≤ k then 1 else 0 := by
  induction p generalizing s k with
  | nil => simp [hits,distance]
  | cons x p ih =>
    cases s with
    | nil => simp [hits]
    | cons y s =>
      by_cases h : x=y
      · subst y
        have er : hits k (x::p) (x::s)=hits k p s := by cases k <;> simp [hits]
        have ed : distance (x::p) (x::s.take p.length) = distance p (s.take p.length) := by
          simp [distance,List.filter_cons]
        simp only [er,List.length_cons,List.take_succ_cons,ed,Nat.add_le_add_iff_right]
        exact ih s k
      · cases k with
        | zero => simp [hits,h,distance,List.filter_cons]
        | succ k => simpa [hits,h,distance,List.filter_cons] using ih s k

private theorem same_head (k x : ℕ) (p s : Word) : hits k (x::p) (x::s)=hits k p s := by cases k <;> simp [hits]
private theorem empty_pattern (k : ℕ) (s : Word) : hits k [] s=1 := by rw [hits]
private theorem corrected_cons (b : ℕ) (r s : Word) :
    corrected (b::r) (b::s) = (corrected r s).map (List.cons b) := by
  unfold corrected
  simp only [lcp,if_true,Nat.add_comm 1,List.take_succ_cons,List.drop_succ_cons]
  cases r.drop (lcp r s) <;> cases s.drop (lcp r s) <;> rfl

private theorem vertical (r p s : Word) (k : ℕ) (before : lcp r s < lcp r p) :
    ((corrected r s).map (hits k p)).sum = hits (k+1) p s := by
  induction r generalizing p s with
  | nil => simp [lcp] at before
  | cons b r ih =>
    cases p with
    | nil => simp [lcp] at before
    | cons x ps =>
      by_cases h : b=x
      swap
      · simp [lcp,h] at before
      subst x
      cases s with
      | nil => simp [corrected,lcp,hits]
      | cons a ss =>
        by_cases ba : b=a
        · subst a
          rw [corrected_cons,same_head]
          simp only [List.map_map,Function.comp_def,same_head]
          exact ih ps ss (by simpa [lcp] using before)
        · simp [corrected,lcp,ba,hits];exact same_head ..

private theorem horizontal (r p s : Word) (k : ℕ) (before : lcp r p < lcp r s) :
    (if lcp r p = p.length then 1 else ((corrected r p).map (fun q => hits k q s)).sum) =
      hits (k+1) p s := by
  induction r generalizing p s with
  | nil => simp [lcp] at before
  | cons b r ih =>
    cases s with
    | nil => simp [lcp] at before
    | cons y ss =>
      by_cases h : b=y
      swap
      · simp [lcp,h] at before
      subst y
      cases p with
      | nil => simp [lcp,empty_pattern]
      | cons a ps =>
        by_cases ba : b=a
        · subst a
          simp only [lcp,if_true,List.length_cons,Nat.add_comm 1,Nat.add_right_cancel_iff,
            corrected_cons,List.map_map,Function.comp_def,same_head]
          exact ih ps ss (by simpa [lcp] using before)
        · simp [lcp,ba,corrected,hits,Ne.symm ba];exact same_head ..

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

private theorem same_prefix (u p s : Word) (k : ℕ) : hits k (u++p) (u++s) = hits k p s := by
  induction u with
  | nil => rfl
  | cons x u ih => simpa [same_head] using ih


private theorem tie (r p s : Word) (k : ℕ) (e : lcp r p=lcp r s) :
    tiedHits k (p.drop (lcp r p)) (s.drop (lcp r p))=hits (k+1) p s := by
  have E (ps ss : Word) : tiedHits k ps ss=hits (k+1) ps ss := by
    cases ps <;> cases ss <;> simp [hits,tiedHits]
  rw [E]
  let d := lcp r p
  have H := same_prefix (p.take d) (p.drop d) (s.drop d) (k+1)
  have both : p.take d=s.take d := (common r p).symm.trans (by simpa only [d,e] using common r s)
  rw [List.take_append_drop,both,List.take_append_drop] at H
  exact H.symm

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
    (pats.map (fun p => tally (hits k p) id xs)).sum =
      tally (fun w => (pats.map (fun p => hits k p w)).sum) id xs := by
  induction pats with
  | nil =>
    change 0 = (xs.map (fun e => if e.1=id then 0 else 0)).sum
    simp
  | cons p pats ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    symm;exact tally_add .. 

private theorem collect {α : Type} (gs : List α) (db : α → List Entry) (work : α → List Call)
    (k id : ℕ) (f : Word → ℕ) (spec : ∀ g∈gs, ((work g).map (resultH k id)).sum=tally f id (db g)) :
    ((gs.flatMap work).map (resultH k id)).sum=tally f id (gs.flatMap db) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rw [List.flatMap_cons,List.map_append,List.sum_append,List.flatMap_cons,score_cat]
    rw [spec g (.head _),ih (fun g h => spec g (.tail _ h))]

private theorem flatten_payload (bs : List Bucket) (refs : List Piece) :
    (payloads bs refs).flatten=grouped bs (refs.flatMap members) := by
  simp [payloads,grouped,List.flatMap_def,List.map_flatten,List.flatten_flatten,List.map_map,Function.comp_def]
private theorem distribute (dbs : List (List Entry)) (f : Word → ℕ) (work : List Entry → List Call) (k id : ℕ)
    (h : ∀ db∈dbs, ((work db).map (resultH k id)).sum=tally f id db) :
    ((dbs.flatMap work).map (resultH k id)).sum=tally f id dbs.flatten := by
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
    resultH k id (.less ps (transform tails db))=tally (tiedHits k (x::ps)) id db := by
  rw [resultH,change_keys]
  apply tally_congr
  intro e he
  have n := ne e he
  cases eq : e.2 with
  | nil => simp [tiedHits,tails]
  | cons y ys =>
    have diff : x≠y := by intro h;apply n;simp [eq,nextKey,h]
    simp [tiedHits,tails,diff]
private theorem same_ok (p : Word) (db : List Entry) (k id : ℕ) :
    ((equalDepth p db).map (resultH k id)).sum = tally (tiedHits k p) id db := by
  cases p with
  | nil => simp [equalDepth,resultH];rfl
  | cons x ps =>
    let bs := bins (fun e => nextKey e.2) db
    let r := splitAt bs (x+1)
    obtain ⟨perm,lo,eq,hi,_⟩ := static_errata_bucket_partition db (fun e => nextKey e.2) (x+1)
    change ((grouped bs (r.lower.flatMap members) ++ grouped bs r.equal.toList ++ grouped bs (r.upper.flatMap members)).Perm db) at perm
    let f := tiedHits k (x::ps)
    let L := payloads bs r.lower
    let U := payloads bs r.upper
    have left := distribute L f (fun xs => [.less ps (transform tails xs)]) k id (fun db hb =>
      by simpa only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] using other_ok x ps db k id (fun e he => (each bs r.lower (fun e => nextKey e.2 < x+1) lo db hb e he).ne))
    have right := distribute U f (fun xs => [.less ps (transform tails xs)]) k id (fun db hb =>
      by simpa only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] using other_ok x ps db k id (fun e he => (each bs r.upper (fun e => x+1 < nextKey e.2) hi db hb e he).ne'))
    have mid :
        ((r.equal.toList.map (fun i => Call.same ps (transform tails (contentsOf bs i.1)))).map (resultH k id)).sum =
          tally f id (grouped bs r.equal.toList) := by
      have tag : ∀ e∈grouped bs r.equal.toList, nextKey e.2=x+1 := eq
      cases E : r.equal with
      | none => simp [E,grouped,tally]
      | some a =>
        simp only [E,Option.toList_some,grouped,List.flatMap_cons,List.flatMap_nil,List.append_nil] at tag ⊢
        simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,resultH,change_keys]
        apply tally_congr
        intro e he
        have v := tag e he
        cases w : e.2 with
        | nil => simp [w,nextKey] at v
        | cons y ys =>
          have same : y=x := Nat.succ.inj (by simpa [w,nextKey] using v)
          simp [f,tiedHits,tails,same]
    have sum := tally_perm f id perm
    simp only [score_cat] at sum
    change (((L++U).map (fun xs => Call.less ps (transform tails xs)) ++ _).map _).sum = _
    rw [←List.map_eq_flatMap] at left right
    rw [List.map_append,List.map_append,List.map_append,List.sum_append,List.sum_append,left,right,mid]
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
private theorem batched_hamming (r p : Word) (db : List Entry) (k id : ℕ) :
    ((requests r p db).map (resultH k id)).sum=tally (hits (k+1) p) id db := by
  let d := lcp r p
  let bs := bins (fun e => lcp r e.2) db
  let h := splitAt bs d
  let f := hits (k+1) p
  let L := payloads bs h.lower
  let U := payloads bs h.upper
  obtain ⟨perm,low,equ,high,_⟩ := static_errata_bucket_partition db (fun e => lcp r e.2) d
  change (grouped bs (h.lower.flatMap members) ++ grouped bs h.equal.toList ++ grouped bs (h.upper.flatMap members)).Perm db at perm
  have E (w : Word) (e : lcp r w=d) : tiedHits k (p.drop d) (w.drop d)=f w :=
    tie r p w k e.symm
  have left : ((L.map (first r p)).map (resultH k id)).sum=tally f id L.flatten := by
    have aux := distribute L f (fun db => [first r p db]) k id (by
      intro block hb
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,first,resultH,change_keys]
      apply tally_congr
      intro e he
      exact vertical r p _ k (each bs h.lower (fun e => lcp r e.2 < d) low block hb e he))
    rwa [←List.map_eq_flatMap] at aux
  have right := distribute U f (last r p) k id (by
    intro block hb
    have H := each bs h.upper (fun e => d < lcp r e.2) high block hb
    by_cases empty : lcp r p=p.length
    · simp [last,empty,resultH]
      apply tally_congr
      intro e he
      simpa only [empty,if_true] using horizontal r p e.2 k (H e he)
    · simp only [last,empty,if_false,List.map_map,Function.comp_def,resultH,commute]
      apply tally_congr
      intro e he
      simpa only [empty,if_false] using horizontal r p e.2 k (H e he))
  have mid :
      ((h.equal.toList.flatMap (fun i => equalDepth (p.drop d) (suffixes i.1 (contentsOf bs i.1)))).map (resultH k id)).sum=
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
  change (((L.map (first r p) ++ U.flatMap (last r p) ++ _).map _).sum)=_
  rw [List.map_append,List.map_append,List.sum_append,List.sum_append,left,right,mid]
  dsimp only [L,U]
  rw [flatten_payload,flatten_payload]
  have sum := tally_perm f id perm
  simp only [score_cat] at sum
  change _=tally f id db
  rw [←sum];ac_rfl

open DynApproxIdx.Main.ErrataQueries
private theorem all_entries (xs : List Entry) (id : ℕ) :
    (output (entire xs)).count id=tally (fun _ => 1) id xs := by
  simp only [output,entire,List.drop_zero,Nat.sub_zero,List.take_length]
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    by_cases h : e.1=id <;> simp [List.count_cons,tally,value,h,Nat.add_comm] at * <;> omega


private theorem zero_eq (p s : Word) : hits 0 p s = GreedyPrefix.reports 0 p s := by
  induction p generalizing s with
  | nil => simp [hits,GreedyPrefix.reports,GreedyPrefix.strip]
  | cons x p ih =>
    cases s with
    | nil => simp [hits,GreedyPrefix.reports,GreedyPrefix.strip]
    | cons y s =>
      by_cases h : x=y
      · subst y;simpa [hits,GreedyPrefix.reports,GreedyPrefix.strip] using ih s
      · simp [hits,GreedyPrefix.reports,GreedyPrefix.strip,h]

private theorem base_ok (p : Word) (db : List Entry) (id : ℕ) :
    (output (base p db)).count id=tally (hits 0 p) id db := by
  have E := (recursive_errata_terminal_queries 0 p db id).2.1
  have same : hits 0 p=GreedyPrefix.reports 0 p := funext (zero_eq p)
  simpa only [locate,List.flatMap_cons,List.flatMap_nil,List.append_nil,same] using E
private theorem same_depth_shrinks (p : Word) (db child : List Entry) (q : Word)
    (h : Call.same q child∈equalDepth p db) : q.length < p.length := by
  cases p with
  | nil => simp [equalDepth] at h
  | cons x ps =>
    rcases List.mem_append.mp h with h|h
    · obtain ⟨_,_,e⟩ := List.mem_map.mp h
      cases e
    · obtain ⟨i,_,e⟩ := List.mem_map.mp h
      cases e
      simp

private theorem same_shrinks (r p : Word) (db child : List Entry) (q : Word)
    (h : Call.same q child∈requests r p db) : q.length<p.length := by
  rcases List.mem_append.mp h with h|h
  · rcases List.mem_append.mp h with h|h
    · obtain ⟨_,_,e⟩ := List.mem_map.mp h
      cases e
    · obtain ⟨ys,_,m⟩ := List.mem_flatMap.mp h
      unfold last at m
      split at m
      · simp at m
      · obtain ⟨_,_,e⟩ := List.mem_map.mp m
        cases e
  · obtain ⟨i,_,m⟩ := List.mem_flatMap.mp h
    have le := same_depth_shrinks _ _ _ _ m
    simp only [List.length_drop] at le
    omega

private theorem score_empty (k : ℕ) (s : Word) : hits k [] s=1 := empty_pattern k s
private theorem layer_ok (lower : Word → List Entry → List Slice) (k : ℕ)
    (lowspec : ∀ p db id, ((lower p db).flatMap output).count id=tally (hits k p) id db)
    (fuel : ℕ) (p : Word) (db : List Entry) (id : ℕ) (enough : p.length ≤ fuel) :
    ((layerH lower fuel p db).flatMap output).count id=tally (hits (k+1) p) id db := by
  induction fuel generalizing p db with
  | zero =>
    have e : p=[] := List.length_eq_zero_iff.mp (by omega)
    subst p
    have eq : hits (k+1) []=(fun _ => 1) := funext (score_empty _)
    simpa [layerH,eq] using all_entries db id
  | succ f ih =>
    let r := MajorityReference.heavy (db.map Prod.snd)
    let eval (c : Call) : List Slice :=
      match c with
      | .all xs => [entire xs]
      | .less q xs => lower q xs
      | .same q xs => layerH lower f q xs
    change ((((requests r p db).flatMap eval).flatMap output).count id)=_
    rw [List.flatMap_assoc,List.count_flatMap,←batched_hamming r p db k id]
    apply congrArg List.sum
    apply List.map_congr_left
    intro c hc
    cases c with
    | all xs => simpa [eval,resultH] using all_entries xs id
    | less q xs => exact lowspec q xs id
    | same q xs => exact ih q xs (by have := same_shrinks r p db xs q hc;omega)

private theorem located (k : ℕ) (p : Word) (db : List Entry) (id : ℕ) :
    ((locateH k p db).flatMap output).count id=tally (hits k p) id db := by
  induction k generalizing p db id with
  | zero => simpa [locateH] using base_ok p db id
  | succ k ih => exact layer_ok (locateH k) k ih _ p db id (by rfl)

private theorem score_positive (f : Word → ℕ) (id : ℕ) (db : List Entry) :
    0 < tally f id db ↔ ∃ w, (id,w)∈db ∧ 0 < f w := by
  induction db with
  | nil => simp [tally]
  | cons e es ih =>
    rcases e with ⟨j,s⟩
    change 0 < value f id (j,s)+tally f id es ↔ _
    by_cases h : j=id
    · subst j
      simp [value,Nat.add_pos_iff_pos_or_pos,ih,List.mem_cons,and_or_left,exists_or]
    · simp [value,h,Ne.symm h,ih,List.mem_cons]

private theorem score_upper (k : ℕ) (p : Word) (id : ℕ) (db : List Entry) :
    tally (hits k p) id db ≤ (db.map Prod.fst).count id := by
  induction db with
  | nil => simp [tally]
  | cons e es ih =>
    have bound : hits k p e.2 ≤ 1 := by rw [match_spec];split <;> decide
    change value _ _ e + tally _ _ es ≤ _
    by_cases h : e.1=id <;> simp [value,h,List.count_cons] <;> omega

theorem solution (k : ℕ) (p : Word) (db : List Entry) (id : ℕ) :
    let out := (locateH k p db).flatMap output
    (id∈out ↔ ∃ s, (id,s)∈db ∧ p.length ≤ s.length ∧ distance p (s.take p.length) ≤ k) ∧
    out.count id = tally (hits k p) id db ∧ out.count id ≤ (db.map Prod.fst).count id := by
  have count := located k p db id
  refine ⟨?_,count,count ▸ score_upper k p id db⟩
  rw [←List.count_pos_iff,count,score_positive]
  apply exists_congr
  intro s
  apply and_congr_right
  intro _
  rw [match_spec]
  split <;> simp_all
