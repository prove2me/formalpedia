-- Prove2me | solution 1 for DynApproxIdx.Main.repack_frozen_anchor_blocks
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T19:45:02.738046+00:00
-- url     : https://prove2.me/submissions/22d8dedf-36a8-4066-8831-8bd8c64393dd

import Definitions.hex_52.hex_fe.Def_DynApproxIdx_Main_FrozenAnchorCompaction
import Theorems.hex_94.hex_0e.Thm_DynApproxIdx_Main_measured_sequence_splice
import Theorems.hex_34.hex_97.Thm_DynApproxIdx_Main_frozen_anchor_coordinate_shifts
import Theorems.hex_a4.hex_fb.Thm_DynApproxIdx_Main_frozen_anchor_deletion_directory
open DynApproxIdx.Main DynApproxIdx.Main.FrozenAnchorCoordinates DynApproxIdx.Main.MeasuredSequence
open DynApproxIdx.Main.FrozenAnchorDirectory
open DynApproxIdx.Main.FrozenAnchorBlocks DynApproxIdx.Main.LocatedAnchorCatalog
variable {α β : Type} {o : Ops α β}
private theorem cache {h : ℕ} {t : Tree α β} (ok : Good o h t) :
    t.height=h ∧ t.count=t.contents.length ∧ 2^h ≤ t.count ∧ t.count ≤ 3^h := by
  induction ok with
  | leaf => simp [tip,DynApproxIdx.Main.MeasuredSequence.Tree.height,Tree.count,Tree.contents]
  | @two n a b va vb ia ib =>
    change a.height+1=n+1 ∧ a.count+b.count=(a.contents++b.contents).length ∧
      2^(n+1) ≤ a.count+b.count ∧ a.count+b.count ≤ 3^(n+1)
    simp only [List.length_append,pow_succ];omega
  | @three n a b c va vb vc ia ib ic =>
    change a.height+1=n+1 ∧ a.count+b.count+c.count=(a.contents++b.contents++c.contents).length ∧
      2^(n+1) ≤ a.count+b.count+c.count ∧ a.count+b.count+c.count ≤ 3^(n+1)
    simp only [List.length_append,pow_succ];omega
private theorem oriented_pair (o : Ops α β) (r : Bool) (a b : Tree α β) :
    oriented r (pairAt o r a b)=oriented r a++oriented r b := by cases r <;> simp [oriented,pairAt,pair,Tree.contents]
private theorem oriented_triple (o : Ops α β) (r : Bool) (a b c : Tree α β) :
    oriented r (tripleAt o r a b c)=oriented r a++oriented r b++oriented r c := by cases r <;> simp [oriented,tripleAt,triple,Tree.contents,List.append_assoc]
private theorem valid_pair (r : Bool) {h : ℕ} {a b : Tree α β} (x : Good o h a) (y : Good o h b) :
    Good o (h+1) (pairAt o r a b) := by cases r <;> first | exact .two x y | exact .two y x
private theorem valid_triple (r : Bool) {h : ℕ} {a b c : Tree α β} (x : Good o h a) (y : Good o h b) (z : Good o h c) :
    Good o (h+1) (tripleAt o r a b c) := by cases r <;> first | exact .three x y z | exact .three z y x

set_option linter.unusedSimpArgs false in
private theorem spine_ok (r : Bool) (gap height : ℕ) {t s : Tree α β}
    (ht : Good o (height+gap) t) (hs : Good o height s) :
    (spine o r gap t s).good o (height+gap) ∧ (spine o r gap t s).contents r=oriented r t++oriented r s := by
  induction gap generalizing t with
  | zero => exact ⟨⟨ht,hs⟩,rfl⟩
  | succ f ih =>
    cases ht with
    | two ha hb =>
      rename_i a b
      cases r
      · obtain ⟨g,e⟩ := ih hb
        cases eq : spine o false f b s with
        | one z =>
          simp only [eq,Pack.good,Pack.contents] at g e
          simp only [pair,spine,eq,Bool.false_eq_true,ite_true,ite_false,Pack.good,Pack.contents,oriented_pair,oriented_triple]
          refine ⟨valid_pair false ha g,?_⟩
          simp only [oriented,Tree.contents,Bool.false_eq_true,ite_true,ite_false,List.reverse_append] at e ⊢
          simp only [List.append_assoc] at *
          simpa only [List.append_assoc] using congrArg (fun z => a.contents++z) e
        | two z y =>
          simp only [eq,Pack.good,Pack.contents] at g e
          simp only [pair,spine,eq,Bool.false_eq_true,ite_true,ite_false,Pack.good,Pack.contents,oriented_pair,oriented_triple]
          refine ⟨valid_triple false ha g.1 g.2,?_⟩
          simp only [oriented,Tree.contents,Bool.false_eq_true,ite_true,ite_false,List.reverse_append] at e ⊢
          simp only [List.append_assoc] at *
          simpa only [List.append_assoc] using congrArg (fun z => a.contents++z) e
      · obtain ⟨g,e⟩ := ih ha
        cases eq : spine o true f a s with
        | one z =>
          simp only [eq,Pack.good,Pack.contents] at g e
          simp only [pair,spine,eq,Bool.false_eq_true,ite_true,ite_false,Pack.good,Pack.contents,oriented_pair,oriented_triple]
          refine ⟨valid_pair true hb g,?_⟩
          simp only [oriented,Tree.contents,Bool.false_eq_true,ite_true,ite_false,List.reverse_append] at e ⊢
          simp only [List.append_assoc] at *
          simpa only [List.append_assoc] using congrArg (fun z => b.contents.reverse++z) e
        | two z y =>
          simp only [eq,Pack.good,Pack.contents] at g e
          simp only [pair,spine,eq,Bool.false_eq_true,ite_true,ite_false,Pack.good,Pack.contents,oriented_pair,oriented_triple]
          refine ⟨valid_triple true hb g.1 g.2,?_⟩
          simp only [oriented,Tree.contents,Bool.false_eq_true,ite_true,ite_false,List.reverse_append] at e ⊢
          simp only [List.append_assoc] at *
          simpa only [List.append_assoc] using congrArg (fun z => b.contents.reverse++z) e
    | three ha hb hc =>
      rename_i a b c
      cases r
      · obtain ⟨g,e⟩ := ih hc
        cases eq : spine o false f c s with
        | one z =>
          simp only [eq,Pack.good,Pack.contents] at g e
          simp only [triple,spine,eq,Bool.false_eq_true,ite_true,ite_false,Pack.good,Pack.contents,oriented_pair,oriented_triple]
          refine ⟨valid_triple false ha hb g,?_⟩
          simp only [oriented,Tree.contents,Bool.false_eq_true,ite_true,ite_false,List.reverse_append] at e ⊢
          simp only [List.append_assoc] at *
          simpa only [List.append_assoc] using congrArg (fun z => a.contents++b.contents++z) e
        | two z y =>
          simp only [eq,Pack.good,Pack.contents] at g e
          simp only [triple,spine,eq,Bool.false_eq_true,ite_true,ite_false,Pack.good,Pack.contents,oriented_pair,oriented_triple]
          refine ⟨And.intro (valid_pair false ha hb) (valid_pair false g.1 g.2),?_⟩
          simp only [oriented,Tree.contents,Bool.false_eq_true,ite_true,ite_false,List.reverse_append] at e ⊢
          simp only [List.append_assoc] at *
          simpa only [List.append_assoc] using congrArg (fun z => a.contents++b.contents++z) e
      · obtain ⟨g,e⟩ := ih ha
        cases eq : spine o true f a s with
        | one z =>
          simp only [eq,Pack.good,Pack.contents] at g e
          simp only [triple,spine,eq,Bool.false_eq_true,ite_true,ite_false,Pack.good,Pack.contents,oriented_pair,oriented_triple]
          refine ⟨valid_triple true hc hb g,?_⟩
          simp only [oriented,Tree.contents,Bool.false_eq_true,ite_true,ite_false,List.reverse_append] at e ⊢
          simp only [List.append_assoc] at *
          simpa only [List.append_assoc] using congrArg (fun z => c.contents.reverse++b.contents.reverse++z) e
        | two z y =>
          simp only [eq,Pack.good,Pack.contents] at g e
          simp only [triple,spine,eq,Bool.false_eq_true,ite_true,ite_false,Pack.good,Pack.contents,oriented_pair,oriented_triple]
          refine ⟨And.intro (valid_pair true hc hb) (valid_pair true g.1 g.2),?_⟩
          simp only [oriented,Tree.contents,Bool.false_eq_true,ite_true,ite_false,List.reverse_append] at e ⊢
          simp only [List.append_assoc] at *
          simpa only [List.append_assoc] using congrArg (fun z => c.contents.reverse++b.contents.reverse++z) e
private theorem finish_ok (rev : Bool) (h : ℕ) (k : Pack α β) (g : k.good o h) :
    (∃ h', Good o h' (finish o rev k)) ∧ oriented rev (finish o rev k)=k.contents rev := by
  cases k with
  | one x => exact ⟨⟨h,g⟩,rfl⟩
  | two a b => exact ⟨⟨_,valid_pair rev g.1 g.2⟩,oriented_pair ..⟩
private theorem join_ok {a b : Tree α β} (ha : Good o a.height a) (hb : Good o b.height b) :
    Good o (join o a b).height (join o a b) ∧ (join o a b).contents=a.contents++b.contents := by
  unfold join
  split
  · rename_i h
    obtain ⟨g,e⟩ := spine_ok false (a.height-b.height) b.height (by rwa [show b.height+(a.height-b.height)=a.height by omega]) hb
    obtain ⟨⟨k,v⟩,f⟩ := finish_ok false _ _ g
    exact ⟨(cache v).1.symm ▸ v,f.trans e⟩
  · rename_i h
    obtain ⟨g,e⟩ := spine_ok true (b.height-a.height) a.height (by rwa [show a.height+(b.height-a.height)=b.height by omega]) ha
    obtain ⟨⟨k,v⟩,f⟩ := finish_ok true _ _ g
    have eq := congrArg List.reverse (f.trans e)
    exact ⟨(cache v).1.symm ▸ v,by simpa [oriented] using eq⟩
private theorem some_ok {h : ℕ} {a : Tree α β} (v : Good o h a) : Sound o (some a) := by
  intro t ht;rcases Option.mem_some_iff.mp ht with rfl;exact (cache v).1.symm ▸ v
private theorem no_tree : Sound o (none : Seq α β) := by simp [Sound]
private theorem cat_ok (a b : Seq α β) (ha : Sound o a) (hb : Sound o b) :
    Sound o (cat o a b) ∧ flatten (cat o a b)=flatten a++flatten b := by
  cases a with
  | none => exact ⟨hb,rfl⟩
  | some a =>
    cases b with
    | none => exact ⟨ha,by simp [cat,flatten]⟩
    | some b =>
      obtain ⟨g,e⟩ := join_ok (ha a rfl) (hb b rfl)
      exact ⟨some_ok g,by simp [cat,flatten,e]⟩
private theorem observed_length (x : ℕ) (g : List Gap) : (observed x g).length=g.length := by
  induction g generalizing x with
  | nil => rfl
  | cons g gs ih => simp [observed,ih]

private theorem decode_gaps (xs : List (ℕ×Bool)) (off : ℕ) (sorted : xs.Pairwise (fun a b=>a.1≤ b.1))
    (base : ∀ a∈xs,off≤ a.1) : observed off (distances off xs)=xs := by
  induction xs generalizing off with
  | nil=>rfl
  | cons x xs ih =>
    obtain ⟨a,b⟩:=x
    have le:=base (a,b) (by simp)
    obtain ⟨head,sort⟩:=List.pairwise_cons.mp sorted
    simp only [distances,observed,show off+(a-off)=a by omega]
    rw [ih a sort head]

private theorem store_count (s : Store) (g : Sound operations s) : count s=(flatten s).length := by
  cases s with
  | none=>rfl
  | some t=>simpa [count,flatten] using (cache (g t rfl)).2.1
private theorem store_height (s : Store) (ok : Sound operations s) (N : ℕ) (cap : (flatten s).length≤N) : levels s≤Nat.clog 2 (N+1) := by
  cases s with
  | none=>simp [levels]
  | some t=>
    have data:=cache (ok t rfl)
    simp [flatten] at cap
    change t.height≤_
    by_contra! h
    have grow:=Nat.pow_lt_pow_right (by decide : 1<2) h
    have cover:=Nat.le_pow_clog (by decide : 1<2) (N+1)
    omega

private theorem ordered_coords (off : ℕ) (gs : List Gap) :
    (∀ x∈observed off gs,off≤x.1) ∧ (observed off gs).Pairwise (fun a b=>a.1≤b.1) := by
  induction gs generalizing off with
  | nil => simp [observed]
  | cons g gs ih =>
    obtain ⟨base,sort⟩:=ih (off+g.delta)
    constructor
    · intro x mem
      change x∈(off+g.delta,g.alive)::observed (off+g.delta) gs at mem
      rcases List.mem_cons.mp mem with rfl|tail
      · simp
      · have :=base _ tail;omega
    · exact List.pairwise_cons.mpr ⟨base,sort⟩

private theorem same_gaps (off : ℕ) (xs : List Gap) : distances off (observed off xs)=xs := by
  induction xs generalizing off with
  | nil=>rfl
  | cons g gs ih=>cases g with | mk a b=>simp [observed,distances,ih]

private theorem build_tree (es : List Gap) (N : ℕ) (upper : es.length≤N) :
    let t:=grow es
    Sound operations t.1 ∧ flatten t.1=es ∧ t.2≤es.length*(Nat.clog 2 (N+1)+1) := by
  induction es with
  | nil=>simp [grow,flatten,Sound]
  | cons g gs ih=>
    let t:=grow gs
    obtain ⟨ok,eq,work⟩:=ih (by simpa using Nat.le_trans (by omega : gs.length≤gs.length+1) upper)
    change Sound operations t.1 at ok
    change flatten t.1=gs at eq
    change t.2≤_ at work
    let one:=some (tip operations g)
    obtain ⟨valid,rows⟩:=cat_ok one t.1 (some_ok (.leaf g)) ok
    have bound:=store_height t.1 ok N (by rw [eq];simp at upper;omega)
    have join : joinCost one t.1≤levels t.1+1 := by cases h:t.1 with
      | none=>simp [joinCost,levels]
      | some a=>change 1+max (0-a.height) (a.height-0)≤a.height+1;simp [Nat.add_comm]
    change Sound operations (cat operations one t.1) ∧ flatten (cat operations one t.1)=g::gs ∧
      t.2+joinCost one t.1≤(gs.length+1)*(Nat.clog 2 (N+1)+1)
    exact ⟨valid,by rw [rows,eq];rfl,by rw [Nat.add_mul,one_mul];omega⟩

private theorem dist_size (xs : List (ℕ×Bool)) (off : ℕ) : (distances off xs).length=xs.length := by
  induction xs generalizing off with
  | nil=>rfl
  | cons x xs ih=>cases x with | mk x b=>simp [distances,ih]

private theorem awaken (es : List (ℕ×Ref)) (texts : ℕ → List ℕ) :
    active (es.map (fun x=>(x.1,true))) (es.map (fun x=>x.2.word texts))=es.map (fun x=>(x.1,x.2.word texts)) := by
  induction es with | nil=>rfl | cons e es ih=>simp [active,ih]

private theorem pack_ok (es : List (ℕ×Ref)) (texts : ℕ→List ℕ) (ord : (es.map Prod.fst).Pairwise (·≤·)) :
    let z:=pack es
    Ready z.1 ∧ view texts z.1=es.map (fun x=>(x.1,x.2.word texts)) ∧ z.2≤es.length*(Nat.clog 2 (es.length+1)+3) := by
  let ps:=es.map (fun e=>(e.1,true))
  let gaps:=distances 0 ps
  let t:=grow gaps
  have size : gaps.length=es.length := by simp [gaps,ps,dist_size]
  obtain ⟨ok,layout,cost⟩:=build_tree gaps es.length size.le
  have sorted : ps.Pairwise (fun a b=>a.1≤b.1) := by
    apply List.pairwise_map.mpr
    exact List.pairwise_map.mp ord
  have decoded := decode_gaps ps 0 sorted (by simp)
  change Sound operations t.1 at ok
  change flatten t.1=gaps at layout
  change t.2≤_ at cost
  refine ⟨⟨ok,?_⟩,?_,?_⟩
  · change (flatten t.1).length=(es.map Prod.snd).toArray.size
    simp [layout,size]
  · change active (observed 0 (flatten t.1)) ((es.map Prod.snd).toArray.toList.map (Ref.word texts))=_
    rw [layout];change active (observed 0 (distances 0 ps)) _=_
    rw [decoded];simpa [List.map_map,Function.comp_def,ps] using awaken es texts
  · change t.2+2*es.length≤_
    rw [size] at cost;nlinarith

private theorem active_absent {α : Type} (xs : List (ℕ×Bool)) (ys : List α) (p : ℕ) (no : (p,true)∉xs) :
    (active xs ys).filter (fun x=>decide (x.1≠p))=active xs ys := by
  induction xs generalizing ys with
  | nil=>simp [active]
  | cons x xs ih=>
    cases ys with
    | nil=>simp [active]
    | cons y ys=>
      obtain ⟨q,b⟩:=x
      simp only [List.mem_cons,not_or] at no
      cases b
      · simpa only [active] using ih ys no.2
      · have diff : q≠p := by intro h;apply no.1;simp [h]
        simp only [active,List.filter_cons,decide_eq_true diff,if_true,ih ys no.2]

private theorem set_active {α : Type} (xs : List (ℕ×Bool)) (ys : List α) (id p : ℕ) (lengths : xs.length=ys.length)
    (single : ((active xs ys).map Prod.fst).Nodup) (before : xs[id]?=some (p,true)) :
    active (xs.set id (p,false)) ys=(active xs ys).filter (fun a=>decide (a.1≠p)) := by
  induction xs generalizing ys id with
  | nil=>simp at before
  | cons x xs ih=>
    cases ys with
    | nil=>simp at lengths
    | cons y ys=>
      obtain ⟨q,b⟩:=x
      have sizes : xs.length=ys.length := by simpa using lengths
      cases id with
      | zero=>
        simp at before
        obtain ⟨rfl,rfl⟩:=before
        simp only [active,List.map_cons,List.nodup_cons] at single
        have all : ∀ a∈active xs ys,a.1≠q := by intro a mem eq;apply single.1;exact List.mem_map.mpr ⟨a,mem,eq⟩
        simp only [List.set_cons_zero,active,List.filter_cons,decide_eq_true_eq,ne_eq,not_true_eq_false,if_false]
        exact (List.filter_eq_self.mpr (fun x mem=>decide_eq_true (all x mem))).symm
      | succ j=>
        change xs[j]?=some (p,true) at before
        cases b with
        | false=>simpa only [List.set_cons_succ,active] using ih ys j sizes single before
        | true=>
          simp only [active,List.map_cons,List.nodup_cons] at single
          have pin : p∈(active xs ys).map Prod.fst := by
            clear single ih lengths
            induction xs generalizing ys j with
            | nil=>simp at before
            | cons x xs ih=>
              cases ys with
              | nil=>simp at sizes
              | cons y ys=>
                obtain ⟨r,b⟩:=x
                cases j with
                | zero=>simp at before;obtain ⟨rfl,rfl⟩:=before;simp [active]
                | succ j=>
                  have hit:=ih ys (by simpa using sizes) j before
                  cases b
                  · exact hit
                  · exact List.mem_cons_of_mem _ hit
          have diff : q≠p := by intro eq;exact single.1 (eq ▸ pin)
          simp only [List.set_cons_succ,active,List.filter_cons,decide_eq_true diff,if_true,ih ys j sizes single.2 before]

private def prune {α : Type} (targets : List ℕ) (rows : List (ℕ×α)) :=
  rows.filter (fun a=>decide (a.1∉targets))

private theorem prune_cons {α : Type} (p : ℕ) (ps : List ℕ) (xs : List (ℕ×α)) :
    prune ps (xs.filter (fun a=>decide (a.1≠p)))=prune (p::ps) xs := by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>
    by_cases h : x.1=p <;> by_cases k : x.1∈ps <;>
      simp only [prune,List.filter_cons,List.mem_cons,not_or,decide_eq_true_eq] at ih ⊢ <;>
      simp [h,k] at ih ⊢ <;> exact ih

private theorem one_erase {α : Type} (s : Store) (ys : List α) (p : ℕ) (ok : Sound operations s)
    (sizes : (flatten s).length=ys.length) (single : ((active (observed 0 (flatten s)) ys).map Prod.fst).Nodup) :
    let t:=erase s p
    Sound operations t.1 ∧ levels t.1=levels s ∧ (flatten t.1).length=ys.length ∧
    active (observed 0 (flatten t.1)) ys=(active (observed 0 (flatten s)) ys).filter (fun a=>decide (a.1≠p)) ∧
    FrozenAnchorBlocks.flags t.1=disable (FrozenAnchorBlocks.flags s) t.2.1.toList ∧
    t.2.2≤8*(Nat.clog 2 (ys.length+1)+1)^2 := by
  intro t
  let old:=observed 0 (flatten s)
  obtain ⟨good,depth,existsH,key,layout,cost⟩:=frozen_anchor_deletion_directory s ok p
  change (t.2.1.isSome=true ↔ (p,true)∈old) at existsH
  change (∀ i∈t.2.1,_) at key
  change observed 0 (flatten t.1)=t.2.1.elim old (fun i=>old.set i (p,false)) at layout
  have len : old.length=ys.length := (observed_length ..).trans sizes
  rw [store_count s ok,sizes] at cost
  refine ⟨good,depth,?_,?_,?_,cost⟩
  · rw [←observed_length 0 (flatten t.1),layout]
    cases t.2.1 <;> simp [len]
  · rw [layout]
    change active _ ys=(active old ys).filter _
    cases h:t.2.1 with
    | none=>
      have absent : (p,true)∉old := by intro mem;have hit:=existsH.mpr mem;simp [h] at hit
      exact (active_absent old ys p absent).symm
    | some j=>exact set_active old ys j p len single (key j h).1
  · unfold FrozenAnchorBlocks.flags
    rw [layout]
    cases h:t.2.1 <;> simp [disable,old,List.map_set]

private theorem retire_ok {α : Type} (s : Store) (ys : List α) (ps : List ℕ) (ok : Sound operations s)
    (sizes : (flatten s).length=ys.length) (single : ((active (observed 0 (flatten s)) ys).map Prod.fst).Nodup) :
    let t:=retire s ps
    Sound operations t.1 ∧ levels t.1=levels s ∧ (flatten t.1).length=ys.length ∧
    active (observed 0 (flatten t.1)) ys=prune ps (active (observed 0 (flatten s)) ys) ∧
    FrozenAnchorBlocks.flags t.1=disable (FrozenAnchorBlocks.flags s) t.2.1 ∧
    t.2.2≤ps.length*(8*(Nat.clog 2 (ys.length+1)+1)^2) := by
  induction ps generalizing s with
  | nil=>simp [retire,prune,disable,ok,sizes]
  | cons p ps ih=>
    let t:=erase s p
    obtain ⟨good,h,len,kept,mask,c⟩:=one_erase s ys p ok sizes single
    change Sound operations t.1 at good
    change levels t.1=levels s at h
    change (flatten t.1).length=ys.length at len
    change active (observed 0 (flatten t.1)) ys=_ at kept
    change FrozenAnchorBlocks.flags t.1=disable _ t.2.1.toList at mask
    change t.2.2≤_ at c
    have unique : ((active (observed 0 (flatten t.1)) ys).map Prod.fst).Nodup := by
      rw [kept];exact single.sublist ((List.filter_sublist).map _)
    obtain ⟨g2,h2,l2,v2,b2,c2⟩:=ih t.1 good len unique
    refine ⟨g2,h2.trans h,l2,?_,?_,?_⟩
    · change active (observed 0 (flatten (retire t.1 ps).1)) ys=_
      rw [v2,kept,prune_cons]
    · change FrozenAnchorBlocks.flags (retire t.1 ps).1=disable _ (t.2.1.toList++(retire t.1 ps).2.1)
      rw [b2,mask];simp only [disable,List.foldl_append]
    · change t.2.2+(retire t.1 ps).2.2≤(ps.length+1)*_
      rw [Nat.add_mul,one_mul];omega

private theorem shifts_view {α : Type} (xs : List (ℕ×Bool)) (ys : List α) (f : ℕ→ℕ) :
    active (xs.map (fun x=>(f x.1,x.2))) ys=(active xs ys).map (fun x=>(f x.1,x.2)) := by
  induction xs generalizing ys with
  | nil=>simp [active]
  | cons x xs ih=>rcases x with ⟨p,b⟩;cases ys <;> cases b <;> simp [active,ih]

private theorem advance_ok (b : Block) (lost : List ℕ) (edits : List (Bool×ℕ)) (texts : ℕ→List ℕ)
    (ready : Ready b) (single : ((view texts b).map Prod.fst).Nodup) :
    let u:=advance b lost edits
    Ready u.block ∧ u.block.table=b.table ∧
    view texts u.block=(prune lost (view texts b)).map (drift edits) ∧
    FrozenAnchorBlocks.flags u.block.positions=disable (FrozenAnchorBlocks.flags b.positions) u.retired ∧
    u.work≤lost.length*(8*(Nat.clog 2 (b.table.size+1)+1)^2)+edits.length*(Nat.clog 2 (b.table.size+1)+1) := by
  intro u
  let words:=b.table.toList.map (Ref.word texts)
  let t:=retire b.positions lost
  let old:=observed 0 (flatten t.1)
  let z:=shifts t.1 edits
  have size : words.length=b.table.size := by simp [words]
  obtain ⟨good,_,len,kept,mask,cost⟩:=retire_ok b.positions words lost ready.1 (ready.2.trans size.symm) single
  change Sound operations t.1 at good
  change (flatten t.1).length=words.length at len
  change active old words=_ at kept
  change FrozenAnchorBlocks.flags t.1=disable _ t.2.1 at mask
  change t.2.2≤_ at cost
  have saved : flatten t.1=distances 0 old := (same_gaps 0 _).symm
  obtain ⟨good',_,layout,work,depth,_⟩:=frozen_anchor_coordinate_shifts t.1 good old (ordered_coords ..).2 saved edits
  change Sound operations z.1 at good'
  change observed 0 (flatten z.1)=_ at layout
  change z.2≤_ at work
  have total : old.length=b.table.size := (observed_length ..).trans (len.trans size)
  refine ⟨⟨good',?_⟩,rfl,?_,?_,?_⟩
  · change (flatten z.1).length=b.table.size
    rw [←observed_length 0 _,layout,List.length_map,total]
  · change active (observed 0 (flatten z.1)) words=_
    rw [layout,shifts_view,kept];rfl
  · change (observed 0 (flatten z.1)).map Prod.snd=disable _ t.2.1
    rw [layout,List.map_map];exact mask
  · change t.2.2+z.2≤_
    rw [size] at cost
    rw [total] at depth
    exact Nat.add_le_add cost (work.trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ depth)))

private theorem chunk {α β : Type} (f : α→List β) (xs : List α) (a : α) (member : a∈xs) :
    (f a).Sublist (xs.flatMap f) := by
  induction xs with
  | nil=>simp at member
  | cons x xs ih=>
    rcases List.mem_cons.mp member with rfl|bel
    · exact List.sublist_append_left ..
    · exact (ih bel).trans (List.sublist_append_right ..)

private theorem apply_all (bs : List Block) (lost : List ℕ) (edits : List (Bool×ℕ)) (texts : ℕ→List ℕ)
    (ok : ∀ b∈bs, view texts (advance b lost edits).block=(prune lost (view texts b)).map (drift edits)) :
    pool texts (bs.map (fun b=>(advance b lost edits).block))=(prune lost (pool texts bs)).map (drift edits) := by
  induction bs with
  | nil=>rfl
  | cons b bs ih=>
    have hb:=ok b (by simp)
    have ht:=ih (fun x mem=>ok x (List.mem_cons_of_mem _ mem))
    change view texts (advance b lost edits).block++pool texts (bs.map _)=_
    rw [hb,ht];simp [pool,prune]


open DynApproxIdx.Main.FrozenAnchorCompaction
private theorem stable_rows (b : Block) (r : Ready b) :
    FrozenAnchorCoordinates.levels b.positions≤Nat.clog 2 (b.table.size+1) ∧
    ∀ i (_h : i<b.table.size),
      (FrozenAnchorCoordinates.observed 0 (flatten b.positions))[i]?=some (FrozenAnchorCoordinates.read b.positions i).1 ∧
      (FrozenAnchorCoordinates.read b.positions i).2=FrozenAnchorCoordinates.levels b.positions+1 := by
  let xs:=FrozenAnchorCoordinates.observed 0 (flatten b.positions)
  have size : xs.length=b.table.size := (observed_length ..).trans r.2
  have saved : flatten b.positions=FrozenAnchorCoordinates.distances 0 xs := (same_gaps 0 _).symm
  obtain ⟨_,_,_,_,height,rows⟩:=frozen_anchor_coordinate_shifts b.positions r.1 xs (ordered_coords ..).2 saved []
  refine ⟨by rwa [size] at height,?_⟩
  intro i hi
  have h : i<xs.length := by omega
  obtain ⟨obs,time⟩:=rows i h
  have eq : (FrozenAnchorCoordinates.read b.positions i).1=xs[i] := by
    simpa only [FrozenAnchorCoordinates.shifts,FrozenAnchorCoordinates.moved,List.foldl_nil,Prod.mk.eta] using obs
  exact ⟨(List.getElem?_eq_getElem h).trans (congrArg some eq.symm),time⟩


private theorem keep_probe (xs : List ((ℕ×Bool)×Ref×ℕ)) :
    xs.filterMap (fun x=>if x.1.2 then some (x.1.1,x.2.1) else none)=
      active (xs.map Prod.fst) (xs.map (fun x=>x.2.1)) := by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>rcases x with ⟨⟨q,b⟩,r,t⟩;cases b <;> simp [active,ih]

private theorem active_subset {α : Type} (xs : List (ℕ×Bool)) (ys : List α) :
    ((active xs ys).map Prod.fst).Sublist (xs.map Prod.fst) := by
  induction xs generalizing ys with
  | nil=>simp [active]
  | cons v xs ih=>
    rcases v with ⟨q,b⟩;cases ys with
    | nil=>simp [active]
    | cons y ys=>cases b with
      | true=>exact (ih ys).cons_cons _
      | false=>exact (ih ys).cons _

private theorem active_map {α β : Type} (xs : List (ℕ×Bool)) (ys : List α) (f : α→β) :
    (active xs ys).map (fun x=>(x.1,f x.2))=active xs (ys.map f) := by
  induction xs generalizing ys with
  | nil=>simp [active]
  | cons x xs ih=>rcases x with ⟨q,b⟩;cases ys <;> cases b <;> simp [active,ih]

private theorem scanned (b : Block) (r : Ready b) :
    let records:=scan b
    records.1=active (observed 0 (flatten b.positions)) b.table.toList ∧
    records.1.Pairwise (fun a b=>ordered a b=true) ∧ records.1.length≤b.table.size ∧
    records.2≤b.table.size*(Nat.clog 2 (b.table.size+1)+2) := by
  intro records
  let probes:=List.ofFn fun i : Fin b.table.size=>((read b.positions i.val).1,b.table[i],(read b.positions i.val).2+1)
  have readings:=stable_rows b r
  let coords:=observed 0 (flatten b.positions)
  have length : coords.length=b.table.size := (observed_length ..).trans r.2
  have atCoords : probes.map Prod.fst=coords := by
    apply List.ext_getElem
    · simp [probes,length]
    · intro i hi hj
      have bound : i<b.table.size := by simpa [probes] using hi
      have got:=(readings.2 i bound).1
      change coords[i]?=_ at got
      rw [List.getElem?_eq_getElem hj] at got
      simpa only [probes,List.getElem_map,List.getElem_ofFn] using (Option.some.inj got).symm
  have atRefs : probes.map (fun x=>x.2.1)=b.table.toList := by
    apply List.ext_getElem
    · simp [probes]
    · intro i hi hj;simp [probes]
  have exactList : records.1=active coords b.table.toList := by
    change probes.filterMap _=_
    rw [keep_probe,atCoords,atRefs]
  have sub:=active_subset coords b.table.toList
  have coordOrder : (coords.map Prod.fst).Pairwise (·≤·) := List.pairwise_map.mpr (ordered_coords ..).2
  have order : (active coords b.table.toList).Pairwise (fun a b=>ordered a b=true) :=
    (List.pairwise_map.mp (coordOrder.sublist sub)).imp (fun h=>decide_eq_true h)
  have num:=sub.length_le
  simp only [List.length_map,length] at num
  have total : probes.map (fun x=>x.2.2)=List.replicate b.table.size (levels b.positions+2) := by
    apply List.ext_getElem
    · simp [probes]
    · intro i hi hj
      have bound : i<b.table.size := by simpa [probes] using hi
      simp [probes,(readings.2 i bound).2]
  refine ⟨exactList,exactList ▸ order,exactList ▸ num,?_⟩
  change (probes.map (fun x=>x.2.2)).sum≤_
  rw [total,List.sum_replicate_nat]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right readings.1 _)

private theorem gather_ok (bs : List Block) (well : ∀ b∈bs,Ready b) (N : ℕ) (upper : FrozenAnchorCompaction.mass bs≤N) :
    let data:=gather bs
    data.1.Perm (bs.flatMap (fun b=>(scan b).1)) ∧ data.1.Pairwise (fun a b=>ordered a b=true) ∧ data.1.length≤FrozenAnchorCompaction.mass bs ∧
    data.2≤FrozenAnchorCompaction.mass bs*(Nat.clog 2 (N+1)+bs.length+2) := by
  induction bs with
  | nil=>simp [gather,FrozenAnchorCompaction.mass]
  | cons b bs ih=>
    let x:=scan b
    let y:=gather bs
    have sizes : FrozenAnchorCompaction.mass (b::bs)=b.table.size+FrozenAnchorCompaction.mass bs := by simp [FrozenAnchorCompaction.mass]
    rw [sizes] at upper
    obtain ⟨px,sortedx,lx,cx⟩:=scanned b (well b (by simp))
    obtain ⟨py,sortedy,ly,cy⟩:=ih (fun b mem=>well b (List.mem_cons_of_mem _ mem)) (by omega)
    have merged : (List.merge x.1 y.1 ordered).Perm (x.1++y.1) := List.merge_perm_append ordered
    have ht (a b c : Tagged) : ordered a b → ordered b c → ordered a c := by simp [ordered];omega
    have all (a b : Tagged) : ordered a b || ordered b a := by simp [ordered];omega
    have ord:=List.pairwise_merge (le:=ordered) ht all _ _ sortedx sortedy
    have lens:=merged.length_eq
    change x.1.length≤b.table.size at lx
    change y.1.length≤FrozenAnchorCompaction.mass bs at ly
    change y.2≤_ at cy
    change x.2≤_ at cx
    have hx : Nat.clog 2 (b.table.size+1)≤Nat.clog 2 (N+1) := Nat.clog_mono_right 2 (by omega)
    have cx' : x.2≤b.table.size*(Nat.clog 2 (N+1)+2) := cx.trans (Nat.mul_le_mul_left _ (by omega))
    refine ⟨merged.trans (py.append_left _),ord,?_,?_⟩
    · change (List.merge x.1 y.1 ordered).length≤_
      rw [lens,List.length_append,sizes];omega
    · change x.2+y.2+x.1.length+y.1.length≤_
      rw [sizes,List.length_cons]
      nlinarith [Nat.zero_le (b.table.size*bs.length)]

private theorem scan_view (bs : List Block) (r : ∀ b∈bs, Ready b) (texts : ℕ→List ℕ) :
    ((bs.flatMap (fun b=>(scan b).1)).map (fun x=>(x.1,x.2.word texts)))=pool texts bs := by
  induction bs with
  | nil=>rfl
  | cons b bs ih=>
    have readout:=(scanned b (r b (by simp))).1
    have rest:=ih (fun q mem=>r q (List.mem_cons_of_mem _ mem))
    rw [List.flatMap_cons,List.map_append,readout,active_map,rest];rfl

set_option maxHeartbeats 1000000 in
theorem solution (bs : List Block) (ok : ∀ b∈bs, Ready b) :
    let fused:=repack bs
    let N:=FrozenAnchorCompaction.mass bs
    Ready fused.1 ∧ fused.1.table.toList=(gather bs).1.map Prod.snd ∧
    (gather bs).1.Perm (bs.flatMap (fun b=>(scan b).1)) ∧ fused.1.table.size≤N ∧
    fused.2≤N*(2*Nat.clog 2 (N+1)+bs.length+5) ∧
    ∀ texts : ℕ→List ℕ, (view texts fused.1).Perm (pool texts bs) ∧
      ∀ (lost : List ℕ) (edits : List (Bool×ℕ)), ((pool texts bs).map Prod.fst).Nodup →
        (view texts (advance fused.1 lost edits).block).Perm
          (pool texts (bs.map (fun b=>(advance b lost edits).block))) := by
  intro fused N
  let records:=gather bs
  obtain ⟨perm,ord,sz,work⟩:=gather_ok bs ok N le_rfl
  change records.1.Perm _ at perm
  change records.1.Pairwise _ at ord
  change records.1.length≤N at sz
  change records.2≤N*_ at work
  have sorted : (records.1.map Prod.fst).Pairwise (·≤·) := by
    apply List.pairwise_map.mpr;exact ord.imp (fun h=>of_decide_eq_true h)
  have cap := Nat.clog_mono_right 2 (Nat.succ_le_succ sz)
  have rawTable : fused.1.table.toList=records.1.map Prod.snd := by simp [fused,repack,records,pack]
  have nrows : fused.1.table.size=records.1.length := by simp [fused,repack,records,pack]
  obtain ⟨newReady,_,cost⟩:=pack_ok records.1 (fun _=>[]) sorted
  change Ready fused.1 at newReady
  have cp : (pack records.1).2≤ N*(Nat.clog 2 (N+1)+3) := cost.trans (Nat.mul_le_mul sz (Nat.add_le_add_right cap _))
  refine ⟨newReady,rawTable,perm,nrows.le.trans sz,?_,?_⟩
  · change records.2+(pack records.1).2≤_
    nlinarith
  · intro texts
    have observe:=(pack_ok records.1 texts sorted).2.1
    change view texts fused.1=records.1.map _ at observe
    have p : (view texts fused.1).Perm (pool texts bs) := by
      rw [observe,←scan_view bs ok texts];exact perm.map _
    refine ⟨p,?_⟩
    intro lost edits unique
    have sortedCoords:=((p.map Prod.fst).nodup_iff).mpr unique
    have atFused:=(advance_ok fused.1 lost edits texts newReady sortedCoords).2.2.1
    have each (b : Block) (mem : b∈bs) :=
      (advance_ok b lost edits texts (ok b mem) (unique.sublist ((chunk (view texts) bs b mem).map _))).2.2.1
    rw [atFused,apply_all bs lost edits texts each]
    exact (p.filter _).map _
