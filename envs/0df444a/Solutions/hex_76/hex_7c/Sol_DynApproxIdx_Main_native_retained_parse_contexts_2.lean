-- Prove2me | solution 2 for DynApproxIdx.Main.native_retained_parse_contexts
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T21:23:53.219128+00:00
-- url     : https://prove2.me/submissions/2e415be8-b4f0-49d4-b0bf-4d2edabd9a1b

import Definitions.hex_73.hex_7c.Def_DynApproxIdx_Main_NativeContextRead

namespace ContextFoundation
open DynApproxIdx.Main.MeasuredSequence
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
private theorem flat_some (x : Tree α β) : flatten (some x)=x.contents := by simp [flatten]
private theorem split_ok {h : ℕ} {t : Tree α β} (g : Good o h t) (n : ℕ) :
    let a := split o t n
    Sound o a.1 ∧ Sound o a.2 ∧ flatten a.1=t.contents.take n ∧ flatten a.2=t.contents.drop n := by
  induction g generalizing n with
  | leaf x =>
    cases n with
    | zero => exact ⟨no_tree,some_ok (.leaf x),rfl,by simp [split,flatten,tip,Tree.contents]⟩
    | succ n => exact ⟨some_ok (.leaf x),no_tree,by simp [split,flatten,tip,Tree.contents],by simp [split,flatten,tip,Tree.contents]⟩
  | @two h a b ga gb ia ib =>
    have la := (cache ga).2.1
    simp only [pair,split,Tree.contents]
    by_cases small : n ≤ a.count
    · simp only [small,ite_true]
      obtain ⟨x,y,l,r⟩ := ia n
      obtain ⟨ok,eq⟩ := cat_ok _ _ y (some_ok gb)
      have inside : n ≤ a.contents.length := by omega
      exact ⟨by simpa [small] using x,by simpa [small] using ok,
        by simpa [pair,Tree.contents,split,small,List.take_append_of_le_length inside] using l,
        by simpa [pair,Tree.contents,split,small,flat_some,List.drop_append,←la,Nat.sub_eq_zero_of_le small] using eq.trans (congrArg (·++flatten (some b)) r)⟩
    · simp only [small,ite_false]
      obtain ⟨x,y,l,r⟩ := ib (n-a.count)
      obtain ⟨ok,eq⟩ := cat_ok _ _ (some_ok ga) x
      have inside : a.contents.length ≤ n := by omega
      exact ⟨by simpa [small] using ok,by simpa [small] using y,
        by simpa [pair,Tree.contents,split,small,flat_some,List.take_append,la,List.take_of_length_le inside] using eq.trans (congrArg (flatten (some a)++·) l),
        by simpa [pair,Tree.contents,split,small,List.drop_append,la,List.drop_eq_nil_of_le inside] using r⟩
  | @three h a b c ga gb gc ia ib ic =>
    have la := (cache ga).2.1
    have lb := (cache gb).2.1
    simp only [triple,split,Tree.contents]
    by_cases left : n ≤ a.count
    · simp only [left,ite_true]
      obtain ⟨x,y,l,r⟩ := ia n
      obtain ⟨ok,eq⟩ := cat_ok _ _ y (some_ok (Good.two gb gc))
      have inside : n ≤ a.contents.length := by omega
      rw [List.append_assoc,List.take_append_of_le_length inside,List.drop_append,←la,Nat.sub_eq_zero_of_le left,List.drop_zero]
      exact ⟨x,ok,l,by simpa [flat_some,pair,Tree.contents,r] using eq⟩
    · have amax : a.contents.length ≤ n := by omega
      simp only [left,ite_false,List.append_assoc,List.take_append,List.drop_append,List.take_of_length_le amax,List.drop_eq_nil_of_le amax,List.nil_append,←la]
      by_cases mid : n ≤ a.count+b.count
      · simp only [mid,ite_true]
        obtain ⟨x,y,l,r⟩ := ib (n-a.count)
        obtain ⟨ok,eq⟩ := cat_ok _ _ (some_ok ga) x
        obtain ⟨ok',eq'⟩ := cat_ok _ _ y (some_ok gc)
        have bm : n-a.count ≤ b.contents.length := by omega
        exact ⟨ok,ok',by simpa [flat_some,l,List.take_of_length_le (le_rfl),List.take_append_of_le_length bm,List.take_of_length_le amax,←la,←lb,Nat.sub_eq_zero_of_le (by omega : n-a.count ≤ b.count)] using eq,
          by simpa [flat_some,r,←lb,Nat.sub_eq_zero_of_le (by omega : n-a.count ≤ b.count)] using eq'⟩
      · simp only [mid,ite_false]
        obtain ⟨x,y,l,r⟩ := ic (n-a.count-b.count)
        obtain ⟨ok,eq⟩ := cat_ok _ _ (some_ok (Good.two ga gb)) x
        have bm : b.contents.length ≤ n-a.count := by omega
        exact ⟨ok,y,by simpa [flat_some,pair,Tree.contents,l,List.take_of_length_le bm,List.append_assoc,←lb] using eq,
          by simpa [List.drop_eq_nil_of_le bm,←lb] using r⟩
private def Fits (z : Seq α β) (h : ℕ) := ∀ t∈z, t.height ≤ h
private theorem bounded_cat (a b : Seq α β) (h : ℕ) (av : Fits a h) (bv : Fits b h) :
    joinCost a b ≤ 1+h := by
  cases a with
  | none => simp [joinCost]
  | some a =>
    cases b with
    | none => simp [joinCost]
    | some b =>
      have aa := av a rfl
      have bb := bv b rfl
      simp only [joinCost];omega
private theorem small_tree (v : Seq α β) (h : ℕ) (ok : Sound o v) (size : (flatten v).length ≤ 3^h) :
    Fits v (2*h) := by
  intro t ht
  cases v with
  | none => contradiction
  | some node =>
    obtain rfl := Option.mem_some_iff.mp ht
    have facts := cache (ok node rfl)
    rw [flat_some] at size
    have lim : 3^h ≤ 2^(2*h) := by rw [pow_mul];exact Nat.pow_le_pow_left (by decide) _
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (facts.2.2.1.trans (facts.2.1 ▸ size.trans lim))
private theorem parts_fit {n h : ℕ} {a : Tree α β} (ga : Good o h a) :
    Fits (split o a n).1 (2*h) ∧ Fits (split o a n).2 (2*h) := by
  have ⟨x,y,l,r⟩ := split_ok ga n
  have ca := cache ga
  exact ⟨small_tree _ h x (by rw [l,List.length_take];omega),small_tree _ h y (by rw [r,List.length_drop];omega)⟩
private theorem fits_single {h : ℕ} {a : Tree α β} (ga : Good o h a) : Fits (some a) (2*h+1) := by
  intro t ht;obtain rfl := Option.mem_some_iff.mp ht;have := (cache ga).1;omega
private theorem fits_pair {h : ℕ} {a b : Tree α β} (ga : Good o h a) (gb : Good o h b) : Fits (some (pair o a b)) (2*h+1) := by
  intro t ht;obtain rfl := Option.mem_some_iff.mp ht;have := (cache (Good.two ga gb)).1;omega
private theorem fits_succ {s : Seq α β} {h : ℕ} (f : Fits s h) : Fits s (h+1) :=
  fun t ht => Nat.le_succ_of_le (f t ht)
private theorem split_cost {h : ℕ} {t : Tree α β} (g : Good o h t) (n : ℕ) :
    splitCost o t n ≤ 4*(h+1)^2 := by
  induction g generalizing n with
  | leaf => simp [tip,splitCost]
  | @two h a b ga gb ia ib =>
    simp only [pair,splitCost]
    split
    · have co := bounded_cat _ _ _ (fits_succ (parts_fit (n:=n) ga).2) (fits_single gb)
      have := ia n;nlinarith
    · have co := bounded_cat _ _ _ (fits_single ga) (fits_succ (parts_fit (n:=n-a.count) gb).1)
      have := ib (n-a.count);nlinarith
  | @three h a b c ga gb gc ia ib ic =>
    simp only [triple,splitCost]
    split
    · have co := bounded_cat _ _ _ (fits_succ (parts_fit (n:=n) ga).2) (fits_pair gb gc)
      have := ia n;nlinarith
    · split
      · have ⟨x,y⟩ := parts_fit (n:=n-a.count) gb
        have co := bounded_cat _ _ _ (fits_single ga) (fits_succ x)
        have co' := bounded_cat _ _ _ (fits_succ y) (fits_single gc)
        have := ib (n-a.count);nlinarith
      · have co := bounded_cat _ _ _ (fits_pair ga gb) (fits_succ (parts_fit (n:=n-a.count-b.count) gc).1)
        have := ic (n-a.count-b.count);nlinarith
private theorem divide_ok (o : Ops α β) (xs : Seq α β) (ok : Sound o xs) (i : ℕ) :
    let a := divide o xs i
    Sound o a.1 ∧ Sound o a.2 ∧ flatten a.1=(flatten xs).take i ∧ flatten a.2=(flatten xs).drop i := by
  cases xs with
  | none => simp [divide,flatten,no_tree]
  | some x => simpa [divide,flat_some] using split_ok (ok x rfl) i
private theorem summary_ok (M : List α → β) (one : ∀ x,M [x]=o.single x)
    (add : ∀ a b,M (a++b)=o.combine (M a) (M b)) {h : ℕ} {t : Tree α β} (g : Good o h t) :
    t.measure=M t.contents := by
  induction g with
  | leaf x => exact (one x).symm
  | @two _ a b va vb ia ib => change o.combine a.measure b.measure=M (a.contents++b.contents);rw [add,ia,ib]
  | @three _ a b c va vb vc ia ib ic => change o.combine (o.combine a.measure b.measure) c.measure=M (a.contents++b.contents++c.contents);rw [add,add,ia,ib,ic]
theorem checked (α β : Type) (o : Ops α β) (M : List α → β) (one : ∀ x, M [x]=o.single x)
    (add : ∀ a b, M (a++b)=o.combine (M a) (M b)) :
    (∀ (xs repl : Seq α β) (i n : ℕ), Sound o xs → Sound o repl →
      Sound o (splice o xs i n repl) ∧
      flatten (splice o xs i n repl)=(flatten xs).take i++flatten repl++((flatten xs).drop i).drop n) ∧
    ∀ (h : ℕ) (t : Tree α β), Good o h t →
      t.measure=M t.contents ∧ t.height=h ∧ t.count=t.contents.length ∧ 2^h ≤ t.count ∧ t.count ≤ 3^h ∧
      ∀ n, let z := split o t n
        Sound o z.1 ∧ Sound o z.2 ∧ flatten z.1=t.contents.take n ∧ flatten z.2=t.contents.drop n ∧
          splitCost o t n ≤ 4*(h+1)^2 := by
  constructor
  · intro xs repl i n ok okr
    obtain ⟨left,right,hl,hr⟩ := divide_ok o xs ok i
    obtain ⟨_,fin,_,hf⟩ := divide_ok o _ right n
    obtain ⟨joined,eq⟩ := cat_ok _ _ left okr
    obtain ⟨g,f⟩ := cat_ok _ _ joined fin
    exact ⟨g,by unfold splice;rw [f,eq,hl,hf,hr]⟩
  · intro h t g
    obtain ⟨eq,num,big,sm⟩ := cache g
    refine ⟨summary_ok M one add g,eq,num,big,sm,?_⟩
    intro n;obtain ⟨a,b,c,d⟩ := split_ok g n;exact ⟨a,b,c,d,split_cost g n⟩

end ContextFoundation

namespace ContextMeasures
open DynApproxIdx.Main MeasuredParseEndpoints MeasuredSequence
private abbrev W := List ParseSymbol
private theorem rows_cons (x : ParseSymbol) (s : W) :
    ∃ n r, parseRuns (x::s)=(x,n+1)::r := by
  cases h : parseRuns s with
  | nil => exact ⟨0,[],by simp [parseRuns,h]⟩
  | cons p r =>
    obtain ⟨y,n⟩ := p
    by_cases eq : x=y
    · exact ⟨n,r,by simp [parseRuns,h,eq]⟩
    · exact ⟨0,(y,n)::r,by simp [parseRuns,h,eq]⟩

private theorem elem_rows (x : ParseSymbol) (s : W) {y n r}
    (eq : parseRuns s = (y,n)::r) :
    parseRuns (x::s) = if x=y then (x,n+1)::r else (x,1)::(y,n)::r := by
  rw [parseRuns,eq]

private theorem rows_length (x : ParseSymbol) (s : W) :
    (parseRuns (x::s)).length = (parseRuns s).length + (if s.head?=some x then 0 else 1) := by
  cases s with
  | nil => simp [parseRuns]
  | cons y ys =>
    obtain ⟨n,r,eq⟩ := rows_cons y ys
    rw [elem_rows x _ eq,eq]
    by_cases h : x=y <;> simp [h,Ne.symm]

private def groupCount (op : FragmentPass) (prev : Option ParseSymbol) : W → ℕ
  | [] => 0
  | x::xs => fragmentChildStep op prev x+groupCount op (some x) xs

private theorem right_new (L : Finset ParseSymbol) (x : ParseSymbol) (h : x∉L) (s : W) :
    groupCount (.half L) (some x) s=groupCount (.half L) none s := by
  cases s <;> simp [groupCount,fragmentChildStep,h]

private theorem count_correct (op : FragmentPass) (s : W) :
    (op.apply s).length=groupCount op none s := by
  cases op with
  | runs =>
    change (runLevel s).length=_
    simp only [runLevel,List.length_map]
    induction s with
    | nil => rfl
    | cons x xs ih =>
      cases xs with
      | nil => rfl
      | cons y ys =>
        rw [rows_length,ih]
        by_cases e : x=y <;> simp [groupCount,fragmentChildStep,e,Ne.symm, Nat.add_comm]
  | half L =>
    change (halfLevel L s).length=_
    induction s using halfLevel.induct L with
    | case1 => rfl
    | case2 x => rfl
    | case3 x y xs hit ih =>
      rw [halfLevel,if_pos hit,List.length_cons,ih]
      simp [groupCount,fragmentChildStep,hit,right_new L y hit.2,Nat.add_comm]
    | case4 x y xs miss ih =>
      rw [halfLevel,if_neg miss,List.length_cons,ih]
      simp [groupCount,fragmentChildStep,miss,Nat.add_comm]

private theorem gc_append (op : FragmentPass) (prev : Option ParseSymbol) (x y : W) :
    groupCount op prev (x++y)=groupCount op prev x+groupCount op (x.getLast?.orElse (fun _ => prev)) y := by
  induction x generalizing prev with
  | nil => simp [groupCount]
  | cons a xs ih =>
    cases xs with
    | nil => simp [groupCount]
    | cons b bs =>
      rw [List.cons_append,groupCount,ih]
      simp only [groupCount,List.getLast?_cons_cons,Nat.add_assoc]
      cases bs with
      | nil => simp
      | cons c cs => simp [List.getLast?_cons]
private theorem rebate_add (op : FragmentPass) (a b : W) :
    (op.apply (a++b)).length=(op.apply a).length+(op.apply b).length-rebate op a.getLast? b.head? := by
  rw [count_correct,count_correct,count_correct,gc_append]
  cases b with
  | nil => simp [groupCount,rebate]
  | cons y ys =>
    cases h : a.getLast? with
    | none => simp [groupCount,rebate,h]
    | some x =>
      cases op with
      | runs => by_cases eq : x=y <;> simp [groupCount,fragmentChildStep,rebate,eq] <;> omega
      | half L => by_cases pair : x∈L ∧ y∉L <;> simp [groupCount,fragmentChildStep,rebate,pair] <;> omega
private theorem initial_append (a b : W) (ha : a≠[]) (hb : b≠[]) :
    runPrefix (a++b)=if runPrefix a=a.length ∧ a.head?=b.head? then a.length+runPrefix b else runPrefix a := by
  cases a with
  | nil => contradiction
  | cons x xs =>
    cases b with
    | nil => contradiction
    | cons y ys =>
      unfold runPrefix
      simp only [List.head?_cons,List.cons_append]
      change (List.takeWhile _ ((x::xs)++y::ys)).length=_
      rw [List.takeWhile_append]
      simp only [Option.some.injEq,List.takeWhile_cons,decide_true,ite_true,List.length_cons,Nat.add_right_cancel_iff]
      by_cases h : (xs.takeWhile (fun z => decide (z=x))).length=xs.length
      · by_cases eq : x=y
        · subst y;simp [h,List.takeWhile_cons];omega
        · simp [eq,Ne.symm eq,h,List.takeWhile_cons]
      · simp [h]
private theorem lastRev (s : W) : s.reverse.head?=s.getLast? := by simp
private theorem append_info (op : FragmentPass) (a b : W) : info op (a++b)=combine op (info op a) (info op b) := by
  by_cases ha : a=[]
  · subst a;simp [info,combine]
  by_cases hb : b=[]
  · subst b;simp [info,combine,ha]
  have aa : a.length≠0 := by simpa using ha
  have bb : b.length≠0 := by simpa using hb
  have hd : (a++b).head?=a.head? := by cases a <;> simp_all
  have tl : (a++b).getLast?=b.getLast? := by
    rw [←lastRev,List.reverse_append];cases g : b.reverse with
    | nil => simp_all
    | cons x xs => rw [←lastRev b,g];rfl
  simp only [info,combine,aa,bb,ite_false,List.length_append,fragmentSpelling,List.flatMap_append,
    rebate_add,hd,tl,initial_append a b ha hb,List.reverse_append,
    initial_append b.reverse a.reverse (by simpa) (by simpa),List.length_reverse,lastRev]
  congr 1 <;> split <;> split <;> grind
private theorem initial_count (x : ParseSymbol) (s : W) :
    (takeInitial x s).1=(s.takeWhile (fun z => decide (some z=some x))).length := by
  induction s with
  | nil => rfl
  | cons y ys ih =>
    by_cases h : x=y
    · subst y;simpa [takeInitial,List.takeWhile_cons] using ih
    · simp [takeInitial,h,Ne.symm h,List.takeWhile_cons]
private theorem desc_left (op : FragmentPass) (s : W) :
    descriptor op false (info op s)=(clipFragmentEnd op false s).1 := by
  cases s with
  | nil => simp [descriptor,info,clipFragmentEnd]
  | cons x xs =>
    cases op with
    | runs => simp [descriptor,info,clipFragmentEnd,runPrefix,initial_count,List.takeWhile_cons]
    | half L => by_cases h : x∈L <;> simp [descriptor,info,clipFragmentEnd,h]
private theorem desc_right (op : FragmentPass) (s : W) :
    descriptor op true (info op s)=(clipFragmentEnd op true s.reverse).1 := by
  rw [←List.reverse_reverse s]
  generalize s.reverse = z
  simp only [List.reverse_reverse]
  cases z with
  | nil => simp [descriptor,info,clipFragmentEnd]
  | cons x xs =>
    cases op with
    | runs => simp [descriptor,info,clipFragmentEnd,runPrefix,initial_count,List.takeWhile_cons]
    | half L => by_cases h : x∈L <;> simp [descriptor,info,clipFragmentEnd,h]
private theorem arity_hold (op : FragmentPass) (rev : Bool) (x : W) :
    IndexedFragmentKeys.arity (clipFragmentEnd op rev x).1=fragmentHold op rev x := by
  unfold fragmentHold;cases h : (clipFragmentEnd op rev x).1 <;> simp [IndexedFragmentKeys.arity,rowTokens]
private abbrev configured (op : FragmentPass) := ContextFoundation.checked ParseSymbol Info (ops op) (info op) (fun _ => rfl) (append_info op)
private theorem get_info (op : FragmentPass) (t : Seq ParseSymbol Info) (sound : Sound (ops op) t) :
    get t=info op (flatten t) := by
  cases t with
  | none => cases op <;> rfl
  | some t =>
    simpa [MeasuredParseEndpoints.get,measured,flatten] using ((configured op).2 t.height t (sound t rfl)).1
private theorem split_info (op : FragmentPass) (t : Seq ParseSymbol Info) (sound : Sound (ops op) t) (i : ℕ) :
    get (divide (ops op) t i).1=info op ((flatten t).take i) ∧
    get (divide (ops op) t i).2=info op ((flatten t).drop i) := by
  cases t with
  | none => simpa [divide,flatten] using And.intro (get_info op none (by simp [Sound])) (get_info op none (by simp [Sound]))
  | some t =>
    have hp := (((configured op).2 t.height t (sound t rfl)).2.2.2.2.2 i)
    simp only [divide]
    rw [get_info _ _ hp.1,get_info _ _ hp.2.1,hp.2.2.1,hp.2.2.2.1]
    simp [flatten]
theorem checked (op : FragmentPass) (t : Seq ParseSymbol Info) (sound : Sound (ops op) t) (i : ℕ) :
    let s := flatten t
    let l := left op t i
    let r := right op t i
    l=((clipFragmentEnd op false (s.drop i)).1,lookupLeftCut op s i) ∧
    r=((clipFragmentEnd op true (s.take i).reverse).1,lookupRightCut op s i) ∧
    (∀ a b, info op (a++b)=combine op (info op a) (info op b)) ∧
    get t=info op s ∧ get (divide (ops op) t i).1=info op (s.take i) ∧
    get (divide (ops op) t i).2=info op (s.drop i) ∧
    (∀ x, descriptor op false (info op x)=(clipFragmentEnd op false x).1 ∧
      descriptor op true (info op x)=(clipFragmentEnd op true x.reverse).1) := by
  intro s l r
  have L (j : ℕ) := (split_info op t sound j).1
  have R (j : ℕ) := (split_info op t sound j).2
  refine ⟨?_,?_,append_info op,get_info op t sound,L i,R i,fun x => ⟨desc_left op x,desc_right op x⟩⟩
  · simp only [l,left,L,R,desc_left,arity_hold,lookupLeftCut,s];rfl
  · simp only [r,right,L,R,desc_right,arity_hold,lookupRightCut,s];rfl

end ContextMeasures

namespace ContextCallbacks

open DynApproxIdx.Main NativeParseInfo NativeNumericFormation RangeTree.RAM
open RangeTree.RAM.Expr (reg)
open SignatureArena (cell pointer SafeRead emitFields extend)

private theorem leafMeaning (op : FragmentPass) (name : ParseSymbol→ℕ) (a : ParseSymbol) :
    leaf (name a) a.spell.length (flag op a)=encode op name (MeasuredParseEndpoints.info op [a]) := by
  cases op <;> simp [encode,leaf,MeasuredParseEndpoints.info,fragmentSpelling,FragmentPass.apply,runLevel,parseRuns,halfLevel,MeasuredParseEndpoints.runPrefix,flag]

private theorem combined (op : FragmentPass) (name : ParseSymbol→ℕ) (a b : MeasuredParseEndpoints.Info)
    (ac : a.count≠0) (bc : b.count≠0) (af al bf bl : ParseSymbol) (firstA : a.first=some af) (lastA : a.last=some al)
    (firstB : b.first=some bf) (lastB : b.last=some bl) (ff : name af=name bf ↔ af=bf)
    (ll : name bl=name al ↔ bl=al) (lf : name al=name bf ↔ al=bf) :
    combine (kind op) (encode op name a) (encode op name b)=encode op name (MeasuredParseEndpoints.combine op a b) := by
  cases op with
  | runs =>
    by_cases edge : al=bf
    · subst bf
      simp [MeasuredParseEndpoints.combine,ac,bc,encode,combine,kind,rebate,MeasuredParseEndpoints.rebate,fragmentChildStep,
        flag,firstA,firstB,lastA,lastB,ff,ll]
    · simp [MeasuredParseEndpoints.combine,ac,bc,encode,combine,kind,rebate,MeasuredParseEndpoints.rebate,fragmentChildStep,
        flag,firstA,firstB,lastA,lastB,ff,ll,lf,edge]
  | half S =>
    by_cases u : al∈S <;> by_cases v : bf∈S <;>
      simp [MeasuredParseEndpoints.combine,ac,bc,encode,combine,kind,rebate,MeasuredParseEndpoints.rebate,fragmentChildStep,
        flag,firstA,firstB,lastA,lastB,ff,ll,u,v]

private theorem parentMeaning (op : FragmentPass) (name : ParseSymbol→ℕ) (a b : List ParseSymbol)
    (na : a≠[]) (nb : b≠[]) (faithful : ∀u∈a++b,∀v∈a++b,name u=name v → u=v) :
    combine (kind op) (encode op name (MeasuredParseEndpoints.info op a)) (encode op name (MeasuredParseEndpoints.info op b))=
      encode op name (MeasuredParseEndpoints.info op (a++b)) := by
  have empty : MeasuredSequence.Sound (MeasuredParseEndpoints.ops op) none := by intro tr mem;cases mem
  rw [(ContextMeasures.checked op none empty 0).2.2.1 a b]
  obtain ⟨x,xt,rfl⟩:=List.exists_cons_of_ne_nil na
  obtain ⟨y,yt,rfl⟩:=List.exists_cons_of_ne_nil nb
  let al:=(x::xt).getLast na
  let bl:=(y::yt).getLast nb
  have fa : x∈(x::xt)++(y::yt) := List.mem_append_left _ (by simp)
  have fb : y∈(x::xt)++(y::yt) := List.mem_append_right _ (by simp)
  have la : al∈(x::xt)++(y::yt) := List.mem_append_left _ (List.getLast_mem na)
  have lb : bl∈(x::xt)++(y::yt) := List.mem_append_right _ (List.getLast_mem nb)
  exact combined op name _ _ (by change (x::xt).length≠0;simp) (by change (y::yt).length≠0;simp) x al y bl rfl
    (List.getLast?_eq_some_getLast na) rfl (List.getLast?_eq_some_getLast nb) ⟨faithful _ fa _ fb,congrArg name⟩
      ⟨faithful _ lb _ la,congrArg name⟩ ⟨faithful _ la _ fb,congrArg name⟩
private theorem transferRead {p R} {m m' : ℕ → ℕ} (same : ∀ i, i<p → m' i=m i)
    (e : Expr) (ok : SafeRead p m e) (small : e.small R m) :
    e.eval m'=e.eval m ∧ SafeRead p m' e ∧ e.small R m' := by
  induction e with
  | lit => exact ⟨rfl,trivial,small⟩
  | reg r => exact ⟨same _ ok,ok,small.1,by simpa [same _ ok] using small.2⟩
  | load a ih =>
    obtain ⟨eq,read,fit⟩ := ih ok.1 small.1
    exact ⟨by simp [Expr.eval,eq,same _ ok.2],⟨read,eq ▸ ok.2⟩,fit,eq ▸ small.2.1,by simpa [eq,same _ ok.2] using small.2.2⟩
  | bin op a b ia ib =>
    have ⟨eq,ra,sa⟩ := ia ok.1 small.1
    have ⟨eb,rb,sb⟩ := ib ok.2 small.2
    exact ⟨by simp [Expr.eval,eq,eb],⟨ra,rb⟩,sa,sb⟩
private theorem fresh_cons (m : ℕ → ℕ) (p x : ℕ) (xs : List ℕ) (i : ℕ) :
    extend (Function.update m p x) (p+1) xs i=extend m p (x::xs) i := by
  by_cases small : i<p
  · simp [extend,show ¬ (p≤ i) by omega,show ¬ (p+1≤ i) by omega,Function.update_of_ne (by omega : i≠p)]
  by_cases eq : i=p
  · subst i;simp [extend]
  obtain ⟨d,rfl⟩ : ∃ d,i=p+1+d := ⟨i-(p+1),by omega⟩
  simp [extend,show p+1+d-p= d+1 by omega,Function.update_of_ne (by omega : p+1+d≠p)];omega
private theorem emit_run (R p dst j : ℕ) (ls : List Expr) (s : NatState)
    (dstSmall : dst<64) (base : s.mem dst=p) (big : 128 ≤ p) (space : p+j+ls.length<R)
    (valid : ∀ e∈ls, SafeRead p s.mem e ∧ e.small R s.mem) :
    ∃ t, BEval R (emitFields dst j ls) s ls.length t ∧ t.input=s.input ∧ t.output=s.output ∧
      ∀ i, t.mem i=extend s.mem (p+j) (ls.map (Expr.eval s.mem)) i := by
  induction ls generalizing s j with
  | nil => exact ⟨s,.skip _,rfl,rfl,fun i => by simp [extend]⟩
  | cons e es ih =>
    let u := s.put (p+j) (e.eval s.mem)
    have preserve (i : ℕ) (h : i<p) : u.mem i=s.mem i := by
      simp [u,NatState.put,Function.update_of_ne (by omega : i≠p+j)]
    have get (a : Expr) (ha : a∈es) := transferRead (R:=R) preserve a
      (valid a (by simp [ha])).1 (valid a (by simp [ha])).2
    have b : u.mem dst=p := (preserve _ (by omega)).trans base
    have len : p+(j+1)+es.length < R := by simpa [Nat.add_assoc,Nat.add_comm 1] using space
    obtain ⟨v,tr,vin,vout,vm⟩ := ih (j+1) u b len (fun a ha => (get a ha).2)
    have ptr : (pointer dst j).eval s.mem=p+j := by simp [pointer,Expr.eval,Op.nat,base]
    have store : BEval R (.store (pointer dst j) e) s 1 u := by
      dsimp [u];rw [←ptr];apply Executes.store
      · exact ⟨⟨Or.inl dstSmall,by omega⟩,by change j<R;omega⟩
      · exact Or.inr (by rw [ptr];omega)
      · exact (valid _ (by simp)).2
    have run : BEval R (emitFields dst j (e::es)) s (1+es.length) v := .seq store tr
    refine ⟨v,by simpa [Nat.add_comm] using run,vin,vout,?_⟩
    intro i
    have ms : es.map (Expr.eval u.mem) = es.map (Expr.eval s.mem) :=
      List.map_congr_left (fun a ha => (get a ha).1)
    rw [vm,ms,show p+(j+1)=p+j+1 by omega]
    exact fresh_cons _ _ _ _ _
private theorem arrChange {m m' : ℕ → ℕ} {p a} (at' : wordsAt m p a) (same : ∀j,p≤j → j<p+a.length → m' j=m j) : wordsAt m' p a := by
  intro i hi;exact (same (p+i) (by omega) (by omega)).trans (at' i hi)

private theorem arrCat {m : ℕ → ℕ} {p a b} : wordsAt m p (a++b) ↔ wordsAt m p a ∧ wordsAt m (p+a.length) b := by
  constructor
  · intro h
    constructor
    · intro i hi
      have hl : i<(a++b).length := by simp;omega
      rw [h i hl,getElem!_pos (a++b) i hl,getElem!_pos a i hi,List.getElem_append_left hi]
    · intro i hi
      have hl : a.length+i<(a++b).length := by simp;omega
      rw [Nat.add_assoc,h (a.length+i) hl,getElem!_pos (a++b) (a.length+i) hl,getElem!_pos b i hi,List.getElem_append_right (by omega : a.length≤a.length+i)]
      simp
  · rintro ⟨hl,hr⟩ i hi
    rw [List.length_append] at hi
    by_cases small : i<a.length
    · rw [hl _ small,getElem!_pos a i small,getElem!_pos (a++b) i (by simp;omega),List.getElem_append_left small]
    · have good : i-a.length<b.length := by omega
      rw [show p+i=p+a.length+(i-a.length) by omega,hr _ good,getElem!_pos b (i-a.length) good,getElem!_pos (a++b) i (by simp;omega),List.getElem_append_right (by omega)]

private def Quiet (m n : ℕ→ℕ) := ∀j,(j<7 ∨ 15<j) → n j=m j
private def Value (R : ℕ) (s : NatState) (e : Expr) (x : ℕ) := ∀ n : ℕ→ℕ,Quiet s.mem n → e.eval n=x ∧ e.small R n
private theorem vLit {R} (s : NatState) (x : ℕ) (fit : x<R) : Value R s (.lit x) x := fun _ _=>⟨rfl,fit⟩
private theorem vCell {R} (s : NatState) (r i p x : ℕ) (rh : 15<r) (rf : r<64) (lo : 128 ≤ p) (ad : p+i<R)
    (ptr : s.mem r=p) (val : s.mem (p+i)=x) (fit : x<R) : Value R s (cell r i) x := by
  intro m fr
  have br:=(fr r (Or.inr rh)).trans ptr
  have v:=(fr (p+i) (Or.inr (by omega))).trans val
  refine ⟨?_,⟨⟨Or.inl rf,by omega⟩,by change i<R;omega⟩,Or.inr ?_,?_⟩
  · change m (m r+i)=x;rwa [br]
  · change 128 ≤ m r+i;omega
  · change m (m r+i)<R;rw [br,v];exact fit
private theorem vBinary {R} {s : NatState} {a b : Expr} {x y : ℕ} (f : Op) (ha : Value R s a x) (hb : Value R s b y) :
    Value R s (.bin f a b) (f.nat x y) := by
  intro m fr;obtain ⟨u,v⟩:=ha m fr;obtain ⟨w,z⟩:=hb m fr;exact ⟨by simp [Expr.eval,u,w],v,z⟩

private theorem loadRun {R : ℕ} (s u : NatState) (r : ℕ) (es : List Expr) (xs : List ℕ)
    (spec : List.Forall₂ (Value R s) es xs) (lo : 7≤r) (hi : r+xs.length≤16) (start : Quiet s.mem u.mem) :
    ∃ d : NatState,BEval R (loadRegisters r es) u xs.length d ∧ d.input=u.input ∧ d.output=u.output ∧
      wordsAt d.mem r xs ∧ ∀j,(j<r ∨ r+xs.length≤j) → d.mem j=u.mem j := by
  induction spec generalizing u r with
  | nil => exact ⟨u,.skip _,rfl,rfl,by intro i h;change i<0 at h;omega,fun _ _=>rfl⟩
  | @cons e x es xs he tail ih =>
    let v:=u.put r x
    have vf {j : ℕ} (h : j≠r) : v.mem j=u.mem j := by simp [v,NatState.put,Function.update_of_ne h]
    have value:=he u.mem start
    have set : BEval R (.set r e) u 1 v := by change BEval _ _ _ _ (u.put r x);rw [←value.1];exact .set value.2
    have next : Quiet s.mem v.mem := by intro j h;exact (vf (by simp only [List.length_cons] at hi;omega)).trans (start j h)
    obtain ⟨d,tr,di,do',at',frame⟩:=ih v (r+1) (by omega) (by simp only [List.length_cons] at hi;omega) next
    refine ⟨d,by simpa only [loadRegisters,List.length_cons,Nat.add_comm 1] using (Executes.seq set tr),di,do',?_,?_⟩
    · change wordsAt d.mem r ([x]++xs);apply arrCat.mpr
      refine ⟨?_,at'⟩
      intro i ib;change i<1 at ib;have z : i=0 := by omega
      subst i;simp only [Nat.add_zero];exact (frame r (Or.inl (by omega))).trans (by simp [v,NatState.put])
    · intro j h;simp only [List.length_cons] at h;exact (frame j (by omega)).trans (vf (by omega))

private theorem writeOut {R dst} (a : Summary) (s : NatState) (lo : 128 ≤ dst) (cap : dst+19<R) (ptr : s.mem 24=dst)
    (values : wordsAt s.mem 7 a.words) (fits : Bounds R a) :
    ∃ d : NatState,BEval R install s 9 d ∧ d.input=s.input ∧ d.output=s.output ∧ stored d.mem dst a ∧
      ∀j,(j<dst+10 ∨ dst+19≤j) → d.mem j=s.mem j := by
  have valid (i : ℕ) (ih : i<9) : s.mem (7+i)<R := by
    have li : i<a.words.length := by simpa [Summary.words] using ih
    rw [values i li,getElem!_pos a.words i li];exact fits _ (List.getElem_mem li)
  have read (r : ℕ) (rlo : 7≤r) (rhi : r≤15) : SafeRead dst s.mem (reg r) ∧ (reg r).small R s.mem := by
    have y:=valid (r-7) (by omega)
    rw [show 7+(r-7)=r by omega] at y
    exact ⟨by change r<dst;omega,Or.inl (by omega),y⟩
  have all (e : Expr) (mem : e∈outputFields) : SafeRead dst s.mem e ∧ e.small R s.mem := by
    simp only [outputFields,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact read _ (by decide) (by decide)
  obtain ⟨d,tr,di,do',fr⟩:=emit_run R dst 24 10 outputFields s (by decide) ptr lo (by change dst+10+9<R;omega) all
  have row : outputFields.map (Expr.eval s.mem)=a.words := by
    have at' (i : ℕ) (hi : i<9) : s.mem (7+i)=a.words[i]! := values i (by simpa [Summary.words] using hi)
    cases a with | mk c v p f l g t fs ls =>
      simp only [outputFields,List.map_cons,List.map_nil,Expr.eval,Summary.words]
      exact congrArg₂ List.cons (at' 0 (by decide)) (congrArg₂ List.cons (at' 1 (by decide)) (congrArg₂ List.cons (at' 2 (by decide))
        (congrArg₂ List.cons (at' 3 (by decide)) (congrArg₂ List.cons (at' 4 (by decide)) (congrArg₂ List.cons (at' 5 (by decide))
        (congrArg₂ List.cons (at' 6 (by decide)) (congrArg₂ List.cons (at' 7 (by decide)) (congrArg (·::[]) (at' 8 (by decide))))))))))
  refine ⟨d,tr,di,do',?_,?_⟩
  · intro i hi;rw [fr,row,extend,if_pos (by omega),show dst+10+i-(dst+10)=i by omega,List.getElem?_eq_getElem hi,getElem!_pos a.words i hi];rfl
  · intro j h;rw [fr,row];rcases h with low|high
    · simp [extend,show ¬dst+10≤j by omega]
    · simp [extend,show dst+10≤j by omega,List.getElem?_eq_none (by simp [Summary.words];omega : a.words.length≤j-(dst+10))]
private def Assigned (R max : ℕ) (cmd : Cmd) (s : NatState) (r val : ℕ) :=
  ∃ (cost : ℕ) (d : NatState),cost ≤ max ∧ BEval R cmd s cost d ∧ d.input=s.input ∧ d.output=s.output ∧
    d.mem r=val ∧ ∀j,j≠r → d.mem j=s.mem j
private theorem idle (R : ℕ) (s : NatState) (r : ℕ) : Assigned R 0 .skip s r (s.mem r) :=
  ⟨0,s,le_rfl,.skip _,rfl,rfl,rfl,fun _ _=>rfl⟩
private theorem assign {R r} (s : NatState) (e : Expr) (x : ℕ) (eq : e.eval s.mem=x) (small : e.small R s.mem) :
    Assigned R 1 (.set r e) s r x := by
  subst x;exact ⟨1,_,le_rfl,.set small,rfl,rfl,by simp [NatState.put],fun j ne=>by simp [NatState.put,Function.update_of_ne ne]⟩
private theorem condLT {R r k} (s : NatState) {e f : Expr} {x y v : ℕ} (X : e.eval s.mem=x ∧ e.small R s.mem)
    (Y : f.eval s.mem=y ∧ f.small R s.mem) {a b : Cmd} (less : x<y → Assigned R k a s r v) (more : y≤x → Assigned R k b s r v) :
    Assigned R (k+1) (.ifLt e f a b) s r v := by
  by_cases lt : x<y
  · obtain ⟨n,d,nt,act,rest⟩:=less lt
    exact ⟨_,d,by omega,Executes.yes ⟨X.2,Y.2⟩ (by rw [X.1,Y.1];exact lt) act,rest⟩
  · obtain ⟨n,d,nt,act,rest⟩:=more (by omega)
    exact ⟨_,d,by omega,Executes.no ⟨X.2,Y.2⟩ (by rw [X.1,Y.1];omega) act,rest⟩
private theorem assignedWiden {R r k k' cmd s v} (h : Assigned R k cmd s r v) (le : k≤k') : Assigned R k' cmd s r v := by
  obtain ⟨n,d,nt,rest⟩:=h;exact ⟨n,d,nt.trans le,rest⟩
private theorem eqGuard {R r k} (s : NatState) (e f : Expr) {x y v : ℕ} (X : e.eval s.mem=x ∧ e.small R s.mem)
    (Y : f.eval s.mem=y ∧ f.small R s.mem) {cmd : Cmd} (body : Assigned R k cmd s r v) :
    Assigned R (k+2) (whenEq e f cmd) s r (if x=y then v else s.mem r) := by
  refine condLT s X Y (fun lt => ?_) (fun le => ?_)
  · rw [if_neg (by omega)];exact assignedWiden (idle R s r) (by omega)
  · refine condLT s Y X (fun lt => ?_) (fun le' => ?_)
    · rw [if_neg (by omega)];exact assignedWiden (idle R s r) (by omega)
    · rw [if_pos (by omega)];exact body

private theorem readSummary {R} (s : NatState) (a : Summary) (r p : ℕ) (rh : 15<r) (rf : r<64) (big : 128 ≤ p)
    (cap : p+19<R) (ptr : s.mem r=p) (old : stored s.mem p a) (bounds : Bounds R a) (i : ℕ) (hi : i<9) :
    Value R s (cell r (10+i)) (a.words[i]!) := by
  have iv : i<a.words.length := by simpa [Summary.words] using hi
  refine vCell s _ _ p _ rh rf big (by omega) ptr ?_ ?_
  · rw [←Nat.add_assoc];exact old i iv
  · rw [getElem!_pos a.words i iv];exact bounds _ (List.getElem_mem iv)

private def initial (a b : Summary) : Summary :=
  ⟨a.count+b.count,a.raw+b.raw,a.parents+b.parents,a.first,b.last,a.leading,b.trailing,a.firstSide,b.lastSide⟩

private theorem lowerLeaf {R p dst id arity width side} (s : NatState) (pLo : 128 ≤ p) (pcap : p+13<R)
    (lo : 128 ≤ dst) (cap : dst+19<R) (idx : id+1<R) (ar : arity<R) (wi : width<R) (mult : arity*width<R) (flagMax : side≤1)
    (src : s.mem 23=p) (toD : s.mem 24=dst) (s1 : s.mem (p+1)=id) (s2 : s.mem (p+2)=side+1)
    (s3 : s.mem (p+3)=arity) (s4 : s.mem (p+4)=width) : Builds R dst NativeParseInfo.leafCmd s (leaf id (arity*width) side) := by
  have one:=vLit (R:=R) s 1 (by omega)
  have f1:=vCell (R:=R) s 23 1 p id (by decide) (by decide) pLo (by omega) src s1 (by omega)
  have f2:=vCell (R:=R) s 23 2 p (side+1) (by decide) (by decide) pLo (by omega) src s2 (by omega)
  have f3:=vCell (R:=R) s 23 3 p arity (by decide) (by decide) pLo (by omega) src s3 ar
  have f4:=vCell (R:=R) s 23 4 p width (by decide) (by decide) pLo (by omega) src s4 wi
  have idVal:=vBinary .add f1 one;have prod:=vBinary .mul f3 f4
  have sideVal : Value R s (cell 23 2-1) side := by change Value R s (.bin .sub (cell 23 2) (.lit 1)) side;simpa [Op.nat] using vBinary .sub f2 one
  let a:=leaf id (arity*width) side
  have vals : List.Forall₂ (Value R s) NativeParseInfo.leafFields a.words :=
    .cons one (.cons prod (.cons one (.cons idVal (.cons idVal (.cons one (.cons one (.cons sideVal (.cons sideVal .nil))))))))
  obtain ⟨v,run,vi,vo,row,vf⟩:=loadRun s s 7 _ _ vals (by decide) (by change 7+9≤16;decide) (fun _ _=>rfl)
  have frame {j : ℕ} (h : j<7 ∨ 15<j) : v.mem j=s.mem j := vf j (by change j<7 ∨ 7+9≤j;omega)
  have bounds : Bounds R a := by
    intro n h;simp [a,leaf,Summary.words] at h;omega
  obtain ⟨d,emit,di,do',rec,df⟩:=writeOut a v lo cap ((frame (Or.inr (by decide : 15<24))).trans toD) row bounds
  exact ⟨_,d,by change 9+9≤32;decide,.seq run emit,di.trans vi,do'.trans vo,rec,fun j ex range=>(df j range).trans (frame ex)⟩
private theorem buildParent {R l r dst} (mode : Pass) (a b : Summary) (s : NatState) (lLo : 128 ≤ l) (lcap : l+19<R)
    (rLo : 128 ≤ r) (rcap : r+19<R) (lo : 128 ≤ dst) (cap : dst+19<R) (ok : fits R a b) (lptr : s.mem 25=l) (rptr : s.mem 26=r)
    (toD : s.mem 24=dst) (left : stored s.mem l a) (right : stored s.mem r b) : Builds R dst (NativeParseInfo.parentCmd mode) s (combine mode a b) := by
  obtain ⟨av,bv,count,raw,pay,lead,trail⟩:=ok
  have L (i : ℕ) (h : i<9) := readSummary s a 25 l (by decide) (by decide) lLo lcap lptr left av i h
  have Q (i : ℕ) (h : i<9) := readSummary s b 26 r (by decide) (by decide) rLo rcap rptr right bv i h
  have vals : List.Forall₂ (Value R s) NativeParseInfo.parentFields (initial a b).words :=
    .cons (vBinary .add (L 0 (by decide)) (Q 0 (by decide))) (.cons (vBinary .add (L 1 (by decide)) (Q 1 (by decide)))
    (.cons (vBinary .add (L 2 (by decide)) (Q 2 (by decide))) (.cons (L 3 (by decide)) (.cons (Q 4 (by decide)) (.cons (L 5 (by decide))
    (.cons (Q 6 (by decide)) (.cons (L 7 (by decide)) (.cons (Q 8 (by decide)) .nil))))))))
  obtain ⟨u,load,ui,uo,row,uf⟩:=loadRun s s 7 _ _ vals (by decide) (by change 7+9≤16;decide) (fun _ _=>rfl)
  have quietU : Quiet s.mem u.mem := fun j h=>uf j (by change j<7 ∨ 7+9≤j;omega)
  have u9 : u.mem 9=a.parents+b.parents := row 2 (by simp [Summary.words])
  have u12 : u.mem 12=a.leading := row 5 (by simp [Summary.words])
  have u13 : u.mem 13=b.trailing := row 6 (by simp [Summary.words])
  have deduct : Assigned R 1 discount u 9 (a.parents+b.parents-1) := assign u _ _
    (by change u.mem 9-1=_;rw [u9]) ⟨⟨Or.inl (by decide),by omega⟩,by change 1<R;omega⟩
  have al : (cell 25 14).eval u.mem=a.last ∧ (cell 25 14).small R u.mem := L 4 (by decide) u.mem quietU
  have bf : (cell 26 13).eval u.mem=b.first ∧ (cell 26 13).small R u.mem := Q 3 (by decide) u.mem quietU
  have as' : (cell 25 18).eval u.mem=a.lastSide ∧ (cell 25 18).small R u.mem := L 8 (by decide) u.mem quietU
  have bs : (cell 26 17).eval u.mem=b.firstSide ∧ (cell 26 17).small R u.mem := Q 7 (by decide) u.mem quietU
  have zero : (0 : Expr).eval u.mem=0 ∧ (0 : Expr).small R u.mem := ⟨rfl,by change 0<R;omega⟩
  have rebateRun : Assigned R 3 (credit mode) u 9 (combine mode a b).parents := by
    cases mode with
    | runs =>
      have t:=eqGuard u _ _ al bf deduct
      by_cases eq : a.last=b.first <;> simpa [credit,combine,rebate,eq,u9] using t
    | pairs =>
      apply condLT u zero as'
      · intro positive;apply condLT u zero bs
        · intro pos;have h : b.firstSide≠0 := by omega
          simpa [combine,rebate,h,u9] using assignedWiden (idle R u 9) (by decide : 0≤1)
        · intro nonpos;have eq : b.firstSide=0 := by omega
          simpa [combine,rebate,positive,eq] using deduct
      · intro nonpos;have h : ¬0<a.lastSide := by omega
        simpa [combine,rebate,h,u9] using assignedWiden (idle R u 9) (by decide : 0≤2)
  obtain ⟨n,v,nt,one,vi,vo,v9,vf⟩:=rebateRun
  have quietV : Quiet s.mem v.mem := fun j h => (vf j (by omega)).trans (quietU j h)
  have v12 := (vf 12 (by decide)).trans u12
  have AL : (cell 25 15).eval v.mem=a.leading ∧ (cell 25 15).small R v.mem := L 5 (by decide) v.mem quietV
  have AC : (cell 25 10).eval v.mem=a.count ∧ (cell 25 10).small R v.mem := L 0 (by decide) v.mem quietV
  have AF : (cell 25 13).eval v.mem=a.first ∧ (cell 25 13).small R v.mem := L 3 (by decide) v.mem quietV
  have BF : (cell 26 13).eval v.mem=b.first ∧ (cell 26 13).small R v.mem := Q 3 (by decide) v.mem quietV
  have plusL := vBinary .add (L 0 (by decide)) (Q 5 (by decide)) v.mem quietV
  have newL : Assigned R 1 (.set 12 (cell 25 10+cell 26 15)) v 12 (a.count+b.leading) := assign _ _ _ plusL.1 plusL.2
  have leadRun : Assigned R 5 extendLeading v 12 (combine mode a b).leading := by
    have t:=eqGuard v _ _ AL AC (eqGuard v _ _ AF BF newL)
    by_cases h : a.leading=a.count <;> by_cases e : a.first=b.first <;> simpa [combine,extendLeading,h,e,v12] using t
  obtain ⟨k,z,kt,two,zi,zo,z12,zf⟩:=leadRun
  have quietZ : Quiet s.mem z.mem := fun j h => (zf j (by omega)).trans (quietV j h)
  have z13 := (zf 13 (by decide)).trans ((vf 13 (by decide)).trans u13)
  have BT : (cell 26 16).eval z.mem=b.trailing ∧ (cell 26 16).small R z.mem := Q 6 (by decide) z.mem quietZ
  have BC : (cell 26 10).eval z.mem=b.count ∧ (cell 26 10).small R z.mem := Q 0 (by decide) z.mem quietZ
  have BL : (cell 26 14).eval z.mem=b.last ∧ (cell 26 14).small R z.mem := Q 4 (by decide) z.mem quietZ
  have AL' : (cell 25 14).eval z.mem=a.last ∧ (cell 25 14).small R z.mem := L 4 (by decide) z.mem quietZ
  have plusT := vBinary .add (Q 0 (by decide)) (L 6 (by decide)) z.mem quietZ
  have newT : Assigned R 1 (.set 13 (cell 26 10+cell 25 16)) z 13 (b.count+a.trailing) := assign _ _ _ plusT.1 plusT.2
  have trailRun : Assigned R 5 extendTrailing z 13 (combine mode a b).trailing := by
    have t:=eqGuard z _ _ BT BC (eqGuard z _ _ BL AL' newT)
    by_cases h : b.trailing=b.count <;> by_cases e : b.last=a.last <;> simpa [combine,extendTrailing,h,e,z13] using t
  obtain ⟨m,y,mt,three,yi,yo,y13,yf⟩:=trailRun
  have quietY : Quiet s.mem y.mem := fun j h => (yf j (by omega)).trans (quietZ j h)
  have same (j : ℕ) (h1 : j≠9) (h2 : j≠12) (h3 : j≠13) : y.mem j=u.mem j := (yf j h3).trans ((zf j h2).trans (vf j h1))
  have final : wordsAt y.mem 7 (combine mode a b).words := by
    intro i hi;change i<9 at hi;interval_cases i
    · exact (same _ (by decide) (by decide) (by decide)).trans (row 0 (by simp [Summary.words]))
    · exact (same _ (by decide) (by decide) (by decide)).trans (row 1 (by simp [Summary.words]))
    · exact (yf _ (by decide)).trans ((zf _ (by decide)).trans v9)
    · exact (same _ (by decide) (by decide) (by decide)).trans (row 3 (by simp [Summary.words]))
    · exact (same _ (by decide) (by decide) (by decide)).trans (row 4 (by simp [Summary.words]))
    · exact (yf _ (by decide)).trans z12
    · exact y13
    · exact (same _ (by decide) (by decide) (by decide)).trans (row 7 (by simp [Summary.words]))
    · exact (same _ (by decide) (by decide) (by decide)).trans (row 8 (by simp [Summary.words]))
  have valid : Bounds R (combine mode a b) := by
    have fa:=av a.first (by simp [Summary.words]);have lb:=bv b.last (by simp [Summary.words])
    have lg:=av a.leading (by simp [Summary.words]);have tg:=bv b.trailing (by simp [Summary.words])
    have fs:=av a.firstSide (by simp [Summary.words]);have ls:=bv b.lastSide (by simp [Summary.words])
    intro j present
    simp only [combine,Summary.words,List.mem_cons,List.not_mem_nil,or_false] at present
    rcases present with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | omega | split <;> omega
  obtain ⟨d,emit,di,do',rec,df⟩:=writeOut _ y lo cap ((quietY 24 (Or.inr (by decide))).trans toD) final valid
  refine ⟨_,d,by change 9+(n+(k+(m+9)))≤32;omega,.seq load (.seq one (.seq two (.seq three emit))),
    di.trans (yi.trans (zi.trans (vi.trans ui))),do'.trans (yo.trans (zo.trans (vo.trans uo))),rec,fun j ex range=>(df j range).trans (quietY j ex)⟩
private theorem buildRoom : NativeParseInfo.leafCmd.room ∧ ∀ mode,(NativeParseInfo.parentCmd mode).room := by
  constructor
  · unfold NativeParseInfo.leafCmd NativeParseInfo.leafFields install outputFields
    dsimp [loadRegisters,emitFields,cell,pointer,Cmd.room,Expr.need]
    repeat' apply And.intro <;> decide
  · intro mode;cases mode <;> unfold NativeParseInfo.parentCmd NativeParseInfo.parentFields install outputFields <;>
      dsimp [extendLeading,extendTrailing,credit,discount,whenEq,loadRegisters,emitFields,cell,pointer,Cmd.room,Expr.need] <;> (repeat' apply And.intro) <;> decide

theorem checked : NativeParseInfoSpec ∧
    (∀ (op : FragmentPass) (name : ParseSymbol→ℕ) (x : ParseSymbol),
      leaf (name x) x.spell.length (flag op x)=encode op name (MeasuredParseEndpoints.info op [x])) ∧
    ∀ (op : FragmentPass) (name : ParseSymbol→ℕ) (a b : List ParseSymbol),
      a≠[] → b≠[] → (∀u∈a++b,∀v∈a++b,name u=name v → u=v) →
      combine (kind op) (encode op name (MeasuredParseEndpoints.info op a)) (encode op name (MeasuredParseEndpoints.info op b))=
        encode op name (MeasuredParseEndpoints.info op (a++b)) := by
  exact ⟨⟨fun _ _ _ _ _ _ _ s => lowerLeaf s,fun mode _ _ _ _ a b s => buildParent mode a b s,buildRoom⟩,leafMeaning,parentMeaning⟩

end ContextCallbacks

open DynApproxIdx.Main NativeContextRead NativeParseInfo NativeNumericFormation SignatureArena RangeTree.RAM
open RangeTree.RAM.Expr (reg)

private structure Frame (q : ℕ) (s d : NatState) : Prop where
  inp : d.input=s.input
  out : d.output=s.output
  atCell : ∀j,j∉scratch → (j<q+10 ∨ q+19 ≤ j) → d.mem j=s.mem j
private theorem Frame.refl {q s} : Frame q s s := ⟨rfl,rfl,fun _ _ _=>rfl⟩
private theorem Frame.trans {q s u d} (a : Frame q s u) (b : Frame q u d) : Frame q s d :=
  ⟨b.inp.trans a.inp,b.out.trans a.out,fun j nr rng=>(b.atCell j nr rng).trans (a.atCell j nr rng)⟩
private theorem Frame.put {q} (s : NatState) {r : ℕ} (allowed : r∈scratch) (v : ℕ) : Frame q s (s.put r v) := by
  refine ⟨rfl,rfl,?_⟩;intro j nj _;have diff : j≠r := fun eq=>nj (eq ▸ allowed)
  simp [NatState.put,Function.update_of_ne diff]
private theorem Frame.heap {q s d} (f : Frame q s d) (j : ℕ) (lo : 128 ≤ j) (hi : j<q) : d.mem j=s.mem j := by
  exact f.atCell _ (by simp [scratch];omega) (Or.inl (by omega))
private theorem Frame.saved {q s d} (f : Frame q s d) (lo : 128 ≤ q) {i : ℕ} (small : i<64) (nr : i∉scratch) : d.mem i=s.mem i :=
  f.atCell i nr (Or.inl (by omega))
private theorem storedFrame {m m' : ℕ→ℕ} {p a} (h : stored m p a)
    (f : ∀i,p+10 ≤ i → i<p+19 → m' i=m i) : stored m' p a := by
  intro i hi;have small : i<9 := by simpa [Summary.words] using hi
  exact (f _ (by omega) (by omega)).trans (h i hi)
private theorem treeFrame {R C q p} {measure : Bin→Summary} {s d : NatState} (t : Bin) (whereAt : treeAt R C q measure s.mem p t) (f : Frame q s d) :
    treeAt R C q measure d.mem p t := by
  induction t generalizing p with
  | tip k id =>
    obtain ⟨pl,ph,cl,ch,record,eqc,small,_⟩:=whereAt
    exact ⟨pl,ph,cl,ch,storedFrame record (fun j lo hi=>f.heap _ (by omega) (by omega)),eqc,small,trivial⟩
  | fork deg a b ia ib =>
    obtain ⟨pl,ph,cl,ch,record,eqc,small,h1,h2⟩:=whereAt
    refine ⟨pl,ph,cl,ch,storedFrame record (fun j lo hi=>f.heap _ (by omega) (by omega)),eqc,small,?_,?_⟩
    · rw [f.heap (p+5) (by omega) (by omega)];exact ia h1
    · rw [f.heap (p+6) (by omega) (by omega)];exact ib h2
private theorem accReg {R q p a j} {s : NatState} (bound : j<64) (v : ℕ) (ok : accumulator R q s.mem p a) : accumulator R q (s.put j v).mem p a := by
  cases a with
  | none => exact ok
  | some x =>
    obtain ⟨lo,hi,row,region⟩:=ok
    refine ⟨lo,hi,storedFrame row ?_,region⟩
    intro i low _;simp [NatState.put,Function.update_of_ne (by omega : i≠j)]
private theorem regHeap {m p a j} (bound : j<64) (lo : 128 ≤ p) (v : ℕ) (row : stored m p a) :
    stored (Function.update m j v) p a := by
  apply storedFrame row;intro i hi _;exact Function.update_of_ne (by omega : i≠j) _ _
private def Value (R : ℕ) (s : NatState) (e : Expr) (x : ℕ) := e.eval s.mem=x ∧ e.small R s.mem
private theorem vr {R} (s : NatState) (r : ℕ) {x : ℕ} (small : r<64) (is : s.mem r=x) (ok : x<R) : Value R s (reg r) x :=
  ⟨is,Or.inl small,is ▸ ok⟩
private theorem lit {R x} (s : NatState) (small : x<R) : Value R s (.lit x) x := ⟨rfl,small⟩
private theorem minus {R s e f x y} (a : Value R s e x) (b : Value R s f y) : Value R s (e-f) (x-y) :=
  ⟨by change e.eval s.mem-f.eval s.mem=x-y;rw [a.1,b.1],a.2,b.2⟩
private theorem va {R C q} (s : NatState) (r p : ℕ) (small : r<64) (cc : s.mem 36=C) (ptr : s.mem r=p)
    (lo : 128 ≤ q) (high : q+19<R) (cap : base C p+19 ≤ q) : Value R s (address r) (base C p) := by
  simp only [base] at cap
  exact ⟨by change s.mem 36+32*s.mem r=C+32*p;rw [cc,ptr],(vr s 36 (by decide) cc (by omega)).2,
    (lit s (by omega : 32<R)).2,(vr s r small ptr (by omega)).2⟩
private theorem vc {R} (s : NatState) (r off p v : ℕ) (sr : r<64) (pr : s.mem r=p)
    (lo : 128 ≤ p) (cap : p+off<R) (val : s.mem (p+off)=v) (small : v<R) : Value R s (cell r off) v := by
  refine ⟨by change s.mem (s.mem r+off)=v;rwa [pr],⟨(vr s r sr pr (by omega)).2,by change off<R;omega⟩,Or.inr ?_,?_⟩
  · change 128 ≤ s.mem r+off;omega
  · change s.mem (s.mem r+off)<R;rw [pr,val];exact small
private theorem setV {R s e v} (r : ℕ) (ok : Value R s e v) : BEval R (.set r e) s 1 (s.put r v) := by
  rw [←ok.1];exact .set ok.2
private theorem countAt {m p a} (storedHere : stored m p a) : m (p+10)=a.count := by
  simpa [Summary.words] using storedHere 0 (by simp [Summary.words])
private theorem sizePos (t : Bin) : 0<size t := by induction t <;> simp_all [size]
private theorem absorbRun (mode : Pass) (rev : Bool) (R q cp : ℕ) (s : NatState) (a : Option Summary) (x : Summary)
    (ql : 128 ≤ q) (qh : q+19<R) (cl : 128 ≤ cp) (ch : cp+19 ≤ q) (cq : s.mem 37=q) (cc : s.mem 41=cp)
    (ac : accumulator R q s.mem (s.mem 40) a) (atx : stored s.mem cp x) (ok : safe mode rev R a x) :
    ∃ (cost : ℕ) (d : NatState),cost ≤ 37 ∧ BEval R (absorb mode rev) s cost d ∧ Frame q s d ∧
      accumulator R q d.mem (d.mem 40) (add mode rev a x) ∧
      ∀j,(j<7 ∨ 15<j) → (j<24 ∨ 26<j) → j≠40 → (j<q+10 ∨ q+19 ≤ j) → d.mem j=s.mem j := by
  cases a with
  | none =>
    change s.mem 40=0 at ac
    let d:=s.put 40 cp
    have read:=vr s 41 (by decide) cc (by omega : cp<R)
    have use : BEval R (absorb mode rev) s 2 d := .no ⟨(lit s (by omega : 0<R)).2,(vr s 40 (by decide) ac (by omega)).2⟩
      (by change s.mem 40 ≤ 0;omega) (setV 40 read)
    refine ⟨2,d,by decide,use,Frame.put s (by decide : 40∈scratch) cp,?_,?_⟩
    · change accumulator R q d.mem (d.mem 40) (some x)
      rw [show d.mem 40=cp by simp [d,NatState.put]]
      exact ⟨cl,by omega,regHeap (by decide : 40<64) cl cp atx,Or.inr ch⟩
    · intro j _ _ hj _;simp [d,NatState.put,Function.update_of_ne hj]
  | some a =>
    obtain ⟨al,ah,ata,region⟩:=ac
    let l:=first rev (s.mem 40) cp
    let r:=first rev cp (s.mem 40)
    let x1:=first rev a x
    let x2:=first rev x a
    have hl : 128 ≤ l ∧ l+19<R ∧ stored s.mem l x1 := by cases rev <;> simp only [l,x1,first,Bool.false_eq_true,if_false,if_true] <;> exact ⟨by omega,by omega,by assumption⟩
    have hr : 128 ≤ r ∧ r+19<R ∧ stored s.mem r x2 := by cases rev <;> simp only [r,x2,first,Bool.false_eq_true,if_false,if_true] <;> exact ⟨by omega,by omega,by assumption⟩
    let s1:=s.put 25 l
    let s2:=s1.put 26 r
    let s3:=s2.put 24 q
    have f1:=Frame.put (q:=q) s (by decide : 25∈scratch) l
    have f2:=Frame.put (q:=q) s1 (by decide : 26∈scratch) r
    have f3:=Frame.put (q:=q) s2 (by decide : 24∈scratch) q
    have u1 : Value R s (reg (first rev 40 41)) l := by
      cases rev
      · exact vr s 40 (by decide) rfl (by omega)
      · exact vr s 41 (by decide) cc (by omega)
    have u2 : Value R s1 (reg (first rev 41 40)) r := by
      cases rev
      · exact vr s1 41 (by decide) (by simp [s1,NatState.put,r,first,cc]) (by change cp<R;omega)
      · exact vr s1 40 (by decide) (by simp [s1,NatState.put,r,first]) (by change s.mem 40<R;omega)
    have u3 := vr s2 37 (by decide) (by simpa [s2,s1,NatState.put] using cq : s2.mem 37=q) (by omega : q<R)
    have keep3 (j : ℕ) (lo : 128 ≤ j) : s3.mem j=s.mem j := by
      simp [s3,s2,s1,NatState.put,Function.update_of_ne (by omega : j≠24),Function.update_of_ne (by omega : j≠25),Function.update_of_ne (by omega : j≠26)]
    obtain ⟨k,v,small,run,inp,out,row,fr⟩:=ContextCallbacks.checked.1.2.1 mode R l r q x1 x2 s3 hl.1 hl.2.1 hr.1 hr.2.1 ql qh ok
      (by simp [s3,s2,s1,NatState.put]) (by simp [s3,s2,NatState.put]) (by simp [s3,NatState.put])
      (storedFrame hl.2.2 (fun j hj _=>keep3 j (by have:=hl.1;omega))) (storedFrame hr.2.2 (fun j hj _=>keep3 j (by have:=hr.1;omega)))
    have vf : Frame q s3 v := ⟨inp,out,fun j nr rng=>fr j (by simp [scratch] at nr;omega) rng⟩
    have vq : v.mem 37=q := (fr 37 (Or.inr (by decide)) (Or.inl (by omega))).trans (by simp [s3,s2,s1,NatState.put,cq])
    let d:=v.put 40 q
    have finish:=setV 40 (vr v 37 (by decide) vq (by omega : q<R))
    have trace := Executes.yes (y:=.set 40 (reg 41)) (a:=0) (b:=reg 40) ⟨(lit s (by omega : 0<R)).2,(vr s 40 (by decide) rfl (by omega : s.mem 40<R)).2⟩
      (by change 0<s.mem 40;omega) (.seq (setV 25 u1) (.seq (setV 26 u2) (.seq (setV 24 u3) (.seq run finish))))
    refine ⟨_,d,by omega,trace,(((f1.trans f2).trans f3).trans vf).trans (Frame.put _ (by decide : 40∈scratch) q),?_,?_⟩
    · change accumulator R q d.mem (d.mem 40) (some (combine mode x1 x2))
      rw [show d.mem 40=q by simp [d,NatState.put]]
      exact ⟨ql,qh,regHeap (by decide : 40<64) ql q row,Or.inl rfl⟩
    · intro j jr jp nj range
      have j24 : j≠24 := by omega
      have j25 : j≠25 := by omega
      have j26 : j≠26 := by omega
      change Function.update v.mem 40 q j=s.mem j
      rw [Function.update_of_ne nj,fr j jr range]
      simp [s3,s2,s1,NatState.put,Function.update_of_ne j24,Function.update_of_ne j25,Function.update_of_ne j26]
private theorem rootAt {R C q m p} {measure : Bin→Summary} (t : Bin) (h : treeAt R C q measure m p t) :
    128 ≤ p ∧ p+7 ≤ q ∧ 128 ≤ base C p ∧ base C p+19 ≤ q ∧ stored m (base C p) (measure t) ∧ (measure t).count=size t ∧ size t<R := by
  cases t <;> exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2.1⟩
private def Answer (mode : Pass) (rev : Bool) (R q k : ℕ) (s : NatState) (a : Option Summary) :=
  ∃ (cost : ℕ) (d : NatState),cost ≤ k ∧ BEval R (program mode rev) s cost d ∧ Frame q s d ∧ d.mem 39=0 ∧ accumulator R q d.mem (d.mem 40) a
private theorem Answer.weaken {mode rev R q k k' s a} (le : k ≤ k') (ok : Answer mode rev R q k s a) : Answer mode rev R q k' s a := by
  obtain ⟨n,d,hn,out⟩:=ok;exact ⟨n,d,hn.trans le,out⟩
private theorem finished {mode rev R q} (s : NatState) (a : Option Summary) (pos : 0<R) (done : s.mem 39=0)
    (ok : accumulator R q s.mem (s.mem 40) a) : Answer mode rev R q 1 s a :=
  ⟨1,s,le_rfl,.stop ⟨(lit s pos).2,(vr s 39 (by decide) done pos).2⟩ (by change s.mem 39 ≤ 0;omega),.refl,done,ok⟩
private theorem full {mode rev R C q p n} {measure : Bin→Summary} (t : Bin) (s : NatState) (a : Option Summary)
    (ql : 128 ≤ q) (cap : q+19<R) (pos : 0<n) (small : n<R) (all : size t ≤ n)
    (cc : s.mem 36=C) (dq : s.mem 37=q) (whereP : s.mem 38=p) (bound : s.mem 39=n)
    (atTree : treeAt R C q measure s.mem p t) (acc : accumulator R q s.mem (s.mem 40) a)
    (ok : safe mode rev R a (measure t)) : Answer mode rev R q 48 s (add mode rev a (measure t)) := by
  obtain ⟨pl,ph,bl,bh,row,rc,ts⟩:=rootAt _ atTree
  let cp:=base C p
  let u:=s.put 41 cp
  have setup:=setV 41 (va s 38 p (by decide) cc whereP ql cap bh)
  have su:=Frame.put (q:=q) s (by decide : 41∈scratch) cp
  have c1 : u.mem 41=cp := by simp [u,NatState.put]
  have ub : u.mem 39=n := by simp [u,NatState.put,bound]
  have uc : u.mem 37=q := by simp [u,NatState.put,dq]
  have rr : stored u.mem cp (measure t) := regHeap (by decide : 41<64) bl _ row
  have value:=vc u 41 10 cp (size t) (by decide) c1 bl (by omega) ((countAt rr).trans rc) ts
  have va39:=vr u 39 (by decide) ub small
  have ac : accumulator R q u.mem (u.mem 40) a := by rw [show u.mem 40=s.mem 40 by simp [u,NatState.put]];exact accReg (by decide : 41<64) _ acc
  obtain ⟨k,v,kh,absorb',uv,av,_⟩:=absorbRun mode rev R q cp u a _ ql cap bl bh uc c1 ac rr ok
  let d:=v.put 39 0
  have vd:=Frame.put (q:=q) v (by decide : 39∈scratch) 0
  have d0 : d.mem 39=0 := by simp [d,NatState.put]
  have ad : accumulator R q d.mem (d.mem 40) (add mode rev a (measure t)) := by
    rw [show d.mem 40=v.mem 40 by simp [d,NatState.put]];exact accReg (by decide : 39<64) _ av
  obtain ⟨z,e,zh,done,de,e0,ea⟩:=finished (mode:=mode) (rev:=rev) d _ (by omega : 0<R) d0 ad
  have go : BEval R (step mode rev) s (1+(1+(k+1))) d :=
    .seq setup (.no ⟨va39.2,value.2⟩ (by rw [va39.1,value.1];exact all) (.seq absorb' (setV 39 (lit v (by omega : 0<R)))))
  exact ⟨_,e,by omega,.more ⟨(lit s (by omega : 0<R)).2,(vr s 39 (by decide) bound small).2⟩
    (by change 0<s.mem 39;omega) go done,((su.trans uv).trans vd).trans de,e0,ea⟩
private def Next (R q : ℕ) (s d : NatState) (p n : ℕ) (a : Option Summary) :=
  Frame q s d ∧ d.mem 38=p ∧ d.mem 39=n ∧ accumulator R q d.mem (d.mem 40) a
private theorem partialRun {mode rev R C q p n fp sp} {measure : Bin→Summary} (t f g : Bin) (s : NatState) (a : Option Summary)
    (ql : 128 ≤ q) (cap : q+19<R) (small : n<R) (part : n<size t)
    (cc : s.mem 36=C) (dq : s.mem 37=q) (whereP : s.mem 38=p) (bound : s.mem 39=n)
    (atTree : treeAt R C q measure s.mem p t) (fTree : treeAt R C q measure s.mem fp f) (sTree : treeAt R C q measure s.mem sp g)
    (fptr : s.mem (p+first rev 5 6)=fp) (sptr : s.mem (p+first rev 6 5)=sp)
    (acc : accumulator R q s.mem (s.mem 40) a) (ok : size f<n → safe mode rev R a (measure f)) :
    ∃ (cost : ℕ) (d : NatState),cost ≤ 47 ∧ BEval R (step mode rev) s cost d ∧
      (if size f<n then Next R q s d sp (n-size f) (add mode rev a (measure f)) else Next R q s d fp n a) := by
  obtain ⟨pl,ph,bl,bh,row,rc,ts⟩:=rootAt _ atTree
  obtain ⟨fl,fh,cl,ch,fr,fc,fs⟩:=rootAt _ fTree
  have sl:=(rootAt _ sTree).1
  have sh:=(rootAt _ sTree).2.1
  have fo : first rev 5 6 ≤ 6 := by cases rev <;> decide
  have so : first rev 6 5 ≤ 6 := by cases rev <;> decide
  let w:=s.put 41 (base C p)
  let y:=w.put 43 fp
  let z:=y.put 41 (base C fp)
  have sw:=Frame.put (q:=q) s (by decide : 41∈scratch) (base C p)
  have wy:=Frame.put (q:=q) w (by decide : 43∈scratch) fp
  have yz:=Frame.put (q:=q) y (by decide : 41∈scratch) (base C fp)
  have sz:=(sw.trans wy).trans yz
  have one:=setV 41 (va s 38 p (by decide) cc whereP ql cap bh)
  have wc : w.mem 41=base C p := by simp [w,NatState.put]
  have wp : w.mem 38=p := by simp [w,NatState.put,whereP]
  have wb : w.mem 39=n := by simp [w,NatState.put,bound]
  have wr : stored w.mem (base C p) (measure t) := regHeap (by decide : 41<64) bl _ row
  have left39:=vr w 39 (by decide) wb small
  have rootCount:=vc w 41 10 _ (size t) (by decide) wc bl (by omega) ((countAt wr).trans rc) ts
  have child:=vc (R:=R) w 38 (first rev 5 6) p fp (by decide) wp pl (by omega) ((sw.heap _ (by omega) (by omega)).trans fptr) (by omega)
  have two:=setV 43 child
  have three:=setV 41 (va (R:=R) y 43 fp (by decide) (by simp [y,w,NatState.put,cc]) (by simp [y,NatState.put]) ql cap ch)
  have z39 : z.mem 39=n := by simp [z,y,w,NatState.put,bound]
  have z38 : z.mem 38=p := by simp [z,y,w,NatState.put,whereP]
  have z43 : z.mem 43=fp := by simp [z,y,NatState.put]
  have z41 : z.mem 41=base C fp := by simp [z,NatState.put]
  have z37 : z.mem 37=q := by simp [z,y,w,NatState.put,dq]
  have z40 : z.mem 40=s.mem 40 := by simp [z,y,w,NatState.put]
  have ar : stored z.mem (base C fp) (measure f) := storedFrame fr (fun j lo hi=>sz.heap _ (by omega) (by omega))
  have ac : accumulator R q z.mem (z.mem 40) a := by
    rw [z40];apply accReg (by decide : 41<64);apply accReg (by decide : 43<64);exact accReg (by decide : 41<64) _ acc
  have childCount:=vc z 41 10 _ (size f) (by decide) z41 cl (by omega) ((countAt ar).trans fc) fs
  have right39:=vr z 39 (by decide) z39 small
  by_cases cut : size f<n
  · obtain ⟨k,v,kh,absorb',zv,av,stable⟩:=absorbRun mode rev R q _ z a _ ql cap cl ch z37 z41 ac ar (ok cut)
    let x:=v.put 39 (n-size f)
    let d:=x.put 38 sp
    have vx:=Frame.put (q:=q) v (by decide : 39∈scratch) (n-size f)
    have xd:=Frame.put (q:=q) x (by decide : 38∈scratch) sp
    have fv : Frame q s v := sz.trans zv
    have v39:=(stable 39 (Or.inr (by decide)) (Or.inr (by decide)) (by decide) (Or.inl (by omega))).trans z39
    have v41:=(stable 41 (Or.inr (by decide)) (Or.inr (by decide)) (by decide) (Or.inl (by omega))).trans z41
    have arV : stored v.mem (base C fp) (measure f) := storedFrame fr (fun j lo hi=>fv.heap _ (by omega) (by omega))
    have sub:=setV 39 (minus (vr v 39 (by decide) v39 small) (vc v 41 10 _ (size f) (by decide) v41 cl (by omega) ((countAt arV).trans fc) fs))
    have xp : x.mem 38=p := by
      change Function.update v.mem 39 (n-size f) 38=p
      rw [Function.update_of_ne (by decide : 38≠39)]
      exact (stable 38 (Or.inr (by decide)) (Or.inr (by decide)) (by decide) (Or.inl (by omega))).trans z38
    have tail:=setV 38 (vc (R:=R) x 38 (first rev 6 5) p sp (by decide) xp pl (by omega) (((fv.trans vx).heap _ (by omega) (by omega)).trans sptr) (by omega))
    have ad : accumulator R q d.mem (d.mem 40) (add mode rev a (measure f)) := by
      rw [show d.mem 40=v.mem 40 by simp [d,x,NatState.put]];apply accReg (by decide : 38<64);exact accReg (by decide : 39<64) _ av
    refine ⟨1+(1+(1+(1+(1+(k+(1+1)))))),d,by omega,.seq one (.yes ⟨left39.2,rootCount.2⟩ (by rw [left39.1,rootCount.1];exact part)
      (.seq two (.seq three (.yes ⟨childCount.2,right39.2⟩ (by rw [childCount.1,right39.1];exact cut) (.seq absorb' (.seq sub tail)))))),?_⟩
    rw [if_pos cut];exact ⟨(fv.trans vx).trans xd,by simp [d,NatState.put],by simp [d,x,NatState.put],ad⟩
  · let d:=z.put 38 fp
    have zd:=Frame.put (q:=q) z (by decide : 38∈scratch) fp
    have assign:=setV 38 (vr z 43 (by decide) z43 (by omega : fp<R))
    refine ⟨6,d,by decide,.seq one (.yes ⟨left39.2,rootCount.2⟩ (by rw [left39.1,rootCount.1];exact part)
      (.seq two (.seq three (.no ⟨childCount.2,right39.2⟩ (by rw [childCount.1,right39.1];omega) assign)))),?_⟩
    rw [if_neg cut]
    refine ⟨sz.trans zd,by simp [d,NatState.put],by simp [d,NatState.put,z39],?_⟩
    rw [show d.mem 40=z.mem 40 by simp [d,NatState.put]];exact accReg (by decide : 38<64) _ ac
private theorem groupsZero (rev : Bool) (measure : Bin→Summary) (t : Bin) : groups rev measure t 0=[] := by cases t <;> simp [groups]
private theorem groupsAll {n} (rev : Bool) (measure : Bin→Summary) (t : Bin) (pos : 0<n) (big : size t ≤ n) :
    groups rev measure t n=[measure t] := by cases t <;> simp [groups,big,Nat.ne_of_gt pos]
private def Reads (mode : Pass) (rev : Bool) (R C q : ℕ) (measure : Bin→Summary) (t : Bin) :=
  ∀ (p n : ℕ) (s : NatState) (a : Option Summary),128 ≤ q → q+19<R → n<R → s.mem 36=C → s.mem 37=q → s.mem 38=p → s.mem 39=n →
    treeAt R C q measure s.mem p t → accumulator R q s.mem (s.mem 40) a → enough mode rev R (groups rev measure t n) a →
    Answer mode rev R q (48*(height t+1)+1) s (result mode rev (groups rev measure t n) a)
private theorem readFork {mode rev R C q p n fp sp} {measure : Bin→Summary} (t f g : Bin) (s : NatState) (a : Option Summary)
    (rf : Reads mode rev R C q measure f) (rg : Reads mode rev R C q measure g)
    (ql : 128 ≤ q) (cap : q+19<R) (pos : 0<n) (small : n<R) (part : n<size t)
    (cc : s.mem 36=C) (dq : s.mem 37=q) (whereP : s.mem 38=p) (bound : s.mem 39=n)
    (atTree : treeAt R C q measure s.mem p t) (fTree : treeAt R C q measure s.mem fp f) (sTree : treeAt R C q measure s.mem sp g)
    (fptr : s.mem (p+first rev 5 6)=fp) (sptr : s.mem (p+first rev 6 5)=sp)
    (hf : height f<height t) (hg : height g<height t)
    (desc : groups rev measure t n=if size f<n then measure f::groups rev measure g (n-size f) else groups rev measure f n)
    (acc : accumulator R q s.mem (s.mem 40) a) (ok : enough mode rev R (groups rev measure t n) a) :
    Answer mode rev R q (48*(height t+1)+1) s (result mode rev (groups rev measure t n) a) := by
  have permit (cut : size f<n) : safe mode rev R a (measure f) := by rw [desc,if_pos cut] at ok;exact ok.1
  obtain ⟨k,d,kh,run,next⟩:=partialRun t f g s a ql cap small part cc dq whereP bound atTree fTree sTree fptr sptr acc permit
  have guard:=vr s 39 (by decide) bound small
  rw [desc] at ok ⊢
  by_cases cut : size f<n
  · rw [if_pos cut] at next ok ⊢
    obtain ⟨frame,dp,dn,ac⟩:=next
    obtain ⟨tk,e,lim,tail,ef,z0,ea⟩:=rg sp (n-size f) d _ ql cap (by omega) ((frame.saved ql (by decide) (by decide : 36∉scratch)).trans cc)
      ((frame.saved ql (by decide) (by decide : 37∉scratch)).trans dq) dp dn (treeFrame _ sTree frame) ac ok.2
    exact ⟨_,e,by omega,.more ⟨(lit s (by omega : 0<R)).2,guard.2⟩ (by rw [guard.1];exact pos) run tail,frame.trans ef,z0,ea⟩
  · rw [if_neg cut] at next ok ⊢
    obtain ⟨frame,dp,dn,ac⟩:=next
    obtain ⟨tk,e,lim,tail,ef,z0,ea⟩:=rf fp n d _ ql cap small ((frame.saved ql (by decide) (by decide : 36∉scratch)).trans cc)
      ((frame.saved ql (by decide) (by decide : 37∉scratch)).trans dq) dp dn (treeFrame _ fTree frame) ac ok
    exact ⟨_,e,by omega,.more ⟨(lit s (by omega : 0<R)).2,guard.2⟩ (by rw [guard.1];exact pos) run tail,frame.trans ef,z0,ea⟩
private theorem readTree (mode : Pass) (rev : Bool) (R C q : ℕ) (measure : Bin→Summary) (t : Bin) : Reads mode rev R C q measure t := by
  intro p n s a ql cap small cc dq whereP bound atTree acc ok
  induction t generalizing p n s a with
  | tip k id =>
    by_cases zero : n=0
    · rw [zero,groupsZero];exact (finished s a (by omega : 0<R) (bound.trans zero) acc).weaken (by omega)
    · have h : size (.tip k id) ≤ n := by change 1 ≤ n;omega
      rw [groupsAll rev measure _ (by omega) h] at ok ⊢
      exact (full _ s a ql cap (by omega) small h cc dq whereP bound atTree acc ok.1).weaken (by omega)
  | fork deg b c ib ic =>
    by_cases zero : n=0
    · rw [zero,groupsZero];exact (finished s a (by omega : 0<R) (bound.trans zero) acc).weaken (by omega)
    by_cases all : size (.fork deg b c) ≤ n
    · rw [groupsAll rev measure _ (by omega) all] at ok ⊢
      exact (full _ s a ql cap (by omega) small all cc dq whereP bound atTree acc ok.1).weaken (by omega)
    have hb : treeAt R C q measure s.mem (s.mem (p+5)) b := atTree.2.2.2.2.2.2.2.1
    have hc : treeAt R C q measure s.mem (s.mem (p+6)) c := atTree.2.2.2.2.2.2.2.2
    have rb : Reads mode rev R C q measure b := fun p n s a _ _ sn cc dq wp bn tree acc ok=>ib p n s a sn cc dq wp bn tree acc ok
    have rc : Reads mode rev R C q measure c := fun p n s a _ _ sn cc dq wp bn tree acc ok=>ic p n s a sn cc dq wp bn tree acc ok
    cases rev with
    | false =>
      apply readFork _ b c s a rb rc ql cap (by omega) small (by omega) cc dq whereP bound atTree hb hc rfl rfl
        (by simp [height];omega) (by simp [height];omega) _ acc ok
      simp only [groups,zero,all,if_false,first,Bool.false_eq_true]
      by_cases cut : size b<n
      · rw [if_neg (by omega : ¬n ≤ size b),if_pos cut]
      · rw [if_pos (by omega : n ≤ size b),if_neg cut]
    | true =>
      apply readFork _ c b s a rc rb ql cap (by omega) small (by omega) cc dq whereP bound atTree hc hb rfl rfl
        (by simp [height];omega) (by simp [height];omega) _ acc ok
      simp only [groups,zero,all,if_false,first,if_true]
      by_cases cut : size c<n
      · rw [if_neg (by omega : ¬n ≤ size c),if_pos cut]
      · rw [if_pos (by omega : n ≤ size c),if_neg cut]

private theorem physical : NativeContextReadSpec := by
  constructor
  · intro mode rev R C q p n measure t s a ql cap small cc dq wp bound tree acc safe
    obtain ⟨cost,d,limit,run,frame,done,result⟩:=readTree mode rev R C q measure t p n s a ql cap small cc dq wp bound tree acc safe
    exact ⟨cost,d,limit,run,frame.inp,frame.out,done,result,frame.atCell⟩
  · intro mode rev
    have parent:=(ContextCallbacks.checked.1.2.2.2 mode)
    cases rev <;> dsimp only [NativeContextRead.program,NativeContextRead.step,absorb,NativeContextRead.address,first,Cmd.room,cell,pointer,Expr.need] <;> (repeat' first | exact parent | apply And.intro) <;> decide
private def orient {α : Type} (rev : Bool) (x : List α) := if rev then x.reverse else x
private theorem invol {α : Type} (rev : Bool) (x : List α) : orient rev (orient rev x)=x := by cases rev <;> simp [orient]
private theorem wordLen (decode : ℕ→ParseSymbol) (t : Bin) : (word decode t).length=size t := by induction t <;> simp_all [word,size]
private theorem orientLen {α : Type} (rev : Bool) (x : List α) : (orient rev x).length=x.length := by cases rev <;> simp [orient]
private theorem orientSlice (rev : Bool) (x : List ParseSymbol) (n : ℕ) : orient rev ((orient rev x).take n)=slice rev x n := by
  cases rev <;> simp [orient,slice,List.reverse_take]
private theorem groupsMap {α β : Type} (rev : Bool) (measure : Bin→α) (f : α→β) (t : Bin) (n : ℕ) :
    groups rev (fun a=>f (measure a)) t n = (groups rev measure t n).map f := by
  induction t generalizing n with
  | tip k id => by_cases h : n=0 <;> simp [groups,h]
  | fork deg a b ia ib => cases rev <;> simp only [groups,first,Bool.false_eq_true,if_false,if_true] <;> split <;> try rfl
                          all_goals split <;> try rfl
                          all_goals split <;> simp [ia,ib]
private theorem groupsNonempty (rev : Bool) (decode : ℕ→ParseSymbol) (t : Bin) (n : ℕ) :
    ∀ x∈groups rev (fun a=>orient rev (word decode a)) t n,x≠[] := by
  have actual (a : Bin) : orient rev (word decode a)≠[] := by intro h;have:=orientLen rev (word decode a);rw [h,wordLen] at this;have:=sizePos a;simp_all
  induction t generalizing n with
  | tip k id => by_cases h : n=0 <;> simp [groups,h,actual]
  | fork deg a b ia ib => cases rev <;> simp only [groups,first,Bool.false_eq_true,if_false,if_true] <;> split <;> try simp
                          all_goals split <;> try simp [actual]
                          all_goals split <;> try simp only [List.mem_cons,forall_eq_or_imp]
                          all_goals first | exact ia _ | exact ib _ | exact ⟨actual _,ia _⟩ | exact ⟨actual _,ib _⟩
private theorem takeFork {α : Type} (x y : List α) (n : ℕ) : (x++y).take n=if n ≤ x.length then x.take n else x++y.take (n-x.length) := by
  rw [List.take_append];split
  · rename_i h;rw [Nat.sub_eq_zero_of_le h,List.take_zero,List.append_nil]
  · rename_i h;rw [List.take_of_length_le (by omega : x.length ≤ n)]
private theorem groupsTake (rev : Bool) (decode : ℕ→ParseSymbol) (t : Bin) (n : ℕ) :
    (groups rev (fun a=>orient rev (word decode a)) t n).flatten=(orient rev (word decode t)).take n := by
  induction t generalizing n with
  | tip k id => cases rev <;> cases n <;> simp [groups,orient,word]
  | fork deg a b ia ib =>
    by_cases zero : n=0
    · rw [zero];cases rev <;> simp [groups]
    by_cases all : size (.fork deg a b) ≤ n
    · rw [List.take_of_length_le (by rw [orientLen,wordLen];exact all)]
      simp only [groups,zero,all,if_false,if_true,List.flatten_cons,List.flatten_nil,List.append_nil]
    cases rev with
    | false =>
      simp only [groups,zero,all,if_false,first,Bool.false_eq_true,orient,word]
      rw [takeFork,wordLen]
      split
      · exact ia _
      · rw [List.flatten_cons];exact congrArg (word decode a ++ ·) (ib _)
    | true =>
      simp only [groups,zero,all,if_false,first,if_true,orient,word,List.reverse_append]
      rw [takeFork,List.length_reverse,wordLen]
      split
      · exact ib _
      · rw [List.flatten_cons];exact congrArg ((word decode b).reverse ++ ·) (ia _)
open MeasuredParseEndpoints (Info info runPrefix)
private theorem parentsLimited (op : FragmentPass) (xs : List ParseSymbol) : (op.apply xs).length ≤ xs.length := by
  cases op with
  | runs =>
    change (runLevel xs).length ≤ xs.length
    simp only [runLevel,List.length_map]
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [parseRuns];cases h : parseRuns xs with
      | nil => simp
      | cons a rest => obtain ⟨y,k⟩:=a;rw [h] at ih;by_cases eq : x=y <;> simp [eq] at * <;> omega
  | half L =>
    change (halfLevel L xs).length ≤ xs.length
    induction xs using halfLevel.induct L with
    | case1 => rfl
    | case2 _ => rfl
    | case3 x y xs hit ih => rw [halfLevel,if_pos hit];simp only [List.length_cons];omega
    | case4 x y xs miss ih => rw [halfLevel,if_neg miss];simp only [List.length_cons] at *;omega
private theorem prefixLimited (xs : List ParseSymbol) : runPrefix xs ≤ xs.length := (List.takeWhile_sublist _).length_le
private theorem rawReverse (xs : List ParseSymbol) : (fragmentSpelling xs.reverse).length=(fragmentSpelling xs).length := by
  simp [fragmentSpelling,List.length_flatMap]
private theorem cropBudget {R name xs ys} (budget : Budget R name xs) (sub : ys.Sublist xs) : Budget R name ys :=
  ⟨lt_of_le_of_lt sub.length_le budget.count,lt_of_le_of_lt (sub.flatMap ParseSymbol.spell).length_le budget.raw,
    fun _ h=>budget.names _ (sub.subset h),fun _ h _ j=>budget.faithful _ (sub.subset h) _ (sub.subset j)⟩
private theorem flipBudget {R name xs} (rev : Bool) (budget : Budget R name xs) : Budget R name (orient rev xs) := by
  cases rev with
  | false=>exact budget
  | true=>
    change Budget R name xs.reverse
    exact ⟨by simpa using budget.count,by simpa only [rawReverse] using budget.raw,fun _ h=>budget.names _ (by simpa using h),
      fun _ h _ j=>budget.faithful _ (by simpa using h) _ (by simpa using j)⟩
private theorem leftBudget {R name xs ys} (budget : Budget R name (xs++ys)) : Budget R name xs := cropBudget budget (List.sublist_append_left _ _)
private theorem rightBudget {R name xs ys} (budget : Budget R name (xs++ys)) : Budget R name ys := cropBudget budget (List.sublist_append_right _ _)
private theorem boundEnc {R : ℕ} (op : FragmentPass) (name : ParseSymbol→ℕ) (xs : List ParseSymbol) (big : 1<R) (budget : Budget R name xs) : Bounds R (numeric op name xs) := by
  have named (o : Option ParseSymbol) (mem : ∀u∈o,u∈xs) : ((o.map (fun x=>name x+1)).getD 0)<R := by
    cases o with
    | none=>change 0<R;omega
    | some a=>exact budget.names a (mem a rfl)
  have bit (o : Option ParseSymbol) : (o.map (flag op)).getD 0<R := by
    cases o with
    | none=>change 0<R;omega
    | some a=>cases op with
      | runs=>change 0<R;omega
      | half L=>change (if a∈L then 1 else 0)<R;split <;> omega
  have n:=budget.count
  have raw:=budget.raw
  have p:=parentsLimited op xs
  have lead:=prefixLimited xs
  have trail:=prefixLimited xs.reverse
  rw [List.length_reverse] at trail
  have f:=named xs.head? (fun _ h=>List.mem_of_mem_head? h)
  have l:=named xs.getLast? (fun _ h=>List.mem_of_mem_getLast? h)
  intro j hj
  simp only [numeric,NativeParseInfo.encode,info,Summary.words,List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | assumption | exact bit _ | omega
private theorem joinedFits {R : ℕ} (op : FragmentPass) (name : ParseSymbol→ℕ) (x y : List ParseSymbol)
    (big : 1<R) (budget : Budget R name (x++y)) : fits R (numeric op name x) (numeric op name y) := by
  have nums:=budget.count
  have raw:=budget.raw
  rw [List.length_append] at nums
  simp only [fragmentSpelling,List.flatMap_append,List.length_append] at raw
  have pa:=parentsLimited op x
  have pb:=parentsLimited op y
  have la:=prefixLimited y
  have lb:=prefixLimited x.reverse
  rw [List.length_reverse] at lb
  exact ⟨boundEnc op name x big (leftBudget budget),boundEnc op name y big (rightBudget budget),nums,raw,by change (op.apply x).length+(op.apply y).length<R;omega,
    by change x.length+runPrefix y<R;omega,by change y.length+runPrefix x.reverse<R;omega⟩
private theorem oneMeaning {R : ℕ} (op : FragmentPass) (rev : Bool) (name : ParseSymbol→ℕ) (prev x : List ParseSymbol)
    (big : 1<R) (live : x≠[]) (budget : Budget R name (prev++x)) :
    let a:=optionalSummary op name (orient rev prev)
    let b:=numeric op name (orient rev x)
    safe (kind op) rev R a b ∧ add (kind op) rev a b=optionalSummary op name (orient rev (prev++x)) := by
  by_cases empty : prev=[]
  · subst prev;cases rev <;> simp [orient,optionalSummary,live,safe,add]
  cases rev with
  | false=>
    simp only [orient,Bool.false_eq_true,if_false,optionalSummary,empty,live,List.append_eq_nil_iff,and_self,safe,add,first,Option.some.injEq]
    exact ⟨joinedFits op name prev x big budget,ContextCallbacks.checked.2.2 op name prev x empty live budget.faithful⟩
  | true=>
    have b : Budget R name (x.reverse++prev.reverse) := by simpa [orient] using flipBudget true budget
    simp only [orient,if_true,List.reverse_append,optionalSummary,List.reverse_eq_nil_iff,empty,live,List.append_eq_nil_iff,
      and_self,if_false,safe,add,first,Option.some.injEq]
    exact ⟨joinedFits op name _ _ big b,ContextCallbacks.checked.2.2 op name _ _ (by simpa using live) (by simpa using empty) b.faithful⟩
private theorem foldMeaning {R} (op : FragmentPass) (rev : Bool) (name : ParseSymbol→ℕ) (blocks : List (List ParseSymbol))
    (prev : List ParseSymbol) (big : 1<R) (budget : Budget R name (prev++blocks.flatten)) (all : ∀x∈blocks,x≠[]) :
    let values:=blocks.map fun xs=>numeric op name (orient rev xs)
    let a:=optionalSummary op name (orient rev prev)
    enough (kind op) rev R values a ∧ result (kind op) rev values a=optionalSummary op name (orient rev (prev++blocks.flatten)) := by
  induction blocks generalizing prev with
  | nil=>simp [enough,result]
  | cons x xs ih=>
    have b : Budget R name ((prev++x)++xs.flatten) := by simpa only [List.flatten_cons,List.append_assoc] using budget
    obtain ⟨localOK,eq⟩:=oneMeaning op rev name prev x big (all _ (by simp)) (leftBudget b)
    obtain ⟨tailOK,tailEq⟩:=ih (prev++x) b (fun y hy=>all _ (by simp [hy]))
    dsimp only
    simp only [List.map_cons,List.flatten_cons,enough,result,List.foldl_cons]
    rw [eq]
    exact ⟨⟨localOK,tailOK⟩,by simpa only [List.append_assoc,result] using tailEq⟩
private theorem semantic (machine : NativeContextReadSpec) : SemanticContextReadSpec := by
  intro op rev R C q p n decode name t s ql cap small cc dq wp bound init atTree budget
  let blocks:=groups rev (fun tr=>orient rev (word decode tr)) t n
  have mapped : groups rev (fun tr=>numeric op name (word decode tr)) t n=blocks.map (fun x=>numeric op name (orient rev x)) := by
    simpa only [invol,blocks] using groupsMap rev (fun tr=>orient rev (word decode tr)) (fun x=>numeric op name (orient rev x)) t n
  have take : blocks.flatten=(orient rev (word decode t)).take n := groupsTake _ _ _ _
  have within : Budget R name ([]++blocks.flatten) := by rw [List.nil_append,take];exact cropBudget (flipBudget rev budget) (List.take_sublist _ _)
  obtain ⟨safe,eq⟩:=foldMeaning op rev name blocks [] (by omega : 1<R) within (groupsNonempty _ _ _ _)
  have empty : optionalSummary op name (orient rev [])=none := by cases rev <;> simp [optionalSummary,orient]
  rw [empty,←mapped] at safe eq
  rw [List.nil_append,take,orientSlice] at eq
  obtain ⟨k,d,kh,run,inp,out,z,acc,frame⟩:=machine.1 (kind op) rev R C q p n _ t s none ql cap small cc dq wp bound atTree init safe
  rw [eq] at acc
  exact ⟨k,d,kh,run,inp,out,z,acc,frame⟩

theorem solution : NativeContextReadSpec ∧ SemanticContextReadSpec := by
  exact ⟨physical,semantic physical⟩
