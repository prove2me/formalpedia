-- Prove2me | solution 1 for DynApproxIdx.Main.measured_sequence_relabelling
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T20:31:48.135612+00:00
-- url     : https://prove2.me/submissions/1c2d207f-7122-4379-8ddc-b9b151ae6eb5

import Definitions.hex_60.hex_5c.Def_DynApproxIdx_Main_MeasuredSequenceRelabelling

open DynApproxIdx.Main.MeasuredSequence DynApproxIdx.Main.MeasuredSequenceRelabelling
variable {α β γ δ : Type} (o : Ops α β) (p : Ops γ δ) (f : α→γ)

private theorem depth (t : Tree α β) : (tree p f t).height=t.height := by cases t <;> rfl
private theorem count (t : Tree α β) : (tree p f t).count=t.count := by cases t <;> rfl
private theorem leaves (t : Tree α β) : (tree p f t).contents=t.contents.map f := by
  induction t with
  | leaf => rfl
  | two h n m a b ia ib => simp only [tree,Tree.contents,ia,ib,List.map_append]
  | three h n m a b c ia ib ic => simp only [tree,Tree.contents,ia,ib,ic,List.map_append]
private theorem binary (a b : Tree α β) : tree p f (pair o a b)=pair p (tree p f a) (tree p f b) := by
  simp only [pair,tree,depth,count]
private theorem ternary (a b c : Tree α β) : tree p f (triple o a b c)=triple p (tree p f a) (tree p f b) (tree p f c) := by
  simp only [triple,tree,depth,count]
private theorem good {h t} (ok : Good o h t) : Good p h (tree p f t) := by
  induction ok with
  | leaf => exact Good.leaf _
  | two _ _ ia ib => rw [binary];exact Good.two ia ib
  | three _ _ _ ia ib ic => rw [ternary];exact Good.three ia ib ic
private theorem oriented2 (r : Bool) (a b : Tree α β) : tree p f (pairAt o r a b)=pairAt p r (tree p f a) (tree p f b) := by
  cases r <;> simp only [pairAt,Bool.false_eq_true,ite_false,ite_true,binary]
private theorem oriented3 (r : Bool) (a b c : Tree α β) : tree p f (tripleAt o r a b c)=tripleAt p r (tree p f a) (tree p f b) (tree p f c) := by
  cases r <;> simp only [tripleAt,Bool.false_eq_true,ite_false,ite_true,ternary]
private theorem spineMap (r : Bool) (k : ℕ) (a b : Tree α β) :
    many p f (spine o r k a b)=spine p r k (tree p f a) (tree p f b) := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    cases a with
    | leaf => rfl
    | two h n m x y =>
      cases r
      · simp only [spine,tree,Bool.false_eq_true,ite_false]
        rw [←ih y];cases spine o false k y b <;> simp only [many,oriented2,oriented3]
      · simp only [spine,tree,ite_true]
        rw [←ih x];cases spine o true k x b <;> simp only [many,oriented2,oriented3]
    | three h n m x y z =>
      cases r
      · simp only [spine,tree,Bool.false_eq_true,ite_false]
        rw [←ih z];cases spine o false k z b <;> simp only [many,oriented2,oriented3]
      · simp only [spine,tree,ite_true]
        rw [←ih x];cases spine o true k x b <;> simp only [many,oriented2,oriented3]
private theorem finishMap (r : Bool) (t : Pack α β) : tree p f (finish o r t)=finish p r (many p f t) := by
  cases t with | one => rfl | two => exact oriented2 o p f r _ _
private theorem joinMap (a b : Tree α β) : tree p f (join o a b)=join p (tree p f a) (tree p f b) := by
  unfold join;rw [depth,depth];split <;> rw [finishMap,spineMap]
private theorem catMap (a b : Seq α β) : seq p f (cat o a b)=cat p (seq p f a) (seq p f b) := by
  cases a <;> cases b <;> simp [cat,seq,joinMap]
private theorem someMap (a : Tree α β) : seq p f (some a)=some (tree p f a) := rfl
private theorem splitMap (a : Tree α β) (n : ℕ) : both p f (split o a n)=split p (tree p f a) n := by
  induction a generalizing n with
  | leaf x m => by_cases h : n=0 <;> simp [split,tree,tip,h,both,seq]
  | two h size m a b ia ib =>
    simp only [tree,split,count];by_cases test : n≤a.count
    · simp only [if_pos test,←ia,both,catMap];rfl
    · simp only [if_neg test,←ib,both,catMap];rfl
  | three h size m a b c ia ib ic =>
    simp only [tree,split,count];by_cases left : n≤a.count
    · simp only [if_pos left,←ia,both,catMap,someMap,binary]
    · simp only [if_neg left];by_cases mid : n≤a.count+b.count
      · simp only [if_pos mid,←ib,both,catMap];rfl
      · simp only [if_neg mid,←ic,both,catMap,someMap,binary]
private theorem divideMap (s : Seq α β) (n : ℕ) : both p f (divide o s n)=divide p (seq p f s) n := by
  cases s with | none => rfl | some a => exact splitMap o p f a n
private theorem spliceMap (a b : Seq α β) (i n : ℕ) : seq p f (splice o a i n b)=splice p (seq p f a) i n (seq p f b) := by
  simp only [splice,←divideMap o p f,both,catMap]
private theorem joinCharge (a b : Seq α β) : joinCost (seq p f a) (seq p f b)=joinCost a b := by
  cases a <;> cases b <;> simp [seq,joinCost,depth]
private theorem splitCharge (a : Tree α β) (n : ℕ) : splitCost p (tree p f a) n=splitCost o a n := by
  induction a generalizing n with
  | leaf => rfl
  | two h size m a b ia ib =>
    simp only [tree,splitCost,count];by_cases test : n≤a.count
    · simp only [if_pos test,ia,←splitMap o p f,both]
      exact congrArg (_+·) (joinCharge p f (split o a n).2 (some b))
    · simp only [if_neg test,ib,←splitMap o p f,both]
      exact congrArg (_+·) (joinCharge p f (some a) (split o b (n-a.count)).1)
  | three h size m a b c ia ib ic =>
    simp only [tree,splitCost,count];by_cases left : n≤a.count
    · simp only [if_pos left,ia,←splitMap o p f,both,←binary o p f]
      exact congrArg (_+·) (joinCharge p f (split o a n).2 (some (pair o b c)))
    · simp only [if_neg left];by_cases mid : n≤a.count+b.count
      · simp only [if_pos mid,ib,←splitMap o p f,both]
        have l:=joinCharge p f (some a) (split o b (n-a.count)).1
        have r:=joinCharge p f (split o b (n-a.count)).2 (some c)
        change _+joinCost (seq p f (some a)) _+joinCost _ (seq p f (some c))=_
        rw [l,r]
      · simp only [if_neg mid,ic,←splitMap o p f,both,←binary o p f]
        exact congrArg (_+·) (joinCharge p f (some (pair o a b)) (split o c (n-a.count-b.count)).1)
private theorem sameNames (a : Tree α β) (g : α→γ) (eq : ∀x∈a.contents, f x=g x) : tree p f a=tree p g a := by
  induction a with
  | leaf x m => simp [tree,eq x (by simp [Tree.contents])]
  | two h n m a b ia ib =>
    change ∀x∈a.contents++b.contents,_ at eq
    simp only [tree,ia (fun x hx=>eq x (List.mem_append_left _ hx)),ib (fun x hx=>eq x (List.mem_append_right _ hx))]
  | three h n m a b c ia ib ic =>
    change ∀x∈(a.contents++b.contents)++c.contents,_ at eq
    simp only [tree,ia (fun x hx=>eq x (List.mem_append_left _ (List.mem_append_left _ hx))),
      ib (fun x hx=>eq x (List.mem_append_left _ (List.mem_append_right _ hx))),ic (fun x hx=>eq x (List.mem_append_right _ hx))]

theorem solution {α β γ δ : Type} (o : Ops α β) (p : Ops γ δ) (f : α→γ) :
    (∀ (a : Tree α β), (tree p f a).height=a.height ∧ (tree p f a).count=a.count ∧ (tree p f a).contents=a.contents.map f) ∧
    (∀ {h a}, Good o h a → Good p h (tree p f a)) ∧
    (∀ a b, tree p f (join o a b)=join p (tree p f a) (tree p f b)) ∧
    (∀ s n, both p f (divide o s n)=divide p (seq p f s) n) ∧
    (∀ a b i n, seq p f (splice o a i n b)=splice p (seq p f a) i n (seq p f b)) ∧
    (∀ a b : Seq α β,joinCost (seq p f a) (seq p f b)=joinCost a b) ∧
    (∀ a n,splitCost p (tree p f a) n=splitCost o a n) ∧
    ∀ (a : Tree α β) (g : α→γ), (∀x∈a.contents,f x=g x) → tree p f a=tree p g a := by
  exact ⟨fun a=>⟨depth p f a,count p f a,leaves p f a⟩,good o p f,joinMap o p f,divideMap o p f,spliceMap o p f,joinCharge p f,splitCharge o p f,sameNames p f⟩
