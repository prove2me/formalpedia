-- Prove2me | solution 1 for DynApproxIdx.Main.claim_7_9
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T13:49:48.073624+00:00
-- url     : https://prove2.me/submissions/c737d61f-c1da-4d64-8f90-3bcc235b6766

import Mathlib
import Definitions.hex_ea.hex_a6.Def_PMEdits_Main_Strings
import Definitions.hex_44.hex_f9.Def_DynApproxIdx_Main_Periodic

open DynApproxIdx.Main PMEdits.Main

/-- A column records the actual symbols consumed by an alignment step. -/
private inductive EditCol where
  | del (x : ℕ)
  | ins (y : ℕ)
  | both (x y : ℕ)
  deriving DecidableEq

private abbrev Cols := List EditCol
private def firstLetters : EditCol → List ℕ
  | .del x | .both x _ => [x]
  | .ins _ => []
private def secondLetters : EditCol → List ℕ
  | .ins y | .both _ y => [y]
  | .del _ => []
private def matched : EditCol → Bool
  | .both x y => decide (x=y)
  | _ => false
private abbrev firstWord (l : Cols) := l.flatMap firstLetters
private abbrev secondWord (l : Cols) := l.flatMap secondLetters
private abbrev matchCount (l : Cols) := (l.filter matched).length
private abbrev edits (l : Cols) := (l.filter (fun c => !matched c)).length
private abbrev sameLetter (x : ℕ) := EditCol.both x x

private theorem score_snoc (a b : Cols) : edits (a++b) = edits a + edits b := by simp [edits]
private def reads (f : ℤ → ℕ) (u : ℤ) : List ℕ → Prop
  | [] => True
  | x::xs => f u=x ∧ reads f (u+1) xs

private theorem reads_spec (f : ℤ → ℕ) (u : ℤ) (xs : List ℕ) :
    reads f u xs ↔ ∀ i : ℕ, ∀ h : i<xs.length, f (u+i)=xs[i] := by
  induction xs generalizing u with
  | nil => simp [reads]
  | cons x xs ih =>
    rw [reads,ih]
    constructor
    · rintro ⟨h,hs⟩ i hi
      cases i with
      | zero => simpa using h
      | succ i => simpa [add_assoc,add_comm,add_left_comm] using hs i (by simpa using hi)
    · intro H
      refine ⟨by simpa using (show f (u+((0:ℕ):ℤ))=x from H 0 (by simp)),?_⟩
      intro i hi
      simpa [add_assoc,add_comm,add_left_comm] using (show f (u+((i+1:ℕ):ℤ))=xs[i] from H (i+1) (by simpa using hi))

private theorem reads_chars (s : List ℕ) : reads (chars s) 0 s := by
  apply (reads_spec ..).mpr
  intro i hi
  simp [chars, List.getD_eq_getElem?_getD,hi]

private theorem word_unique (f : ℤ → ℕ) (x y : List ℕ) (h : x.length=y.length)
    (hx : reads f 0 x) (hy : reads f 0 y) : x=y := by
  apply List.ext_getElem h
  intro i h1 h2
  exact ((reads_spec ..).mp hx i h1).symm.trans ((reads_spec ..).mp hy i h2)

private theorem prepend_step (f g : ℤ → ℕ) (a b z : ℤ × ℤ) (A : List (ℤ × ℤ))
    (h : IsAlignment b.1 z.1 b.2 z.2 A) (hs : IsStep a b) :
    IsAlignment a.1 z.1 a.2 z.2 (a::A) ∧
      alnCost f g (a::A) = stepCost f g a b + alnCost f g A := by
  obtain ⟨hh,ht,hc⟩ := h
  cases A with
  | nil => simp at hh
  | cons c cs =>
    have he : c=b := by simpa using hh
    subst c
    exact ⟨⟨rfl,by simpa using ht,List.isChain_cons_cons.mpr ⟨hs,hc⟩⟩,rfl⟩

private theorem from_columns (f g : ℤ → ℕ) (l : Cols) (u v : ℤ)
    (hu : reads f u (firstWord l)) (hv : reads g v (secondWord l)) :
    ∃ A, IsAlignment u (u+(firstWord l).length) v (v+(secondWord l).length) A ∧ alnCost f g A = edits l := by
  induction l generalizing u v with
  | nil => exact ⟨[(u,v)],by simp [IsAlignment],rfl⟩
  | cons c l ih =>
    cases c with
    | del x =>
      obtain ⟨A,hA,hc⟩ := ih (u+1) v hu.2 hv
      have hh := prepend_step f g (u,v) (u+1,v) (u+1+(firstWord l).length,v+(secondWord l).length) A hA (Or.inl rfl)
      refine ⟨(u,v)::A,?_,?_⟩
      · simpa [firstWord,secondWord,firstLetters,secondLetters,add_assoc,add_comm,add_left_comm] using hh.1
      · rw [hh.2,hc]; simp [stepCost,matched,edits,Nat.add_comm]
    | ins y =>
      obtain ⟨A,hA,hc⟩ := ih u (v+1) hu hv.2
      have hh := prepend_step f g (u,v) (u,v+1) (u+(firstWord l).length,v+1+(secondWord l).length) A hA (Or.inr (Or.inl rfl))
      refine ⟨(u,v)::A,?_,?_⟩
      · simpa [firstWord,secondWord,firstLetters,secondLetters,add_assoc,add_comm,add_left_comm] using hh.1
      · rw [hh.2,hc]; simp [stepCost,matched,edits,Nat.add_comm]
    | both x y =>
      obtain ⟨A,hA,hc⟩ := ih (u+1) (v+1) hu.2 hv.2
      have hh := prepend_step f g (u,v) (u+1,v+1)
        (u+1+(firstWord l).length,v+1+(secondWord l).length) A hA (Or.inr (Or.inr rfl))
      refine ⟨(u,v)::A,?_,?_⟩
      · simpa [firstWord,secondWord,firstLetters,secondLetters,add_assoc,add_comm,add_left_comm] using hh.1
      · rw [hh.2,hc]; by_cases h : x=y <;> simp [stepCost,hu.1,hv.1,matched,edits,h,Nat.add_comm]

private theorem to_columns (f g : ℤ → ℕ) (a : ℤ × ℤ) (as : List (ℤ × ℤ)) (z : ℤ × ℤ)
    (last : (a::as).getLast? = some z) (hc : (a::as).IsChain IsStep) :
    ∃ l : Cols, reads f a.1 (firstWord l) ∧ reads g a.2 (secondWord l) ∧
      a.1+(firstWord l).length=z.1 ∧ a.2+(secondWord l).length=z.2 ∧
      edits l = alnCost f g (a::as) := by
  induction as generalizing a with
  | nil =>
    have he : a=z := by simpa using last
    subst z
    exact ⟨[],trivial,trivial,by simp [firstWord],by simp [secondWord],rfl⟩
  | cons b bs ih =>
    obtain ⟨hs,hc⟩ := List.isChain_cons_cons.mp hc
    obtain ⟨l,hf,hg,hl,hr,hcost⟩ := ih b (by simpa using last) hc
    have Hcost : alnCost f g (a::b::bs) = stepCost f g a b + alnCost f g (b::bs) := rfl
    rcases hs with rfl | rfl | rfl
    · refine ⟨.del (f a.1)::l,⟨rfl,hf⟩,hg,?_,hr,?_⟩
      · simpa [firstWord,firstLetters,add_assoc,add_comm,add_left_comm] using hl
      · rw [Hcost,←hcost]; simp [edits,matched,stepCost,Nat.add_comm]
    · refine ⟨.ins (g a.2)::l,hf,⟨rfl,hg⟩,hl,?_,?_⟩
      · simpa [secondWord,secondLetters,add_assoc,add_comm,add_left_comm] using hr
      · rw [Hcost,←hcost]; simp [edits,matched,stepCost,Nat.add_comm]
    · refine ⟨.both (f a.1) (g a.2)::l,⟨rfl,hf⟩,⟨rfl,hg⟩,?_,?_,?_⟩
      · simpa [firstWord,firstLetters,add_assoc,add_comm,add_left_comm] using hl
      · simpa [secondWord,secondLetters,add_assoc,add_comm,add_left_comm] using hr
      · rw [Hcost,←hcost]; by_cases h : f a.1=g a.2 <;> simp [edits,matched,stepCost,h,Nat.add_comm]

private theorem col_path (l : Cols) :
    ∃ A, IsAlignment 0 (firstWord l).length 0 (secondWord l).length A ∧
      alnCost (chars (firstWord l)) (chars (secondWord l)) A = edits l := by
  simpa using from_columns _ _ l 0 0 (reads_chars _) (reads_chars _)

private theorem ed_le_cols (l : Cols) : ed (firstWord l) (secondWord l) ≤ edits l :=
  Nat.sInf_le (col_path l)

private theorem optimal_cols (P X : List ℕ) :
    ∃ l : Cols, firstWord l = P ∧ secondWord l = X ∧ edits l = ed P X := by
  let d : Cols := (P.map EditCol.del) ++ X.map EditCol.ins
  have hd : firstWord d = P ∧ secondWord d = X := by
    constructor <;> simp [d,firstWord,secondWord,List.flatMap_map,firstLetters,secondLetters]
  have hnon : Set.Nonempty {c | ∃ A, IsAlignment 0 P.length 0 X.length A ∧ alnCost (chars P) (chars X) A = c} :=
    ⟨edits d,by change ∃ A, IsAlignment 0 P.length 0 X.length A ∧ _; simpa only [hd.1,hd.2] using col_path d⟩
  obtain ⟨A,h,hcost⟩ := Nat.sInf_mem hnon
  obtain ⟨hh,hl,hch⟩ := h
  cases A with
  | nil => simp at hh
  | cons a as =>
    have he : a=(0,0) := by simpa using hh
    subst a
    obtain ⟨l,hf,hg,hp,hx,hc⟩ := to_columns (chars P) (chars X) (0,0) as (P.length,X.length) hl hch
    have hpl : (firstWord l).length=P.length := by change (0:ℤ)+↑(firstWord l).length=↑P.length at hp; omega
    have hxl : (secondWord l).length=X.length := by change (0:ℤ)+↑(secondWord l).length=↑X.length at hx; omega
    exact ⟨l,word_unique _ _ _ hpl hf (reads_chars P),word_unique _ _ _ hxl hg (reads_chars X),hc.trans hcost⟩

/-- Replacing both subpaths by optimal ones gives the reverse inequality. -/
private theorem split_optimal (a b : Cols) (hmin : edits (a++b)=ed (firstWord (a++b)) (secondWord (a++b))) :
    ed (firstWord a) (secondWord a) + ed (firstWord b) (secondWord b) = edits (a++b) := by
  apply le_antisymm
  · rw [score_snoc]; exact Nat.add_le_add (ed_le_cols a) (ed_le_cols b)
  · obtain ⟨a',hpa,hxa,ha⟩ := optimal_cols (firstWord a) (secondWord a)
    obtain ⟨b',hpb,hxb,hb⟩ := optimal_cols (firstWord b) (secondWord b)
    have H := ed_le_cols (a'++b')
    simp only [List.flatMap_append,score_snoc,hpa,hpb,hxa,hxb,ha,hb] at H
    simpa only [hmin,List.flatMap_append] using H

private theorem left_app (a b : Cols) : firstWord (a++b)=firstWord a++firstWord b := List.flatMap_append
private theorem right_app (a b : Cols) : secondWord (a++b)=secondWord a++secondWord b := List.flatMap_append
private theorem same_info (w : List ℕ) :
    firstWord (w.map sameLetter)=w ∧ secondWord (w.map sameLetter)=w ∧
    edits (w.map sameLetter)=0 ∧ matchCount (w.map sameLetter)=w.length := by
  induction w with
  | nil => decide
  | cons x w ih =>
    obtain ⟨hl,hr,he,hm⟩ := ih
    simpa [firstWord,secondWord,firstLetters,secondLetters,edits,matchCount,matched] using
      (show firstWord (List.map sameLetter w)=w ∧ secondWord (List.map sameLetter w)=w ∧
          edits (List.map sameLetter w)=0 ∧ matchCount (List.map sameLetter w)=w.length from ⟨hl,hr,he,hm⟩)

private theorem cut_columns (cs : Cols) (n : ℕ) (hn : n≤(firstWord cs).length) :
    ∃ a b : Cols, cs=a++b ∧ (firstWord a).length=n := by
  induction cs generalizing n with
  | nil =>
    have : n=0 := by simpa [firstWord] using hn
    exact ⟨[],[],rfl,this.symm⟩
  | cons c cs ih =>
    cases n with
    | zero => exact ⟨[],c::cs,rfl,rfl⟩
    | succ n =>
      cases c with
      | ins x =>
        obtain ⟨a,b,he,ha⟩ := ih (n+1) hn
        exact ⟨.ins x::a,b,by simp [he],ha⟩
      | del x =>
        obtain ⟨a,b,he,ha⟩ := ih n (by simpa [firstWord,firstLetters] using hn)
        exact ⟨.del x::a,b,by simp [he],by change (x::firstWord a).length=n+1; simp only [List.length_cons,ha]⟩
      | both x y =>
        obtain ⟨a,b,he,ha⟩ := ih n (by simpa [firstWord,firstLetters] using hn)
        exact ⟨.both x y::a,b,by simp [he],by change (x::firstWord a).length=n+1; simp only [List.length_cons,ha]⟩

private theorem cut_word (cs : Cols) (x y : List ℕ) (H : firstWord cs = x++y) :
    ∃ a b : Cols, cs = a++b ∧ firstWord a = x ∧ firstWord b = y := by
  obtain ⟨a,b,he,ha⟩ := cut_columns cs x.length (by rw [H,List.length_append]; omega)
  rw [he,left_app] at H
  refine ⟨a,b,he,?_,?_⟩
  · have hh := congrArg (List.take x.length) H
    simpa only [←ha,List.take_left] using (show (firstWord a++firstWord b).take x.length=x from hh.trans List.take_left)
  · have hh := congrArg (List.drop x.length) H
    simpa only [←ha,List.drop_left] using (show (firstWord a++firstWord b).drop x.length=y from hh.trans List.drop_left)

private theorem pure_word (cs : Cols) (H : edits cs=0) : secondWord cs=firstWord cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    cases c with
    | ins x | del x => simp [edits,matched] at H
    | both x y =>
      by_cases he : x=y
      · subst y
        have hh : edits cs=0 := by simpa [edits,matched] using H
        change x :: secondWord cs=x :: firstWord cs
        rw [ih hh]
      · simp [edits,matched,he] at H

private theorem next_power (Q : List ℕ) (n : ℕ) : qpow Q (n+1)=Q++qpow Q n := by
  simp [qpow,List.replicate_succ]

/-- At most one of the specified disjoint copies can be charged to each edit column. -/
private theorem clean_copy (n : ℕ) (cs : Cols) (Q W : List ℕ)
    (H : firstWord cs=qpow Q n ++ W) (hn : edits cs < n) :
    ∃ (t : ℕ) (a s b : Cols), t<n ∧ cs=a++s++b ∧
      firstWord a=qpow Q t ∧ firstWord s=Q ∧ edits s=0 ∧ firstWord b=qpow Q (n-1-t)++W := by
  induction n generalizing cs with
  | zero => omega
  | succ n ih =>
    rw [next_power,List.append_assoc] at H
    obtain ⟨p,r,he,hp,hr⟩ := cut_word cs Q _ H
    by_cases hc : edits p=0
    · exact ⟨0,[],p,r,by omega,by simpa using he,rfl,hp,hc,by simpa using hr⟩
    · have hcr : edits cs=edits p+edits r := by rw [he,score_snoc]
      obtain ⟨t,a,s,b,ht,hr',ha,hs,hsc,hb⟩ := ih r hr (by omega)
      refine ⟨t+1,p++a,s,b,by omega,by rw [he,hr']; simp [List.append_assoc],?_,hs,hsc,?_⟩
      · rw [left_app,hp,ha,next_power]
      · have : n-1-t = (n+1)-1-(t+1) := by omega
        rwa [←this]

private theorem optimal_triple (a s b : Cols)
    (hmin : edits (a++s++b)=ed (firstWord (a++s++b)) (secondWord (a++s++b))) :
    ed (firstWord a) (secondWord a)+ed (firstWord s) (secondWord s)+ed (firstWord b) (secondWord b)
      = edits (a++s++b) := by
  have H := split_optimal (a++s) b hmin
  have h1 := ed_le_cols (a++s)
  have h2 := ed_le_cols b
  have ha : edits (a++s)=ed (firstWord (a++s)) (secondWord (a++s)) := by
    rw [score_snoc (a++s) b] at H
    omega
  rw [split_optimal a s ha,ha,H]

private theorem self_zero (w : List ℕ) : ed w w=0 := by
  have H := ed_le_cols (w.map sameLetter)
  obtain ⟨hl,hr,he,_⟩ := same_info w
  rw [hl,hr,he] at H
  omega
private theorem periodic_anchor (Q pre post Y : List ℕ) (k n : ℕ)
    (hn : k < n) (hcost : ed (pre ++ qpow Q n ++ post) Y ≤ k) :
    ∃ (t : ℕ) (U V : List ℕ), t < n ∧ Y = U ++ Q ++ V ∧
      ed (pre ++ qpow Q n ++ post) Y =
        ed (pre ++ qpow Q t) U + ed (qpow Q (n-1-t) ++ post) V := by
  obtain ⟨cs,hp,hx,hmin⟩ := optimal_cols (pre ++ qpow Q n ++ post) Y
  obtain ⟨l,r,he,hl,hr⟩ := cut_word cs pre (qpow Q n ++ post) (by simpa only [List.append_assoc] using hp)
  have hh : edits r < n := by
    have H : edits cs=edits l+edits r := by rw [he,score_snoc]
    omega
  obtain ⟨t,a,s,b,ht,hr',ha,hs,hsc,hb⟩ := clean_copy n r Q post hr hh
  have hy : secondWord s=Q := (pure_word s hsc).trans hs
  have HC : cs=(l++a)++s++b := by rw [he,hr']; simp [List.append_assoc]
  have opt : edits cs=ed (firstWord cs) (secondWord cs) := by rw [hp,hx,hmin]
  have H := optimal_triple (l++a) s b (HC ▸ opt)
  refine ⟨t,secondWord (l++a),secondWord b,ht,?_,?_⟩
  · rw [←hx,HC,right_app,right_app,hy]
  · rw [←hmin,HC,←H,left_app,hl,ha,hs,hy,hb,self_zero,Nat.add_zero]
private theorem power_add (w : List ℕ) (n m : ℕ) : qpow w (n+m)=qpow w n++qpow w m := by
  induction n with
  | zero => simp [qpow]
  | succ n ih =>
    rw [Nat.succ_add,next_power,next_power w n,ih,List.append_assoc]

private theorem paired_power (w : List ℕ) (n : ℕ) : qpow (w++w) n=qpow w (2*n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ,next_power,ih,next_power w (2*n+1),next_power w (2*n),List.append_assoc]

private theorem power_at (w : List ℕ) (n t : ℕ) (h : t<n) :
    qpow w n=qpow w t++w++qpow w (n-1-t) := by
  have hh : t+((n-1-t)+1)=n := by omega
  calc qpow w n = qpow w (t+((n-1-t)+1)) := congrArg (qpow w) hh.symm
    _ = _ := by rw [power_add,next_power,List.append_assoc]
theorem solution (k : ℕ) (hk : 1 ≤ k) (X Y : List ℕ) (hE : ed X Y ≤ k)
    (Q : List ℕ) (hQ : Primitive Q) (Xs Ys : List (List ℕ))
    (hXs : IsQDecomp Q X Xs) (hYs : IsQDecomp Q Y Ys)
    (h0 : qpow Q (4 * k) <:+ Xs.headD []) (ht : qpow Q (4 * k) <+: Xs.getLastD [])
    (hfar : IsFar (k * Q.length) Xs Ys) :
    ∃ UV : List (List ℕ × List ℕ), Odd UV.length ∧
      (UV.map Prod.fst).flatten = X ∧ (UV.map Prod.snd).flatten = Y ∧
      ed X Y = (UV.map fun p => ed p.1 p.2).sum ∧
      (∀ (i : ℕ) (hi : i < UV.length), Odd i → UV[i].1 = Q ∧ UV[i].2 = Q) ∧
      ∀ (i : ℕ) (hi : i < UV.length), Even i → 0 < i → i + 1 < UV.length →
        (∃ e : ℕ, UV[i].1 = qpow Q e) ∨ ∃ e : ℕ, UV[i].2 = qpow Q e := by
  -- An optimal alignment must preserve two consecutive copies in the first factor.
  cases Xs with
  | nil => exact False.elim (hXs.1 rfl)
  | cons firstBlock rest =>
    obtain ⟨p,hp⟩ := h0
    have hb : p++qpow Q (4*k)=firstBlock := hp
    have hX : X = p++qpow (Q++Q) (2*k)++rest.flatten := by
      have hh : 2*(2*k)=4*k := by omega
      rw [paired_power,hh,hb]
      exact hXs.2.1.symm
    obtain ⟨t,U,V,ht',hY,hcost⟩ := periodic_anchor (Q++Q) p rest.flatten Y k (2*k) (by omega) (hX ▸ hE)
    let A := p++qpow (Q++Q) t
    let B := qpow (Q++Q) (2*k-1-t)++rest.flatten
    have hfirst : X=A++Q++Q++B := by
      rw [hX,power_at (Q++Q) (2*k) t ht']
      simp [A,B,List.append_assoc]
    have he : ed X Y=ed A U+ed B V := hX ▸ hcost
    refine ⟨[(A,U),(Q,Q),([],[]),(Q,Q),(B,V)],⟨2,rfl⟩,?_,?_,?_,?_,?_⟩
    · simpa [List.append_assoc] using hfirst.symm
    · simpa [List.append_assoc] using hY.symm
    · simpa [self_zero] using he
    · intro i hi ho
      have : i < 5 := hi
      have oi : i=1 ∨ i=3 := by obtain ⟨z,hz⟩ := ho; omega
      rcases oi with rfl|rfl <;> exact ⟨rfl,rfl⟩
    · intro i hi hei hpos hlt
      have hlt' : i+1<5 := hlt
      have : i=2 := by obtain ⟨z,hz⟩ := hei; omega
      subst i; exact Or.inl ⟨0,rfl⟩
