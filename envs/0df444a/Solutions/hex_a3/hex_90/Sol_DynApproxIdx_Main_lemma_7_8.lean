-- Prove2me | solution 1 for DynApproxIdx.Main.lemma_7_8
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T14:28:19.544145+00:00
-- url     : https://prove2.me/submissions/01cce59b-0e52-485b-a96e-d349885c1bda

import Mathlib
import Definitions.hex_ea.hex_a6.Def_PMEdits_Main_Strings
import Definitions.hex_19.hex_70.Def_HammingSumset729_Approximation_Strings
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
private theorem match_snoc (a b : Cols) : matchCount (a++b) = matchCount a + matchCount b := by simp [matchCount]
private theorem column_bounds (l : Cols) :
    matchCount l ≤ (firstWord l).length ∧ (firstWord l).length ≤ matchCount l + edits l ∧
      (secondWord l).length ≤ matchCount l + edits l := by
  induction l with
  | nil => simp [matchCount,edits]
  | cons c l ih =>
    cases c with
    | del x | ins x =>
      simp [firstWord,secondWord,firstLetters,secondLetters,matched,matchCount,edits] at *; omega
    | both x y =>
      by_cases h : x=y <;>
        simp [firstWord,secondWord,firstLetters,secondLetters,matched,matchCount,edits,h] at * <;> omega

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


private theorem left_app (a b : Cols) : firstWord (a++b)=firstWord a++firstWord b := List.flatMap_append
private theorem right_app (a b : Cols) : secondWord (a++b)=secondWord a++secondWord b := List.flatMap_append
/-- Positions inside odd, interior factors of a Q-decomposition. -/
private def Dirty (S : List (List ℕ)) (p : ℕ) : Prop :=
  ∃ j, 0 < j ∧ j+1 < S.length ∧ Odd j ∧ startPos S j ≤ p ∧ p < endPos S j

private def Spells (Q : List ℕ) (f : ℕ) (word : List ℕ) : Prop :=
  ∀ i < word.length, word[i]? = Q[(f+i) % Q.length]?

private theorem phase_add {a b d : ℕ} (h : a%d=b%d) (n : ℕ) :
    (a+n)%d=(b+n)%d := by rw [Nat.add_mod a n,Nat.add_mod b n,h]

private theorem join_spells {Q x y : List ℕ} {a b : ℕ} (hx : Spells Q a x) (hy : Spells Q b y)
    (h : (a+x.length)%Q.length = b%Q.length) : Spells Q a (x++y) := by
  intro i hi
  by_cases hix : i < x.length
  · rw [List.getElem?_append_left hix]; exact hx i hix
  · rw [List.getElem?_append_right (by omega),hy (i-x.length) (by simp only [List.length_append] at hi; omega)]
    have H := phase_add h (i-x.length)
    have he : a+x.length+(i-x.length)=a+i := by omega
    rw [he] at H
    exact congrArg (fun n => Q[n]?) H.symm

private theorem spells_word (Q : List ℕ) : Spells Q 0 Q := by
  intro i hi; simp [Nat.mod_eq_of_lt hi]

private theorem power_length (Q : List ℕ) (n : ℕ) : (qpow Q n).length=n*Q.length := by
  simp [qpow]

private theorem spells_power (Q : List ℕ) (n : ℕ) : Spells Q 0 (qpow Q n) := by
  induction n with
  | zero => intro i hi; simp [qpow] at hi
  | succ n ih =>
    have H : qpow Q (n+1)=Q++qpow Q n := by simp [qpow,List.replicate_succ]
    rw [H]; exact join_spells (spells_word Q) ih (by simp)

private theorem spells_final (Q : List ℕ) (ℓ n : ℕ) (hℓ : ℓ ≤ Q.length) :
    Spells Q 0 (qpow Q n ++ frag Q 0 ℓ) := by
  apply join_spells (spells_power Q n) (b:=0) _ (by simp [power_length])
  intro i hi
  simp [frag] at hi ⊢
  rw [List.getElem?_take_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]

private theorem spells_initial (Q : List ℕ) (i n : ℕ) (hi : i ≤ Q.length) :
    Spells Q i (frag Q i Q.length ++ qpow Q n) ∧
      (i+(frag Q i Q.length ++ qpow Q n).length)%Q.length=0 := by
  have hf : frag Q i Q.length=Q.drop i := by simp [frag]
  have hl : i+(Q.drop i).length=Q.length := by simp; omega
  rw [hf]
  constructor
  · apply join_spells (b:=0) _ (spells_power Q n) (by rw [hl]; simp)
    intro j hj
    have H : i+j < Q.length := by simp at hj; omega
    simp [List.getElem?_drop,Nat.mod_eq_of_lt H]
  · rw [List.length_append,←Nat.add_assoc,hl,power_length,Nat.add_mod]; simp

/-- Clean factors have matched periodic phases at their boundaries. Dirty factors
reset the phase and mark all of their positions. -/
private inductive Pieces (Q : List ℕ) (D : ℕ → Prop) : ℕ → ℕ → List ℕ → Prop where
  | nil (a f : ℕ) : Pieces Q D a f []
  | clean {a f f' : ℕ} {w r : List ℕ} (hw : Spells Q f w)
      (hphase : (f+w.length)%Q.length=f'%Q.length)
      (tail : Pieces Q D (a+w.length) f' r) : Pieces Q D a f (w++r)
  | dirty {a f : ℕ} {w r : List ℕ} (hne : w≠[]) (mark : ∀ i < w.length, D (a+i))
      (tail : Pieces Q D (a+w.length) 0 r) : Pieces Q D a f (w++r)

private theorem piece_prefix {Q X : List ℕ} {a f : ℕ} {D : ℕ → Prop} (H : Pieces Q D a f X)
    (p : ℕ) (hp : p < X.length) (clean : ∀ i ≤ p, ¬D (a+i)) : X[p]? = Q[(f+p)%Q.length]? := by
  induction H generalizing p with
  | nil => simp at hp
  | @clean a f f' w r hw hf tail ih =>
    by_cases h : p < w.length
    · rw [List.getElem?_append_left h]; exact hw p h
    · have hlt : p-w.length < r.length := by simp only [List.length_append] at hp; omega
      rw [List.getElem?_append_right (by omega),ih (p-w.length) hlt (by
        intro j hj; simpa only [Nat.add_assoc] using clean (w.length+j) (by omega))]
      have K := phase_add hf (p-w.length)
      rw [show f+w.length+(p-w.length)=f+p by omega] at K
      exact congrArg (fun n => Q[n]?) K.symm
  | dirty h mark tail ih =>
    exact False.elim (clean 0 (by omega) (mark 0 (List.length_pos_iff.mpr h)))

private theorem piece_period {Q X : List ℕ} {a f : ℕ} {D : ℕ→Prop} (H : Pieces Q D a f X)
    (p : ℕ) (hp : p+Q.length < X.length) (clean : ∀ i, p ≤ i → i ≤ p+Q.length → ¬D (a+i)) :
    X[p+Q.length]?=X[p]? := by
  induction H generalizing p with
  | nil => simp at hp
  | @clean a f f' w r hw hf tail ih =>
    by_cases h : p < w.length
    · rw [List.getElem?_append_left h,hw p h]
      by_cases h' : p+Q.length < w.length
      · rw [List.getElem?_append_left h',hw _ h']
        simp [←Nat.add_assoc]
      · let j := p+Q.length-w.length
        have hj : j < r.length := by dsimp [j]; simp only [List.length_append] at hp; omega
        have hpre : ∀ i ≤ j, ¬D (a+w.length+i) := by
          intro i hi
          exact Nat.add_assoc a w.length i ▸ clean (w.length+i) (by omega) (by dsimp [j] at hi; omega)
        rw [List.getElem?_append_right (by omega),piece_prefix tail j hj hpre]
        have K := phase_add hf j
        have hj' : f+w.length+j=f+p+Q.length := by dsimp [j]; omega
        rw [hj',Nat.add_mod_right] at K
        exact congrArg (fun n => Q[n]?) K.symm
    · rw [List.getElem?_append_right (by omega),List.getElem?_append_right (by omega)]
      rw [show p+Q.length-w.length=p-w.length+Q.length by omega]
      apply ih
      · simp only [List.length_append] at hp; omega
      · intro i h1 h2
        simpa only [Nat.add_assoc] using clean (w.length+i) (by omega) (by omega)
  | @dirty a f w r hne mark tail ih =>
    by_cases h : p < w.length
    · exact False.elim (clean p le_rfl (by omega) (mark p h))
    · rw [List.getElem?_append_right (by omega),List.getElem?_append_right (by omega)]
      rw [show p+Q.length-w.length=p-w.length+Q.length by omega]
      apply ih
      · simp only [List.length_append] at hp; omega
      · intro i h1 h2
        simpa only [Nat.add_assoc] using clean (w.length+i) (by omega) (by omega)
private theorem start_next (Xs : List (List ℕ)) (j : ℕ) (hj : j < Xs.length) :
    startPos Xs (j+1)=startPos Xs j + Xs[j].length := by
  unfold startPos
  rw [List.take_succ_eq_append_getElem hj]; simp only [List.map_append,List.map_singleton,List.sum_append,List.sum_singleton]

private theorem start_mono (Xs : List (List ℕ)) {i j : ℕ} (h : i ≤ j) :
    startPos Xs i ≤ startPos Xs j := by
  induction j,h using Nat.le_induction with
  | base => exact le_rfl
  | succ k h ih =>
    by_cases H : k < Xs.length
    · rw [start_next Xs k H]; omega
    · simp [startPos,List.take_of_length_le (show Xs.length ≤ k by omega),
          List.take_of_length_le (show Xs.length ≤ k+1 by omega)] at ih ⊢
      exact ih

private theorem pieces_tail {Q X : List ℕ} {S : List (List ℕ)} (hS : IsQDecomp Q X S)
    (j : ℕ) (hj : 0 < j) : Pieces Q (Dirty S) (startPos S j) 0 (S.drop j).flatten := by
  by_cases hn : j < S.length
  · rw [List.drop_eq_getElem_cons hn,List.flatten_cons]
    have hnext := start_next S j hn
    by_cases last : j+1=S.length
    · obtain ⟨ℓ,r,hℓ,hend⟩ := hS.2.2.2.2.2
      have hw : S[j]=qpow Q r++frag Q 0 ℓ := by
        rw [List.getLast?_eq_getElem?,show S.length-1=j by omega, List.getElem?_eq_getElem hn] at hend
        exact Option.some.inj hend
      have hzero : (S.drop (j+1)).flatten=[] := by simp [last]
      rw [hzero]
      exact .clean (by rw [hw]; exact spells_final Q ℓ r hℓ.le) rfl (.nil _ _)
    · have hlt : j+1 < S.length := by omega
      have hrest := pieces_tail hS (j+1) (by omega)
      rw [hnext] at hrest
      rcases Nat.even_or_odd j with even|odd
      · obtain ⟨r,hw⟩ := hS.2.2.2.1 j hn hj hlt even
        exact .clean (by rw [hw]; exact spells_power Q r) (by simp [hw,power_length]) hrest
      · apply Pieces.dirty (hS.2.2.2.2.1 j hn hj hlt odd) _ hrest
        intro i hi
        exact ⟨j,hj,hlt,odd,by omega,by rw [endPos,hnext]; omega⟩
  · rw [List.drop_eq_nil_of_le (by omega)]
    exact .nil _ _
termination_by S.length-j

private theorem decomp_period {Q X : List ℕ} {S : List (List ℕ)} (hS : IsQDecomp Q X S)
    (p : ℕ) (hp : p+Q.length < X.length)
    (clean : ∀ i, p ≤ i → i ≤ p+Q.length → ¬Dirty S i) : X[p+Q.length]?=X[p]? := by
  have hn := List.length_pos_iff.mpr hS.1
  obtain ⟨i,r,hi,hb⟩ := hS.2.2.1
  have hfirst : S[0]=frag Q i Q.length++qpow Q r := by
    simpa only [List.head?_eq_getElem?,List.getElem?_eq_getElem hn,Option.some.injEq] using hb
  obtain ⟨hspell,hend⟩ := spells_initial Q i r hi
  rw [←hfirst] at hspell hend
  have H := pieces_tail hS 1 (by decide)
  have he : startPos S 1=0+(S[0]).length := by simpa [startPos] using start_next S 0 hn
  rw [he] at H
  have pieces : Pieces Q (Dirty S) 0 i X := by
    have HX : X=S[0]++(S.drop 1).flatten := by
      rw [←hS.2.1]; conv_lhs => rw [show S=S.drop 0 by simp,List.drop_eq_getElem_cons hn,List.flatten_cons]
    rw [HX]; exact .clean hspell (by simpa only [Nat.zero_mod] using hend) H
  exact piece_period pieces p hp (by simpa only [Nat.zero_add] using clean)

private theorem dirt_between {Q X : List ℕ} {S : List (List ℕ)} {k : ℕ} (hS : IsQDecomp Q X S)
    (h0 : qpow Q (4*k) <:+ S.headD []) (ht : qpow Q (4*k) <+: S.getLastD [])
    {x : ℕ} (hd : Dirty S x) :
    4*k*Q.length ≤ x ∧ x+4*k*Q.length < X.length := by
  obtain ⟨j,hj,hl,ho,hx1,hx2⟩ := hd
  have hp := h0.length_le
  have hs := ht.length_le
  rw [power_length] at hp hs
  have hn : 0 < S.length := by omega
  have hfirst : S.headD []=S[0] := by cases S <;> simp_all
  rw [hfirst] at hp
  have h1 := start_mono S (show 1 ≤ j by omega)
  rw [start_next S 0 hn] at h1
  have hzero : startPos S 0=0 := by simp [startPos]
  rw [hzero,Nat.zero_add] at h1
  have hlast : S.length-1 < S.length := by omega
  have hend : S.getLastD []=S[S.length-1] := by simp [List.getLast?_eq_getElem?,List.getElem?_eq_getElem hlast]
  rw [hend] at hs
  have h2 := start_mono S (show j+1 ≤ S.length-1 by omega)
  have h3 := start_next S (S.length-1) hlast
  rw [show S.length-1+1=S.length by omega] at h3
  have hfull : startPos S S.length=X.length := by simp [startPos,←hS.2.1]
  rw [hfull] at h3
  change x < startPos S (j+1) at hx2
  omega
private def Near (D : ℕ→Prop) (i r : ℕ) := ∃ x, D x ∧ i ≤ x+r ∧ x ≤ i+r

private theorem near_mono {D : ℕ→Prop} {i r s : ℕ} (h : Near D i r) (hs : r ≤ s) : Near D i s := by
  obtain ⟨x,hx,h1,h2⟩ := h
  exact ⟨x,hx,by omega,by omega⟩

private theorem near_right {D : ℕ→Prop} {i r : ℕ} (h : Near D i r) (q : ℕ) : Near D (i+q) (r+q) := by
  obtain ⟨x,hx,h1,h2⟩ := h
  exact ⟨x,hx,by omega,by omega⟩

private theorem near_left {D : ℕ→Prop} {i r q : ℕ} (h : Near D (i+q) r) : Near D i (r+q) := by
  obtain ⟨x,hx,h1,h2⟩ := h
  exact ⟨x,hx,by omega,by omega⟩

private theorem separated {Xs Ys : List (List ℕ)} {d x y : ℕ} (far : IsFar d Xs Ys)
    (hx : Dirty Xs x) (hy : Dirty Ys y) (h1 : x ≤ y+12*d) (h2 : y ≤ x+12*d) : False := by
  obtain ⟨i,hi,hi',hoi,hxs,hxe⟩ := hx
  obtain ⟨j,hj,hj',hoj,hys,hye⟩ := hy
  apply far i j hi hi' hoi hj hj' hoj y
  have hleft : (startPos Xs i : ℤ) ≤ (y:ℤ)+12*(d:ℤ) := by exact_mod_cast hxs.trans h1
  have hright : (y:ℤ) < (endPos Xs i : ℤ)+12*(d:ℤ) := by
    exact_mod_cast (show y < endPos Xs i + 12*d by omega)
  exact ⟨by linarith,hright,by exact_mod_cast hys,by exact_mod_cast hye⟩

private theorem shifted_word (X : List ℕ) (q : ℕ) (hq : q ≤ X.length) :
    (shiftQ X q).length=X.length ∧ ∀ i < X.length,
    (shiftQ X q)[i]? = if i+q < X.length then X[i+q]? else X[i]? := by
  have H : shiftQ X q = X.drop q ++ X.drop (X.length-q) := by
    have take_tail (a : ℕ) : frag X a X.length=X.drop a := by
      unfold frag
      exact List.take_of_length_le (by simp)
    rw [shiftQ,take_tail,take_tail]
  rw [H]
  constructor
  · simp
  · intro i hi
    by_cases h : i+q < X.length
    · rw [if_pos h,List.getElem?_append_left (by simp; omega),List.getElem?_drop,Nat.add_comm]
    · rw [if_neg h,List.getElem?_append_right (by simp; omega),List.getElem?_drop,List.length_drop]
      rw [show X.length-q+(i-(X.length-q))=i by omega]
private def blockAt (B : List Cols) (j : ℕ) := (B[j]?).getD []
private def trail (b : ℕ → Cols) (i : ℕ) : Cols := (List.range i).flatMap b

private theorem trail_succ (b : ℕ → Cols) (j : ℕ) : trail b (j+1)=trail b j++b j := by
  simp [trail,List.range_succ]

private theorem trail_take (B : List Cols) (i : ℕ) (hi : i ≤ B.length) :
    trail (blockAt B) i=(B.take i).flatten := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [trail_succ,ih (by omega),List.take_succ_eq_append_getElem (by omega : i < B.length)]
    simp only [blockAt,List.getElem?_eq_getElem (by omega : i < B.length),Option.getD_some,List.flatten_append,List.flatten_cons,List.flatten_nil,List.append_nil]

private theorem trail_prefix (b : ℕ → Cols) {i j : ℕ} (h : i ≤ j) :
    ∃ r : Cols, trail b j=trail b i++r := by
  induction j,h using Nat.le_induction with
  | base => exact ⟨[],by simp⟩
  | succ z _ ih =>
    obtain ⟨r,H⟩ := ih
    exact ⟨r++b z,by rw [trail_succ,H,List.append_assoc]⟩

private theorem block_partition (cs : Cols) (q : ℕ) (hq : 0 < q) :
    ∃ B : List Cols, B.flatten=cs ∧ (∀ b∈B, b.length ≤ q) ∧
        ∀ i, 0 < i → i < B.length → (blockAt B i).length=q := by
  by_cases h : cs.length ≤ q
  · exact ⟨[cs],by simp,by simpa using h,by intro i hi hlt; simp at hlt; omega⟩
  · let d := cs.length-q
    have Hlt : (cs.take d).length < cs.length := by dsimp [d]; simp; omega
    obtain ⟨B,hB,hlen,hfull⟩ := block_partition (cs.take d) q hq
    have hh : (cs.drop d).length=q := by dsimp [d];simp;omega
    refine ⟨B++[cs.drop d],by simp [hB],?_,?_⟩
    · intro b hb
      rcases List.mem_append.mp hb with hi|he
      · exact hlen b hi
      · have : b=cs.drop d := by simpa using he
        rw [this,hh]
    · intro i hi hlt
      by_cases hin : i < B.length
      · simpa only [blockAt,List.getElem?_append_left hin] using hfull i hi hin
      · have he : i=B.length := by simp at hlt; omega
        subst i; simpa [blockAt,List.getElem?_append_right] using hh
termination_by cs.length

private theorem col_sizes (c : Cols) :
    (firstWord c).length ≤ c.length ∧ (secondWord c).length ≤ c.length ∧
    (firstWord c).length ≤ (secondWord c).length+edits c ∧
    (secondWord c).length ≤ (firstWord c).length+edits c ∧
    (edits c=0 → (firstWord c).length=c.length ∧ (secondWord c).length=c.length) := by
  induction c with
  | nil => simp [firstWord,secondWord,edits]
  | cons a c ih =>
    obtain ⟨h1,h2,h3,h4,h5⟩ := ih
    cases a with
    | ins z =>
      have he : edits (.ins z::c)=edits c+1 := by simp [edits,matched]
      rw [he]
      change (firstWord c).length ≤ c.length+1 ∧ (secondWord c).length+1 ≤ c.length+1 ∧
        (firstWord c).length ≤ (secondWord c).length+1+(edits c+1) ∧
        (secondWord c).length+1 ≤ (firstWord c).length+(edits c+1) ∧ _
      omega
    | del z =>
      have he : edits (.del z::c)=edits c+1 := by simp [edits,matched]
      rw [he]
      change (firstWord c).length+1 ≤ c.length+1 ∧ (secondWord c).length ≤ c.length+1 ∧
        (firstWord c).length+1 ≤ (secondWord c).length+(edits c+1) ∧
        (secondWord c).length ≤ (firstWord c).length+1+(edits c+1) ∧ _
      omega
    | both z z' =>
      have hlen : (firstWord (.both z z'::c)).length=(firstWord c).length+1 := rfl
      have hlen' : (secondWord (.both z z'::c)).length=(secondWord c).length+1 := rfl
      rw [hlen,hlen',List.length_cons]
      by_cases he : z=z'
      · have hh : edits (.both z z'::c)=edits c := by simp [edits,matched,he]
        rw [hh];omega
      · have hh : edits (.both z z'::c)=edits c+1 := by simp [edits,matched,he]
        rw [hh];omega

private def ReadsAt (part s : List ℕ) (p : ℕ) := ∀ i < part.length, part[i]? = s[p+i]?

private theorem reads_join {a b s : List ℕ} {p : ℕ} (left : ReadsAt a s p)
    (right : ReadsAt b s (p+a.length)) : ReadsAt (a++b) s p := by
  intro i hi
  by_cases he : i < a.length
  · rw [List.getElem?_append_left he]; exact left i he
  · rw [List.getElem?_append_right (by omega),right _ (by simp only [List.length_append] at hi;omega)]
    congr 1; omega

private theorem reads_whole {a s : List ℕ} (h : ReadsAt a s 0) (hlen : a.length=s.length) : a=s := by
  apply List.ext_getElem hlen
  intro i hi hi'
  have H := h i hi
  simpa only [Nat.zero_add,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hi',Option.some.injEq] using H

private theorem reads_middle (a b c : List ℕ) : ReadsAt b (a++b++c) a.length := by
  intro i hi
  rw [List.append_assoc,List.getElem?_append_right (by omega),show a.length+i-a.length=i by omega,
      List.getElem?_append_left hi]

private def xc (b : ℕ → Cols) (i : ℕ) := (firstWord (trail b i)).length
private def yc (b : ℕ → Cols) (i : ℕ) := (secondWord (trail b i)).length
private def ec (b : ℕ → Cols) (i : ℕ) := edits (trail b i)
private theorem xc_step (b : ℕ → Cols) (i : ℕ) : xc b (i+1)=xc b i+(firstWord (b i)).length := by simp only [xc,trail_succ,left_app,List.length_append]
private theorem yc_step (b : ℕ → Cols) (i : ℕ) : yc b (i+1)=yc b i+(secondWord (b i)).length := by simp only [yc,trail_succ,right_app,List.length_append]
private theorem ec_step (b : ℕ → Cols) (i : ℕ) : ec b (i+1)=ec b i+edits (b i) := by simp only [ec,trail_succ,score_snoc]

private theorem coords_mono (b : ℕ → Cols) {i j : ℕ} (h : i ≤ j) :
    xc b i ≤ xc b j ∧ yc b i ≤ yc b j ∧ ec b i ≤ ec b j := by
  obtain ⟨r,he⟩ := trail_prefix b h
  simp only [xc,yc,ec,he,left_app,right_app,score_snoc,List.length_append]; omega

private theorem at_block (b : ℕ → Cols) {i M : ℕ} (h : i < M) :
    ReadsAt (firstWord (b i)) (firstWord (trail b M)) (xc b i) ∧
    ReadsAt (secondWord (b i)) (secondWord (trail b M)) (yc b i) := by
  obtain ⟨r,he⟩ := trail_prefix b (show i+1 ≤ M by omega)
  rw [he,trail_succ,left_app,left_app,right_app,right_app]
  exact ⟨reads_middle (firstWord (trail b i)) (firstWord (b i)) (firstWord r),
    reads_middle (secondWord (trail b i)) (secondWord (b i)) (secondWord r)⟩

private theorem bad_budget (b : ℕ → Cols) (M : ℕ) :
    ((Finset.range M).filter fun i => 0 < edits (b i)).card ≤ ec b M := by
  induction M with
  | zero => simp [ec]
  | succ i ih =>
    rw [ec_step,Finset.range_add_one,Finset.filter_insert]
    by_cases h : 0 < edits (b i)
    · rw [if_pos h,Finset.card_insert_of_notMem (by simp)];omega
    · rw [if_neg h];omega

/-- A radius is chosen so that turning the shift on or off always happens
at a block containing no edit. A bad block excludes at most one candidate. -/
private theorem quiet_switch (D : ℕ → Prop) (b : ℕ → Cols) (M k q : ℕ)
    (size : ∀ i < M, (b i).length ≤ q) (he : ec b M ≤ k) :
    ∃ t ≤ k, ∀ i, i+1 < M → 0 < edits (b (i+1)) →
      (Near D (xc b i) ((t+2)*q) ↔ Near D (xc b (i+1)) ((t+2)*q)) := by
  classical
  by_contra! h
  let B := (Finset.range M).filter (fun i => 0 < edits (b i))
  have pick (t : Fin (k+1)) : ∃ z : B,
      ¬(Near D (xc b (z.val-1)) ((t.val+2)*q) ↔ Near D (xc b z.val) ((t.val+2)*q)) := by
    obtain ⟨i,hi,he,H⟩ := h t.val (by omega)
    exact ⟨⟨i+1,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi,he⟩⟩,by intro hh; simp only [Nat.add_one_sub_one] at hh; tauto⟩
  choose g hg using pick
  have neq (t u : Fin (k+1)) (h : t.val < u.val) : g t ≠ g u := by
    intro eq
    let j := (g t).val
    have jlt : j < M := Finset.mem_range.mp (Finset.mem_filter.mp (g t).property).1
    have hb : xc b j ≤ xc b (j-1)+q ∧ xc b (j-1) ≤ xc b j := by
      by_cases hz : j=0
      · rw [hz]; simp
      · have js : (j-1)+1=j := by omega
        have H := xc_step b (j-1)
        rw [js] at H
        have := (col_sizes (b (j-1))).1.trans (size _ (by omega)); omega
    have nearStep (r : ℕ) :
        (Near D (xc b (j-1)) r → Near D (xc b j) (r+q)) ∧
        (Near D (xc b j) r → Near D (xc b (j-1)) (r+q)) := by
      constructor <;> rintro ⟨x,hx,h1,h2⟩ <;> exact ⟨x,hx,by omega,by omega⟩
    have Hle : (t.val+2)*q+q ≤ (u.val+2)*q := by
      have K := Nat.mul_le_mul_right q (show (t.val+2)+1 ≤ u.val+2 by omega)
      simpa only [Nat.add_mul,Nat.one_mul] using K
    have Ht := hg t
    have Hu := hg u
    rw [←eq] at Hu
    change ¬(_ ↔ _) at Hu
    apply Hu
    have old : Near D (xc b (j-1)) ((t.val+2)*q) ∨ Near D (xc b j) ((t.val+2)*q) := by
      by_contra! none
      exact Ht (iff_of_false none.1 none.2)
    rcases old with H|H
    · exact iff_of_true (near_mono H (by omega)) (near_mono ((nearStep _).1 H) Hle)
    · exact iff_of_true (near_mono ((nearStep _).2 H) Hle) (near_mono H (by omega))
  have inj : Function.Injective g := by
    intro t u he; apply Fin.ext; by_contra htu
    rcases lt_or_gt_of_ne htu with h|h
    · exact neq t u h he
    · exact neq u t h he.symm
  have HH := Fintype.card_le_of_injective g inj
  have := bad_budget b M
  simp only [Fintype.card_fin,Fintype.card_coe] at HH
  change k+1 ≤ ((Finset.range M).filter fun i => 0 < edits (b i)).card at HH
  omega
private def nextIdx (mark : ℕ → Bool) (i : ℕ) := if mark i then i+1 else i
private def offset (mark : ℕ → Bool) (i q : ℕ) := if mark i then q else 0
private def selectBlock (b : ℕ → Cols) (mark : ℕ → Bool) (i : ℕ) := b (nextIdx mark i)

/-- Keep unmarked blocks. In a marked interval use the following block at each
step. At either end a block of q identical diagonal columns changes hands. -/
private theorem moved_coords (b : ℕ → Cols) (m : ℕ → Bool) (M q : ℕ) (h0 : m 0=false)
    (switch : ∀ i < M, m i ≠ m (i+1) →
      (firstWord (b (i+1))).length=q ∧ (secondWord (b (i+1))).length=q ∧ edits (b (i+1))=0)
    (i : ℕ) (hi : i ≤ M) :
    xc (selectBlock b m) i+offset m i q=xc b (nextIdx m i) ∧
    yc (selectBlock b m) i+offset m i q=yc b (nextIdx m i) ∧
    ec (selectBlock b m) i=ec b (nextIdx m i) := by
  induction i with
  | zero => simp [h0,nextIdx,offset,xc,yc,ec,trail,firstWord,secondWord,edits]
  | succ i ih =>
    obtain ⟨hl,hr,he⟩ := ih (by omega)
    have Hx : xc (selectBlock b m) (i+1)+offset m i q=xc b (nextIdx m i+1) := by
      rw [xc_step,xc_step b (nextIdx m i),←hl]; dsimp [selectBlock]; omega
    have Hy : yc (selectBlock b m) (i+1)+offset m i q=yc b (nextIdx m i+1) := by
      rw [yc_step,yc_step b (nextIdx m i),←hr]; dsimp [selectBlock]; omega
    have He : ec (selectBlock b m) (i+1)=ec b (nextIdx m i+1) := by
      rw [ec_step,ec_step b (nextIdx m i),he];rfl
    have K := switch i (by omega)
    have Kx := xc_step b (i+1)
    have Ky := yc_step b (i+1)
    have Ke := ec_step b (i+1)
    cases hcur : m i <;> cases hn : m (i+1)
    all_goals simp only [hcur,hn] at K
    all_goals simp only [nextIdx,offset,hcur,hn,Bool.false_eq_true,if_false,if_true,Nat.add_zero] at Hx Hy He ⊢
    · omega
    · obtain ⟨H1,H2,H3⟩ := K Bool.false_ne_true; omega
    · obtain ⟨H1,H2,H3⟩ := K (Ne.symm Bool.false_ne_true); omega
    · omega

/-- Concatenating the chosen blocks turns local reads into reads of the two entire words. -/
private theorem gather_reads (b : ℕ → Cols) (M : ℕ) (X Y : List ℕ)
    (H : ∀ i < M, ReadsAt (firstWord (b i)) X (xc b i) ∧ ReadsAt (secondWord (b i)) Y (yc b i)) :
    ReadsAt (firstWord (trail b M)) X 0 ∧ ReadsAt (secondWord (trail b M)) Y 0 := by
  induction M with
  | zero => exact ⟨by intro i hi; simp [trail,firstWord] at hi,by intro i hi; simp [trail,secondWord] at hi⟩
  | succ i ih =>
    obtain ⟨hx,hy⟩ := ih (fun j hj => H j (by omega))
    obtain ⟨hx',hy'⟩ := H i (by omega)
    rw [trail_succ,left_app,right_app]
    exact ⟨reads_join hx (by simpa only [xc,Nat.zero_add] using hx'),reads_join hy (by simpa only [yc,Nat.zero_add] using hy')⟩
theorem solution (k : ℕ) (hk : 1 ≤ k) (X Y : List ℕ) (hE : ed X Y ≤ k)
    (Q : List ℕ) (hQ : Primitive Q) (Xs Ys : List (List ℕ))
    (hXs : IsQDecomp Q X Xs) (hYs : IsQDecomp Q Y Ys)
    (h0 : qpow Q (4 * k) <:+ Xs.headD []) (ht : qpow Q (4 * k) <+: Xs.getLastD [])
    (hfar : IsFar (k * Q.length) Xs Ys) :
    ed (shiftQ X Q.length) Y ≤ ed X Y := by
  classical
  let q := Q.length
  have hq : 0 < q := List.length_pos_iff.mpr hQ.1
  obtain ⟨cs,hcx,hcy,hce⟩ := optimal_cols X Y
  obtain ⟨B,hB,short,whole⟩ := block_partition cs q hq
  let b := blockAt B
  let M := B.length
  have Hcs : trail b M=cs := by simpa [b,M,hB] using trail_take B B.length le_rfl
  have HX : firstWord (trail b M)=X := by rw [Hcs,hcx]
  have HY : secondWord (trail b M)=Y := by rw [Hcs,hcy]
  have hxe : xc b M=X.length := congrArg List.length HX
  have hye : yc b M=Y.length := congrArg List.length HY
  have hee : ec b M=ed X Y := by rw [ec,Hcs,hce]
  have bound : ec b M ≤ k := hee ▸ hE
  have size (i : ℕ) (hi : i < M) : (b i).length ≤ q := by
    simpa only [b,blockAt,List.getElem?_eq_getElem hi,Option.getD_some] using short B[i] (List.getElem_mem ..)
  obtain ⟨t,htk,quiet⟩ := quiet_switch (Dirty Xs) b M k q size bound
  let R := (t+2)*q
  let m := fun i => decide (Near (Dirty Xs) (xc b i) R)
  let new := selectBlock b m
  have positiveR : 2*q ≤ R := Nat.mul_le_mul_right q (by omega)
  have shell : R+q ≤ 4*k*q := by
    have H := Nat.mul_le_mul_right q (show (t+2)+1 ≤ 4*k by omega)
    simpa only [R,Nat.add_mul,Nat.one_mul] using H
  have qbound : q ≤ k*q := by simpa using Nat.mul_le_mul_right q hk
  have kbound : k ≤ k*q := by simpa using Nat.mul_le_mul_left k hq
  have radius : R+2*q+k ≤ 12*(k*q) := by
    rw [Nat.mul_assoc] at shell
    omega
  have initial : m 0=false := by
    apply decide_eq_false
    rintro ⟨p,hp,h1,h2⟩
    have low := (dirt_between hXs h0 ht hp).1
    change 4*k*q ≤ p at low
    change p ≤ 0+R at h2
    omega
  have endoff (i : ℕ) (hi : X.length ≤ xc b i+q) : m i=false := by
    apply decide_eq_false
    rintro ⟨p,hp,h1,h2⟩
    have high := (dirt_between hXs h0 ht hp).2
    change p+4*k*q < X.length at high; omega
  have endM := endoff M (by omega)
  have next (i : ℕ) (hi : i < M) (on : m i=true) : i+1 < M := by
    by_contra! h
    have H := xc_step b i
    rw [show i+1=M by omega,hxe] at H
    have hh := (col_sizes (b i)).1.trans (size i hi)
    have bad := endoff i (by omega)
    simp_all
  have switch (i : ℕ) (hi : i < M) (ne : m i ≠ m (i+1)) :
      (firstWord (b (i+1))).length=q ∧ (secondWord (b (i+1))).length=q ∧ edits (b (i+1))=0 := by
    have hnext : i+1 < M := by
      by_contra! hend
      have hh : i+1=M := by omega
      rw [hh,endM] at ne
      exact (by have := next i hi (by simpa using ne); omega : False)
    have hz : edits (b (i+1))=0 := by
      by_contra! h
      have quiet' := quiet i hnext (by omega)
      exact ne (by simp only [m,R,propext quiet'])
    have wf := whole (i+1) (by omega) hnext
    obtain ⟨h1,h2⟩ := (col_sizes (b (i+1))).2.2.2.2 hz
    exact ⟨h1.trans wf,h2.trans wf,hz⟩
  have moved := moved_coords b m M q initial switch
  have hhead : (Xs.headD []).length ≤ X.length := by rw [←hXs.2.1]; cases Xs <;> simp
  have full : 4*k*q ≤ X.length := by simpa only [power_length] using h0.length_le.trans hhead
  have hqn : q ≤ X.length := by rw [Nat.mul_assoc] at full; omega
  obtain ⟨hlen,shift⟩ := shifted_word X q hqn
  have read (i : ℕ) (hi : i < M) :
      ReadsAt (firstWord (new i)) (shiftQ X q) (xc new i) ∧ ReadsAt (secondWord (new i)) Y (yc new i) := by
    obtain ⟨mx,my,me⟩ := moved i hi.le
    cases hm : m i with
    | false =>
      have no : ¬Near (Dirty Xs) (xc b i) R := by simpa [m] using hm
      have H := at_block b hi
      rw [HX,HY] at H
      simp only [offset,nextIdx,hm,Bool.false_eq_true,if_false,Nat.add_zero] at mx my
      change xc new i=xc b i at mx
      change yc new i=yc b i at my
      simp only [new,selectBlock,nextIdx,hm,Bool.false_eq_true,if_false,mx,my]
      refine ⟨?_,H.2⟩
      intro a ha
      have hxb := (coords_mono b (show i+1 ≤ M by omega)).1
      rw [xc_step,hxe] at hxb
      have hbig := (col_sizes (b i)).1.trans (size i hi)
      rw [H.1 a ha,shift (xc b i+a) (by omega)]
      split
      · rename_i hcut
        apply Eq.symm
        apply decomp_period hXs (xc b i+a) hcut
        intro z h1 h2 hz
        exact no ⟨z,hz,by omega,by omega⟩
      · rfl
    | true =>
      have on : Near (Dirty Xs) (xc b i) R := by simpa [m] using hm
      obtain ⟨p,hp,p1,p2⟩ := on
      have hi' := next i hi hm
      have H := at_block b hi'
      rw [HX,HY] at H
      simp only [offset,nextIdx,hm,if_true] at mx my
      change xc new i+q=xc b (i+1) at mx
      change yc new i+q=yc b (i+1) at my
      have neweq : new i=b (i+1) := by simp [new,selectBlock,nextIdx,hm]
      rw [neweq]
      have hxm := (coords_mono b (show (i+1)+1 ≤ M by omega)).1
      have hym := (coords_mono b (show (i+1)+1 ≤ M by omega)).2.1
      rw [xc_step,hxe] at hxm
      rw [yc_step,hye] at hym
      constructor
      · intro a ha
        rw [H.1 a ha,shift _ (by omega),if_pos (by omega)]
        congr 1; omega
      · intro a ha
        rw [H.2 a ha]
        have he : yc new i+a+q=yc b (i+1)+a := by omega
        rw [←he]
        apply decomp_period hYs (yc new i+a) (by change yc new i+a+q < Y.length;omega)
        intro z h1 h2 hz
        have hdist := col_sizes (trail b (i+1))
        have d1 : xc b (i+1) ≤ yc b (i+1)+ec b (i+1) := hdist.2.2.1
        have d2 : yc b (i+1) ≤ xc b (i+1)+ec b (i+1) := hdist.2.2.2.1
        have hepre := (coords_mono b hi'.le).2.2
        have xi := xc_step b i
        have hsw := (col_sizes (b i)).1.trans (size i hi)
        have htw := (col_sizes (b (i+1))).2.1.trans (size _ hi')
        change z ≤ yc new i+a+q at h2
        exact separated hfar hp hz (by change p ≤ z+12*(k*q); omega) (by change z ≤ p+12*(k*q); omega)
  obtain ⟨spX,spY⟩ := gather_reads new M (shiftQ X q) Y read
  obtain ⟨fm,gm,cm⟩ := moved M le_rfl
  simp only [nextIdx,offset,endM,Bool.false_eq_true,if_false,Nat.add_zero] at fm gm cm
  have hx' : firstWord (trail new M)=shiftQ X q := reads_whole spX (fm.trans (hxe.trans hlen.symm))
  have hy' : secondWord (trail new M)=Y := reads_whole spY (gm.trans hye)
  have H := ed_le_cols (trail new M)
  rw [hx',hy'] at H
  exact H.trans_eq (cm.trans hee)
