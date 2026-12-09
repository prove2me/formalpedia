-- Prove2me | solution 1 for DynApproxIdx.Main.native_rectangle_anchor_trace
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T17:35:03.54687+00:00
-- url     : https://prove2.me/submissions/a8995576-0b01-436d-bde2-759fd17e1a4d

import Definitions.hex_bc.hex_80.Def_DynApproxIdx_Main_RectangleAnchorTrace
import Theorems.hex_58.hex_fa.Thm_DynApproxIdx_Main_indexed_two_sided_edit_nesting
import Theorems.hex_84.hex_e1.Thm_DynApproxIdx_Main_indexed_two_sided_hamming_nesting
import Theorems.hex_20.hex_61.Thm_DynApproxIdx_Main_shared_recompression_depth
import Theorems.hex_95.hex_b9.Thm_DynApproxIdx_Main_window_search_geometry
import Theorems.hex_aa.hex_b1.Thm_DynApproxIdx_Main_anchor_record_charging
import Theorems.hex_02.hex_c5.Thm_DynApproxIdx_Main_sparse_block_recovery
import Theorems.hex_fa.hex_4a.Thm_DynApproxIdx_Main_native_local_edit_anchors
import Theorems.hex_c2.hex_fb.Thm_DynApproxIdx_Main_native_local_hamming_anchors

open DynApproxIdx.Main DynApproxIdx.Main.AnchorRect PMEdits.Main
private abbrev Word := List ℕ
private abbrev W := List ParseSymbol
private abbrev hd (x y : Word) := HammingSumset729.Approximation.distance x y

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
private theorem append_step {u v : ℤ × ℤ} {A : List (ℤ × ℤ)}
    (h : IsAlignment 0 u.1 0 u.2 A) (s : IsStep u v) : IsAlignment 0 v.1 0 v.2 (A ++ [v]) := by
  obtain ⟨hh,hl,hch⟩ := h
  refine ⟨by simp [List.head?_append,hh], by simp [List.getLast?_append], ?_⟩
  apply List.isChain_append.mpr
  refine ⟨hch,by simp,?_⟩
  simpa [hl] using s

private theorem axis_alignment (n m : ℕ) : ∃ A, IsAlignment 0 n 0 m A := by
  have horizontal (n : ℕ) : ∃ A, IsAlignment 0 n 0 0 A := by
    induction n with
    | zero => exact ⟨[(0,0)], by simp [IsAlignment]⟩
    | succ i ih =>
      obtain ⟨A,h⟩ := ih
      exact ⟨_,append_step (u := (i,0)) (v := (↑(i+1 : ℕ),0)) h (Or.inl (by simp))⟩
  induction m with
  | zero => exact horizontal n
  | succ j ih =>
    obtain ⟨A,h⟩ := ih
    exact ⟨_,append_step (u := (n,j)) (v := (n,↑(j+1 : ℕ))) h (Or.inr (Or.inl (by simp)))⟩

private theorem offset_cost (f g : ℤ → ℕ) (u v : ℤ × ℤ) (l : List (ℤ × ℤ))
    (hl : (u::l).getLast? = some v) (hc : (u::l).IsChain IsStep) :
    (v.1-u.1) - (v.2-u.2) ≤ (alnCost f g (u::l) : ℤ) ∧
    (v.2-u.2) - (v.1-u.1) ≤ (alnCost f g (u::l) : ℤ) := by
  induction l generalizing u with
  | nil =>
    have hv : u = v := by simpa using hl
    simp [hv,alnCost,edges]
  | cons w t ih =>
    obtain ⟨step, tail⟩ := List.isChain_cons_cons.mp hc
    obtain ⟨left,right⟩ := ih w (by simpa using hl) tail
    have hcst : alnCost f g (u::w::t) = stepCost f g u w + alnCost f g (w::t) := by
      simp [alnCost,edges]
    rw [hcst, Nat.cast_add]
    rcases step with rfl | rfl | rfl
    · simp [stepCost] at *
      omega
    · simp [stepCost] at *
      omega
    · have hpos := Int.natCast_nonneg (stepCost f g u (u.1+1,u.2+1))
      dsimp at *
      omega

private theorem length_bounds (P U : List ℕ) : P.length ≤ U.length + ed P U ∧ U.length ≤ P.length + ed P U := by
  obtain ⟨A,hA⟩ := axis_alignment P.length U.length
  have nonempty : Set.Nonempty {c | ∃ A, IsAlignment 0 P.length 0 U.length A ∧
      alnCost (chars P) (chars U) A = c} := ⟨_,A,hA,rfl⟩
  obtain ⟨A,h,cost⟩ := Nat.sInf_mem nonempty
  change alnCost (chars P) (chars U) A = ed P U at cost
  obtain ⟨hh,hl,hch⟩ := h
  cases A with
  | nil => simp at hh
  | cons z zs =>
    have hz : z = (0,0) := by simpa using hh
    subst z
    have hd := offset_cost (chars P) (chars U) (0,0) (P.length,U.length) zs hl hch
    rw [cost] at hd
    dsimp at hd
    omega

private def fragMatch (k : ℕ) (P U : List ℕ) : QKind → Prop
  | .oneE | .allE => ed P U ≤ k
  | .oneH | .allH => U.length = P.length ∧ HammingSumset729.Approximation.distance P U ≤ k

private theorem match_length {k : ℕ} {P U : List ℕ} {κ : QKind} (h : fragMatch k P U κ) :
    P.length ≤ U.length+k ∧ U.length ≤ P.length+k := by
  have gap := length_bounds P U
  cases κ <;> simp only [fragMatch] at h <;> omega

private theorem frag_length (T : List ℕ) (a b : ℕ) (h : b ≤ T.length) :
    (frag T a b).length = b - a := by
  simp [frag]
  omega

private theorem present {k a : ℕ} {P T : List ℕ} {κ : QKind} :
    a ∈ queryPositions k P T κ ↔ ∃ b, a ≤ b ∧ b ≤ T.length ∧ fragMatch k P (frag T a b) κ := by
  have edit : a ∈ Occ k P T ↔ ∃ b, a ≤ b ∧ b ≤ T.length ∧ ed P (frag T a b) ≤ k :=
    ⟨fun h => h.2, fun ⟨b,ha,hb,h⟩ => ⟨ha.trans hb,b,ha,hb,h⟩⟩
  have ham : a ∈ OccH k P T ↔ ∃ b, a ≤ b ∧ b ≤ T.length ∧
      (frag T a b).length = P.length ∧ HammingSumset729.Approximation.distance P (frag T a b) ≤ k := by
    constructor
    · rintro ⟨hlen,hd⟩
      exact ⟨_,Nat.le_add_right a P.length,hlen,by rw [frag_length T _ _ hlen]; omega,hd⟩
    · rintro ⟨b,ha,hb,hl,hr⟩
      rw [frag_length _ _ _ hb] at hl
      have beq : b = a + P.length := by omega
      exact ⟨beq ▸ hb,beq ▸ hr⟩
  cases κ with
  | oneE | allE => exact edit
  | oneH | allH => exact ham

private theorem true_mem {k a : ℕ} {P T : List ℕ} {κ : QKind} :
    a ∈ occurrenceStarts k P T κ ↔ a ∈ queryPositions k P T κ := by
  classical
  simp only [occurrenceStarts, Finset.mem_filter, Finset.mem_range]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  obtain ⟨b,ha,hb,_⟩ := present.mp h
  omega

private theorem frag_nested (T : List ℕ) (lo hi x y : ℕ)
    (hy : y ≤ (frag T lo hi).length) :
    frag (frag T lo hi) x y = frag T (lo+x) (lo+y) := by
  simp only [frag, List.drop_take, List.take_take, List.drop_drop, Nat.add_sub_add_left]
  simp only [frag, List.length_take, List.length_drop] at hy
  rw [min_eq_left (by omega)]

private theorem window_mem {k a lo hi : ℕ} {P T : List ℕ} {κ : QKind} :
    a ∈ windowStarts k P T κ lo hi ↔
      ∃ b, lo ≤ a ∧ a ≤ b ∧ b ≤ min hi T.length ∧ fragMatch k P (frag T a b) κ := by
  classical
  by_cases rangeValid : lo ≤ T.length ∧ lo ≤ hi
  · rw [windowStarts,if_pos rangeValid]
    constructor
    · intro hm
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hm
      obtain ⟨y,hxy,hy,hit⟩ := present.mp (true_mem.mp hx)
      have := frag_nested T lo hi x y hy
      rw [this] at hit
      simp only [frag,List.length_take,List.length_drop] at hy
      exact ⟨lo+y,by omega,by omega,by omega,hit⟩
    · rintro ⟨b,hlo,hab,hb,hit⟩
      have bly : b-lo ≤ (frag T lo hi).length := by simp [frag]; omega
      apply Finset.mem_image.mpr
      refine ⟨a-lo,true_mem.mpr (present.mpr ⟨b-lo,by omega,bly,?_⟩),by omega⟩
      rw [frag_nested T lo hi (a-lo) (b-lo) bly, Nat.add_sub_of_le hlo, Nat.add_sub_of_le (hlo.trans hab)]
      exact hit
  · rw [windowStarts, if_neg rangeValid]
    simp only [Finset.notMem_empty, false_iff, not_exists]
    intro b ⟨hla,hab,hb,_⟩
    omega

private theorem frag_split (W : List ℕ) (i j k : ℕ) (lo : i ≤ j) (hi : j ≤ k) :
    frag W i k = frag W i j++frag W j k := by
  have eq := List.take_add (l:=W.drop i) (i:=j-i) (j:=k-j)
  simpa only [frag,show j-i+(k-j)=k-i by omega,List.drop_drop,show i+(j-i)=j by omega] using eq


private theorem empty_half (s : W) : halfLevel ∅ s=s := by
  induction s using halfLevel.induct ∅ with
  | case1 => rfl
  | case2 _ => rfl
  | case3 _ _ _ hit _ => simp at hit
  | case4 x y xs _ ih => rw [halfLevel]; simp [ih]

private theorem pass_spelling (op : FragmentPass) (s : W) :
    fragmentSpelling (op.apply s)=fragmentSpelling s := by
  cases op with
  | runs =>
    have eq := (shared_recompression_depth [s] 0).1 ∅
    simpa [FragmentPass.apply,nextForest,empty_half] using eq
  | half L =>
    change fragmentSpelling (halfLevel L s)=_
    induction s using halfLevel.induct L with
    | case1 => rfl
    | case2 _ => rfl
    | case3 x y xs hit ih =>
      rw [halfLevel,if_pos hit]
      simpa [fragmentSpelling,ParseSymbol.spell,List.append_assoc] using congrArg (fun t => x.spell++(y.spell++t)) ih
    | case4 x y xs miss ih =>
      rw [halfLevel,if_neg miss]
      exact congrArg (x.spell++·) ih


private theorem path_spelling (L : ℕ → W) (lv n : ℕ) (ops : List FragmentPass)
    (path : CompressionPath L lv ops) (bound : n ≤ ops.length) :
    fragmentSpelling (L (lv+n))=fragmentSpelling (L lv) := by
  induction ops generalizing lv n with
  | nil =>
    obtain rfl : n=0 := by simpa using bound
    rfl
  | cons op ops ih =>
    cases n with
    | zero => rfl
    | succ n =>
      have later := ih (lv+1) n path.2 (by simpa using bound)
      have step : fragmentSpelling (L (lv+1))=fragmentSpelling (L lv) := by rw [path.1,pass_spelling]
      simpa only [Nat.succ_eq_add_one,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using later.trans step

private theorem letter_word (p : List ℕ) (l r : ℕ) (ok : l ≤ r) :
    p=p.take l++frag p l r++p.drop r := by
  have eq := List.take_append_drop (r-l) (p.drop l)
  rw [List.drop_drop,show l+(r-l)=r by omega] at eq
  rw [frag,List.append_assoc,eq,List.take_append_drop]

private theorem eq_empty_of_seeds_empty {t m : ℕ} {A S : Finset ℕ} {raw : ℕ → Finset ℕ}
    (h : RecoveryGeometry t m A S raw) (hs : S = ∅) : A = ∅ := by
  by_contra hn
  have he : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr hn
  let a := A.max' he
  rcases h.covers a (A.max'_mem he) with hseed | ⟨y,hy,hxy,_⟩
  · simp [hs] at hseed
  · exact (not_lt_of_ge (A.le_max' y hy)) hxy

private theorem correct_trace {k : ℕ} {P T out : List ℕ} {κ : QKind}
    {A : Finset ℕ} {a : AnchorTrace} (hA : (A : Set ℕ) = queryPositions k P T κ)
    (h : RecoveryGeometry T.length P.length A a.seeds a.raw)
    (hout : TraceOutput T.length P.length κ a out) : AnswerOK k P T out κ := by
  have pos (x : ℕ) : x ∈ A ↔ x ∈ queryPositions k P T κ := by
    change x ∈ (A : Set ℕ) ↔ _
    rw [hA]
  have single (hs : (out = [] ∧ a.seeds = ∅) ∨ ∃ x ∈ a.seeds, out = [x]) :
      (out = [] ∧ queryPositions k P T κ = ∅) ∨ ∃ x ∈ queryPositions k P T κ, out = [x] := by
    rcases hs with ⟨ho, hz⟩ | ⟨x,hx,ho⟩
    · exact Or.inl ⟨ho, by rw [← hA, eq_empty_of_seeds_empty h hz, Finset.coe_empty]⟩
    · exact Or.inr ⟨x,(pos x).mp (h.seeds_sound hx),ho⟩
  have allout (hp : out.Perm (recoveryOutput T.length P.length a.seeds a.raw)) :
      out.Nodup ∧ ∀ x, x ∈ out ↔ x ∈ queryPositions k P T κ := by
    obtain ⟨nd, source,_,_⟩ := sparse_block_recovery T.length P.length A a.seeds a.raw h
    exact ⟨hp.nodup_iff.mpr nd, fun x => hp.mem_iff.trans ((source x).trans (pos x))⟩
  cases κ with
  | oneH | oneE => exact single hout
  | allH | allE => exact allout hout

private theorem cols_rev (w : Cols) : firstWord w.reverse=(firstWord w).reverse ∧
    secondWord w.reverse=(secondWord w).reverse ∧ edits w.reverse=edits w := by
  have project (f : EditCol → Word) (single : ∀ c,(f c).reverse=f c) :
      ∀ z : Cols, z.reverse.flatMap f=(z.flatMap f).reverse := by
    intro z
    induction z with
    | nil => simp
    | cons h t ih => simp [List.reverse_cons,List.reverse_append,ih,single]
  exact ⟨project _ (fun c => by cases c <;> rfl) _,project _ (fun c => by cases c <;> rfl) _,
    by simp [edits,List.filter_reverse]⟩
private theorem ed_reversed (x y : Word) : ed x.reverse y.reverse=ed x y := by
  have one (u v : Word) : ed u.reverse v.reverse ≤ ed u v := by
    obtain ⟨z,l,r,c⟩ := optimal_cols u v
    obtain ⟨a,b,cost⟩ := cols_rev z
    have result := ed_le_cols z.reverse
    rwa [a,b,l,r,cost,c] at result
  exact Nat.le_antisymm (one _ _) (by simpa using one x.reverse y.reverse)
private theorem ed_join (a x b y : Word) : ed (a++b) (x++y) ≤ ed a x+ed b y := by
  obtain ⟨u,ul,ur,uc⟩ := optimal_cols a x
  obtain ⟨v,vl,vr,vc⟩ := optimal_cols b y
  have h := ed_le_cols (u++v)
  rwa [left_app,right_app,score_snoc,ul,ur,vl,vr,uc,vc] at h
private theorem hd_join (a x b y : Word) (ax : a.length=x.length) : hd (a++b) (x++y)=hd a x+hd b y := by
  simp [hd,HammingSumset729.Approximation.distance,List.zip_append ax]
private theorem hd_reversed (x y : Word) (eq : x.length=y.length) : hd x.reverse y.reverse=hd x y := by
  induction x generalizing y with
  | nil => cases y <;> simp_all [hd,HammingSumset729.Approximation.distance]
  | cons a xs ih =>
    cases y with
    | nil => simp at eq
    | cons b ys =>
      have len : xs.length=ys.length := by simpa using eq
      rw [List.reverse_cons,List.reverse_cons,hd_join _ _ _ _ (by simpa using len),ih ys len]
      have h := hd_join [a] [b] xs ys rfl
      simpa only [List.singleton_append,Nat.add_comm] using h.symm

private theorem reverse_pair (κ : QKind) (k : ℕ) (p l q r : Word) :
    pairMatch κ k p.reverse l.reverse q r ↔ pairMatch κ k p l q r := by
  cases κ with
  | oneE | allE => simp [pairMatch,ed_reversed]
  | oneH | allH =>
    by_cases h : p.length=l.length
    · simp [pairMatch,←show hd=HammingSumset729.Approximation.distance from rfl,hd_reversed _ _ h,h]
    · simp [pairMatch,Ne.symm h]

private def prefixes (κ : QKind) (k : ℕ) (P L Q R : Word) :=
  ∃ x≤L.length, ∃ y≤R.length, pairMatch κ k P (L.take x) Q (R.take y)

private theorem rectangle_semantics (κ : QKind) (k : ℕ) (P : Word) (p t : W) (alpha reach slot id : ℕ) :
    id∈queryAt κ k P p t alpha reach slot ↔
      id∈ids t alpha ∧ prefixes κ k (P.take (splitAtSlot p alpha slot)).reverse (runAnchorWords t id reach).1.reverse
        (P.drop (splitAtSlot p alpha slot)) (runAnchorWords t id reach).2 := by
  let db:=ids t alpha
  let left:=fun i => (runAnchorWords t i reach).1.reverse
  let right:=fun i => (runAnchorWords t i reach).2
  let a:=(P.take (splitAtSlot p alpha slot)).reverse
  let b:=P.drop (splitAtSlot p alpha slot)
  have unique : db.Nodup := by
    classical
    exact Finset.nodup_toList _
  have la : a.length ≤ P.length := by simp [a]
  have lb : b.length ≤ P.length := by simp [b]
  have H (kind : QKind) (iskind : kind=.oneH ∨ kind=.allH) :
      id∈queryAt kind k P p t alpha reach slot ↔ id∈db ∧ prefixes kind k a (left id) b (right id) := by
    have spec := (indexed_two_sided_hamming_nesting db unique Set.univ left right P.length k a b la lb).1 id
    have equivalence : prefixes kind k a (left id) b (right id) ↔
        a.length ≤ (left id).length ∧ b.length ≤ (right id).length ∧
        hd a ((left id).take a.length)+hd b ((right id).take b.length) ≤ k := by
      constructor
      · rintro ⟨l,lf,r,rf,matched⟩
        have good : ((left id).take l).length=a.length ∧ ((right id).take r).length=b.length ∧
            hd a ((left id).take l)+hd b ((right id).take r) ≤ k := by rcases iskind with rfl|rfl <;> exact matched
        rw [List.length_take_of_le lf,List.length_take_of_le rf] at good
        obtain ⟨rfl,rfl,good⟩ := good
        exact ⟨lf,rf,good⟩
      · rintro ⟨l,r,good⟩
        refine ⟨a.length,l,b.length,r,?_⟩
        rcases iskind with rfl|rfl <;> exact ⟨List.length_take_of_le l,List.length_take_of_le r,good⟩
    rw [equivalence]
    rcases iskind with rfl|rfl <;> simpa only [queryAt,Set.mem_univ,true_and] using spec
  cases κ with
  | oneH => exact H _ (Or.inl rfl)
  | allH => exact H _ (Or.inr rfl)
  | oneE | allE =>
    have spec := (indexed_two_sided_edit_nesting db unique Set.univ left right P.length k a b la lb).1 id
    simpa only [queryAt,prefixes,pairMatch,Set.mem_univ,true_and] using spec

private theorem take_left_window (T : Word) {lo c d : ℕ} (lc : lo≤c) (cf : c≤T.length) (ok : d≤c-lo) :
    (frag T lo c).reverse.take d=(frag T (c-d) c).reverse := by
  have split := frag_split T lo (c-d) c (by omega) (by omega)
  rw [split,List.reverse_append]
  have len : (frag T (c-d) c).reverse.length=d := by rw [List.length_reverse,frag_length _ _ _ cf];omega
  simpa only [len] using (List.take_left (l₁:=(frag T (c-d) c).reverse) (l₂:=(frag T lo (c-d)).reverse))
private theorem take_right_window (T : Word) {c hi d : ℕ} (ch : c≤hi) (hf : hi≤T.length) (ok : d≤hi-c) :
    (frag T c hi).take d=frag T c (c+d) := by
  have split := frag_split T c (c+d) hi (by omega) (by omega)
  rw [split]
  have len : (frag T c (c+d)).length=d := by rw [frag_length _ _ _ (by omega)];omega
  simpa only [len] using (List.take_left (l₁:=frag T c (c+d)) (l₂:=frag T (c+d) hi))

private theorem raw_witness (κ : QKind) (k : ℕ) (P T : Word) (cut lo c hi : ℕ)
    (lc : lo≤c) (ch : c≤hi) (hf : hi≤T.length) :
    prefixes κ k (P.take cut).reverse (frag T lo c).reverse (P.drop cut) (frag T c hi) ↔
      ∃ a b, Witness κ k P T cut lo c hi a b := by
  constructor
  · rintro ⟨u,ub,v,vb,hit⟩
    rw [List.length_reverse,frag_length T _ _ (by omega)] at ub
    rw [frag_length _ _ _ hf] at vb
    rw [take_left_window _ lc (by omega) ub,take_right_window _ ch hf vb] at hit
    exact ⟨c-u,c+v,by omega,by omega,by omega,by omega,(reverse_pair _ _ _ _ _ _).mp hit⟩
  · rintro ⟨a,b,la,ac,cb,bh,hit⟩
    refine ⟨c-a,by rw [List.length_reverse,frag_length _ _ _ (by omega)];omega,b-c,by rw [frag_length _ _ _ hf];omega,?_⟩
    rw [take_left_window _ lc (by omega) (by omega),take_right_window _ ch hf (by omega),
      show c-(c-a)=a by omega,show c+(b-c)=b by omega]
    exact (reverse_pair _ _ _ _ _ _).mpr hit

private def loWall (t : W) (id reach : ℕ) := rawBoundary t (localRunLeft t id reach)
private def hiWall (t : W) (id reach : ℕ) := rawBoundary t (localRunRight t id reach+1)

private theorem wall_mono (s : W) {i j : ℕ} (le : i ≤ j) : rawBoundary s i ≤ rawBoundary s j := by
  have h := List.take_add (l:=s) (i:=i) (j:=j-i)
  rw [show i+(j-i)=j by omega] at h
  simp [rawBoundary,h,fragmentSpelling]
private theorem wall_cap (s : W) (i : ℕ) : rawBoundary s i ≤ (fragmentSpelling s).length := by
  have eq := congrArg (fun w : W => (fragmentSpelling w).length) (List.take_append_drop i s)
  change (fragmentSpelling (s.take i++s.drop i)).length=_ at eq
  simp only [fragmentSpelling,List.flatMap_append,List.length_append] at eq
  change (List.flatMap ParseSymbol.spell (s.take i)).length+(List.flatMap ParseSymbol.spell (s.drop i)).length=(List.flatMap ParseSymbol.spell s).length at eq
  change (List.flatMap ParseSymbol.spell (s.take i)).length ≤ (List.flatMap ParseSymbol.spell s).length
  omega

private theorem table_span (s : W) (i r : ℕ) :
    loWall s i r≤rawBoundary s (i+1) ∧ rawBoundary s (i+1)≤hiWall s i r ∧
      hiWall s i r ≤ (fragmentSpelling s).length := by
  let L:=(Finset.Icc 0 i).filter (fun j => (tokenRunChanges s j i).card ≤ r)
  let R:=(Finset.Icc i (max i (s.length-1))).filter (fun j => (tokenRunChanges s i j).card ≤ r)
  have pl : i∈L := Finset.mem_filter.mpr ⟨by simp,by simp [tokenRunChanges]⟩
  have pr : i∈R := Finset.mem_filter.mpr ⟨by simp,by simp [tokenRunChanges]⟩
  have lo : localRunLeft s i r ≤ i := Finset.min'_le L i pl
  have hi : i ≤localRunRight s i r := Finset.le_max' R i pr
  exact ⟨wall_mono s (by omega),wall_mono s (by omega),wall_cap s _⟩

private theorem id_mem (t : W) (alpha i : ℕ) :
    i∈ids t alpha ↔ i<t.length ∧ RunBoundaryAnchor t i alpha := by
  classical
  simp [ids]

private theorem anchor_rectangle (κ : QKind) (k : ℕ) (P : Word) (p t : W) (alpha reach slot id : ℕ) :
    id∈queryAt κ k P p t alpha reach slot ↔ id∈ids t alpha ∧
      ∃ a b, Witness κ k P (fragmentSpelling t) (splitAtSlot p alpha slot)
        (loWall t id reach) (rawBoundary t (id+1)) (hiWall t id reach) a b := by
  obtain ⟨lc,ch,hf⟩ := table_span t id reach
  rw [rectangle_semantics]
  exact and_congr_right (fun _ => raw_witness κ k P (fragmentSpelling t) _ _ _ _ lc ch hf)

private theorem witness_sound (κ : QKind) (k : ℕ) (P T : Word) {cut lo c hi a b : ℕ}
    (cutcap : cut≤P.length) (hicap : hi≤T.length) (h : Witness κ k P T cut lo c hi a b) :
    a∈shortHits κ k P T cut c ∧ a+cut≤c+k ∧ c≤a+cut+k := by
  obtain ⟨_,ac,cb,bh,hit⟩ := h
  let L:=P.take cut
  let R:=P.drop cut
  let X:=frag T a c
  let Y:=frag T c b
  have l : L.length=cut := List.length_take_of_le cutcap
  have r : R.length=P.length-cut := List.length_drop
  have x : X.length=c-a := frag_length _ _ _ (by omega)
  have y : Y.length=b-c := frag_length _ _ _ (by omega)
  have g : fragMatch k P (frag T a b) κ ∧ L.length ≤ X.length+k ∧ X.length ≤ L.length+k ∧ Y.length≤R.length+k := by
    have pe : L++R=P := List.take_append_drop .. 
    have te : frag T a b=X++Y := frag_split T a c b ac cb
    cases κ with
    | oneE | allE =>
      change ed L X+ed R Y≤k at hit
      change ed P (frag T a b)≤k ∧ _
      rw [←pe,te]
      have m := ed_join L X R Y
      have u := length_bounds L X
      have v := length_bounds R Y
      omega
    | oneH | allH =>
      obtain ⟨xl,yl,d⟩ : X.length=L.length ∧ Y.length=R.length ∧ hd L X+hd R Y≤k := hit
      change ((frag T a b).length=P.length ∧ hd P (frag T a b)≤k) ∧ _
      rw [←pe,te,List.length_append,List.length_append,hd_join _ _ _ _ xl.symm]
      omega
  obtain ⟨good,leftGap,rightGap,rightLen⟩ := g
  refine ⟨window_mem.mpr ⟨b,?_,by omega,?_,good⟩,by omega,by omega⟩
  · dsimp [searchLo]; omega
  · dsimp [searchHi]; omega

private theorem hits_sound (κ : QKind) (k : ℕ) (P T : Word) (cut c : ℕ) :
    shortHits κ k P T cut c ⊆ occurrenceStarts k P T κ := by
  intro a ha
  obtain ⟨b,_,h,h',hit⟩ := window_mem.mp ha
  exact true_mem.mpr (present.mpr ⟨b,h,by omega,hit⟩)

private theorem known_spelling (ops : List FragmentPass) (L : ℕ → W) (w : Word) (v : ℕ)
    (h : CompressionPath L 0 ops) (base : L 0=w.map ParseSymbol.letter) (bound : v≤ops.length) :
    fragmentSpelling (L v)=w := by
  have eq := path_spelling L 0 v ops h bound
  simpa [base,fragmentSpelling,List.flatMap_map,ParseSymbol.spell] using eq

private theorem slot_cap (P : Word) (p : W) (sp : fragmentSpelling p=P) (alpha slot : ℕ) :
    splitAtSlot p alpha slot ≤ P.length := sp ▸ wall_cap p _

private theorem record_mem (κ : QKind) (k v : ℕ) (P : Word) (p t : W) (alpha reach : ℕ) (r : SplitRecord) :
    r∈records κ k v P p t alpha reach ↔ ∃ slot<(slots p alpha).length, ∃ id∈queryAt κ k P p t alpha reach slot,
      r=(slot,v,rawBoundary t (id+1)) := by
  classical
  simp only [records,Finset.mem_biUnion,Finset.mem_range,Finset.mem_image,Finset.mem_filter,List.mem_toFinset]
  constructor
  · rintro ⟨slot,ok,id,⟨_,hit⟩,eq⟩
    exact ⟨slot,ok,id,hit,eq.symm⟩
  · rintro ⟨slot,ok,id,hit,eq⟩
    exact ⟨slot,ok,id,⟨((anchor_rectangle ..).mp hit).1,hit⟩,eq.symm⟩

private def LocalAnchorCase (κ : QKind) (k : ℕ) (P T : Word) (p t : W) (alpha reach : ℕ) :=
  ∀ (X A B : Word), T=A++X++B → fragMatch k P X κ →
    (∃ (pi ti a b : ℕ), pi∈patternSplitNodes p alpha ∧ ti∈ids t alpha ∧
       rawBoundary p (pi+1)=a ∧ rawBoundary t (ti+1)=A.length+b ∧
       a≤P.length ∧ b≤X.length ∧ pairMatch κ k (P.take a) (X.take b) (P.drop a) (X.drop b) ∧
       X.take b <:+ (runAnchorWords t ti reach).1 ∧ X.drop b <+: (runAnchorWords t ti reach).2) ∨
    ∃ d, A.length<d ∧ d<A.length+P.length ∧ d∈queryPositions k P T κ

private theorem obtain_raw_slot (p : W) (alpha pi : ℕ) (sel : pi∈patternSplitNodes p alpha) :
    ∃ j<(slots p alpha).length, splitAtSlot p alpha j=rawBoundary p (pi+1) := by
  classical
  have mem : pi∈slots p alpha := by simpa [slots] using sel
  obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp mem
  exact ⟨i,hi,by simp [splitAtSlot,List.getD_eq_getElem?_getD,hi,eq]⟩

private theorem first_last (s : Word) (n : ℕ) : frag s 0 n=s.take n ∧ frag s n s.length=s.drop n := by
  exact ⟨by simp [frag],by simp [frag]⟩

private theorem trace_cover (κ : QKind) (k v : ℕ) (P T : Word) (p t : W) (alpha reach : ℕ)
    (textEq : fragmentSpelling t=T) (cover : LocalAnchorCase κ k P T p t alpha reach) :
    ∀ a∈occurrenceStarts k P T κ, a∈(trace κ k v P T p t alpha reach).seeds ∨
      ∃ b∈occurrenceStarts k P T κ, a<b ∧ b<a+P.length := by
  classical
  intro a ha
  obtain ⟨b,ab,bt,hit⟩ := present.mp (true_mem.mp ha)
  let A:=T.take a
  let X:=frag T a b
  let B:=T.drop b
  have alen : A.length=a := List.length_take_of_le (by omega)
  have xlen : X.length=b-a := frag_length _ _ _ bt
  rcases cover X A B (letter_word T a b ab) hit with split|shift
  · left
    obtain ⟨pi,id,cut,d,pc,tc,praw,traw,cutcap,dcap,matched,l,r⟩ := split
    obtain ⟨j,jok,jcut⟩ := obtain_raw_slot p alpha pi pc
    have sc : splitAtSlot p alpha j=cut := jcut.trans praw
    rw [alen] at traw
    let c:=rawBoundary t (id+1)
    let lo:=loWall t id reach
    let hi:=hiWall t id reach
    have cs : c=a+d := traw
    obtain ⟨lc,ch,hf⟩ := table_span t id reach
    change lo≤c at lc
    change c≤hi at ch
    change hi≤(fragmentSpelling t).length at hf
    rw [textEq] at hf
    have lu : (runAnchorWords t id reach).1=frag T lo c := by change frag (fragmentSpelling t) lo c=_;rw [textEq]
    have ru : (runAnchorWords t id reach).2=frag T c hi := by change frag (fragmentSpelling t) c hi=_;rw [textEq]
    rw [lu] at l
    rw [ru] at r
    have leftLen := l.length_le
    have rightLen := r.length_le
    rw [List.length_take_of_le dcap,frag_length _ _ _ (by omega)] at leftLen
    rw [List.length_drop,frag_length _ _ _ hf] at rightLen
    have lx : X.take d=frag T a c := by
      have z := frag_nested T a b 0 d dcap
      change frag X 0 d=frag T (a+0) (a+d) at z
      simpa only [(first_last X d).1,Nat.add_zero,←cs] using z
    have rx : X.drop d=frag T c b := by
      have z := frag_nested T a b d X.length le_rfl
      change frag X d X.length=frag T (a+d) (a+X.length) at z
      rw [(first_last X d).2,←cs,xlen,Nat.add_sub_of_le ab] at z
      exact z
    rw [lx,rx] at matched
    have witness : Witness κ k P T cut lo c hi a b := ⟨by omega,by omega,by omega,by omega,matched⟩
    have returned : id∈queryAt κ k P p t alpha reach j := by
      apply (anchor_rectangle ..).mpr
      exact ⟨tc,a,b,by rw [sc,textEq];exact witness⟩
    apply Finset.mem_biUnion.mpr
    refine ⟨(j,v,c),(record_mem ..).mpr ⟨j,jok,id,returned,rfl⟩,?_⟩
    change a∈shortHits κ k P T (splitAtSlot p alpha j) c
    rw [sc]
    exact (witness_sound κ k P T cutcap hf witness).1
  · right
    obtain ⟨d,l,r,m⟩ := shift
    rw [alen] at l r
    exact ⟨d,true_mem.mpr m,l,r⟩

private theorem actual_trace (κ : QKind) (k v : ℕ) (P T : Word) (p t : W) (alpha reach : ℕ)
    (hk : k<P.length) (sp : fragmentSpelling p=P) (st : fragmentSpelling t=T)
    (localProof : LocalAnchorCase κ k P T p t alpha reach) :
    Result κ k P T (trace κ k v P T p t alpha reach) := by
  classical
  let tr:=trace κ k v P T p t alpha reach
  let A:=occurrenceStarts k P T κ
  have hs : tr.seeds⊆A := by
    intro x hx
    obtain ⟨r,_,mem⟩ := Finset.mem_biUnion.mp hx
    exact hits_sound κ k P T _ _ mem
  have complete := trace_cover κ k v P T p t alpha reach st localProof
  have ⟨recovery,size⟩ := window_search_geometry k P T κ hk tr.seeds hs complete
  have facts (r : SplitRecord) (mem : r∈tr.records) :
      r.1<tr.slots ∧ r.2.1<tr.levels ∧ tr.owner r ∈ A ∧ tr.owner r+tr.splitPos r.1≤r.2.2+k ∧
        r.2.2≤tr.owner r+tr.splitPos r.1+k ∧ (tr.hits r).card≤4*k+1 := by
    obtain ⟨j,jok,id,hit,rfl⟩ := (record_mem ..).mp mem
    let cut:=splitAtSlot p alpha j
    let center:=rawBoundary t (id+1)
    have cc : cut≤P.length := slot_cap P p sp alpha j
    obtain ⟨_,x,y,hits⟩ := (anchor_rectangle ..).mp hit
    rw [st] at hits
    have cap := (table_span t id reach).2.2
    rw [st] at cap
    obtain ⟨mem,left,right⟩ := witness_sound κ k P T cc cap hits
    have ex : ∃ a∈shortHits κ k P T cut center, a+cut ≤ center+k ∧ center ≤ a+cut+k :=
      ⟨x,mem,left,right⟩
    have own : recordOwner κ k P T cut center=Nat.find ex := by simp [recordOwner,ex]
    have known := Nat.find_spec ex
    change j<(slots p alpha).length ∧ v<v+1 ∧ recordOwner κ k P T cut center ∈ A ∧
      recordOwner κ k P T cut center+cut≤center+k ∧ center≤recordOwner κ k P T cut center+cut+k ∧
      (shortHits κ k P T cut center).card ≤ 4*k+1
    rw [own]
    exact ⟨jok,by omega,hits_sound κ k P T _ _ known.1,known.2.1,known.2.2,
      size _ _ (by dsimp [searchHi,searchLo]; omega)⟩
  have geom : AnchorGeometry k A tr :=
    ⟨fun r h => (facts r h).1,fun r h => (facts r h).2.1,fun r h => (facts r h).2.2.1,
     fun r h => (facts r h).2.2.2.1,fun r h => (facts r h).2.2.2.2.1,fun r h => (facts r h).2.2.2.2.2⟩
  obtain ⟨records,work⟩ := anchor_record_charging k T.length P.length A tr geom recovery
  obtain ⟨nd,enumerated,visits,reported⟩ := sparse_block_recovery T.length P.length A tr.seeds tr.raw recovery
  have nonempty : tr.seeds.Nonempty ↔ A.Nonempty := by
    constructor
    · rintro ⟨x,mem⟩
      exact ⟨x, hs mem⟩
    · intro non
      rcases recovery.covers (A.max' non) (A.max'_mem non) with seed|⟨y,ym,lt,_⟩
      · exact ⟨_,seed⟩
      · exact False.elim ((not_lt_of_ge (A.le_max' y ym)) lt)
  have Aset : (A : Set ℕ)=queryPositions k P T κ := Set.ext (fun _ => true_mem)
  exact ⟨geom,recovery,records,work,nd,fun x => (enumerated x).trans true_mem,visits,reported,nonempty,
    fun _ h => correct_trace Aset recovery h⟩

private def PatternCases (κ : QKind) (k : ℕ) (P : Word) (ops : List FragmentPass)
    (layer : ℕ → W) (alpha reach : ℕ) {w : ℕ} (ω : ℕ → BitVec w) : Prop :=
  ∃ (steps : ℕ) (qs I : List (ℕ × ℕ)) (v : ℕ),
    PatternRun P k ops layer alpha ω steps qs I v ∧
    ∀ (T : Word) (TL : ℕ → W), CompressionPath TL 0 ops → TL 0=T.map ParseSymbol.letter →
      (TL ops.length).length≤1 → LocalAnchorCase κ k P T (layer v) (TL v) alpha reach

private theorem pattern_cases_E (P : List ℕ) (k : ℕ) (ops : List FragmentPass)
    (layer : ℕ → List ParseSymbol) (hk : 0<k) (hm : k<P.length)
    (path : CompressionPath layer 0 ops) (base : layer 0=P.map ParseSymbol.letter)
    (finished : (layer ops.length).length ≤ 1) (w : ℕ)
    (width : 6*Nat.clog 2 (P.length+max 1 ops.length+3) ≤ w) (ω : ℕ → BitVec w) (κ : QKind) (kind : κ=.oneE ∨ κ=.allE) :
    let lam:=max 1 ops.length
    let cap:=5*k*lam
    let beta:=(cap+k)*(2*ops.length+1)+k
    let alpha:=beta+13*k+2
    let reach:=cap*(2*ops.length+1)+2*beta
    PatternCases κ k P ops layer alpha reach ω := by
  obtain ⟨step,qs,I,v,h1,h2,h3,h4,h5,h6,h7,h8,h9,handle⟩ :=
    native_local_edit_anchors P k ops layer hk hm path base finished w width ω
  refine ⟨step,qs,I,v,⟨h1,h2,h3,h4,h5,h6,h7,h8,h9⟩,?_⟩
  intro T TL op t0 tf X A B eq hit
  subst T
  have kost : ed P X ≤ k := by rcases kind with rfl|rfl <;> exact hit
  rcases handle X A B TL kost op t0 tf with anchor|shift
  · left
    obtain ⟨pi,ti,a,b,s,pc,tc,_,tag,praw,traw,_,acap,_,bcap,cost,_,_,l,r⟩ := anchor
    have tv : ti < (TL v).length := by
      by_contra! h
      rw [List.getElem?_eq_none h] at tag
      contradiction
    rw [(first_last P a).1,(first_last P a).2,(first_last X b).1,(first_last X b).2] at cost
    rw [(first_last X b).1] at l
    rw [(first_last X b).2] at r
    refine ⟨pi,ti,a,b,pc,(id_mem ..).mpr ⟨tv,tc⟩,praw,traw,acap,bcap,?_,l,r⟩
    rcases kind with rfl|rfl <;> exact cost.le.trans kost
  · right
    obtain ⟨a,l,r,_,_,yes⟩ := shift
    refine ⟨a,l,r,?_⟩
    rcases kind with rfl|rfl <;> exact yes
private theorem pattern_cases_H (P : List ℕ) (k : ℕ) (ops : List FragmentPass)
    (layer : ℕ → List ParseSymbol) (hk : 0<k) (hm : k<P.length)
    (path : CompressionPath layer 0 ops) (base : layer 0=P.map ParseSymbol.letter)
    (finished : (layer ops.length).length ≤ 1) (w : ℕ)
    (width : 6*Nat.clog 2 (P.length+max 1 ops.length+3) ≤ w) (ω : ℕ → BitVec w) (κ : QKind) (kind : κ=.oneH ∨ κ=.allH) :
    let lam:=max 1 ops.length
    let cap:=5*k*lam
    let beta:=(cap+k)*(2*ops.length+1)+k
    let alpha:=beta+13*k+2
    let reach:=cap*(2*ops.length+1)+2*beta
    PatternCases κ k P ops layer alpha reach ω := by
  obtain ⟨step,qs,I,v,h1,h2,h3,h4,h5,h6,h7,h8,h9,handle⟩ :=
    native_local_hamming_anchors P k ops layer hk hm path base finished w width ω
  refine ⟨step,qs,I,v,⟨h1,h2,h3,h4,h5,h6,h7,h8,h9⟩,?_⟩
  intro T TL op t0 tf X A B eq hit
  subst T
  have mlen : X.length=P.length := by rcases kind with rfl|rfl <;> exact hit.1
  have kost : hd P X ≤ k := by rcases kind with rfl|rfl <;> exact hit.2
  rcases handle X A B TL mlen kost op t0 tf with anchor|shift
  · left
    obtain ⟨pi,ti,a,b,s,pc,tc,_,tag,praw,traw,_,acap,_,bcap,ab,cost,_,_,l,r⟩ := anchor
    have tv : ti < (TL v).length := by
      by_contra! h
      rw [List.getElem?_eq_none h] at tag
      contradiction
    rw [(first_last P a).1,(first_last P a).2,(first_last X b).1,(first_last X b).2] at cost
    rw [(first_last X b).1] at l
    rw [(first_last X b).2] at r
    refine ⟨pi,ti,a,b,pc,(id_mem ..).mpr ⟨tv,tc⟩,praw,traw,acap,bcap,?_,l,r⟩
    have leftEq : (X.take b).length=(P.take a).length := by rw [List.length_take_of_le bcap,List.length_take_of_le acap,ab]
    have rightEq : (X.drop b).length=(P.drop a).length := by simp [mlen,ab]
    rcases kind with rfl|rfl <;> exact ⟨leftEq,rightEq,cost.le.trans kost⟩
  · right
    obtain ⟨a,l,r,_,_,yes⟩ := shift
    refine ⟨a,l,r,?_⟩
    rcases kind with rfl|rfl <;> exact yes
theorem solution (P : List ℕ) (k : ℕ) (ops : List FragmentPass)
    (layer : ℕ → List ParseSymbol) (hk : 0<k) (hm : k<P.length)
    (path : CompressionPath layer 0 ops) (base : layer 0=P.map ParseSymbol.letter)
    (finished : (layer ops.length).length ≤ 1) (w : ℕ)
    (width : 6*Nat.clog 2 (P.length+max 1 ops.length+3) ≤ w) (ω : ℕ → BitVec w) (κ : QKind) :
    let lam:=max 1 ops.length
    let cap:=5*k*lam
    let beta:=(cap+k)*(2*ops.length+1)+k
    let alpha:=beta+13*k+2
    let reach:=cap*(2*ops.length+1)+2*beta
    ∃ (steps : ℕ) (qs I : List (ℕ × ℕ)) (v : ℕ),
      PatternRun P k ops layer alpha ω steps qs I v ∧
      ∀ (T : List ℕ) (TL : ℕ → List ParseSymbol), CompressionPath TL 0 ops →
        TL 0=T.map ParseSymbol.letter → (TL ops.length).length≤1 →
        Result κ k P T (AnchorRect.trace κ k v P T (layer v) (TL v) alpha reach) := by
  let lam:=max 1 ops.length
  let cap:=5*k*lam
  let beta:=(cap+k)*(2*ops.length+1)+k
  let alpha:=beta+13*k+2
  let reach:=cap*(2*ops.length+1)+2*beta
  have cases' : PatternCases κ k P ops layer alpha reach ω := by
    cases κ with
    | oneE => exact pattern_cases_E P k ops layer hk hm path base finished w width ω _ (Or.inl rfl)
    | allE => exact pattern_cases_E P k ops layer hk hm path base finished w width ω _ (Or.inr rfl)
    | oneH => exact pattern_cases_H P k ops layer hk hm path base finished w width ω _ (Or.inl rfl)
    | allH => exact pattern_cases_H P k ops layer hk hm path base finished w width ω _ (Or.inr rfl)
  obtain ⟨step,qs,I,v,pattern,answer⟩ := cases'
  refine ⟨step,qs,I,v,pattern,?_⟩
  intro T TL tpath t0 tf
  have vlim : v≤ops.length := pattern.2.2.2.2.2.2.1
  exact actual_trace κ k v P T (layer v) (TL v) alpha reach hm (known_spelling ops layer P v path base vlim)
    (known_spelling ops TL T v tpath t0 vlim) (answer T TL tpath t0 tf)
