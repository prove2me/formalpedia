-- Prove2me | solution 1 for DynApproxIdx.Main.indexed_errata_slice_lce
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T17:18:28.434074+00:00
-- url     : https://prove2.me/submissions/8b3d1377-5168-416d-81e9-7b5f7ac3ca07

import Definitions.hex_7b.hex_71.Def_DynApproxIdx_Main_ErrataSliceLCE
import Theorems.hex_e2.hex_06.Thm_DynApproxIdx_Main_indexed_named_fragment_lce
open DynApproxIdx.Main ErrataSliceLCE ErrataDivergence IndexedFragmentKeys NamedFragmentLCE
private theorem lcp_clip (a b : Word) (n : ℕ) :
    lcp (a.take n) (b.take n)=min n (lcp a b) := by
  induction n generalizing a b with
  | zero => simp [lcp]
  | succ n ih =>
    cases a with
    | nil => simp [lcp]
    | cons x a =>
      cases b with
      | nil => simp [lcp]
      | cons y b =>
        by_cases h : x=y <;> simp [lcp,h,ih] <;> omega
private theorem lcp_split (a b : Word) (n : ℕ) (ha : n ≤ a.length) (hb : n ≤ b.length) :
    lcp a b = if lcp (a.take n) (b.take n) < n then lcp (a.take n) (b.take n)
      else n+lcp (a.drop n) (b.drop n) := by
  induction n generalizing a b with
  | zero => simp [lcp]
  | succ n ih =>
    cases a with
    | nil => simp at ha
    | cons x a =>
      cases b with
      | nil => simp at hb
      | cons y b =>
        by_cases h : x=y
        · subst y
          simp only [lcp,ite_true,List.take_succ_cons,List.drop_succ_cons]
          have e := ih a b (by simpa using ha) (by simpa using hb)
          split at e <;> split <;> omega
        · simp [lcp,h]
private theorem valid_adv (base : ℕ → Word) (s : Slice) (ss : List Slice) (n : ℕ)
    (le : n ≤ s.size) (v : ∀ a ∈ s::ss, valid base a) :
    ∀ a ∈ advance s ss n, valid base a := by
  have va := v s (by simp)
  have rest (a : Slice) (h : a ∈ ss) := v a (by simp [h])
  unfold advance
  split
  · exact rest
  · intro a h
    rcases List.mem_cons.mp h with rfl|h
    · unfold valid at va ⊢; dsimp;omega
    · exact rest a h
private theorem spelled_size (base : ℕ → Word) (x : Slice) (v : valid base x) :
    (word base x).length=x.size := by
  unfold valid at v
  simp [word]; omega
private theorem split_take (base : ℕ → Word) (x : Slice) (xs : List Slice) (n : ℕ)
    (h : n ≤ x.size) (v : valid base x) :
    (spell base (x::xs)).take n=((base x.doc).drop x.start).take n := by
  change ((word base x)++_).take n=_
  rw [List.take_append_of_le_length (by rw [spelled_size _ _ v];exact h)]
  simp [word,List.take_take,Nat.min_eq_left h]
private theorem split_drop (base : ℕ → Word) (x : Slice) (xs : List Slice) (n : ℕ)
    (h : n ≤ x.size) (v : valid base x) :
    (spell base (x::xs)).drop n=spell base (advance x xs n) := by
  change ((word base x)++spell base xs).drop n=_
  by_cases eq : n=x.size
  · rw [←spelled_size _ _ v] at eq
    simpa [advance,eq,spelled_size _ _ v] using List.drop_left (word base x) (spell base xs)
  · rw [List.drop_append,spelled_size _ _ v,Nat.sub_eq_zero_of_le h,List.drop_zero]
    simp [spelled_size _ _ v,Nat.sub_eq_zero_of_le h,advance,eq,spell,word,List.drop_take,List.drop_drop,Nat.add_comm]
private theorem scan_correct (base : ℕ → Word) (cmp : Slice → Slice → ℕ)
    (correct : ∀ x y, valid base x → valid base y →
       cmp x y=lcp ((base x.doc).drop x.start) ((base y.doc).drop y.start))
    (fuel : ℕ) (a b : List Slice) (space : a.length+b.length ≤ fuel)
    (va : ∀ x∈a,valid base x) (vb : ∀ y∈b,valid base y) :
    (scan cmp fuel a b).1=lcp (spell base a) (spell base b) ∧ (scan cmp fuel a b).2 ≤ a.length+b.length := by
  induction fuel generalizing a b with
  | zero =>
    have : a=[] := List.length_eq_zero_iff.mp (by omega)
    subst a;simp [scan,spell,lcp]
  | succ f ih =>
    cases a with
    | nil => simp [scan,spell,lcp]
    | cons x xs =>
      cases b with
      | nil => simp [scan,spell,lcp]
      | cons y ys =>
        let n := min x.size y.size
        have nx : n ≤ x.size := Nat.min_le_left .. 
        have ny : n ≤ y.size := Nat.min_le_right ..
        have vx := va x (by simp)
        have vy := vb y (by simp)
        have cut := lcp_split (spell base (x::xs)) (spell base (y::ys)) n
          (by simpa [spell,spelled_size base x vx] using (show n ≤ x.size+(spell base xs).length by omega))
          (by simpa [spell,spelled_size base y vy] using (show n ≤ y.size+(spell base ys).length by omega))
        rw [split_take _ _ _ _ nx vx,split_take _ _ _ _ ny vy,lcp_clip,←correct x y vx vy,
            split_drop _ _ _ _ nx vx,split_drop _ _ _ _ ny vy] at cut
        change ((if cmp x y<n then (_,_) else (_,_) : ℕ×ℕ)).1=_ ∧ ((if cmp x y<n then (_,_) else (_,_) : ℕ×ℕ)).2 ≤ _
        by_cases small : cmp x y<n
        · simp only [small,ite_true,Prod.fst,Prod.snd]
          rw [Nat.min_eq_right (by omega),if_pos small] at cut
          exact ⟨cut.symm,by simp only [List.length_cons];omega⟩
        · have advance_count : (advance x xs n).length+(advance y ys n).length < (x::xs).length+(y::ys).length := by
            dsimp [advance,n];split <;> split <;> simp_all <;> omega
          obtain ⟨val,cost⟩ := ih (advance x xs n) (advance y ys n) (by omega)
            (valid_adv _ _ _ _ nx va) (valid_adv _ _ _ _ ny vb)
          simp only [small,ite_false,Prod.fst,Prod.snd]
          rw [Nat.min_eq_left (by omega),if_neg (by omega)] at cut
          exact ⟨by rw [val,cut],by change 1+(scan cmp f (advance x xs n) (advance y ys n)).2 ≤ _;omega⟩
theorem solution (base : ℕ → Word) (ops : List FragmentPass) (names : List ParseSymbol)
    (coverage : ∀ i, ∀ s∈symbols (build ((base i).map ParseSymbol.letter) ops), s∈names)
    (a b : List Slice) (va : ∀ x∈a,valid base x) (vb : ∀ y∈b,valid base y) :
    let idx := indexOf ops names base
    let cmp := compareAt idx (fun i => (base i).length)
    let answer := scan cmp (a.length+b.length) a b
    answer.1=lcp (spell base a) (spell base b) ∧ answer.2 ≤ a.length+b.length := by
  intro idx cmp answer
  apply scan_correct base cmp _ _ _ _ (by omega) va vb
  intro x y vx vy
  unfold valid at vx vy
  exact (indexed_named_fragment_lce ops (base x.doc) (base y.doc) x.start y.start (by omega) (by omega)
    names (coverage _) (coverage _)).1
