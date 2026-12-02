-- Prove2me | solution 1 for FixedMachinePrec.all_slots_short_hierarchy
-- status  : ACCEPTED   (prove)
-- author  : @kj
-- created : 2026-12-01T12:59:53.242467+00:00
-- url     : https://prove2.me/submissions/52884a58-be3e-4892-aa86-0ed906151aea

import Mathlib
import Definitions.hex_68.hex_1a.Def_FixedMachinePrec_Formula
import Definitions.hex_61.hex_1e.Def_FixedMachinePrec_Hierarchy


open FixedMachinePrec



private theorem union_mem {N} (s : List (Finset (Fin N))) (x) : x ∈ unionSlots s ↔ ∃ A ∈ s, x ∈ A := by
  unfold unionSlots; induction s with | nil => simp | cons A s ih => simp [ih]


private theorem represent_slots {N m} (p : Fin N → Fin N → Prop) [DecidableRel p] (r : Fin N → ℕ) (l : List (Finset (Fin N))) (hl : ∀ A ∈ l, A.card = m) :
    ∃ f : Formula N, f.Valid m ∧ f.leaves ≤ max 1 l.length ∧ f.eval p r = unionSlots l := by
  induction l with
  | nil => exact ⟨.atom .empty,trivial,by simp [Formula.leaves],rfl⟩
  | cons a l ih =>
    have ha := hl a (by simp)
    cases l with
    | nil => exact ⟨.atom (.boundary a),ha,by simp [Formula.leaves],by simp [Formula.eval,Atom.eval,unionSlots]⟩
    | cons b bs =>
      obtain ⟨g,hg,lg,eg⟩ := ih (fun c hc => hl c (by simp [hc]))
      refine ⟨.union (.atom (.boundary a)) g,⟨ha,hg⟩,?_,?_⟩
      · simp only [Formula.leaves,List.length_cons] at *;omega
      · simp only [Formula.eval,Atom.eval,eg,unionSlots,List.foldr_cons]

theorem solution {N : ℕ} (m : ℕ) (p : Fin N → Fin N → Prop) [DecidableRel p] (rank : Fin N → ℕ)
    (S : List (Finset (Fin N))) (hs : IsFullSchedule p m Finset.univ S) (short : S.length ≤ 2*m+7) :
    Described p m (family p rank m (4*m+5)) (family p rank m (m+3)) Finset.univ := by
  classical
  let W : Finset (Fin N) := Finset.univ
  have root : W ∈ family p rank m (4*m+5) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,.atom .univ,trivial,show 1 ≤ 4*m+5 by omega,rfl⟩
  change Described p m _ _ W
  by_cases emp : W=∅
  · rw [emp] at root ⊢; exact .empty root
  let marks := List.range' 1 S.length
  have nonnil : S ≠ [] := by rintro rfl;exact emp hs.2.2.1.symm
  have good (A) (h : A ∈ S) := (hs.1 A h).1
  have dt {i j} (hi : i < S.length) (hj : j < S.length) (hlt : i<j) := List.pairwise_iff_getElem.mp hs.2.1 i j hi hj hlt
  refine .node W root (Finset.nonempty_iff_ne_empty.mpr emp) S hs marks ?_ List.pairwise_lt_range' ?_ ?_ ?_
  · intro h;have hlen := congrArg List.length h; simp [marks,nonnil] at hlen
  · intro t ht; simp [marks,List.mem_range'_1] at ht;omega
  · intro t ht
    have range : 1 ≤ t ∧ t ≤ S.length := by simp [marks,List.mem_range'_1] at ht;omega
    let i := t-1
    let A := unionSlots (S.take i)
    let B := unionSlots (S.drop i)
    have pref : slotsBetween S 0 t = A := by
      ext x; simp only [slotsBetween,Finset.mem_biUnion,Finset.mem_filter,Finset.mem_range,A,union_mem]
      constructor
      · rintro ⟨j,⟨hj,_,hjt⟩,hx⟩; have ji : j < (S.take i).length := by simp [i];omega
        exact ⟨_,List.getElem_mem ji,by simpa [List.getD_eq_getElem?_getD,hj] using hx⟩
      · rintro ⟨C,hC,hx⟩;obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hC
        have bound : j < min i S.length := by simpa only [List.length_take] using hj
        have js : j<S.length := by omega
        exact ⟨j,⟨js,by omega,by dsimp [i] at bound;omega⟩,by simpa [List.getD_eq_getElem?_getD,js] using hx⟩
    have eq : Finset.univ \ B = A := by
      have dis : Disjoint A B := by
        rw [Finset.disjoint_left];intro x xa xb
        obtain ⟨a,ha,hxa⟩ := (union_mem _ _).mp xa
        obtain ⟨b,hb,hxb⟩ := (union_mem _ _).mp xb
        have ord : (S.take i ++ S.drop i).Pairwise Disjoint := by simpa using hs.2.1
        exact Finset.disjoint_left.mp ((List.pairwise_append.mp ord).2.2 a ha b hb) hxa hxb
      have all (x : Fin N) : x ∈ A ∨ x ∈ B := by
        have mem : x ∈ unionSlots S := (show unionSlots S = Finset.univ from hs.2.2.1) ▸ Finset.mem_univ _
        obtain ⟨a,ha,hx⟩ := (union_mem _ _).mp mem
        rw [← List.take_append_drop i S] at ha
        exact (List.mem_append.mp ha).elim (fun h => Or.inl ((union_mem _ _).mpr ⟨a,h,hx⟩)) (fun h => Or.inr ((union_mem _ _).mpr ⟨a,h,hx⟩))
      ext x; simp only [Finset.mem_sdiff,Finset.mem_univ,true_and];have := all x;have sep : x ∈ A → x ∈ B → False := fun ha hb => Finset.disjoint_left.mp dis ha hb;tauto
    refine ⟨A,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,by simpa [W] using pref⟩
    by_cases small : i ≤ m+3
    · obtain ⟨f,hf,lf,ef⟩ := represent_slots p rank (S.take i) (fun a ha => good a ((List.take_sublist _ _).subset ha))
      exact ⟨f,hf,by simp only [List.length_take] at lf;omega,ef⟩
    · obtain ⟨f,hf,lf,ef⟩ := represent_slots p rank (S.drop i) (fun a ha => good a ((List.drop_sublist _ _).subset ha))
      refine ⟨f.compl,hf,show f.leaves ≤ m+3 by simp only [List.length_drop] at lf;omega,?_⟩
      exact (congrArg (Finset.univ \ ·) ef).trans eq
  · intro A ha ne
    obtain ⟨⟨i,j⟩,hij,rfl⟩ := List.mem_map.mp ha
    have chain (a n : ℕ) : (List.range' a n).IsChain (fun x y => y=x+1) := by
      induction n generalizing a with
      | zero => simp
      | succ n ih =>
        rw [List.range'_succ];cases n with
        | zero => simp
        | succ n => rw [List.range'_succ]; exact List.isChain_cons_cons.mpr ⟨rfl,by simpa only [List.range'_succ] using ih (a+1)⟩
    let bs := 0 :: marks ++ [S.length+1]
    have all : bs = List.range' 0 (S.length+2) := by
      change 0 :: (List.range' 1 S.length ++ [S.length+1]) = _
      rw [List.range'_succ (n := S.length+1)];congr 1
      rw [List.range'_1_concat];simp [Nat.add_comm]
    have adj (l : List ℕ) (h : l.IsChain (fun x y => y=x+1)) (pair : ℕ × ℕ) (hp : pair ∈ l.zip l.tail) : pair.2=pair.1+1 := by
      cases l with
      | nil => simp at hp
      | cons a l =>
        induction l generalizing a with
        | nil => simp at hp
        | cons b l ih => rcases List.mem_cons.mp hp with rfl|ht;exact (List.isChain_cons_cons.mp h).1;exact ih b (List.isChain_cons_cons.mp h).2 ht
    have e : j=i+1 := adj bs (all ▸ chain _ _) (i,j) hij
    obtain ⟨x,hx⟩ := ne
    obtain ⟨u,hu,_⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨_,lo,up⟩ := Finset.mem_filter.mp hu
    omega
