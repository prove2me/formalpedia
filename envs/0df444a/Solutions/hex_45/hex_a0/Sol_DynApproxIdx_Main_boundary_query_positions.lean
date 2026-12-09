-- Prove2me | solution 1 for DynApproxIdx.Main.boundary_query_positions
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T13:52:04.857215+00:00
-- url     : https://prove2.me/submissions/6c66b654-a6b2-4a9a-82e4-bef9b30db7e7

import Definitions.hex_7c.hex_12.Def_DynApproxIdx_Main_WindowSearch

open DynApproxIdx.Main PMEdits.Main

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

private theorem frag_length (T : List ℕ) (a b : ℕ) (h : b ≤ T.length) :
    (frag T a b).length = b - a := by
  simp [frag]
  omega

private def deletions (n : ℕ) (x : ℤ) : List (ℤ × ℤ) :=
  match n with
  | 0 => [(x,0)]
  | j+1 => (x,0) :: deletions j (x+1)

private theorem del_spec (f g : ℤ → ℕ) (n : ℕ) (x : ℤ) :
    IsAlignment x (x+n) 0 0 (deletions n x) ∧ alnCost f g (deletions n x) = n := by
  induction n generalizing x with
  | zero => simp [deletions, IsAlignment, alnCost, edges]
  | succ n ih =>
    obtain ⟨⟨hh,hl,hch⟩,cost⟩ := ih (x+1)
    cases heq : deletions n (x+1) with
    | nil => simp [heq] at hh
    | cons z zs =>
      rw [heq] at hh hl hch cost
      have hz : z = (x+1,0) := by simpa using hh
      subst z
      refine ⟨⟨by simp [deletions],?_,?_⟩,?_⟩
      · simpa [deletions,heq,add_assoc,add_comm,add_left_comm] using hl
      · rw [deletions,heq]
        exact List.isChain_cons_cons.mpr ⟨Or.inl rfl,hch⟩
      · rw [deletions,heq]
        change stepCost f g (x,0) (x+1,0) + alnCost f g ((x+1,0)::zs) = _
        rw [cost]
        simp [stepCost,Nat.add_comm]

private theorem delete_all (P : List ℕ) : ed P [] ≤ P.length := by
  obtain ⟨h,c⟩ := del_spec (chars P) (chars []) P.length 0
  apply Nat.sInf_le
  exact ⟨_,by simpa using h,c⟩

private theorem occH_mem {k a : ℕ} {P T : List ℕ} :
    a ∈ occurrenceStarts k P T .allH ↔ a ∈ OccH k P T := by
  classical
  constructor
  · intro hm
    exact (Finset.mem_filter.mp hm).2
  · intro h
    apply Finset.mem_filter.mpr
    have := h.1
    exact ⟨Finset.mem_range.mpr (by omega),h⟩

private theorem occE_mem {k a : ℕ} {P T : List ℕ} :
    a ∈ occurrenceStarts k P T .allE ↔ a ∈ Occ k P T := by
  classical
  constructor
  · intro hm
    exact (Finset.mem_filter.mp hm).2
  · intro h
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le h.1),h⟩

private theorem edit_end_bound {k a : ℕ} {P T : List ℕ} (h : a ∈ occurrenceStarts k P T .allE) :
    a + P.length ≤ T.length+k := by
  obtain ⟨_,b,hab,hb,hit⟩ := occE_mem.mp h
  have lb := (length_bounds P (frag T a b)).1
  rw [frag_length T _ _ hb] at lb
  omega

theorem solution (k : ℕ) (P T : List ℕ) :
    (T.length < P.length → occurrenceStarts k P T .allH = ∅) ∧
    (P.length ≤ T.length → P.length ≤ k →
      occurrenceStarts k P T .allH = Finset.range (T.length-P.length+1)) ∧
    (T.length+k < P.length → occurrenceStarts k P T .allE = ∅) ∧
    (P.length ≤ k → occurrenceStarts k P T .allE = Finset.range (T.length+1)) ∧
    (T.length < P.length → P.length ≤ T.length+k →
      occurrenceStarts k P T .allE ⊆ Finset.range (T.length+k-P.length+1) ∧
      (occurrenceStarts k P T .allE).card ≤ k) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro hm
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro a ha
    have := (occH_mem.mp ha).1
    omega
  · intro hmt hmk
    ext a
    rw [occH_mem, Finset.mem_range]
    constructor
    · intro h
      have := h.1
      omega
    · intro ha
      refine ⟨by omega,?_⟩
      calc
        _ ≤ (P.zip (frag T a (a+P.length))).length := List.length_filter_le _ _
        _ ≤ P.length := by simp
        _ ≤ k := hmk
  · intro hm
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro a ha
    have := edit_end_bound ha
    omega
  · intro hm
    ext a
    rw [occE_mem, Finset.mem_range]
    constructor
    · intro h
      exact Nat.lt_succ_of_le h.1
    · intro ha
      refine ⟨by omega,a,le_rfl,by omega,?_⟩
      simpa [frag] using (delete_all P).trans hm
  · intro htm hmt
    have inc : occurrenceStarts k P T .allE ⊆ Finset.range (T.length+k-P.length+1) := by
      intro a ha
      have := edit_end_bound ha
      exact Finset.mem_range.mpr (by omega)
    refine ⟨inc, (Finset.card_le_card inc).trans ?_⟩
    simp
    omega
