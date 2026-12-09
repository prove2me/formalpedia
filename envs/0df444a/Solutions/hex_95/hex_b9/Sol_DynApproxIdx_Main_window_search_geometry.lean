-- Prove2me | solution 1 for DynApproxIdx.Main.window_search_geometry
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T13:49:43.103682+00:00
-- url     : https://prove2.me/submissions/2ead35b4-66ea-4435-a360-ddd735e1ecda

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

theorem solution (k : ℕ) (P T : List ℕ) (κ : QKind) (hk : k < P.length)
    (seeds : Finset ℕ) (hs : seeds ⊆ occurrenceStarts k P T κ)
    (hc : ∀ a ∈ occurrenceStarts k P T κ, a ∈ seeds ∨
      ∃ b ∈ occurrenceStarts k P T κ, a < b ∧ b < a + P.length) :
    RecoveryGeometry T.length P.length (occurrenceStarts k P T κ) seeds (extendedStarts k P T κ) ∧
      ∀ lo hi, hi - lo ≤ P.length + 3*k → (windowStarts k P T κ lo hi).card ≤ 4*k+1 := by
  have hm : 0 < P.length := by omega
  constructor
  · refine ⟨hm,?_,hs,hc,?_,?_,?_⟩
    · intro a ha
      obtain ⟨b,hab,hb,_⟩ := present.mp (true_mem.mp ha)
      exact hab.trans hb
    · intro i a ha
      obtain ⟨b,_,hab,hb,hit⟩ := window_mem.mp ha
      exact true_mem.mpr (present.mpr ⟨b,hab,le_trans hb (min_le_right ..),hit⟩)
    · intro i a ha
      obtain ⟨b,hlo,hab,hb,_⟩ := window_mem.mp ha
      refine ⟨(Nat.le_div_iff_mul_le hm).mpr hlo,?_⟩
      have hu := le_trans hb (min_le_left ..)
      apply Nat.le_of_lt_succ
      apply (Nat.div_lt_iff_lt_mul hm).mpr
      change a < (i+2+1)*P.length
      rw [Nat.add_mul]
      omega
    · intro a ha
      obtain ⟨b,hab,hb,hit⟩ := present.mp (true_mem.mp ha)
      have blen := (match_length hit).2
      rw [frag_length _ _ _ hb] at blen
      apply window_mem.mpr
      refine ⟨b,Nat.div_mul_le_self a _,hab,le_min ?_ hb,hit⟩
      have haEnd : a < (a/P.length+1)*P.length := by simpa [Nat.mul_comm] using Nat.lt_mul_div_succ a hm
      rw [Nat.add_mul] at haEnd ⊢
      omega
  · intro lo hi width
    let W := windowStarts k P T κ lo hi
    have range (a : ℕ) (ha : a ∈ W) : lo ≤ a ∧ a-lo < 4*k+1 := by
      obtain ⟨b,hlo,hab,hb,hit⟩ := window_mem.mp ha
      have hi' := le_trans hb (min_le_left ..)
      have ht := le_trans hb (min_le_right ..)
      have ll := (match_length hit).1
      rw [frag_length _ _ _ ht] at ll
      omega
    have into : Set.MapsTo (fun a : ℕ => a-lo) (↑W) (↑(Finset.range (4*k+1))) :=
      fun x hx => Finset.mem_range.mpr (range x hx).2
    have inj : Set.InjOn (fun a : ℕ => a-lo) (↑W) := by
      intro x hx y hy he
      have := (range x hx).1
      have := (range y hy).1
      dsimp at he
      omega
    simpa using Finset.card_le_card_of_injOn _ into inj
