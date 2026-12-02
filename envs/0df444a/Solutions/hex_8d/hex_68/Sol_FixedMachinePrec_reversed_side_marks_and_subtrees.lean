-- Prove2me | solution 1 for FixedMachinePrec.reversed_side_marks_and_subtrees
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @kj
-- created : 2026-12-01T17:27:31.73789+00:00
-- url     : https://prove2.me/submissions/e62e3a4f-dcdc-49ad-8c26-fb606a48f662
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_68.hex_1a.Def_FixedMachinePrec_Formula
import Definitions.hex_61.hex_1e.Def_FixedMachinePrec_Hierarchy
import Definitions.hex_76.hex_f0.Def_FixedMachinePrec_Separator

import Theorems.hex_68.hex_b3.Thm_FixedMachinePrec_reversed_ranked_suffix_schedule
import Theorems.hex_05.hex_c1.Thm_FixedMachinePrec_subtrees_of_reversed_rank_gaps

open FixedMachinePrec



private theorem union_mem {N} (s : List (Finset (Fin N))) (x) : x ∈ unionSlots s ↔ ∃ A ∈ s, x ∈ A := by
  unfold unionSlots; induction s with | nil => simp | cons A s ih => simp [ih]

private theorem slot_time {N} {s : List (Finset (Fin N))} (hd : s.Pairwise Disjoint) {i} (hi : i < s.length) {x} (hx : x ∈ s[i]) : localTime s x = i+1 := by
  unfold localTime
  congr 1
  apply (List.findIdx_eq hi).mpr
  refine ⟨decide_eq_true hx,?_⟩
  intro j hj; simp only [decide_eq_false_iff_not]
  exact fun h => Finset.disjoint_left.mp (List.pairwise_iff_getElem.mp hd j i (hj.trans hi) hi hj) h hx

private theorem location {N} {s : List (Finset (Fin N))} {x} (hx : x ∈ unionSlots s) :
    ∃ (i : ℕ) (hi : i < s.length), x ∈ s[i] := by
  obtain ⟨A,hA,hx⟩ := (union_mem _ _).mp hx
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hA
  exact ⟨i,hi,hx⟩

private theorem prefix_time {N} {s : List (Finset (Fin N))} (hd : s.Pairwise Disjoint) (r x) :
    x ∈ slotsBetween s 0 r ↔ x ∈ unionSlots s ∧ localTime s x < r := by
  simp only [slotsBetween,Finset.mem_biUnion,Finset.mem_filter,Finset.mem_range]
  constructor
  · rintro ⟨i,⟨hi,_,hlt⟩,hx⟩
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi] at hx
    exact ⟨(union_mem _ _).mpr ⟨_,List.getElem_mem hi,hx⟩,slot_time hd hi hx ▸ hlt⟩
  · rintro ⟨hu,ht⟩; obtain ⟨i,hi,hx⟩ := location hu
    exact ⟨i,⟨hi,by omega,slot_time hd hi hx ▸ ht⟩,by simpa [List.getD_eq_getElem?_getD,hi] using hx⟩

private theorem reversed_time {N} {s : List (Finset (Fin N))} (hd : s.Pairwise Disjoint) {x} (hx : x ∈ unionSlots s) :
    localTime s.reverse x + localTime s x = s.length + 1 := by
  obtain ⟨i,hi,hx⟩ := location hx
  have hr : s.reverse.Pairwise Disjoint := List.pairwise_reverse.mpr (hd.imp fun h => h.symm)
  have hj : s.length-1-i < s.reverse.length := by simp;omega
  have he : s.length-1-(s.length-1-i) = i := by omega
  have hy : x ∈ s.reverse[s.length-1-i] := by simpa only [List.getElem_reverse,he] using hx
  rw [slot_time hr hj hy,slot_time hd hi hx]; omega

private theorem schedule_inc {N m} {p : Fin N → Fin N → Prop} {W S} (hs : IsFullSchedule p m W S) {x y} (hx : x ∈ W) (hy : y ∈ W) (h : p x y) : localTime S x < localTime S y := by
  have dom : unionSlots S=W := hs.2.2.1
  obtain ⟨i,hi,xi⟩ := location (dom ▸ hx);obtain ⟨j,hj,yj⟩ := location (dom ▸ hy)
  rw [slot_time hs.2.1 hi xi,slot_time hs.2.1 hj yj];exact Nat.succ_lt_succ (hs.2.2.2 _ _ hi hj _ _ xi yj h)

set_option maxHeartbeats 1600000 in
theorem solution {N : ℕ} (m : ℕ) (prec : Fin N → Fin N → Prop) [DecidableRel prec] (hm : 3 ≤ m) (hp : IsStrictOrder' prec) (rank : Fin N → ℕ) (hr : IsTopoRank prec rank)
    (S₀ : List (Finset (Fin N))) (h₀ : IsFullSchedule prec m Finset.univ S₀)
    (walk : ∀ (p : Fin N → Fin N → Prop) [DecidableRel p], IsStrictOrder' p → ∀ U pri S,
    IsPriorityList p U pri → IsNormalized p m U pri S → ∀ k s, k < U.card → ∀ ext : Finset (Fin N),
    (∀ x ∈ ext, ∀ y ∈ U, p x y → y ∈ ext) →
    let sep := fun L r => if r=0 then L ⊆ ext else Separates p S L r
    sep (priorityPrefix pri k) s → ∃ t ≥ s, sep (priorityPrefix pri k) t ∧ sep (priorityPrefix pri (k+1)) t ∧
      (s < t → ∃ e ∈ S.getD (t-1) ∅, ∀ y ∈ U \ priorityPrefix pri k, ¬p y e))  (several : 3 ≤ S₀.length)
    (normalized : List (Finset (Fin N))) (left right : List (Fin N)) (center : ℕ) :
    let seed := slotsBetween S₀ 0 S₀.length
    let finalSlot := S₀.getD (S₀.length-1) ∅
    let I := seed ∩ predCone prec finalSlot
    let flip := fun x y => prec y x
    let switched := Finset.univ \ weakPredCone flip finalSlot
    (seed = Finset.univ \ finalSlot) → (seed \ succCone flip finalSlot ⊆ switched) →
    (∀ x ∈ switched, localTime S₀ x < S₀.length) →
    IsPriorityList prec seed (left++right) → left.toFinset = I → right.toFinset = seed \ I →
    left.Pairwise (fun x y => rank x < rank y) → right.Pairwise (fun x y => rank x < rank y) →
    IsNormalized prec m seed (left++right) normalized → IsFullSchedule prec m Finset.univ (normalized++[finalSlot]) →
    Separates prec normalized I center → Separates flip normalized.reverse (seed \ I) (normalized.length+1-center) →
    let F := family prec rank m
    let layer := fun k => F k ∪ family (fun x y => prec y x) (fun x => N+1-rank x) m k
    let charged := fun (g : ℕ) => g ≤ 1 ∨ ∃ (p : Fin N → Fin N → Prop) (W L V Z : Finset (Fin N)) (G : Fin g → Finset (Fin N)),
      Z.card = m ∧ Z ⊆ W ∧ V ⊆ W ∧ (∀ i, ∃ x ∈ V, x ∈ G i ∧ x ∉ L) ∧
      (∀ x ∈ V \ L, ∃ y ∈ Z, p x y) ∧ (∀ i x, x ∈ G i → ∀ y, p x y → y ∈ G i) ∧
      (∀ i j, i ≠ j → Disjoint (G i ∩ W) (G j ∩ W)) ∧ (∃ e ∈ Z, ∀ x ∈ W \ L, ¬p x e)
    let grouped := fun h c (X : Finset (Fin N)) => ∃ head ∈ layer h, ∃ tail : List (Finset (Fin N)),
      charged (tail.length+1) ∧ (∀ A ∈ tail, A ∈ layer c) ∧ X = tail.foldl (· ∪ ·) head
    let atom := layer 1
    let node := fun V : Finset (Fin N) => ∃ (τ : Fin N → ℕ) (a p q b : ℕ) (L : Finset (Fin N)),
          a ≤ p ∧ p < q ∧ q ≤ b ∧ (∀ x, x ∈ V ↔ p < τ x ∧ τ x < q) ∧
          ∃ Q, grouped (m+4) 2 Q ∧ ∃ P ∈ atom, ∃ B ∈ atom,
            (∀ x ∈ V, x ∈ Q ↔ x ∉ L) ∧ (∀ x ∈ V \ L, x ∈ P) ∧ (∀ x ∈ P, τ x < q) ∧
            (∀ x ∈ B, τ x ≤ p) ∧ (∀ x ∈ Q, τ x ≤ p → x ∈ B) ∧
          ∃ X ∈ atom, ∃ Y ∈ atom, ∃ Z ∈ atom,
            (∀ x ∈ V ∩ L, x ∈ X ∩ Y) ∧ (∀ x ∈ X, p < τ x) ∧ (∀ x ∈ Y, τ x < b) ∧
            (∀ x ∈ Z, q ≤ τ x) ∧
            ((∃ H, grouped 2 1 H ∧ (∀ x, a < τ x → τ x < b → (x ∈ L ↔ x ∈ Y ∧ x ∉ H)) ∧
              (∀ x ∈ L, q ≤ τ x → x ∈ Z)) ∨
             ∃ A ∈ atom, ∃ R ∈ atom, ∃ C ∈ atom, ∃ v, q ≤ v ∧
              (∀ x, a < τ x → τ x < b → (x ∈ L ↔ x ∉ A ∧ x ∈ R)) ∧
              (∀ x ∈ C, v ≤ τ x) ∧ (∀ x ∈ L, v ≤ τ x → x ∈ C) ∧
              (∀ x ∈ L, q ≤ τ x → τ x < v → x ∈ Z))
    let cut := fun (W : Finset (Fin N)) (S : List (Finset (Fin N))) (t : ℕ) => ∃ (τ : Fin N → ℕ) (q : ℕ),
          ((∀ x, x ∈ slotsBetween S 0 t ↔ x ∈ W ∧ τ x < q) ∨
           (∀ x, x ∈ slotsBetween S 0 t ↔ x ∈ W ∧ q < τ x)) ∧
          ∃ P ∈ atom, ∃ Dq ∈ atom, ∃ wP ∈ atom, ∃ wD ∈ atom,
          (∀ x ∈ W, x ∈ P → τ x < q) ∧ (∀ x ∈ W, x ∈ Dq → q < τ x) ∧
          (∀ x ∈ W, x ∈ wP ↔ x ∈ P ∨ τ x = q) ∧ (∀ x ∈ W, x ∈ wD ↔ x ∈ Dq ∨ τ x = q) ∧
          ((∃ H, (∃ P ∈ atom, ∃ carry, grouped 2 1 carry ∧ H = P \ carry) ∧ (∀ x ∈ W, τ x < q → x ∉ H → x ∈ P) ∧
                   (∀ x ∈ W, q < τ x → x ∈ H → x ∈ Dq)) ∨
           ∃ H₀ ∈ atom, ∃ R ∈ atom, ∃ wV ∈ atom, ∃ v, q < v ∧
             (∀ x ∈ W, x ∈ wV → v ≤ τ x) ∧ (∀ x ∈ W, v ≤ τ x → x ∈ H₀ → x ∈ wV) ∧
             (∀ x ∈ W, τ x < q → x ∉ H₀ ∩ R → x ∈ P) ∧
             (∀ x ∈ W, q < τ x → τ x < v → x ∈ H₀ ∩ R → x ∈ Dq))
    ∃ S marks, IsFullSchedule prec m seed S ∧ marks.head? = some center ∧
      marks.Pairwise (· < ·) ∧ (∀ t ∈ marks, 1 ≤ t ∧ t ≤ S.length) ∧
      slotsBetween S 0 center = slotsBetween normalized 0 center ∧
      (∀ t ∈ marks, t ≠ center → cut seed S t) ∧
      ∀ A ∈ gaps S marks, A ≠ slotsBetween normalized 0 center → A.Nonempty → (A.card=m ∧ IsAntichainSet prec A) ∨
        (m < A.card ∧ A.card < seed.card ∧ ∃ D : Finset (Finset (Fin N)), A ∈ D ∧(∀ X ∈ D, node X) ∧ ∀ W ∈ D, m<W.card → ∃ T ts, IsFullSchedule prec m W T ∧ ts ≠ [] ∧
            ts.Pairwise (· < ·) ∧ (∀ t ∈ ts, 1 ≤ t ∧ t ≤ T.length) ∧ (∀ t ∈ ts, cut W T t) ∧
            ∀ G ∈ gaps T ts, G.Nonempty → (G ∈ D ∧ m<G.card ∧ G.card<W.card) ∨ (G.card=m ∧ IsAntichainSet prec G))  := by
  classical
  let seed := slotsBetween S₀ 0 S₀.length
  let finalSlot := S₀.getD (S₀.length-1) ∅
  let I := seed ∩ predCone prec finalSlot
  let flip := fun x y => prec y x
  let rr := fun x : Fin N => N+1-rank x
  dsimp only
  intro cover hsw hpast pri leftEq rightEq lr rR norm complete sep dual
  let F := family prec rank m
  let layer := fun k => F k ∪ family (fun x y => prec y x) (fun x => N+1-rank x) m k
  let charged := fun (g : ℕ) => g ≤ 1 ∨ ∃ (p : Fin N → Fin N → Prop) (W L V Z : Finset (Fin N)) (G : Fin g → Finset (Fin N)),
    Z.card = m ∧ Z ⊆ W ∧ V ⊆ W ∧ (∀ i, ∃ x ∈ V, x ∈ G i ∧ x ∉ L) ∧
    (∀ x ∈ V \ L, ∃ y ∈ Z, p x y) ∧ (∀ i x, x ∈ G i → ∀ y, p x y → y ∈ G i) ∧
    (∀ i j, i ≠ j → Disjoint (G i ∩ W) (G j ∩ W)) ∧ (∃ e ∈ Z, ∀ x ∈ W \ L, ¬p x e)
  let grouped := fun h c (X : Finset (Fin N)) => ∃ head ∈ layer h, ∃ tail : List (Finset (Fin N)),
    charged (tail.length+1) ∧ (∀ A ∈ tail, A ∈ layer c) ∧ X = tail.foldl (· ∪ ·) head
  let atom := layer 1
  let node := fun V : Finset (Fin N) => ∃ (τ : Fin N → ℕ) (a p q b : ℕ) (L : Finset (Fin N)),
        a ≤ p ∧ p < q ∧ q ≤ b ∧ (∀ x, x ∈ V ↔ p < τ x ∧ τ x < q) ∧
        ∃ Q, grouped (m+4) 2 Q ∧ ∃ P ∈ atom, ∃ B ∈ atom,
          (∀ x ∈ V, x ∈ Q ↔ x ∉ L) ∧ (∀ x ∈ V \ L, x ∈ P) ∧ (∀ x ∈ P, τ x < q) ∧
          (∀ x ∈ B, τ x ≤ p) ∧ (∀ x ∈ Q, τ x ≤ p → x ∈ B) ∧
        ∃ X ∈ atom, ∃ Y ∈ atom, ∃ Z ∈ atom,
          (∀ x ∈ V ∩ L, x ∈ X ∩ Y) ∧ (∀ x ∈ X, p < τ x) ∧ (∀ x ∈ Y, τ x < b) ∧
          (∀ x ∈ Z, q ≤ τ x) ∧
          ((∃ H, grouped 2 1 H ∧ (∀ x, a < τ x → τ x < b → (x ∈ L ↔ x ∈ Y ∧ x ∉ H)) ∧
            (∀ x ∈ L, q ≤ τ x → x ∈ Z)) ∨
           ∃ A ∈ atom, ∃ R ∈ atom, ∃ C ∈ atom, ∃ v, q ≤ v ∧
            (∀ x, a < τ x → τ x < b → (x ∈ L ↔ x ∉ A ∧ x ∈ R)) ∧
            (∀ x ∈ C, v ≤ τ x) ∧ (∀ x ∈ L, v ≤ τ x → x ∈ C) ∧
            (∀ x ∈ L, q ≤ τ x → τ x < v → x ∈ Z))
  let cut := fun (W : Finset (Fin N)) (S : List (Finset (Fin N))) (t : ℕ) => ∃ (τ : Fin N → ℕ) (q : ℕ),
        ((∀ x, x ∈ slotsBetween S 0 t ↔ x ∈ W ∧ τ x < q) ∨
         (∀ x, x ∈ slotsBetween S 0 t ↔ x ∈ W ∧ q < τ x)) ∧
        ∃ P ∈ atom, ∃ Dq ∈ atom, ∃ wP ∈ atom, ∃ wD ∈ atom,
        (∀ x ∈ W, x ∈ P → τ x < q) ∧ (∀ x ∈ W, x ∈ Dq → q < τ x) ∧
        (∀ x ∈ W, x ∈ wP ↔ x ∈ P ∨ τ x = q) ∧ (∀ x ∈ W, x ∈ wD ↔ x ∈ Dq ∨ τ x = q) ∧
        ((∃ H, (∃ P ∈ atom, ∃ carry, grouped 2 1 carry ∧ H = P \ carry) ∧ (∀ x ∈ W, τ x < q → x ∉ H → x ∈ P) ∧
                 (∀ x ∈ W, q < τ x → x ∈ H → x ∈ Dq)) ∨
         ∃ H₀ ∈ atom, ∃ R ∈ atom, ∃ wV ∈ atom, ∃ v, q < v ∧
           (∀ x ∈ W, x ∈ wV → v ≤ τ x) ∧ (∀ x ∈ W, v ≤ τ x → x ∈ H₀ → x ∈ wV) ∧
           (∀ x ∈ W, τ x < q → x ∉ H₀ ∩ R → x ∈ P) ∧
           (∀ x ∈ W, q < τ x → τ x < v → x ∈ H₀ ∩ R → x ∈ Dq))
  let E := unionSlots (normalized.drop center)
  let K := E ∩ (seed \ I)
  obtain ⟨U,marks,last,normalizedU,uf,ulen,feas,prefixEq,sorted,ending,endSep,markSep,links⟩ := reversed_ranked_suffix_schedule m hm prec hp rank hr seed I normalized norm.1 center sep
  let P := normalized.take center
  let S := P ++ U.reverse
  let refTime := fun q : ℕ => normalized.length+1-q
  let actual := center::marks.reverse.map refTime
  have lo := sep.2.1;have hi := sep.2.2.1
  have plen : P.length=center := by simp [P,hi]
  have len : normalized.length = center+U.length := by simp only [List.length_drop] at ulen;omega
  have slen : S.length=normalized.length := by simp [S,plen,len]
  have ht (q) (hq : q ∈ marks) := markSep q hq
  have forwardBounds {q} (hq : q ∈ marks) : center < refTime q ∧ refTime q ≤ S.length := by
    obtain ⟨qq,qu,_⟩ := ht q hq; dsimp [refTime];omega
  have order : actual.Pairwise (· < ·) := by
    apply List.pairwise_cons.mpr
    refine ⟨?_,List.pairwise_map.mpr ?_⟩
    · intro t h;obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h;exact (forwardBounds (List.mem_reverse.mp hq)).1
    · apply List.pairwise_reverse.mpr
      apply List.pairwise_iff_getElem.mpr
      intro i j il jl ij
      have h := List.pairwise_iff_getElem.mp (List.pairwise_cons.mp sorted).2 i j il jl ij
      have bound := (ht _ (List.getElem_mem jl)).2.1
      dsimp [refTime];omega
  have domS : unionSlots S=seed := feas.2.2.1
  have domU : unionSlots U=E := uf.2.2.1
  have domOld : unionSlots normalized=seed := norm.1.2.2.1
  have sub : E ⊆ seed := by
    intro x hx;obtain ⟨B,hB,xb⟩ := (union_mem _ _).mp hx;exact domOld ▸ (union_mem _ _).mpr ⟨B,(List.drop_sublist _ _).subset hB,xb⟩
  let τ (x : Fin N) := normalized.length+1-localTime S x
  let v := refTime center
  have onE {x} (hx : x ∈ E) : τ x = localTime U x := by
    obtain ⟨i,il,xi⟩ := location (domU ▸ hx)
    let j := U.length-1-i
    have jr : j<U.reverse.length := by simp [j];omega
    have rev : x ∈ U.reverse[j] := by simpa only [List.getElem_reverse,show U.length-1-j=i by dsimp [j];omega] using xi
    have js : P.length+j < S.length := by change _ < (P++U.reverse).length;simp only [List.length_append];omega
    have mem : x ∈ S[P.length+j] := by simpa [S,List.getElem_append_right] using rev
    have sTime := slot_time feas.2.1 js mem
    change localTime S x = P.length+j+1 at sTime
    dsimp only [τ];rw [sTime,slot_time uf.2.1 il xi];dsimp [j];omega
  have outside {x} (hx : x ∈ seed) (ne : x ∉ E) : localTime S x = localTime normalized x ∧ localTime S x ≤ center := by
    obtain ⟨i,il,xi⟩ := location (domOld ▸ hx)
    have ic : i<center := by
      by_contra! ci
      have j : i-center < (normalized.drop center).length := by simp;omega
      have h : x ∈ (normalized.drop center)[i-center] := by simpa only [List.getElem_drop,show center+(i-center)=i by omega] using xi
      exact ne ((union_mem _ _).mpr ⟨_,List.getElem_mem j,h⟩)
    have ip : i<P.length := by omega
    have is' : i<S.length := by omega
    have h : x ∈ S[i] := by simpa only [S,List.getElem_append_left ip,P,List.getElem_take] using xi
    rw [slot_time feas.2.1 is' h,slot_time norm.1.2.1 il xi];omega
  have span {x} (hx : x ∈ seed) : 1 ≤ localTime S x ∧ localTime S x ≤ normalized.length := by
    obtain ⟨i,il,h⟩ := location (domS ▸ hx);rw [slot_time feas.2.1 il h];omega
  have inRange {x} (hx : x ∈ seed) (h : τ x < v) : x ∈ E := by
    by_contra no;have := (outside hx no).2;dsimp [τ,v,refTime] at h;omega
  have timeDecrease {x y} (hx : x ∈ seed) (hy : y ∈ seed) (h : flip x y) : τ x < τ y := by
    have lt : localTime S y < localTime S x := schedule_inc feas hy hx h;have := span hx; dsimp [τ];omega
  have atomOld (a : Atom N) (ha : a.Valid m) : a.eval prec rank ∈ atom := Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,.atom a,ha,le_rfl,rfl⟩)
  have atomRev (a : Atom N) (ha : a.Valid m) : a.eval flip rr ∈ atom := Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,.atom a,ha,le_rfl,rfl⟩)
  have fsCard : finalSlot.card=m := by
    have j : S₀.length-1<S₀.length := by omega
    simpa only [finalSlot,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem j,Option.getD_some] using (h₀.1 _ (List.getElem_mem j)).1
  let centerSlot := normalized.getD (center-1) ∅
  have ci : center-1 < normalized.length := by omega
  have cmem : centerSlot=normalized[center-1] := by simp [centerSlot,List.getD_eq_getElem?_getD,ci]
  have ccard : centerSlot.card=m := cmem ▸ (norm.1.1 _ (List.getElem_mem ci)).1
  have newCenter {x} (hx : x ∈ centerSlot) : x ∈ seed ∧ τ x=v := by
    have ip : center-1<P.length := by omega
    have js : center-1<S.length := by omega
    have h : x ∈ S[center-1] := by simpa only [S,List.getElem_append_left ip,P,List.getElem_take,cmem] using hx
    have tm : localTime S x = center-1+1 := slot_time feas.2.1 js h
    refine ⟨domS ▸ (union_mem _ _).mpr ⟨_,List.getElem_mem js,h⟩,?_⟩;dsimp [τ,v,refTime];omega
  let H := Finset.univ \ predCone prec finalSlot
  have hH : H ∈ atom := Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,(.atom (.pred finalSlot) : Formula N).compl,fsCard,le_rfl,rfl⟩)
  have centerLate {x} (hx : x ∈ seed) (hh : x ∈ H) (h : v ≤ τ x) : x ∈ weakSuccCone flip centerSlot := by
    by_cases e : x ∈ E
    · have u := onE e;obtain ⟨j,hj,hx'⟩ := location (domU ▸ e);have jt := slot_time uf.2.1 hj hx'; dsimp [v,refTime] at h;omega
    · obtain ⟨eq,bound⟩ := outside hx e
      have nx : x ∉ I := fun l => (Finset.mem_sdiff.mp hh).2 (Finset.mem_inter.mp l).2
      rcases bound.lt_or_eq with lt|ec
      · exact Finset.mem_union_left _ (sep.2.2.2.1 x (Finset.mem_sdiff.mpr ⟨domOld ▸ hx,nx⟩) (eq ▸ lt))
      · obtain ⟨i,il,xi⟩ := location (domOld ▸ hx); have tt := slot_time norm.1.2.1 il xi
        have ei : i=center-1 := by omega
        exact Finset.mem_union_right _ (by simpa only [cmem,ei] using xi)
  refine ⟨S,actual,feas,rfl,order,?_,prefixEq,?_,?_⟩
  · intro t h;rcases List.mem_cons.mp h with rfl|h
    · exact ⟨lo,slen ▸ hi⟩
    · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h;have := forwardBounds (List.mem_reverse.mp hq);omega
  · intro t h ne
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ((List.mem_cons.mp h).resolve_left ne)
    have qm := List.mem_reverse.mp hq
    obtain ⟨qlo,qhi,k,hk,hsep⟩ := ht q qm
    let Z := U.getD (q-1) ∅
    have qi : q-1<U.length := by omega
    have zrow : Z=U[q-1] := by simp [Z,List.getD_eq_getElem?_getD,qi]
    have zcard : Z.card=m := zrow ▸ (uf.1 _ (List.getElem_mem qi)).1
    have ztm {x} (hx : x ∈ Z) : x ∈ seed ∧ τ x=q := by
      have xi : x ∈ U[q-1] := zrow ▸ hx
      have e : x∈E := domU ▸ (union_mem _ _).mpr ⟨_,List.getElem_mem qi,xi⟩
      exact ⟨sub e,(onE e).trans ((slot_time uf.2.1 qi xi).trans (Nat.sub_add_cancel qlo))⟩
    have ziff {x} (hx : x ∈ seed) : x ∈ Z ↔ τ x=q := by
      refine ⟨fun h => (ztm h).2,?_⟩; intro eq
      have e := inRange hx (show τ x<v by dsimp [v,refTime];omega)
      obtain ⟨i,il,xi⟩ := location (domU ▸ e);have ti := slot_time uf.2.1 il xi;have et := onE e
      have ei : i=q-1 := by clear * - eq et ti qlo;omega
      simpa only [zrow,ei] using xi
    let R := Finset.univ.filter fun x => rr x ≤ k
    have hrLit : R ∈ atom := Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,(.atom (.rankSuffix (k+1)) : Formula N).compl,⟨by omega,by omega⟩,le_rfl,by ext; simp [Atom.eval,Atom.rankSuffixSet,Formula.eval,R,rr]⟩)
    have low {x} (hx : x∈E) : x ∈ K.filter (fun y => rr y ≤ k) ↔ x∈H ∩ R := by
      have hw := sub hx
      simp [H,R,K,I,hx,hw]
    refine ⟨τ,q,Or.inr ?_,predCone flip Z,atomRev (.pred Z) zcard,succCone flip Z,atomRev (.succ Z) zcard,weakPredCone flip Z,atomRev (.weakPred Z) zcard,weakSuccCone flip Z,atomRev (.weakSucc Z) zcard,?_,?_,?_,?_,Or.inr ⟨H,hH,R,hrLit,weakSuccCone flip centerSlot,atomRev (.weakSucc centerSlot) ccard,v,?_,?_,?_,?_,?_⟩⟩
    · intro x; rw [prefix_time feas.2.1,domS];apply and_congr_right; intro hw;have := span hw;change localTime S x < normalized.length+1-q ↔ q < normalized.length+1-localTime S x;omega
    · intro x hx h;obtain ⟨y,hy,xy⟩ := (Finset.mem_filter.mp h).2; exact (ztm hy).2 ▸ timeDecrease hx (ztm hy).1 xy
    · intro x hx h;obtain ⟨y,hy,yx⟩ := (Finset.mem_filter.mp h).2; exact (ztm hy).2 ▸ timeDecrease (ztm hy).1 hx yx
    · intro x hx;simp only [weakPredCone,Finset.mem_union,ziff hx]
    · intro x hx;simp only [weakSuccCone,Finset.mem_union,ziff hx]
    · dsimp [v,refTime];omega
    · intro x hx h;rcases Finset.mem_union.mp h with pred|z
      · obtain ⟨y,hy,yx⟩ := (Finset.mem_filter.mp pred).2;exact (newCenter hy).2 ▸ (timeDecrease (newCenter hy).1 hx yx).le
      · exact ((newCenter z).2).ge
    · exact fun x hx hv hh => centerLate hx hh hv
    · intro x hx lt no
      have e := inRange hx (show τ x < v by dsimp [v,refTime];omega)
      exact hsep.2.2.2.1 x (Finset.mem_sdiff.mpr ⟨domU ▸ e,fun h => no ((low e).mp h)⟩) (onE e ▸ lt)
    · intro x hx lt upper yes
      have e := inRange hx upper
      exact hsep.2.2.2.2 x ((low e).mpr yes) (onE e ▸ lt)
  · exact subtrees_of_reversed_rank_gaps m prec hm hp rank hr S₀ h₀ walk several normalized left right center cover hsw hpast pri leftEq rightEq lr rR norm complete sep dual U marks last normalizedU uf ulen feas prefixEq sorted ending endSep markSep links
