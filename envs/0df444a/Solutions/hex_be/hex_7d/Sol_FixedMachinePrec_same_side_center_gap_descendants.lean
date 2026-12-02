-- Prove2me | solution 1 for FixedMachinePrec.same_side_center_gap_descendants
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @kj
-- created : 2026-12-01T17:55:23.647154+00:00
-- url     : https://prove2.me/submissions/eb793a5a-470c-48db-9629-5e02efde180b
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_68.hex_1a.Def_FixedMachinePrec_Formula
import Definitions.hex_61.hex_1e.Def_FixedMachinePrec_Hierarchy
import Definitions.hex_76.hex_f0.Def_FixedMachinePrec_Separator

import Theorems.hex_61.hex_00.Thm_FixedMachinePrec_left_sentinel_prefix_step
import Theorems.hex_5e.hex_03.Thm_FixedMachinePrec_opposite_forests_at_sentinel_prefix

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

private theorem between_mem {N} {S : List (Finset (Fin N))} (hd : S.Pairwise Disjoint) (a b x) :
    x ∈ slotsBetween S a b ↔ x ∈ unionSlots S ∧ a < localTime S x ∧ localTime S x < b := by
  simp only [slotsBetween,Finset.mem_biUnion,Finset.mem_filter,Finset.mem_range]
  constructor
  · rintro ⟨i,⟨hi,ha,hb⟩,hx⟩
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi] at hx
    exact ⟨(union_mem _ _).mpr ⟨_,List.getElem_mem hi,hx⟩,slot_time hd hi hx ▸ ha,slot_time hd hi hx ▸ hb⟩
  · rintro ⟨hu,ha,hb⟩; obtain ⟨i,hi,hx⟩ := location hu
    exact ⟨i,⟨hi,slot_time hd hi hx ▸ ha,slot_time hd hi hx ▸ hb⟩,by simpa [List.getD_eq_getElem?_getD,hi] using hx⟩




private theorem full_count {N m} {p : Fin N → Fin N → Prop} {W S} (hs : IsFullSchedule p m W S) : W.card = m*S.length := by
  obtain ⟨hslot,hdis,hu,horder⟩ := hs
  clear horder
  rw [← hu]; clear hu
  induction S with
  | nil => simp
  | cons a s ih =>
    have hd := List.pairwise_cons.mp hdis
    have dj : Disjoint a (s.foldr (· ∪ ·) ∅) := by
      have aux (l : List (Finset (Fin N))) (h : ∀ b ∈ l, Disjoint a b) : Disjoint a (l.foldr (· ∪ ·) ∅) := by
        induction l with
        | nil => simp
        | cons b l ih => simp [h b (by simp),ih (fun c hc => h c (by simp [hc]))]
      exact aux _ hd.1
    simp only [List.foldr_cons,Finset.card_union_of_disjoint dj,List.length_cons,Nat.mul_add,Nat.mul_one]
    rw [(hslot a (by simp)).1,ih (fun b hb => hslot b (by simp [hb])) hd.2,Nat.add_comm]


set_option maxHeartbeats 3000000 in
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
    let splitBelow := fun (D : Finset (Finset (Fin N))) => ∀ W ∈ D, m<W.card → ∃ T ts, IsFullSchedule prec m W T ∧ ts ≠ [] ∧
            ts.Pairwise (· < ·) ∧ (∀ t ∈ ts, 1 ≤ t ∧ t ≤ T.length) ∧ (∀ t ∈ ts, cut W T t) ∧
            ∀ G ∈ gaps T ts, G.Nonempty → (G ∈ D ∧ m<G.card ∧ G.card<W.card) ∨ (G.card=m ∧ IsAntichainSet prec G)
    let A := slotsBetween normalized 0 center
    let J := normalized.getD (center-1) ∅
    A = predCone prec J ∪ (predCone prec finalSlot \ weakSuccCone prec J) →
    IsFullSchedule prec m A (normalized.take (center-1)) →
    (∀ x ∈ A, x ∉ I → x ∈ predCone prec J) →
    m < A.card → ∃ D : Finset (Finset (Fin N)), A ∈ D ∧ (∀ X ∈ D, X ≠ A → node X) ∧ splitBelow D := by
  classical
  let seed := slotsBetween S₀ 0 S₀.length
  let finalSlot := S₀.getD (S₀.length-1) ∅
  dsimp only
  intro cover switchCover past pri leftSet rightSet lr rr norm complete sep dual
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
  let splitBelow := fun (D : Finset (Finset (Fin N))) => ∀ W ∈ D, m<W.card → ∃ T ts, IsFullSchedule prec m W T ∧ ts ≠ [] ∧
          ts.Pairwise (· < ·) ∧ (∀ t ∈ ts, 1 ≤ t ∧ t ≤ T.length) ∧ (∀ t ∈ ts, cut W T t) ∧
          ∀ G ∈ gaps T ts, G.Nonempty → (G ∈ D ∧ m<G.card ∧ G.card<W.card) ∨ (G.card=m ∧ IsAntichainSet prec G)
  let Start := slotsBetween normalized 0 center
  let boundary := normalized.getD (center-1) ∅
  intro exactSet startFull highStart startBig
  have grow (n : ℕ) (W : Finset (Fin N)) (P : List (Finset (Fin N))) (B : Finset (Fin N)) (R : List (Finset (Fin N))) (history : Finset (Fin N))
      (hn : W.card=n) (kind : history=Finset.univ ∨ ∃ Z ∈ R, history=predCone prec Z)
      (form : W = predCone prec B ∪ (history \ weakSuccCone prec B))
      (wholeOld : IsFullSchedule prec m Finset.univ (P++B::R)) (localP : IsFullSchedule prec m W P) (big : m<W.card) :
      ∃ D : Finset (Finset (Fin N)), W∈D ∧ (∀ X ∈ D, X≠W → node X) ∧ splitBelow D := by
    induction n using Nat.strong_induction_on generalizing W P B R history with
    | h n ih =>
      obtain ⟨S,c,hs,whole,hsep,dual,pb,global,split,feas,smaller,base⟩ := left_sentinel_prefix_step prec hm hp P B R wholeOld W localP big
      let A := slotsBetween S 0 c
      change A.Nonempty → A.card ≤ m → A.card=m ∧ IsAntichainSet prec A at base
      change A.card < W.card at smaller
      let J := S.getD (c-1) ∅
      change A = predCone prec J ∪ (predCone prec B \ weakSuccCone prec J) at global
      have dom : unionSlots S = W := hs.2.2.1
      have timeBound {x} (hx : x ∈ W) : 1 ≤ localTime S x ∧ localTime S x ≤ S.length := by
        obtain ⟨i,hi,h⟩ := location (s := S) (x := x) (dom ▸ hx)
        have := slot_time hs.2.1 hi h;omega
      have atSlot : 1 ≤ c ∧ c ≤ S.length := ⟨hsep.2.1,hsep.2.2.1⟩
      have ci : c-1 < S.length := by omega
      have lastCard := (whole.1 B (by simp)).1
      have cCard : J.card=m := by simpa only [J,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem ci,Option.getD_some] using (hs.1 _ (List.getElem_mem ci)).1
      have atomic (a : Atom N) (ha : a.Valid m) : a.eval prec rank ∈ atom :=
        Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Formula.atom a,ha,le_rfl,rfl⟩)
      have groupedOne {X} (hh cc : ℕ) (pos : 1 ≤ hh) (hX : X ∈ F 1) : grouped hh cc X := by
        obtain ⟨f,hv,hl,he⟩ := (Finset.mem_filter.mp hX).2
        exact ⟨X,Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,f,hv,hl.trans pos,he⟩),[],Or.inl le_rfl,by simp,rfl⟩
      let Q := Finset.univ \ predCone prec B
      have qgroup : grouped (m+4) 2 Q := groupedOne _ _ (by omega) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,(.atom (.pred B) : Formula N).compl,lastCard,le_rfl,rfl⟩)
      have emptyGroup : grouped 2 1 ∅ := groupedOne _ _ (by decide) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Formula.atom .empty,trivial,le_rfl,rfl⟩)
      let τ (x : Fin N) := if x ∈ W then localTime S x else S.length+1
      have bound (x) : 1 ≤ τ x := by
        by_cases h : x ∈ W
        · simpa [τ,h] using (timeBound h).1
        · simp [τ,h]
      have tm (x) : x ∈ A ↔ τ x < c := by
        simp only [A,between_mem hs.2.1,show unionSlots S=W from hs.2.2.1];by_cases h : x∈W
        · simp [h,τ,localTime]
        · simp [h,τ];omega
      have inc {x y} (hx : x ∈ W) (hy : y ∈ W) (h : prec x y) : τ x < τ y := by
        obtain ⟨i,hi,xi⟩ := location (s := S) (x := x) (dom ▸ hx)
        obtain ⟨j,hj,yj⟩ := location (s := S) (x := y) (dom ▸ hy)
        simp only [τ,if_pos hx,if_pos hy,slot_time hs.2.1 hi xi,slot_time hs.2.1 hj yj];exact Nat.succ_lt_succ (hs.2.2.2 _ _ hi hj _ _ xi yj h)
      have cj {x} (hx : x ∈ J) : x ∈ W ∧ τ x=c := by
        have h : x ∈ S[c-1] := by simpa [J,List.getD_eq_getElem?_getD,ci] using hx
        have mem : x ∈ W := (show unionSlots S=W from hs.2.2.1) ▸ (union_mem _ _).mpr ⟨_,List.getElem_mem ci,h⟩
        exact ⟨mem,by simp only [τ,if_pos mem,slot_time hs.2.1 ci h];exact Nat.sub_add_cancel atSlot.1⟩
      have predC (x) (hx : x ∈ predCone prec J) : τ x < c := by rw [← tm];exact global ▸ Finset.mem_union_left _ hx
      have cWeak (x) (hx : x ∈ weakSuccCone prec J) : c ≤ τ x := by
        by_cases Wx : x ∈ W
        · rcases Finset.mem_union.mp hx with h|h
          · obtain ⟨z,hz,hzx⟩ := (Finset.mem_filter.mp h).2;exact (cj hz).2 ▸ (inc (cj hz).1 Wx hzx).le
          · exact ((cj h).2).ge
        · simp [τ,Wx];omega
      have nodeA : node A := by
        refine ⟨τ,0,0,c,S.length+1,predCone prec B,le_rfl,atSlot.1,by omega,?_,Q,qgroup,predCone prec J,atomic (.pred J) cCard,∅,atomic .empty trivial,?_,?_,predC,by simp,?_,Finset.univ,atomic .univ trivial,predCone prec B,atomic (.pred B) lastCard,weakSuccCone prec J,atomic (.weakSucc J) cCard,?_,?_,?_,cWeak,Or.inl ⟨∅,emptyGroup,?_,?_⟩⟩
        · intro x;rw [tm];have := bound x;omega
        · simp [Q]
        · intro x h;have xa := (Finset.mem_sdiff.mp h).1
          rcases Finset.mem_union.mp (global ▸ xa) with hy|hy
          · exact hy
          · exact False.elim ((Finset.mem_sdiff.mp h).2 (Finset.mem_sdiff.mp hy).1)
        · intro x _ h;have := bound x;omega
        · simp
        · intro x _;exact bound x
        · intro x hx;have mem := pb hx;have := (timeBound mem).2;simp [τ,mem];omega
        · simp
        · intro x hx cx;have mem := pb hx
          have hI : x ∈ W ∩ predCone prec B := Finset.mem_inter.mpr ⟨mem,hx⟩
          rcases cx.eq_or_lt with e|lt
          · obtain ⟨i,hi,hx'⟩ := location (s := S) (x := x) (dom ▸ mem)
            have h := slot_time hs.2.1 hi hx';simp [τ,mem] at e
            have ei : i=c-1 := by clear * - h e;omega
            exact Finset.mem_union_right _ (by simpa only [J,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem ci,Option.getD_some,ei] using hx')
          · exact Finset.mem_union_left _ (hsep.2.2.2.2 x hI (by simpa [τ,mem] using lt))
      obtain ⟨repl,marks,hrepl,mc,sort,bounds,pref,otherCuts,others⟩ := opposite_forests_at_sentinel_prefix m prec hm hp rank hr W B R history kind form S c hs whole hsep dual
      have slotAt {x} (hx : x∈W) : x∈J ↔ τ x=c := by
        refine ⟨fun h => (cj h).2,?_⟩;intro h
        obtain ⟨i,hi,mem⟩ := location (s := S) (x := x) (dom ▸ hx)
        have e := slot_time hs.2.1 hi mem; simp only [τ,if_pos hx] at h
        have ei : i=c-1 := by clear * - h e; omega
        simpa only [J,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem ci,Option.getD_some,ei] using mem
      have centerCut : cut W repl c := by
        refine ⟨τ,c,Or.inl ?_,predCone prec J,atomic (.pred J) cCard,succCone prec J,atomic (.succ J) cCard,weakPredCone prec J,atomic (.weakPred J) cCard,weakSuccCone prec J,atomic (.weakSucc J) cCard,?_,?_,?_,?_,Or.inl ?_⟩
        · intro x;rw [pref,between_mem hs.2.1,dom];by_cases hx : x∈W <;> simp [hx,τ,localTime]
        · intro x hx hh;obtain ⟨z,hz,hxz⟩ := (Finset.mem_filter.mp hh).2
          exact (cj hz).2 ▸ inc hx (cj hz).1 hxz
        · intro x hx hh;obtain ⟨z,hz,hzx⟩ := (Finset.mem_filter.mp hh).2
          exact (cj hz).2 ▸ inc (cj hz).1 hx hzx
        · intro x hx;simp only [weakPredCone,Finset.mem_union,slotAt hx]
        · intro x hx;simp only [weakSuccCone,Finset.mem_union,slotAt hx]
        · refine ⟨predCone prec B,⟨_,atomic (.pred B) lastCard,∅,emptyGroup,by simp [Atom.eval]⟩,?_,?_⟩
          · intro x hx ht no;apply hsep.2.2.2.1 x _ (by simpa only [τ,if_pos hx] using ht)
            exact Finset.mem_sdiff.mpr ⟨dom ▸ hx,fun h => no (Finset.mem_inter.mp h).2⟩
          · intro x hx ht yes;exact hsep.2.2.2.2 x (Finset.mem_inter.mpr ⟨hx,yes⟩) (by simpa only [τ,if_pos hx] using ht)
      let gapsList := gaps repl marks
      let largeGaps := gapsList.toFinset.filter fun X => m<X.card
      have branch (X) (hX : X∈largeGaps) : ∃ D : Finset (Finset (Fin N)), X∈D ∧ (∀ Y ∈ D,node Y) ∧ splitBelow D := by
        obtain ⟨hmemb,large⟩ := Finset.mem_filter.mp hX
        by_cases eq : X=A
        · subst X
          have smaller' : A.card<n := hn ▸ smaller
          let tail := S.drop c ++ B::R
          have w : IsFullSchedule prec m Finset.univ (S.take (c-1) ++ J::tail) := by
            have eq : S.take (c-1) ++ J::tail = S++B::R := by simp only [tail,← List.cons_append,← List.append_assoc];change (S.take (c-1) ++ S.getD (c-1) ∅ :: S.drop c) ++ B::R = _; rw [split]
            exact eq ▸ whole
          obtain ⟨D,ad,inD,more⟩ := ih A.card smaller' A (S.take (c-1)) J tail (predCone prec B) rfl (Or.inr ⟨B,by simp [tail],rfl⟩) global w feas large
          exact ⟨D,ad,fun Y hy => by by_cases e : Y=A;exact e ▸ nodeA;exact inD Y hy e,more⟩
        · rcases others X (List.mem_toFinset.mp hmemb) eq (Finset.card_pos.mp (by omega)) with term|next
          · omega
          · exact next.2.2
      let familyOf (X) := if h : X∈largeGaps then (branch X h).choose else ∅
      let forest := largeGaps.biUnion familyOf
      have branchOK {X} (h : X∈largeGaps) : X∈familyOf X ∧ (∀ Y∈familyOf X,node Y) ∧ splitBelow (familyOf X) := by simpa only [familyOf,dif_pos h] using (branch X h).choose_spec
      have incl {X Y} (h : X∈largeGaps) (y : Y∈familyOf X) : Y∈insert W forest := Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨X,h,y⟩)
      refine ⟨insert W forest,by simp,?_,?_⟩
      · intro Y hy ne
        obtain ⟨X,hX,hyX⟩ := Finset.mem_biUnion.mp ((Finset.mem_insert.mp hy).resolve_left ne)
        exact (branchOK hX).2.1 _ hyX
      · intro Y hy hlarge
        rcases Finset.mem_insert.mp hy with rfl|hy
        · refine ⟨repl,marks,hrepl,fun e => by simpa [e] using mc,sort,bounds,?_,?_⟩
          · intro t ht;by_cases e : t=c;exact e ▸ centerCut;exact otherCuts t ht e
          · intro X hX hne
            have condition : (X.card=m ∧ IsAntichainSet prec X) ∨ (m<X.card ∧ X.card<Y.card) := by
              by_cases e : X=A
              · subst X;by_cases b : m<A.card;exact Or.inr ⟨b,smaller⟩;exact Or.inl (base hne (by omega))
              · rcases others X hX e hne with terminal|⟨lb,ub,_⟩;exact Or.inl terminal;exact Or.inr ⟨lb,ub⟩
            rcases condition with terminal|⟨lb,ub⟩
            · exact Or.inr terminal
            · have hg : X∈largeGaps := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hX,lb⟩
              exact Or.inl ⟨incl hg (branchOK hg).1,lb,ub⟩
        · obtain ⟨X,hX,hyX⟩ := Finset.mem_biUnion.mp hy
          obtain ⟨s,ts,hs,hk,hi,hr,hcut,hgap⟩ := (branchOK hX).2.2 Y hyX hlarge
          refine ⟨s,ts,hs,hk,hi,hr,hcut,?_⟩;intro Z hz hne
          rcases hgap Z hz hne with ⟨mem,lb,ub⟩|terminal
          · exact Or.inl ⟨incl hX mem,lb,ub⟩
          · exact Or.inr terminal
  have lo := sep.2.1;have hi := sep.2.2.1
  have ci : center-1<normalized.length := by omega
  have eq : normalized.take (center-1) ++ boundary :: normalized.drop center = normalized := by
    simp only [boundary,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem ci,Option.getD_some]
    rw [← List.singleton_append,← List.append_assoc,← List.take_succ_eq_append_getElem ci,Nat.sub_add_cancel lo,List.take_append_drop]
  let R := normalized.drop center ++ [finalSlot]
  have w : IsFullSchedule prec m Finset.univ (normalized.take (center-1) ++ boundary::R) := by
    have e : normalized.take (center-1) ++ boundary::R = normalized++[finalSlot] := by simp only [R,← List.cons_append,← List.append_assoc,eq]
    exact e ▸ complete
  exact grow Start.card Start (normalized.take (center-1)) boundary R (predCone prec finalSlot) rfl (Or.inr ⟨finalSlot,by simp [R],rfl⟩) exactSet w startFull startBig
