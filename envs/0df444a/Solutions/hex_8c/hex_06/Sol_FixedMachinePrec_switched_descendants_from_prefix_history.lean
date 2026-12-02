-- Prove2me | solution 1 for FixedMachinePrec.switched_descendants_from_prefix_history
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @kj
-- created : 2026-12-02T07:56:07.605031+00:00
-- url     : https://prove2.me/submissions/1bd754eb-9cf2-4677-b0b1-1e24b99ba396
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_68.hex_1a.Def_FixedMachinePrec_Formula
import Definitions.hex_61.hex_1e.Def_FixedMachinePrec_Hierarchy
import Definitions.hex_76.hex_f0.Def_FixedMachinePrec_Separator

import Theorems.hex_2f.hex_8f.Thm_FixedMachinePrec_children_after_switch_pair_promotion
import Theorems.hex_ff.hex_50.Thm_FixedMachinePrec_normalized_switch_pair_marks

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


private theorem between_mem {N} {S : List (Finset (Fin N))} (hd : S.Pairwise Disjoint) (a b x) :
    x ∈ slotsBetween S a b ↔ x ∈ unionSlots S ∧ a < localTime S x ∧ localTime S x < b := by
  simp only [slotsBetween,Finset.mem_biUnion,Finset.mem_filter,Finset.mem_range]
  constructor
  · rintro ⟨i,⟨hi,ha,hb⟩,hx⟩
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi] at hx
    exact ⟨(union_mem _ _).mpr ⟨_,List.getElem_mem hi,hx⟩,slot_time hd hi hx ▸ ha,slot_time hd hi hx ▸ hb⟩
  · rintro ⟨hu,ha,hb⟩; obtain ⟨i,hi,hx⟩ := location hu
    exact ⟨i,⟨hi,slot_time hd hi hx ▸ ha,slot_time hd hi hx ▸ hb⟩,by simpa [List.getD_eq_getElem?_getD,hi] using hx⟩


set_option maxHeartbeats 2400000 in
theorem solution {N : ℕ} (m : ℕ) (prec : Fin N → Fin N → Prop) [DecidableRel prec] (hm : 3 ≤ m) (hp : IsStrictOrder' prec) (rank : Fin N → ℕ) (hr : IsTopoRank prec rank) (seed : Finset (Fin N)) (finalSlot : Finset (Fin N)) (exterior : List (Finset (Fin N))) (history : Finset (Fin N))
    (kind : history=Finset.univ ∨ ∃ Z ∈ exterior, history=predCone prec Z)
    (formula : seed = predCone prec finalSlot ∪ (history \ weakSuccCone prec finalSlot)) (normalized : List (Finset (Fin N))) (center : ℕ)
    (original : IsFullSchedule prec m seed normalized) (complete : IsFullSchedule prec m Finset.univ (normalized ++ finalSlot :: exterior)) :
    let I := seed ∩ predCone prec finalSlot
    let flip := fun x y => prec y x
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
    let E := unionSlots (normalized.drop center)
    let K := E ∩ (seed \ I)
    let rr := fun x => N+1-rank x
    ∀ (U : List (Finset (Fin N))) (marks : List ℕ) (last : ℕ),
      (∃ A B, A.toFinset=K ∧ B.toFinset=E \ K ∧ A.Pairwise (fun x y => rr x < rr y) ∧ B.Pairwise (fun x y => rr x < rr y) ∧ IsPriorityList flip E (A++B) ∧ IsNormalized flip m E (A++B) U) → IsFullSchedule flip m E U → U.length = (normalized.drop center).length →
      IsFullSchedule prec m seed (normalized.take center ++ U.reverse) →
      slotsBetween (normalized.take center ++ U.reverse) 0 center = slotsBetween normalized 0 center →
      let sep' := fun L t => if t=0 then L=∅ else Separates flip U L t
      (0::marks).Pairwise (· < ·) → (0::marks).getLast? = some last → sep' K last →
      (∀ t ∈ marks, 1 ≤ t ∧ t ≤ U.length ∧ ∃ k ≤ N, Separates flip U (K.filter fun x => rr x ≤ k) t) →
      (0::marks).IsChain (fun a b => ∃ k ≤ N, let L := K.filter fun x => rr x ≤ k
        sep' L a ∧ sep' L b ∧ ∃ e ∈ U.getD (b-1) ∅, ∀ y ∈ E \ L, ¬flip y e) →
      let S := normalized.take center ++ U.reverse
      let actual := center :: (marks.reverse.map (fun q => normalized.length+1-q))
      ∀ A ∈ gaps S actual, A ≠ slotsBetween normalized 0 center → m < A.card →
      ∀ p q k : ℕ, p < q → q ≤ U.length+1 → k ≤ N →
      (q=U.length+1 → k=N) →
      let L := K.filter (fun x => rr x ≤ k)
      sep' L p → (q < U.length+1 → Separates flip U L q) →
      (q < U.length+1 → ∃ e ∈ U.getD (q-1) ∅, ∀ y ∈ E \ L, ¬flip y e) →
      A = slotsBetween U p q → IsFullSchedule flip m A ((U.drop p).take (q-1-p)) →
      let G := history \ weakPredCone flip finalSlot
      let firstEntry := G ∩ Atom.rankSuffixSet rr (k+1)
      let companion := succCone flip finalSlot
      (A ∩ (firstEntry ∪ companion) = A \ L) →
      (∀ x ∈ firstEntry ∪ companion, x ∈ seed) →
      (p ≠ 0 → ∀ x ∈ firstEntry ∪ companion, x ∈ E → localTime U x ≤ p → x ∈ weakPredCone flip (U.getD (p-1) ∅)) →
      ∃ D : Finset (Finset (Fin N)), A ∈ D ∧ (∀ X ∈ D, X ≠ A → node X) ∧ ∀ W ∈ D, m<W.card → ∃ T ts, IsFullSchedule prec m W T ∧ ts ≠ [] ∧
            ts.Pairwise (· < ·) ∧ (∀ t ∈ ts, 1 ≤ t ∧ t ≤ T.length) ∧ (∀ t ∈ ts, cut W T t) ∧
            ∀ G ∈ gaps T ts, G.Nonempty → (G ∈ D ∧ m<G.card ∧ G.card<W.card) ∨ (G.card=m ∧ IsAntichainSet prec G)  := by
  classical
  let I := seed ∩ predCone prec finalSlot
  let flip := fun x y => prec y x
  dsimp only;intro sep dual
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
  let rr := fun x => N+1-rank x
  intro U marks last Upri uf ulen whole pref ord ending ex marksOK links
  intro A agap different big p q k pq qb kb terminal psep qsep spare same full
  let G := history \ weakPredCone flip finalSlot
  let companion := succCone flip finalSlot
  let firstEntry := G ∩ Atom.rankSuffixSet rr (k+1)
  let Q := firstEntry ∪ companion
  let L := K.filter (fun x => rr x ≤ k)
  intro localQ globalQ past
  let row := fun t => U.getD (t-1) ∅
  let leftSlot := if p=0 then finalSlot else row p
  let rightSlot := if q=U.length+1 then normalized.getD (center-1) ∅ else row q
  let P := predCone flip rightSlot
  let D := companion
  let ext := succCone flip leftSlot
  have lowL : A ∩ Q = A \ L := localQ
  have domU : unionSlots U=E := uf.2.2.1
  have subset : A ⊆ E := by intro x hx;rw [same,between_mem uf.2.1,domU] at hx;exact hx.1
  have subSeed : E ⊆ seed := by
    intro x hx;obtain ⟨B,hB,xb⟩ := (union_mem _ _).mp hx
    exact (show unionSlots normalized=seed from original.2.2.1) ▸ (union_mem _ _).mpr ⟨_,(List.drop_sublist _ _).subset hB,xb⟩
  have cover : A ∩ Q ⊆ P := by
    intro x hx;have ha := (Finset.mem_inter.mp hx).1;have ex := subset ha
    have high := (Finset.mem_sdiff.mp (lowL ▸ hx)).2
    have tm : localTime U x < q := by rw [same,between_mem uf.2.1] at ha;exact ha.2.2
    by_cases eq : q=U.length+1
    · have e := terminal eq
      have lk : L=K := by
        ext y
        have le : rr y ≤ N := by dsimp [rr];have := hr.1 y;omega
        simp only [L,e,Finset.mem_filter,le,and_true]
      have notK := lk ▸ high
      have ix : x∈I := by by_contra no;exact notK (Finset.mem_inter.mpr ⟨ex,Finset.mem_sdiff.mpr ⟨subSeed ex,no⟩⟩)
      obtain ⟨B,hB,xb⟩ := (union_mem _ _).mp ex
      obtain ⟨i,il,rfl⟩ := List.mem_iff_getElem.mp hB
      have si : center+i<normalized.length := by simp only [List.length_drop] at il;omega
      have time := slot_time original.2.1 si (x := x) (by simpa only [List.getElem_drop] using xb)
      have ht : center<localTime normalized x := by omega
      simpa only [P,rightSlot,if_pos eq,flip,predCone,succCone] using sep.2.2.2.2 x ix ht
    · simpa only [P,rightSlot,if_neg eq] using (qsep (lt_of_le_of_ne qb eq)).2.2.2.1 x (Finset.mem_sdiff.mpr ⟨domU ▸ ex,high⟩) tm
  have firstCovered : A \ Q ⊆ ext := by
    intro x hx;obtain ⟨ax,notQ⟩ := Finset.mem_sdiff.mp hx
    have low : x∈L := by by_contra h;exact notQ (Finset.mem_inter.mp (lowL ▸ Finset.mem_sdiff.mpr ⟨ax,h⟩)).2
    by_cases eq : p=0
    · change (if p=0 then L=∅ else Separates flip U L p) at psep
      have e : L=∅ := by simpa only [if_pos eq] using psep
      simpa [e] using low
    · have sp : Separates flip U L p := by simpa only [if_neg eq] using psep
      rw [same,between_mem uf.2.1] at ax;simpa only [ext,leftSlot,if_neg eq] using sp.2.2.2.2 x low ax.2.1
  have birth : A \ D ⊆ G := by
    intro x hx;have h := subSeed (subset (Finset.mem_sdiff.mp hx).1);rw [formula] at h
    exact (Finset.mem_union.mp h).resolve_left (Finset.mem_sdiff.mp hx).2
  have flipStrict : IsStrictOrder' flip := ⟨hp.1,fun x y z hxy hyz => hp.2 z y x hyz hxy⟩
  have ranks : IsTopoRank flip rr := by
    refine ⟨fun x => ?_,?_,?_⟩
    · have := hr.1 x;dsimp [rr];omega
    · intro x y e;apply hr.2.1;change N+1-rank x=N+1-rank y at e;have := hr.1 x;have := hr.1 y;omega
    · intro x y h;have := hr.2.2 y x h;have := hr.1 x;have := hr.1 y;dsimp [rr];omega
  have ideal : IsIdealIn flip Finset.univ P := by
    refine ⟨Finset.subset_univ _,?_⟩; intro y hy x hx xy
    obtain ⟨z,hz,yz⟩ := (Finset.mem_filter.mp hy).2;exact Finset.mem_filter.mpr ⟨hx,z,hz,flipStrict.2 _ _ _ xy yz⟩
  have up (Z : Finset (Fin N)) (x) (hx : x∈succCone flip Z) (y) (xy : flip x y) : y∈succCone flip Z := by
    obtain ⟨z,hz,zx⟩ := (Finset.mem_filter.mp hx).2;exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,z,hz,flipStrict.2 _ _ _ zx xy⟩
  obtain ⟨a,b,d,t,V,kept,v,hpri,hv,sorted,ab,bb,db,tb,inc,last',vm,cs,atMarks,chain⟩ := normalized_switch_pair_marks flip flipStrict rr ranks A P G D (k+1) (by omega) ideal (up finalSlot) birth ext (fun x hx y _ => up leftSlot x hx y) ⟨_,full⟩ hm (Finset.card_pos.mp (by omega)) cover firstCovered
  obtain ⟨s,ts,hs,hk,hi,range,keep,extra,forests⟩ := children_after_switch_pair_promotion m prec hm hp rank hr seed finalSlot exterior history kind formula normalized center original complete sep dual U marks last Upri uf ulen whole pref ord ending ex marksOK links A agap different big p q k pq qb kb terminal psep qsep spare same full localQ globalQ past cover firstCovered birth a b d t V kept v hpri hv sorted ab bb db tb inc last' vm cs atMarks chain
  have fcard : finalSlot.card=m := (complete.1 finalSlot (by simp)).1
  have zcard {j} (pos : 1 ≤ j) (bound : j ≤ U.length) : (row j).card=m := by
    have i : j-1<U.length := by omega
    simpa [row,List.getD_eq_getElem?_getD,i] using (uf.1 _ (List.getElem_mem i)).1
  have rcard : rightSlot.card=m := by
    by_cases eq : q=U.length+1
    · have i : center-1<normalized.length := by have := sep.2.1;have := sep.2.2.1;omega
      simpa [rightSlot,eq,List.getD_eq_getElem?_getD,i] using (original.1 _ (List.getElem_mem i)).1
    · simpa only [rightSlot,if_neg eq] using zcard (j := q) (by omega) (by omega)
  have atomic (atom' : Atom N) (h : atom'.Valid m) : atom'.eval flip rr ∈ atom := Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Formula.atom atom',h,le_rfl,rfl⟩)
  have flatCost {X} (flat : ∃ j, 1≤j ∧ j≤N+1 ∧ (X=D∪Atom.rankSuffixSet rr j ∨ X=D∩Atom.rankSuffixSet rr j)) : grouped 2 1 X := by
    obtain ⟨j,jlo,jhi,hx|hx⟩ := flat
    · refine ⟨X,Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,.union (.atom (.succ finalSlot)) (.atom (.rankSuffix j)),⟨fcard,⟨jlo,jhi⟩⟩,le_rfl,hx.symm⟩),[],Or.inl le_rfl,by simp,rfl⟩
    · refine ⟨X,Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,.inter (.atom (.succ finalSlot)) (.atom (.rankSuffix j)),⟨fcard,⟨jlo,jhi⟩⟩,le_rfl,hx.symm⟩),[],Or.inl le_rfl,by simp,rfl⟩
  have dom : unionSlots V=A := hv.1.2.2.1
  have checkCut {j} (hj : j∈kept) : cut A s (V.length+1-j) := by
    obtain ⟨jlo,jhi,F,hF,hsep⟩ := atMarks j hj
    let Z := V.getD (j-1) ∅
    have ji : j-1<V.length := by omega
    have eq : Z=V[j-1] := by simp [Z,List.getD_eq_getElem?_getD,ji]
    have card : Z.card=m := eq ▸ (hv.1.1 _ (List.getElem_mem ji)).1
    have rowTime {x} (hx : x∈Z) : x∈A ∧ localTime V x=j := by
      have xi : x∈V[j-1] := eq ▸ hx
      exact ⟨dom ▸ (union_mem _ _).mpr ⟨_,List.getElem_mem ji,xi⟩,(slot_time hv.1.2.1 ji xi).trans (Nat.sub_add_cancel jlo)⟩
    have weak {x} (hx : x∈A) : x∈Z ↔ localTime V x=j := by
      constructor;exact fun h => (rowTime h).2
      intro xt;obtain ⟨i,il,xi⟩ := location (dom ▸ hx);have e := slot_time hv.1.2.1 il xi; have ij : i=j-1 := by clear * - xt e jlo;omega
      simpa only [eq,ij] using xi
    have revD : V.reverse.Pairwise Disjoint := List.pairwise_reverse.mpr (hv.1.2.1.imp fun h => h.symm)
    have revDom : unionSlots V.reverse=A := by rw [← dom];ext x;simp only [union_mem,List.mem_reverse]
    refine ⟨localTime V,j,Or.inr ?_,predCone flip Z,atomic (.pred Z) card,succCone flip Z,atomic (.succ Z) card,weakPredCone flip Z,atomic (.weakPred Z) card,weakSuccCone flip Z,atomic (.weakSucc Z) card,?_,?_,?_,?_,Or.inl ?_⟩
    · intro x; rw [(keep j hj).2,prefix_time revD,revDom];apply and_congr_right; intro xA
      have ht := reversed_time hv.1.2.1 (dom ▸ xA);omega
    · intro x hx h;obtain ⟨y,hy,xy⟩ := (Finset.mem_filter.mp h).2;exact (rowTime hy).2 ▸ schedule_inc hv.1 hx (rowTime hy).1 xy
    · intro x hx h;obtain ⟨y,hy,yx⟩ := (Finset.mem_filter.mp h).2;exact (rowTime hy).2 ▸ schedule_inc hv.1 (rowTime hy).1 hx yx
    · intro x hx;simp only [weakPredCone,Finset.mem_union,weak hx]
    · intro x hx;simp only [weakSuccCone,Finset.mem_union,weak hx]
    · refine ⟨P \ F,⟨P,atomic (.pred rightSlot) rcard,F,flatCost hF,rfl⟩,?_,?_⟩
      · intro x hx h nx;exact hsep.2.2.2.1 x (Finset.mem_sdiff.mpr ⟨dom ▸ hx,fun h => nx (Finset.mem_inter.mp h).2⟩) h
      · intro x hx h yes;exact hsep.2.2.2.2 x (Finset.mem_inter.mpr ⟨hx,yes⟩) h
  let largeGaps := (gaps s ts).toFinset.filter fun X => m<X.card
  have branch (X) (hX : X∈largeGaps) := ((forests X (List.mem_toFinset.mp (Finset.mem_filter.mp hX).1) (Finset.card_pos.mp (by have := (Finset.mem_filter.mp hX).2;change m<X.card at this;omega))).resolve_left (fun h => (by have := (Finset.mem_filter.mp hX).2;change m<X.card at this;omega))).2.2
  let subtree (X) := if h : X∈largeGaps then (branch X h).choose else ∅
  let forest := largeGaps.biUnion subtree
  have incD {X Y} (h : X∈largeGaps) (hy : Y∈subtree X) : Y∈insert A forest := Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨X,h,hy⟩)
  have subtreeOK {X} (h : X∈largeGaps) := (branch X h).choose_spec
  have member {X} (h : X∈largeGaps) : X∈subtree X := by simpa only [subtree,dif_pos h] using (subtreeOK h).1
  refine ⟨insert A forest,by simp,?_,?_⟩
  · intro Y hy ne; obtain ⟨X,hX,yD⟩ := Finset.mem_biUnion.mp ((Finset.mem_insert.mp hy).resolve_left ne);exact (subtreeOK hX).2.1 _ (by simpa only [subtree,dif_pos hX] using yD)
  · intro Y hy size;rcases Finset.mem_insert.mp hy with rfl|hy
    · refine ⟨s,ts,hs,hk,hi,range,?_,?_⟩
      · intro j hj;by_cases inherited : ∃ z∈kept, j=V.length+1-z
        · obtain ⟨z,hz,rfl⟩ := inherited;exact checkCut hz
        · exact extra j hj (fun z hz e => inherited ⟨z,hz,e⟩)
      · intro X hx hn;rcases forests X hx hn with ter|⟨lb,ub,_⟩
        · exact Or.inr ter
        · have lg : X∈largeGaps := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hx,lb⟩;exact Or.inl ⟨incD lg (member lg),lb,ub⟩
    · obtain ⟨Z,lg,zY⟩ := Finset.mem_biUnion.mp hy
      obtain ⟨Zs,zs,hZ,nz,order,bd,ct,ch⟩ := (subtreeOK lg).2.2 Y (by simpa only [subtree,dif_pos lg] using zY) size
      refine ⟨Zs,zs,hZ,nz,order,bd,ct,?_⟩; intro X hx hn
      rcases ch X hx hn with ⟨mem,lb,ub⟩|term
      · exact Or.inl ⟨incD lg (by simpa only [subtree,dif_pos lg] using mem),lb,ub⟩
      · exact Or.inr term
