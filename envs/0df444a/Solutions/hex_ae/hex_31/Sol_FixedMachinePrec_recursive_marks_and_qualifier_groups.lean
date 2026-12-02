-- Prove2me | solution 1 for FixedMachinePrec.recursive_marks_and_qualifier_groups
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @kj
-- created : 2026-12-01T13:48:00.409644+00:00
-- url     : https://prove2.me/submissions/883e9adc-ba65-4826-b7c7-3dea2da75104
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_68.hex_1a.Def_FixedMachinePrec_Formula
import Definitions.hex_61.hex_1e.Def_FixedMachinePrec_Hierarchy
import Definitions.hex_76.hex_f0.Def_FixedMachinePrec_Separator

import Theorems.hex_3d.hex_93.Thm_FixedMachinePrec_subtrees_below_prefix_center
import Theorems.hex_b0.hex_3a.Thm_FixedMachinePrec_normalized_prefix_center

open FixedMachinePrec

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



set_option maxHeartbeats 2000000 in
theorem solution {N : ℕ} (m : ℕ) (prec : Fin N → Fin N → Prop) [DecidableRel prec] (hm : 3 ≤ m) (hp : IsStrictOrder' prec) (rank : Fin N → ℕ) (hr : IsTopoRank prec rank)
    (hf : ∃ S, IsFullSchedule prec m Finset.univ S)
    (walk : ∀ (p : Fin N → Fin N → Prop) [DecidableRel p], IsStrictOrder' p → ∀ U pri S,
    IsPriorityList p U pri → IsNormalized p m U pri S → ∀ k s, k < U.card → ∀ ext : Finset (Fin N),
    (∀ x ∈ ext, ∀ y ∈ U, p x y → y ∈ ext) →
    let sep := fun L r => if r=0 then L ⊆ ext else Separates p S L r
    sep (priorityPrefix pri k) s → ∃ t ≥ s, sep (priorityPrefix pri k) t ∧ sep (priorityPrefix pri (k+1)) t ∧
      (s < t → ∃ e ∈ S.getD (t-1) ∅, ∀ y ∈ U \ priorityPrefix pri k, ¬p y e)) :
    let F := family prec rank m
    let layer := fun k => F k ∪ family (fun x y => prec y x) (fun x => N+1-rank x) m k
    let charged := fun (g : ℕ) => g ≤ 1 ∨ ∃ (p : Fin N → Fin N → Prop) (W L V Z : Finset (Fin N)) (G : Fin g → Finset (Fin N)),
      Z.card = m ∧ Z ⊆ W ∧ V ⊆ W ∧ (∀ i, ∃ x ∈ V, x ∈ G i ∧ x ∉ L) ∧
      (∀ x ∈ V \ L, ∃ y ∈ Z, p x y) ∧ (∀ i x, x ∈ G i → ∀ y, p x y → y ∈ G i) ∧
      (∀ i j, i ≠ j → Disjoint (G i ∩ W) (G j ∩ W)) ∧ (∃ e ∈ Z, ∀ x ∈ W \ L, ¬p x e)
    let grouped := fun h c (X : Finset (Fin N)) => ∃ head ∈ layer h, ∃ tail : List (Finset (Fin N)),
      charged (tail.length+1) ∧ (∀ A ∈ tail, A ∈ layer c) ∧ X = tail.foldl (· ∪ ·) head
    let atom := layer 1
    ∃ D : Finset (Finset (Fin N)), (m < N → Finset.univ ∈ D) ∧
      (∀ V ∈ D, V = Finset.univ ∨ ∃ (τ : Fin N → ℕ) (a p q b : ℕ) (L : Finset (Fin N)),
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
              (∀ x ∈ L, q ≤ τ x → τ x < v → x ∈ Z))) ∧
      ∀ W ∈ D, m < W.card → ∃ S marks, IsFullSchedule prec m W S ∧ marks ≠ [] ∧
        marks.Pairwise (· < ·) ∧ (∀ t ∈ marks, 1 ≤ t ∧ t ≤ S.length) ∧
        (∀ t ∈ marks, ∃ (τ : Fin N → ℕ) (q : ℕ),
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
             (∀ x ∈ W, q < τ x → τ x < v → x ∈ H₀ ∩ R → x ∈ Dq))) ∧
        ∀ A ∈ gaps S marks, A.Nonempty → (A ∈ D ∧ m < A.card ∧ A.card < W.card) ∨
          (A.card = m ∧ IsAntichainSet prec A)    := by
  classical
  dsimp only
  let F := family prec rank m
  let layer := fun k => F k ∪ family (fun x y => prec y x) (fun x => N+1-rank x) m k
  let charged := fun (g : ℕ) => g ≤ 1 ∨ ∃ (p : Fin N → Fin N → Prop) (W L V Z : Finset (Fin N)) (G : Fin g → Finset (Fin N)),
    Z.card = m ∧ Z ⊆ W ∧ V ⊆ W ∧ (∀ i, ∃ x ∈ V, x ∈ G i ∧ x ∉ L) ∧
    (∀ x ∈ V \ L, ∃ y ∈ Z, p x y) ∧ (∀ i x, x ∈ G i → ∀ y, p x y → y ∈ G i) ∧
    (∀ i j, i ≠ j → Disjoint (G i ∩ W) (G j ∩ W)) ∧ (∃ e ∈ Z, ∀ x ∈ W \ L, ¬p x e)
  let grouped := fun h c (X : Finset (Fin N)) => ∃ head ∈ layer h, ∃ tail : List (Finset (Fin N)),
    charged (tail.length+1) ∧ (∀ A ∈ tail, A ∈ layer c) ∧ X = tail.foldl (· ∪ ·) head
  let atom := layer 1
  have atomic (a : Atom N) (ha : a.Valid m) : a.eval prec rank ∈ atom :=
    Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Formula.atom a,ha,le_rfl,rfl⟩)
  have emptyGroup (h c : ℕ) (hh : 1 ≤ h) : grouped h c ∅ := by
    refine ⟨∅,Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Formula.atom .empty,trivial,hh,rfl⟩),[],Or.inl le_rfl,by simp,rfl⟩
  by_cases large : m<N
  case neg => exact ⟨∅,by simp [large],by simp,by simp⟩
  obtain ⟨S,hS⟩ := hf
  let T := S.length
  let τ := localTime S
  let Z := S.getD (T-1) ∅
  let V := slotsBetween S 0 T
  have count := full_count hS
  simp only [Finset.card_univ,Fintype.card_fin] at count
  change N = m*T at count
  have two : 2 ≤ T := by
    by_contra! h
    have bound := Nat.mul_le_mul_left m (show T ≤ 1 by omega)
    rw [Nat.mul_one,← count] at bound;omega
  have ix : T-1<S.length := by change T-1<T;omega
  have sz : Z.card=m := by simpa only [Z,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem ix,Option.getD_some] using (hS.1 _ (List.getElem_mem ix)).1
  have hu : unionSlots S = Finset.univ := hS.2.2.1
  have loc (x : Fin N) := location (s := S) (x := x) (by rw [hu];simp)
  have bounds (x : Fin N) : 1 ≤ τ x ∧ τ x ≤ T := by
    obtain ⟨i,hi,hx⟩ := loc x; have e : τ x = i+1 := slot_time hS.2.1 hi hx; change i < T at hi;omega
  have ztime (x : Fin N) : x ∈ Z ↔ τ x=T := by
    constructor
    · intro h; have hi : x ∈ S[T-1] := by simpa [Z,List.getD_eq_getElem?_getD,ix] using h
      exact (slot_time hS.2.1 ix hi).trans (by omega)
    · intro eq; obtain ⟨i,hi,mem⟩ := loc x;have e : τ x = i+1 := slot_time hS.2.1 hi mem
      have ei : i=T-1 := by omega
      simpa only [Z,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem ix,Option.getD_some,ei] using mem
  have vtime (x) : x ∈ V ↔ τ x<T := by
    simp only [V,between_mem hS.2.1,hu,Finset.mem_univ,true_and];have := bounds x; change 0 < τ x ∧ τ x < T ↔ τ x < T;omega
  have complement : V = Finset.univ \ Z := by ext x;simp only [vtime,Finset.mem_sdiff,Finset.mem_univ,true_and,ztime];have := bounds x;omega
  have card : V.card = N-m := by rw [complement,Finset.card_sdiff_of_subset (Finset.subset_univ _),sz];simp
  have below : V.card < N := by omega
  have one : V.card=m → IsAntichainSet prec V := by
    intro hv
    have tt : T=2 := by
      have hn : N=m*2 := by omega
      exact Nat.eq_of_mul_eq_mul_left (show 0 < m by omega) (count.symm.trans hn)
    have i0 : 0 < S.length := by change 0<T;omega
    have identity : V=S[0] := by
      ext x;rw [vtime];constructor
      · intro h;obtain ⟨i,hi,mem⟩ := loc x;have e : τ x=i+1 := slot_time hS.2.1 hi mem
        have ei : i=0 := by omega
        simpa only [ei] using mem
      · intro h; have e : τ x=1 := slot_time hS.2.1 i0 h;omega
    rw [identity];exact (hS.1 _ (List.getElem_mem i0)).2
  have floor : m ≤ V.card := by have h := Nat.mul_le_mul_left m two;omega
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
  let seed := V
  let SeedOK (D : Finset (Finset (Fin N))) :=
    (∀ V ∈ D, V = seed ∨ ∃ (τ : Fin N → ℕ) (a p q b : ℕ) (L : Finset (Fin N)),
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
              (∀ x ∈ L, q ≤ τ x → τ x < v → x ∈ Z))) ∧
      ∀ W ∈ D, m < W.card → ∃ S marks, IsFullSchedule prec m W S ∧ marks ≠ [] ∧
        marks.Pairwise (· < ·) ∧ (∀ t ∈ marks, 1 ≤ t ∧ t ≤ S.length) ∧
        (∀ t ∈ marks, ∃ (τ : Fin N → ℕ) (q : ℕ),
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
             (∀ x ∈ W, q < τ x → τ x < v → x ∈ H₀ ∩ R → x ∈ Dq))) ∧
        ∀ A ∈ gaps S marks, A.Nonempty → (A ∈ D ∧ m < A.card ∧ A.card < W.card) ∨
          (A.card = m ∧ IsAntichainSet prec A)

  obtain ⟨D,includeSeed,inherited⟩ : ∃ D : Finset (Finset (Fin N)), (m<V.card → V ∈ D) ∧ SeedOK D := by
    by_cases big : m < V.card
    · have three : 3 ≤ S.length := by change 3 ≤ T; by_contra! ht; have := Nat.mul_le_mul_left m (show T≤2 by omega); omega
      have history : ∀ x ∈ Finset.univ \ weakPredCone (fun x y => prec y x) Z, localTime S x < S.length := by
        intro x hx;have notz : x ∉ Z := fun h => (Finset.mem_sdiff.mp hx).2 (Finset.mem_union_right _ h)
        have ne := mt (ztime x).mpr notz;have := bounds x;change τ x<T;omega
      have inc {x y : Fin N} (h : prec x y) : τ x < τ y := by
        obtain ⟨i,hi,hx⟩ := loc x;obtain ⟨j,hj,hy⟩ := loc y
        have e : τ x=i+1 := slot_time hS.2.1 hi hx;have f : τ y=j+1 := slot_time hS.2.1 hj hy
        have := hS.2.2.2 _ _ hi hj _ _ hx hy h;omega
      have coverage : V \ succCone (fun x y => prec y x) Z ⊆ Finset.univ \ weakPredCone (fun x y => prec y x) Z := by
        intro x hx;have xt := (vtime x).mp (Finset.mem_sdiff.mp hx).1
        apply Finset.mem_sdiff.mpr; refine ⟨Finset.mem_univ _,?_⟩
        rintro h;rcases Finset.mem_union.mp h with h | h
        · obtain ⟨z,hz,hzx⟩ := (Finset.mem_filter.mp h).2
          have et := (ztime z).mp hz;have := inc hzx;omega
        · exact xt.ne ((ztime x).mp h)
      obtain ⟨U,left,right,c,hpri,hL,hR,sl,sr,norm,complete,sep,dual⟩ := normalized_prefix_center m hm prec hp rank hr S hS three
      let I := V ∩ predCone prec Z
      have comp := subtrees_below_prefix_center m prec hm hp rank hr S hS walk three U left right c complement coverage history hpri hL hR sl sr norm complete sep dual
      obtain ⟨repl,marks,feas,mc,order,range,pref,cuts,children⟩ := comp
      let row := U.getD (c-1) ∅
      have cp := sep.2.1;have cb := sep.2.2.1
      have ci : c-1<U.length := by omega
      have cardRow : row.card=m := by simpa only [row,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem ci,Option.getD_some] using (norm.1.1 _ (List.getElem_mem ci)).1
      have dom : unionSlots U = V := norm.1.2.2.1
      have domainTime {x} (hx : x ∈ V) := location (s := U) (dom ▸ hx)
      have atCenter {x} (hx : x ∈ V) : x ∈ row ↔ localTime U x=c := by
        constructor
        · intro h;have mem : x ∈ U[c-1] := by simpa [row,List.getD_eq_getElem?_getD,ci] using h
          exact (slot_time norm.1.2.1 ci mem).trans (by omega)
        · intro e;obtain ⟨i,hi,mem⟩ := domainTime hx
          have eq := slot_time norm.1.2.1 hi mem;have ii : i=c-1 := by omega
          simpa only [ii,row,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem ci,Option.getD_some] using mem
      have lies {x} (h : x ∈ row) : x ∈ V := by
        apply (show unionSlots U = V from dom) ▸ (union_mem U x).mpr ?_
        exact ⟨_,List.getElem_mem ci,by simpa [row,List.getD_eq_getElem?_getD,ci] using h⟩
      have prior {x y} (hx : x ∈ V) (hy : y ∈ V) (h : prec x y) : localTime U x < localTime U y := by
        obtain ⟨i,hi,hit⟩ := domainTime hx;obtain ⟨j,hj,hjt⟩ := domainTime hy
        rw [slot_time norm.1.2.1 hi hit,slot_time norm.1.2.1 hj hjt];exact Nat.succ_lt_succ (norm.1.2.2.2 _ _ hi hj _ _ hit hjt h)
      have centerCut : cut V repl c := by
        refine ⟨localTime U,c,Or.inl ?_,predCone prec row,atomic (.pred row) cardRow,succCone prec row,atomic (.succ row) cardRow,weakPredCone prec row,atomic (.weakPred row) cardRow,weakSuccCone prec row,atomic (.weakSucc row) cardRow,?_,?_,?_,?_,Or.inl ?_⟩
        · intro x;rw [pref,between_mem norm.1.2.1,dom];simp [localTime]
        · intro x hx hh;obtain ⟨z,hz,hxz⟩ := (Finset.mem_filter.mp hh).2
          exact (atCenter (lies hz)).mp hz ▸ prior hx (lies hz) hxz
        · intro x hx hh;obtain ⟨z,hz,hzx⟩ := (Finset.mem_filter.mp hh).2
          exact (atCenter (lies hz)).mp hz ▸ prior (lies hz) hx hzx
        · intro x hx;simp [weakPredCone,atCenter hx]
        · intro x hx;simp [weakSuccCone,atCenter hx]
        · refine ⟨predCone prec Z,⟨_,atomic (.pred Z) sz,∅,emptyGroup _ _ (by omega),by simp [Atom.eval]⟩,?_,?_⟩
          · intro x hx ht no;apply sep.2.2.2.1 x _ ht
            exact Finset.mem_sdiff.mpr ⟨dom ▸ hx,fun h => no (Finset.mem_inter.mp h).2⟩
          · intro x hx ht yes;exact sep.2.2.2.2 x (Finset.mem_inter.mpr ⟨hx,yes⟩) ht
      let split (D : Finset (Finset (Fin N))) := ∀ W ∈ D, m<W.card → ∃ s ts, IsFullSchedule prec m W s ∧ ts ≠ [] ∧ ts.Pairwise (· < ·) ∧ (∀ t ∈ ts, 1 ≤ t ∧ t ≤ s.length) ∧ (∀ t ∈ ts, cut W s t) ∧ ∀ G ∈ gaps s ts, G.Nonempty → (G ∈ D ∧ m<G.card ∧ G.card<W.card) ∨ (G.card=m ∧ IsAntichainSet prec G)
      let largeGaps := (gaps repl marks).toFinset.filter fun A => m<A.card
      have each (A) (h : A ∈ largeGaps) : ∃ D : Finset (Finset (Fin N)), A ∈ D ∧ (∀ X ∈ D,node X) ∧ split D := by
        obtain ⟨ha,hs⟩ := Finset.mem_filter.mp h
        rcases children A (List.mem_toFinset.mp ha) (Finset.card_pos.mp (by omega)) with small|d
        · omega
        · exact d.2.2
      let branch (A) := if h : A ∈ largeGaps then (each A h).choose else ∅
      let forest := largeGaps.biUnion branch
      have branchOK {A} (h : A ∈ largeGaps) : A ∈ branch A ∧ (∀ X ∈ branch A,node X) ∧ split (branch A) := by simpa [branch,h] using (each A h).choose_spec
      have incl {A X} (h : A ∈ largeGaps) (hx : X ∈ branch A) : X ∈ insert V forest := Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨A,h,hx⟩)
      refine ⟨insert V forest,by simp,?_,?_⟩
      · intro X hx;rcases Finset.mem_insert.mp hx with rfl|hf
        · exact Or.inl rfl
        · obtain ⟨A,ha,mem⟩ := Finset.mem_biUnion.mp hf;exact Or.inr ((branchOK ha).2.1 X mem)
      · intro W hw _
        rcases Finset.mem_insert.mp hw with rfl|hf
        · refine ⟨repl,marks,feas,fun e => by simpa [e] using mc,order,range,?_,?_⟩
          · intro t ht;by_cases eq : t=c;exact eq ▸ centerCut;exact cuts t ht eq
          · intro A ha hn;rcases children A ha hn with terminal|⟨big,lt,_⟩
            · exact Or.inr terminal
            · have ag : A ∈ largeGaps := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ha,big⟩
              exact Or.inl ⟨incl ag (branchOK ag).1,big,lt⟩
        · obtain ⟨A,ha,mem⟩ := Finset.mem_biUnion.mp hf
          obtain ⟨s,ts,hs,hk,hi,hr,hc,hg⟩ := (branchOK ha).2.2 W mem (by assumption)
          refine ⟨s,ts,hs,hk,hi,hr,hc,?_⟩;intro X hx hn
          rcases hg X hx hn with ⟨h,big,lt⟩|terminal
          · exact Or.inl ⟨incl ha h,big,lt⟩
          · exact Or.inr terminal
    · refine ⟨∅,fun h => (big h).elim,?_⟩;simp [SeedOK]
  refine ⟨insert Finset.univ D,by simp,?_,?_⟩
  · intro X hX
    rcases Finset.mem_insert.mp hX with rfl|hd
    · exact Or.inl rfl
    · rcases inherited.1 X hd with rfl|h
      · right
        refine ⟨τ,0,0,T,T+1,Finset.univ,by omega,by omega,by omega,?_,∅,emptyGroup _ _ (by omega),∅,atomic .empty trivial,∅,atomic .empty trivial,?_,?_,?_,?_,?_,Finset.univ,atomic .univ trivial,Finset.univ,atomic .univ trivial,Z,atomic (.boundary Z) sz,?_,?_,?_,?_,Or.inl ⟨∅,emptyGroup _ _ (by omega),?_,?_⟩⟩
        · intro x;rw [vtime];have := bounds x;omega
        · simp
        · simp
        · simp
        · simp
        · simp
        · simp
        · intro x _;exact (bounds x).1
        · intro x _;have := (bounds x).2;omega
        · intro x hx;exact ((ztime x).mp hx).ge
        · simp
        · intro x _ h;exact (ztime x).mpr (le_antisymm (bounds x).2 h)
      · exact Or.inr h
  · intro W hW hw
    rcases Finset.mem_insert.mp hW with rfl|hd
    · refine ⟨S,[T],hS,by simp,by simp,by simp;omega,?_,?_⟩
      · intro t ht; obtain rfl := List.mem_singleton.mp ht
        refine ⟨τ,T,Or.inl ?_,∅,atomic .empty trivial,∅,atomic .empty trivial,Z,atomic (.boundary Z) sz,Z,atomic (.boundary Z) sz,by simp,by simp,?_,?_,Or.inl ⟨Finset.univ,⟨Finset.univ,atomic .univ trivial,∅,emptyGroup _ _ (by omega),by simp⟩,by simp,?_⟩⟩
        · intro x; simpa only [Finset.mem_univ,true_and] using vtime x
        · simpa using ztime
        · simpa using ztime
        · intro x _ h;exact (h.not_ge (bounds x).2).elim
      · intro A ha hne
        have e : slotsBetween S T (S.length+1) = ∅ := by ext x; simp only [between_mem hS.2.1,Finset.notMem_empty,iff_false];intro h;exact h.2.1.not_ge (bounds x).2
        have av : A=V := by simpa [gaps,e,V,hne.ne_empty] using ha
        subst A;rcases floor.eq_or_lt with f|f
        · exact Or.inr ⟨f.symm,one f.symm⟩
        · exact Or.inl ⟨Finset.mem_insert_of_mem (includeSeed f),f,by simpa using below⟩
    · obtain ⟨s,marks,hf,hk,hi,hr,cert,next⟩ := inherited.2 W hd hw
      refine ⟨s,marks,hf,hk,hi,hr,cert,?_⟩; intro A ha hn
      rcases next A ha hn with ⟨mA,big,lt⟩|terminal
      · exact Or.inl ⟨Finset.mem_insert_of_mem mA,big,lt⟩
      · exact Or.inr terminal
