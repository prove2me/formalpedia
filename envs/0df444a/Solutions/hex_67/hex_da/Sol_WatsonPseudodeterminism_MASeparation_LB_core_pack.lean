-- Prove2me | solution 1 for WatsonPseudodeterminism.MASeparation.LB.core_pack
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T02:39:06.964251+00:00
-- url     : https://prove2.me/submissions/1fd669a0-0509-4849-9470-e290a4c7cde8

import Definitions.hex_2a.hex_1d.Def_WatsonPD_LB

namespace WatsonPseudodeterminism.MASeparation.LB.CorePack

open WatsonPseudodeterminism.MASeparation WatsonPseudodeterminism.MASeparation.LB

variable {h m : ℕ}

lemma mem_rectPoints {X Y : Type} {R : Rectangle X Y} {p : X × Y} :
    p ∈ rectPoints R ↔ p.1 ∈ R.1 ∧ p.2 ∈ R.2 := by
  classical
  unfold rectPoints; simp [Finset.mem_product]

lemma mem_slice {R : GadgetRectangle h m} {z : Fin m → Bool} {p : BlockInput h m × BlockInput h m} :
    p ∈ slice R z ↔ p.1 ∈ R.1 ∧ p.2 ∈ R.2 ∧ gadgetPower p.1 p.2 = z := by
  classical
  unfold slice; rw [Finset.mem_filter, mem_rectPoints]; tauto

lemma mem_structRect1 (s : GadgetStructure h m) (x : BlockInput h m) :
    x ∈ s.rectangle.1 ↔ ∀ i u, s.a i = some u → x i = u := by
  classical
  unfold GadgetStructure.rectangle; simp

lemma mem_structRect2 (s : GadgetStructure h m) (y : BlockInput h m) :
    y ∈ s.rectangle.2 ↔ ∀ i v, s.b i = some v → y i = v := by
  classical
  unfold GadgetStructure.rectangle; simp

lemma mem_freeSet (s : GadgetStructure h m) (i : Fin m) : i ∈ freeSet s ↔ s.c i = none := by
  classical
  unfold freeSet; simp

lemma gadget_comm (x y : Block h) : gadget x y = gadget y x := by
  unfold gadget; simp [Bool.and_comm]

lemma gadgetPower_comm (x y : BlockInput h m) : gadgetPower x y = gadgetPower y x := by
  funext i; exact gadget_comm _ _

/-! ### basic predicates -/

def SubSides (Q R : GadgetRectangle h m) : Prop := Q.1 ⊆ R.1 ∧ Q.2 ⊆ R.2

noncomputable def M (Q : GadgetRectangle h m) (z : Fin m → Bool) : ℝ := ((slice Q z).card : ℝ)

lemma M_nonneg (Q : GadgetRectangle h m) (z : Fin m → Bool) : 0 ≤ M Q z := by
  unfold M; positivity

lemma SubSides.trans {Q R S : GadgetRectangle h m} (h1 : SubSides Q R) (h2 : SubSides R S) :
    SubSides Q S := ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

lemma SubSides.refl (Q : GadgetRectangle h m) : SubSides Q Q := ⟨subset_rfl, subset_rfl⟩

lemma slice_mono {Q R : GadgetRectangle h m} (hs : SubSides Q R) (z : Fin m → Bool) :
    slice Q z ⊆ slice R z := by
  intro p hp; rw [mem_slice] at hp ⊢; exact ⟨hs.1 hp.1, hs.2 hp.2.1, hp.2.2⟩

lemma M_mono {Q R : GadgetRectangle h m} (hs : SubSides Q R) (z : Fin m → Bool) :
    M Q z ≤ M R z := by
  unfold M; exact_mod_cast Finset.card_le_card (slice_mono hs z)

lemma subrect_of_subSides {Q R : GadgetRectangle h m} (hs : SubSides Q R) : Subrectangle Q R := by
  intro p hp; rw [mem_rectPoints] at hp ⊢; exact ⟨hs.1 hp.1, hs.2 hp.2⟩

lemma Extends.refl' (s : GadgetStructure h m) : Extends s s := fun _ _ => ⟨rfl, rfl, rfl⟩

lemma Extends.trans' {s t u : GadgetStructure h m} (h1 : Extends s t) (h2 : Extends t u) :
    Extends s u := by
  intro i hi
  obtain ⟨ha, hb, hc⟩ := h1 i hi
  have hi' : t.c i ≠ none := by rw [hc]; exact hi
  obtain ⟨ha', hb', hc'⟩ := h2 i hi'
  exact ⟨ha'.trans ha, hb'.trans hb, hc'.trans hc⟩

lemma width_eq_card (s : GadgetStructure h m) :
    s.width = (Finset.univ.filter (fun i => s.c i ≠ none)).card := by
  classical
  unfold GadgetStructure.width; congr 1

lemma Extends.width_le {s t : GadgetStructure h m} (he : Extends s t) : s.width ≤ t.width := by
  classical
  rw [width_eq_card, width_eq_card]
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  rw [(he i hi).2.2]; exact hi

/-! ### transposition -/

def sswap (s : GadgetStructure h m) : GadgetStructure h m where
  a := s.b
  b := s.a
  c := s.c
  consistent := by
    intro i
    rcases s.consistent i with ⟨ha, hb, hc⟩ | ⟨x, y, ha, hb, hc⟩
    · exact Or.inl ⟨hb, ha, hc⟩
    · exact Or.inr ⟨y, x, hb, ha, by rw [hc, gadget_comm]⟩

def rswap (Q : GadgetRectangle h m) : GadgetRectangle h m := (Q.2, Q.1)

lemma sswap_sswap (s : GadgetStructure h m) : sswap (sswap s) = s := by
  cases s; rfl

lemma rswap_rswap (Q : GadgetRectangle h m) : rswap (rswap Q) = Q := rfl

lemma freeSet_sswap (s : GadgetStructure h m) : freeSet (sswap s) = freeSet s := by
  ext i; rw [mem_freeSet, mem_freeSet]; rfl

lemma width_sswap (s : GadgetStructure h m) : (sswap s).width = s.width := by
  rw [width_eq_card, width_eq_card]; rfl

lemma agrees_sswap (s : GadgetStructure h m) (z : Fin m → Bool) :
    (sswap s).Agrees z ↔ s.Agrees z := Iff.rfl

lemma extends_sswap {s t : GadgetStructure h m} (he : Extends s t) :
    Extends (sswap s) (sswap t) := by
  intro i hi
  obtain ⟨ha, hb, hc⟩ := he i hi
  exact ⟨hb, ha, hc⟩

lemma rect_sswap (s : GadgetStructure h m) :
    (sswap s).rectangle = rswap s.rectangle := by
  apply Prod.ext
  · ext x; rw [mem_structRect1]; show _ ↔ x ∈ s.rectangle.2; rw [mem_structRect2]; rfl
  · ext y; rw [mem_structRect2]; show _ ↔ y ∈ s.rectangle.1; rw [mem_structRect1]; rfl

lemma subSides_rswap {Q R : GadgetRectangle h m} (hs : SubSides Q R) :
    SubSides (rswap Q) (rswap R) := ⟨hs.2, hs.1⟩

lemma card_filter_slice_rswap (Q : GadgetRectangle h m) (z : Fin m → Bool)
    (P : BlockInput h m × BlockInput h m → Prop) [DecidablePred P] :
    ((slice (rswap Q) z).filter P).card = ((slice Q z).filter (fun p => P p.swap)).card := by
  apply Finset.card_nbij' (fun p => p.swap) (fun p => p.swap)
  · intro p hp
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, mem_slice] at hp ⊢
    refine ⟨⟨hp.1.2.1, hp.1.1, ?_⟩, by simpa using hp.2⟩
    rw [gadgetPower_comm]; exact hp.1.2.2
  · intro p hp
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, mem_slice] at hp ⊢
    refine ⟨⟨hp.1.2.1, hp.1.1, ?_⟩, hp.2⟩
    rw [gadgetPower_comm]; exact hp.1.2.2
  · intro p _; rfl
  · intro p _; rfl

lemma card_slice_rswap (Q : GadgetRectangle h m) (z : Fin m → Bool) :
    (slice (rswap Q) z).card = (slice Q z).card := by
  have := card_filter_slice_rswap Q z (fun _ => True)
  simpa using this

lemma M_rswap (Q : GadgetRectangle h m) (z : Fin m → Bool) : M (rswap Q) z = M Q z := by
  unfold M; rw [card_slice_rswap]

lemma sliceDense_rswap {θ : ℝ} {Q : GadgetRectangle h m} {s : GadgetStructure h m}
    {z : Fin m → Bool} (hd : SliceDense θ Q s z) : SliceDense θ (rswap Q) (sswap s) z := by
  intro T hT hTn u
  rw [freeSet_sswap] at hT
  obtain ⟨h1, h2⟩ := hd T hT hTn u
  rw [card_filter_slice_rswap, card_filter_slice_rswap, card_slice_rswap]
  exact ⟨h2, h1⟩

lemma disjoint_rswap {Q Q' : GadgetRectangle h m} (hd : DisjointRectangles Q Q') :
    DisjointRectangles (rswap Q) (rswap Q') := by
  unfold DisjointRectangles at *
  rw [Finset.disjoint_left] at *
  intro p hp hp'
  rw [mem_rectPoints] at hp hp'
  exact hd (a := p.swap) (by rw [mem_rectPoints]; exact ⟨hp.2, hp.1⟩)
    (by rw [mem_rectPoints]; exact ⟨hp'.2, hp'.1⟩)

/-! ### structure update -/

def upd (s : GadgetStructure h m) (T : Finset (Fin m)) (u β : BlockInput h m) :
    GadgetStructure h m where
  a := fun i => if i ∈ T then some (u i) else s.a i
  b := fun i => if i ∈ T then some (β i) else s.b i
  c := fun i => if i ∈ T then some (gadget (u i) (β i)) else s.c i
  consistent := by
    intro i
    by_cases hi : i ∈ T
    · simp only [hi, if_true]; exact Or.inr ⟨u i, β i, rfl, rfl, rfl⟩
    · simp only [hi, if_false]; exact s.consistent i

section upd
variable (s : GadgetStructure h m) (T : Finset (Fin m)) (u β : BlockInput h m)

lemma upd_extends (hT : T ⊆ freeSet s) : Extends s (upd s T u β) := by
  intro i hi
  have hiT : i ∉ T := fun h => hi ((mem_freeSet s i).1 (hT h))
  simp [upd, hiT]

lemma upd_width (hT : T ⊆ freeSet s) : (upd s T u β).width = s.width + T.card := by
  classical
  rw [width_eq_card, width_eq_card]
  have : (Finset.univ.filter (fun i => (upd s T u β).c i ≠ none)) =
      (Finset.univ.filter (fun i => s.c i ≠ none)) ∪ T := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hi : i ∈ T
    · simp only [upd, hi, if_true, ne_eq, reduceCtorEq, not_false_eq_true, or_true]
    · simp only [upd, hi, if_false, or_false]
  rw [this, Finset.card_union_of_disjoint]
  rw [Finset.disjoint_left]
  intro i hi hiT
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  exact hi ((mem_freeSet s i).1 (hT hiT))

lemma upd_freeSet : freeSet (upd s T u β) = freeSet s \ T := by
  ext i
  rw [mem_freeSet, Finset.mem_sdiff, mem_freeSet]
  by_cases hi : i ∈ T <;> simp [upd, hi]

lemma upd_agrees (z : Fin m → Bool) (hz : s.Agrees z) (hg : ∀ i ∈ T, gadget (u i) (β i) = z i) :
    (upd s T u β).Agrees z := by
  intro i b hb
  by_cases hi : i ∈ T
  · simp only [upd, hi, if_true, Option.some.injEq] at hb
    rw [← hb]; exact (hg i hi).symm
  · simp only [upd, hi, if_false] at hb
    exact hz i b hb

end upd

/-! ### splitting slices -/

lemma slice_filter_fst (A B : Finset (BlockInput h m)) (z : Fin m → Bool)
    (P : BlockInput h m → Prop) [DecidablePred P] :
    slice (A.filter P, B) z = (slice (A, B) z).filter (fun p => P p.1) := by
  ext p
  simp only [mem_slice, Finset.mem_filter]
  tauto

lemma slice_filter_snd (A B : Finset (BlockInput h m)) (z : Fin m → Bool)
    (P : BlockInput h m → Prop) [DecidablePred P] :
    slice (A, B.filter P) z = (slice (A, B) z).filter (fun p => P p.2) := by
  ext p
  simp only [mem_slice, Finset.mem_filter]
  tauto

lemma M_split_fst (A B : Finset (BlockInput h m)) (z : Fin m → Bool)
    (P : BlockInput h m → Prop) [DecidablePred P] :
    M (A, B) z = M (A.filter P, B) z + M (A.filter (fun x => ¬ P x), B) z := by
  unfold M
  rw [slice_filter_fst, slice_filter_fst]
  rw [← Nat.cast_add, Finset.card_filter_add_card_filter_not]

lemma M_split_snd (A B : Finset (BlockInput h m)) (z : Fin m → Bool)
    (P : BlockInput h m → Prop) [DecidablePred P] :
    M (A, B) z = M (A, B.filter P) z + M (A, B.filter (fun x => ¬ P x)) z := by
  unfold M
  rw [slice_filter_snd, slice_filter_snd]
  rw [← Nat.cast_add, Finset.card_filter_add_card_filter_not]

/-! ### classes by restriction to T -/

def rT (T : Finset (Fin m)) (y : BlockInput h m) : BlockInput h m :=
  fun i => if i ∈ T then y i else fun _ => false

lemma rT_eq_iff (T : Finset (Fin m)) (y β : BlockInput h m) (hβ : rT T β = β) :
    rT T y = β ↔ ∀ i ∈ T, y i = β i := by
  constructor
  · intro hy i hi
    have := congrFun hy i
    simp only [rT, hi, if_true] at this
    rw [this]
  · intro hy
    rw [← hβ]
    funext i
    by_cases hi : i ∈ T <;> simp [rT, hi, hy i]

lemma rT_rT (T : Finset (Fin m)) (y : BlockInput h m) : rT T (rT T y) = rT T y := by
  funext i; by_cases hi : i ∈ T <;> simp [rT, hi]

lemma card_image_rT_le (T : Finset (Fin m)) (B : Finset (BlockInput h m)) :
    (B.image (rT T)).card ≤ 2 ^ (h * T.card) := by
  classical
  have hinj : Set.InjOn (fun (β : BlockInput h m) (i : T) => β i) ↑(B.image (rT T)) := by
    intro β hβ β' hβ' he
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hβ hβ'
    obtain ⟨y, -, rfl⟩ := hβ
    obtain ⟨y', -, rfl⟩ := hβ'
    funext i
    by_cases hi : i ∈ T
    · exact congrFun he ⟨i, hi⟩
    · simp [rT, hi]
  have := Finset.card_le_card_of_injOn (t := (Finset.univ : Finset (T → Block h))) _
    (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) hinj
  refine this.trans (le_of_eq ?_)
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    Fintype.card_coe, ← pow_mul]

lemma sum_classes (A B : Finset (BlockInput h m)) (T : Finset (Fin m)) (z : Fin m → Bool) :
    ∑ β ∈ B.image (rT T), M (A, B.filter (fun y => rT T y = β)) z = M (A, B) z := by
  classical
  unfold M
  rw [← Nat.cast_sum]
  congr 1
  rw [Finset.card_eq_sum_card_fiberwise (f := fun p => rT T p.2) (t := B.image (rT T))]
  · apply Finset.sum_congr rfl
    intro β _
    rw [slice_filter_snd]
  · intro p hp
    simp only [Finset.mem_coe] at hp ⊢
    rw [mem_slice] at hp
    exact Finset.mem_image_of_mem _ hp.2.1

/-! ### packings -/

def Good (s : GadgetStructure h m) (z : Fin m → Bool) (c δ1 : ℝ) (Rin Q : GadgetRectangle h m) :
    Prop :=
  0 < M Q z ∧ ∃ s' : GadgetStructure h m, Extends s s' ∧ s'.Agrees z ∧ SubSides Q s'.rectangle ∧
    SliceDense 0.8 Q s' z ∧ δ1 * c ^ (s'.width - s.width) * M Rin z ≤ M Q z

def IsPack (R : GadgetRectangle h m) (P : GadgetRectangle h m → Prop)
    (qs : Finset (GadgetRectangle h m)) : Prop :=
  (∀ Q ∈ qs, SubSides Q R) ∧ (∀ Q ∈ qs, ∀ Q' ∈ qs, Q ≠ Q' → DisjointRectangles Q Q') ∧
    ∀ Q ∈ qs, P Q

lemma disjoint_of_sides {Q Q' R R' : GadgetRectangle h m} (h1 : SubSides Q R) (h2 : SubSides Q' R')
    (hd : DisjointRectangles R R') : DisjointRectangles Q Q' :=
  Finset.disjoint_of_subset_left (subrect_of_subSides h1)
    (Finset.disjoint_of_subset_right (subrect_of_subSides h2) hd)

lemma M_pos_not_self_disjoint {Q : GadgetRectangle h m} {z : Fin m → Bool} (hM : 0 < M Q z)
    (hd : DisjointRectangles Q Q) : False := by
  unfold M at hM
  have hne : (slice Q z).Nonempty := Finset.card_pos.1 (by exact_mod_cast hM)
  obtain ⟨p, hp⟩ := hne
  rw [mem_slice] at hp
  have hp' : p ∈ rectPoints Q := by rw [mem_rectPoints]; exact ⟨hp.1, hp.2.1⟩
  exact Finset.disjoint_left.1 hd hp' hp'

lemma pack_union {z : Fin m → Bool} {R R1 R2 : GadgetRectangle h m} {P : GadgetRectangle h m → Prop}
    (hP : ∀ Q, P Q → 0 < M Q z) {qs1 qs2 : Finset (GadgetRectangle h m)}
    (h1 : IsPack R1 P qs1) (h2 : IsPack R2 P qs2) (hR1 : SubSides R1 R) (hR2 : SubSides R2 R)
    (hd : DisjointRectangles R1 R2) :
    IsPack R P (qs1 ∪ qs2) ∧ ∑ Q ∈ qs1 ∪ qs2, M Q z = ∑ Q ∈ qs1, M Q z + ∑ Q ∈ qs2, M Q z := by
  classical
  have hdisj : Disjoint qs1 qs2 := by
    rw [Finset.disjoint_left]
    intro Q hQ1 hQ2
    exact M_pos_not_self_disjoint (hP Q (h1.2.2 Q hQ1))
      (disjoint_of_sides (h1.1 Q hQ1) (h2.1 Q hQ2) hd)
  refine ⟨⟨?_, ?_, ?_⟩, Finset.sum_union hdisj⟩
  · intro Q hQ
    rcases Finset.mem_union.1 hQ with hQ | hQ
    · exact (h1.1 Q hQ).trans hR1
    · exact (h2.1 Q hQ).trans hR2
  · intro Q hQ Q' hQ' hne
    rcases Finset.mem_union.1 hQ with hQ | hQ <;> rcases Finset.mem_union.1 hQ' with hQ' | hQ'
    · exact h1.2.1 Q hQ Q' hQ' hne
    · exact disjoint_of_sides (h1.1 Q hQ) (h2.1 Q' hQ') hd
    · exact disjoint_of_sides (h2.1 Q hQ) (h1.1 Q' hQ')
        (by unfold DisjointRectangles at hd ⊢; exact hd.symm)
    · exact h2.2.1 Q hQ Q' hQ' hne
  · intro Q hQ
    rcases Finset.mem_union.1 hQ with hQ | hQ
    · exact h1.2.2 Q hQ
    · exact h2.2.2 Q hQ

lemma pack_biUnion {ι : Type} [DecidableEq ι] {z : Fin m → Bool} {R : GadgetRectangle h m}
    {P : GadgetRectangle h m → Prop} (hP : ∀ Q, P Q → 0 < M Q z) (G : Finset ι)
    (Rs : ι → GadgetRectangle h m) (F : ι → Finset (GadgetRectangle h m))
    (hF : ∀ β ∈ G, IsPack (Rs β) P (F β)) (hRs : ∀ β ∈ G, SubSides (Rs β) R)
    (hd : ∀ β ∈ G, ∀ β' ∈ G, β ≠ β' → DisjointRectangles (Rs β) (Rs β')) :
    IsPack R P (G.biUnion F) ∧
      ∑ Q ∈ G.biUnion F, M Q z = ∑ β ∈ G, ∑ Q ∈ F β, M Q z := by
  classical
  have hpd : (G : Set ι).PairwiseDisjoint F := by
    intro β hβ β' hβ' hne
    rw [Function.onFun, Finset.disjoint_left]
    intro Q hQ hQ'
    exact M_pos_not_self_disjoint (hP Q ((hF β hβ).2.2 Q hQ))
      (disjoint_of_sides ((hF β hβ).1 Q hQ) ((hF β' hβ').1 Q hQ') (hd β hβ β' hβ' hne))
  refine ⟨⟨?_, ?_, ?_⟩, Finset.sum_biUnion hpd⟩
  · intro Q hQ
    obtain ⟨β, hβ, hQ⟩ := Finset.mem_biUnion.1 hQ
    exact ((hF β hβ).1 Q hQ).trans (hRs β hβ)
  · intro Q hQ Q' hQ' hne
    obtain ⟨β, hβ, hQ⟩ := Finset.mem_biUnion.1 hQ
    obtain ⟨β', hβ', hQ'⟩ := Finset.mem_biUnion.1 hQ'
    by_cases hbb : β = β'
    · subst hbb; exact (hF β hβ).2.1 Q hQ Q' hQ' hne
    · exact disjoint_of_sides ((hF β hβ).1 Q hQ) ((hF β' hβ').1 Q' hQ') (hd β hβ β' hβ' hbb)
  · intro Q hQ
    obtain ⟨β, hβ, hQ⟩ := Finset.mem_biUnion.1 hQ
    exact (hF β hβ).2.2 Q hQ

lemma good_pos {s : GadgetStructure h m} {z : Fin m → Bool} {c δ1 : ℝ} {Rin : GadgetRectangle h m} :
    ∀ Q, Good s z c δ1 Rin Q → 0 < M Q z := fun _ hQ => hQ.1

lemma good_rswap {s : GadgetStructure h m} {z : Fin m → Bool} {c δ1 : ℝ}
    {Rin Q : GadgetRectangle h m} (hQ : Good (sswap s) z c δ1 (rswap Rin) Q) :
    Good s z c δ1 Rin (rswap Q) := by
  obtain ⟨hpos, s', he, ha, hss, hd, hm⟩ := hQ
  refine ⟨by rw [M_rswap]; exact hpos, sswap s', ?_, ha, ?_, ?_, ?_⟩
  · have := extends_sswap he; rwa [sswap_sswap] at this
  · rw [rect_sswap]; exact subSides_rswap hss
  · exact sliceDense_rswap hd
  · rw [width_sswap, M_rswap]; rw [M_rswap, width_sswap] at hm; exact hm

lemma pack_rswap {z : Fin m → Bool} {R : GadgetRectangle h m} {P : GadgetRectangle h m → Prop}
    {qs : Finset (GadgetRectangle h m)} (hq : IsPack (rswap R) P qs) :
    IsPack R (fun Q => P (rswap Q)) (qs.image rswap) ∧
      ∑ Q ∈ qs.image rswap, M Q z = ∑ Q ∈ qs, M Q z := by
  classical
  have hinj : Set.InjOn (rswap (h := h) (m := m)) ↑qs := by
    intro a _ b _ hab
    have := congrArg rswap hab
    simpa [rswap_rswap] using this
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro Q hQ
    obtain ⟨Q0, hQ0, rfl⟩ := Finset.mem_image.1 hQ
    exact subSides_rswap (hq.1 Q0 hQ0)
  · intro Q hQ Q' hQ' hne
    obtain ⟨Q0, hQ0, rfl⟩ := Finset.mem_image.1 hQ
    obtain ⟨Q1, hQ1, rfl⟩ := Finset.mem_image.1 hQ'
    have hne' : Q0 ≠ Q1 := fun h' => hne (by rw [h'])
    exact disjoint_rswap (hq.2.1 Q0 hQ0 Q1 hQ1 hne')
  · intro Q hQ
    obtain ⟨Q0, hQ0, rfl⟩ := Finset.mem_image.1 hQ
    show P (rswap (rswap Q0)); rw [rswap_rswap]; exact hq.2.2 Q0 hQ0
  · rw [Finset.sum_image hinj]
    apply Finset.sum_congr rfl
    intro Q _; exact M_rswap Q z
/-! ### the recursion -/

structure Params (h m : ℕ) (δ c : ℝ) : Prop where
  δpos : 0 < δ
  δhalf : δ ≤ 1 / 2
  hm : 2 * δ * m ≤ 1
  c0 : 0 ≤ c
  cle : c ≤ δ ^ 2 * (2 : ℝ) ^ (-(1.8 * (h : ℝ)))

def ChildIH (z : Fin m → Bool) (δ c : ℝ) (f : ℕ) : Prop :=
  ∀ s' : GadgetStructure h m, (freeSet s').card < f → s'.Agrees z →
    ∀ R' : GadgetRectangle h m, SubSides R' s'.rectangle →
    ∃ qs, IsPack R' (Good s' z c δ R') qs ∧
      (1 - 2 * δ * (freeSet s').card) * (1 - δ) * M R' z - δ * M R' z ≤ ∑ Q ∈ qs, M Q z

lemma pow_bound {δ c : ℝ} (P : Params h m δ c) (k : ℕ) (hk : 1 ≤ k) :
    c ^ k ≤ δ ^ 2 * ((2 : ℝ) ^ (-(0.8 * (h : ℝ) * k)) * ((2 : ℝ) ^ (h * k))⁻¹) := by
  have ha : (0 : ℝ) ≤ (2 : ℝ) ^ (-(1.8 * (h : ℝ))) := by positivity
  have h1 : c ^ k ≤ (δ ^ 2 * (2 : ℝ) ^ (-(1.8 * (h : ℝ)))) ^ k :=
    pow_le_pow_left₀ P.c0 P.cle k
  have hδ2 : δ ^ 2 ≤ 1 := by
    have := P.δhalf; have := P.δpos; nlinarith
  have h2 : (δ ^ 2) ^ k ≤ δ ^ 2 := pow_le_of_le_one (by positivity) hδ2 (by omega)
  have h3 : ((2 : ℝ) ^ (-(1.8 * (h : ℝ)))) ^ k =
      (2 : ℝ) ^ (-(0.8 * (h : ℝ) * k)) * ((2 : ℝ) ^ (h * k))⁻¹ := by
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
    rw [← Real.rpow_natCast, ← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), ← Real.rpow_add (by norm_num)]
    congr 1; push_cast; ring
  calc c ^ k ≤ (δ ^ 2 * (2 : ℝ) ^ (-(1.8 * (h : ℝ)))) ^ k := h1
    _ = (δ ^ 2) ^ k * ((2 : ℝ) ^ (-(1.8 * (h : ℝ)))) ^ k := mul_pow _ _ _
    _ ≤ δ ^ 2 * ((2 : ℝ) ^ (-(1.8 * (h : ℝ)))) ^ k :=
        mul_le_mul_of_nonneg_right h2 (pow_nonneg ha k)
    _ = _ := by rw [h3]

lemma coef_le {δ : ℝ} (hδ : 0 ≤ δ) (fb f : ℕ) (hlt : fb < f) :
    1 - 2 * δ * f ≤ (1 - 2 * δ * fb) * (1 - δ) - δ := by
  have h1 : (fb : ℝ) + 1 ≤ f := by exact_mod_cast hlt
  have h2 : (0 : ℝ) ≤ fb := Nat.cast_nonneg fb
  nlinarith [mul_nonneg hδ (sub_nonneg.2 h1), mul_nonneg (mul_nonneg hδ hδ) h2]

lemma card_freeSet_le (s : GadgetStructure h m) : (freeSet s).card ≤ m := by
  have := Finset.card_le_univ (freeSet s)
  simpa using this

lemma xstep {z : Fin m → Bool} {δ c : ℝ} (P : Params h m δ c) (s : GadgetStructure h m)
    (hz : s.Agrees z) (IH : ChildIH (h := h) z δ c (freeSet s).card)
    (Rin R : GadgetRectangle h m) (δ1 : ℝ) (hδ1 : 0 < δ1) (hRin : SubSides Rin s.rectangle)
    (hR : SubSides R Rin) (hmass : δ1 * M Rin z < M R z)
    (T : Finset (Fin m)) (hT : T ⊆ freeSet s) (hTne : T.Nonempty) (u : BlockInput h m)
    (hviol : (2 : ℝ) ^ (-(0.8 * (h : ℝ) * T.card)) * M R z <
      M (R.1.filter (fun x => ∀ i ∈ T, x i = u i), R.2) z) :
    ∃ qs, IsPack (R.1.filter (fun x => ∀ i ∈ T, x i = u i), R.2) (Good s z c δ1 Rin) qs ∧
      (1 - 2 * δ * (freeSet s).card) * (1 - δ) *
          M (R.1.filter (fun x => ∀ i ∈ T, x i = u i), R.2) z ≤ ∑ Q ∈ qs, M Q z := by
  classical
  set Aα := R.1.filter (fun x => ∀ i ∈ T, x i = u i) with hAα
  set B := R.2 with hB
  set K := B.image (rT T) with hK
  set Rb : BlockInput h m → GadgetRectangle h m :=
    fun β => (Aα, B.filter (fun y => rT T y = β)) with hRb
  set inv : ℝ := ((2 : ℝ) ^ (h * T.card))⁻¹ with hinv
  set X : ℝ := (2 : ℝ) ^ (-(0.8 * (h : ℝ) * T.card)) with hX
  set thr : ℝ := δ * inv * M (Aα, B) z with hthr
  set G := K.filter (fun β => thr < M (Rb β) z) with hG
  set f := (freeSet s).card with hf
  have hδ := P.δpos
  have hRs : SubSides R s.rectangle := hR.trans hRin
  have hinv0 : 0 ≤ inv := by positivity
  have hX0 : 0 ≤ X := by positivity
  have hthr0 : 0 ≤ thr := by have := M_nonneg (Aα, B) z; positivity
  have hfacts : ∀ β ∈ G, 0 < M (Rb β) z ∧ (upd s T u β).Agrees z ∧
      SubSides (Rb β) (upd s T u β).rectangle ∧ (freeSet (upd s T u β)).card < f := by
    intro β hβ
    rw [Finset.mem_filter] at hβ
    have hpos : 0 < M (Rb β) z := lt_of_le_of_lt hthr0 hβ.2
    have hββ : rT T β = β := by
      obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hβ.1; exact rT_rT T y
    refine ⟨hpos, ?_, ?_, ?_⟩
    · have hne : (slice (Rb β) z).Nonempty :=
        Finset.card_pos.1 (by unfold M at hpos; exact_mod_cast hpos)
      obtain ⟨p, hp⟩ := hne
      rw [mem_slice] at hp
      obtain ⟨hp1, hp2, hpz⟩ := hp
      simp only [hRb, hAα, Finset.mem_filter] at hp1 hp2
      have hy := (rT_eq_iff T p.2 β hββ).1 hp2.2
      apply upd_agrees s T u β z hz
      intro i hi
      rw [← hp1.2 i hi, ← hy i hi]
      exact congrFun hpz i
    · constructor
      · intro x hx
        simp only [hRb, hAα, Finset.mem_filter] at hx
        rw [mem_structRect1]
        intro i v hv
        by_cases hi : i ∈ T
        · simp only [upd, hi, if_true, Option.some.injEq] at hv; rw [← hv]; exact hx.2 i hi
        · simp only [upd, hi, if_false] at hv
          exact (mem_structRect1 s x).1 (hRs.1 hx.1) i v hv
      · intro y hy
        simp only [hRb, Finset.mem_filter] at hy
        have hy' := (rT_eq_iff T y β hββ).1 hy.2
        rw [mem_structRect2]
        intro i v hv
        by_cases hi : i ∈ T
        · simp only [upd, hi, if_true, Option.some.injEq] at hv; rw [← hv]; exact hy' i hi
        · simp only [upd, hi, if_false] at hv
          exact (mem_structRect2 s y).1 (hRs.2 hy.1) i v hv
    · rw [upd_freeSet]
      exact Finset.card_lt_card (Finset.sdiff_ssubset hT hTne)
  have hmassβ : ∀ β ∈ G, δ * (X * inv) * δ1 * M Rin z ≤ M (Rb β) z := by
    intro β hβ
    rw [Finset.mem_filter] at hβ
    have h1 : X * M R z ≤ M (Aα, B) z := hviol.le
    have h2 : δ1 * M Rin z ≤ M R z := hmass.le
    have h3 : X * (δ1 * M Rin z) ≤ M (Aα, B) z :=
      le_trans (mul_le_mul_of_nonneg_left h2 hX0) h1
    calc δ * (X * inv) * δ1 * M Rin z = δ * inv * (X * (δ1 * M Rin z)) := by ring
      _ ≤ δ * inv * M (Aα, B) z := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ ≤ M (Rb β) z := hβ.2.le
  have hex : ∀ β ∈ G, ∃ qs, IsPack (Rb β) (Good (upd s T u β) z c δ (Rb β)) qs ∧
      (1 - 2 * δ * (freeSet (upd s T u β)).card) * (1 - δ) * M (Rb β) z - δ * M (Rb β) z ≤
        ∑ Q ∈ qs, M Q z := by
    intro β hβ
    obtain ⟨_, hag, hss, hlt⟩ := hfacts β hβ
    exact IH _ hlt hag _ hss
  choose! F hF using hex
  have hTk : 1 ≤ T.card := Finset.card_pos.2 hTne
  have htrans : ∀ β ∈ G, ∀ Q ∈ F β, Good s z c δ1 Rin Q := by
    intro β hβ Q hQ
    obtain ⟨hpos, s', he, ha, hss, hd, hm⟩ := (hF β hβ).1.2.2 Q hQ
    refine ⟨hpos, s', Extends.trans' (upd_extends s T u β hT) he, ha, hss, hd, ?_⟩
    have hwb := upd_width s T u β hT
    have hwle := Extends.width_le he
    have hw : s'.width - s.width = (s'.width - (upd s T u β).width) + T.card := by omega
    have hpb := pow_bound P T.card hTk
    have hc0 := P.c0
    calc δ1 * c ^ (s'.width - s.width) * M Rin z
        = c ^ (s'.width - (upd s T u β).width) * (c ^ T.card * (δ1 * M Rin z)) := by
          rw [hw, pow_add]; ring
      _ ≤ c ^ (s'.width - (upd s T u β).width) * ((δ ^ 2 * (X * inv)) * (δ1 * M Rin z)) := by
          apply mul_le_mul_of_nonneg_left _ (pow_nonneg hc0 _)
          exact mul_le_mul_of_nonneg_right hpb (mul_nonneg hδ1.le (M_nonneg _ _))
      _ = δ * c ^ (s'.width - (upd s T u β).width) * (δ * (X * inv) * δ1 * M Rin z) := by ring
      _ ≤ δ * c ^ (s'.width - (upd s T u β).width) * M (Rb β) z :=
          mul_le_mul_of_nonneg_left (hmassβ β hβ) (mul_nonneg hδ.le (pow_nonneg hc0 _))
      _ ≤ M Q z := hm
  have hF' : ∀ β ∈ G, IsPack (Rb β) (Good s z c δ1 Rin) (F β) := fun β hβ =>
    ⟨(hF β hβ).1.1, (hF β hβ).1.2.1, htrans β hβ⟩
  have hsub : ∀ β ∈ G, SubSides (Rb β) (Aα, B) := fun β _ =>
    ⟨subset_rfl, Finset.filter_subset _ _⟩
  have hdisj : ∀ β ∈ G, ∀ β' ∈ G, β ≠ β' → DisjointRectangles (Rb β) (Rb β') := by
    intro β _ β' _ hne
    unfold DisjointRectangles
    rw [Finset.disjoint_left]
    intro p hp hp'
    rw [mem_rectPoints] at hp hp'
    simp only [hRb, Finset.mem_filter] at hp hp'
    exact hne (hp.2.2.symm.trans hp'.2.2)
  obtain ⟨hpack, hsum⟩ := pack_biUnion (z := z) good_pos G Rb F hF' hsub hdisj
  refine ⟨G.biUnion F, hpack, ?_⟩
  rw [hsum]
  have hf0 : 0 ≤ 1 - 2 * δ * f := by
    have h1 : (f : ℝ) ≤ m := by exact_mod_cast card_freeSet_le s
    have := P.hm; nlinarith
  have hcover : ∀ β ∈ G, (1 - 2 * δ * f) * M (Rb β) z ≤ ∑ Q ∈ F β, M Q z := by
    intro β hβ
    have hlt := (hfacts β hβ).2.2.2
    have hc := coef_le hδ.le _ _ hlt
    have hM := M_nonneg (Rb β) z
    have := (hF β hβ).2
    nlinarith [mul_le_mul_of_nonneg_right hc hM]
  have hgood : (1 - δ) * M (Aα, B) z ≤ ∑ β ∈ G, M (Rb β) z := by
    have htot := sum_classes Aα B T z
    rw [← Finset.sum_filter_add_sum_filter_not K (fun β => thr < M (Rb β) z)] at htot
    have hbad : ∑ β ∈ K.filter (fun β => ¬ thr < M (Rb β) z), M (Rb β) z ≤ δ * M (Aα, B) z := by
      calc ∑ β ∈ K.filter (fun β => ¬ thr < M (Rb β) z), M (Rb β) z
          ≤ ∑ β ∈ K.filter (fun β => ¬ thr < M (Rb β) z), thr := by
            apply Finset.sum_le_sum; intro β hβ; rw [Finset.mem_filter] at hβ; exact not_lt.1 hβ.2
        _ = (K.filter (fun β => ¬ thr < M (Rb β) z)).card * thr := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 ^ (h * T.card) : ℕ) * thr := by
            apply mul_le_mul_of_nonneg_right _ hthr0
            exact_mod_cast (Finset.card_filter_le _ _).trans (card_image_rT_le T B)
        _ = δ * M (Aα, B) z := by
            rw [hthr, hinv]; push_cast; field_simp
    have : ∑ β ∈ G, M (Rb β) z = ∑ β ∈ K.filter (fun β => thr < M (Rb β) z), M (Rb β) z := rfl
    linarith
  calc (1 - 2 * δ * f) * (1 - δ) * M (Aα, B) z = (1 - 2 * δ * f) * ((1 - δ) * M (Aα, B) z) := by ring
    _ ≤ (1 - 2 * δ * f) * ∑ β ∈ G, M (Rb β) z := mul_le_mul_of_nonneg_left hgood hf0
    _ = ∑ β ∈ G, (1 - 2 * δ * f) * M (Rb β) z := by rw [Finset.mul_sum]
    _ ≤ ∑ β ∈ G, ∑ Q ∈ F β, M Q z := Finset.sum_le_sum hcover


lemma M_pos_fst_nonempty {A B : Finset (BlockInput h m)} {z : Fin m → Bool}
    {P : BlockInput h m → Prop} [DecidablePred P] (hpos : 0 < M (A.filter P, B) z) :
    ∃ x ∈ A, P x := by
  have hne : (slice (A.filter P, B) z).Nonempty :=
    Finset.card_pos.1 (by unfold M at hpos; exact_mod_cast hpos)
  obtain ⟨p, hp⟩ := hne
  rw [mem_slice] at hp
  have := Finset.mem_filter.1 hp.1
  exact ⟨p.1, this.1, this.2⟩

lemma M_pos_snd_nonempty {A B : Finset (BlockInput h m)} {z : Fin m → Bool}
    {P : BlockInput h m → Prop} [DecidablePred P] (hpos : 0 < M (A, B.filter P) z) :
    ∃ y ∈ B, P y := by
  have hne : (slice (A, B.filter P) z).Nonempty :=
    Finset.card_pos.1 (by unfold M at hpos; exact_mod_cast hpos)
  obtain ⟨p, hp⟩ := hne
  rw [mem_slice] at hp
  have := Finset.mem_filter.1 hp.2.1
  exact ⟨p.2, this.1, this.2⟩

lemma loop {z : Fin m → Bool} {δ c : ℝ} (P : Params h m δ c) (s : GadgetStructure h m)
    (hz : s.Agrees z) (IH : ChildIH (h := h) z δ c (freeSet s).card)
    (Rin : GadgetRectangle h m) (δ1 : ℝ) (hδ1 : 0 < δ1) (hRin : SubSides Rin s.rectangle) :
    ∀ N, ∀ R : GadgetRectangle h m, R.1.card + R.2.card = N → SubSides R Rin →
    ∃ qs, IsPack R (Good s z c δ1 Rin) qs ∧
      (1 - 2 * δ * (freeSet s).card) * (1 - δ) * M R z - δ1 * M Rin z ≤ ∑ Q ∈ qs, M Q z := by
  classical
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro R hN hR
  set f := (freeSet s).card with hf
  have hδ := P.δpos
  have hf0 : 0 ≤ 1 - 2 * δ * f := by
    have h1 : (f : ℝ) ≤ m := by exact_mod_cast card_freeSet_le s
    have := P.hm; nlinarith
  have hA0 : 0 ≤ (1 - 2 * δ * f) * (1 - δ) := mul_nonneg hf0 (by linarith [P.δhalf])
  have hA1 : (1 - 2 * δ * f) * (1 - δ) ≤ 1 := by
    have : 0 ≤ 2 * δ * f := by positivity
    nlinarith
  have hMR := M_nonneg R z
  by_cases hsmall : M R z ≤ δ1 * M Rin z
  · refine ⟨∅, ⟨by simp, by simp, by simp⟩, ?_⟩
    rw [Finset.sum_empty]
    nlinarith
  push Not at hsmall
  have hMpos : 0 < M R z := lt_of_le_of_lt (mul_nonneg hδ1.le (M_nonneg _ _)) hsmall
  by_cases hdense : SliceDense 0.8 R s z
  · refine ⟨{R}, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro Q hQ; rw [Finset.mem_singleton] at hQ; subst hQ; exact SubSides.refl _
    · intro Q hQ Q' hQ' hne; rw [Finset.mem_singleton] at hQ hQ'
      exact absurd (hQ.trans hQ'.symm) hne
    · intro Q hQ; rw [Finset.mem_singleton] at hQ; subst hQ
      refine ⟨hMpos, s, Extends.refl' s, hz, SubSides.trans hR hRin, hdense, ?_⟩
      simp only [Nat.sub_self, pow_zero, mul_one]; exact hsmall.le
    · rw [Finset.sum_singleton]
      nlinarith [mul_le_mul_of_nonneg_right hA1 hMR, mul_nonneg hδ1.le (M_nonneg Rin z)]
  simp only [SliceDense, not_forall, not_and_or, not_le] at hdense
  obtain ⟨T, hT, hTne, u, hv | hv⟩ := hdense
  · -- x-side violation
    have hcnt : ((slice R z).filter (fun p => ∀ i ∈ T, p.1 i = u i)).card =
        (slice (R.1.filter (fun x => ∀ i ∈ T, x i = u i), R.2) z).card := by
      rw [slice_filter_fst]
    have hviol : (2 : ℝ) ^ (-(0.8 * (h : ℝ) * T.card)) * M R z <
        M (R.1.filter (fun x => ∀ i ∈ T, x i = u i), R.2) z := by
      unfold M; rw [← hcnt]; exact hv
    obtain ⟨qa, hqa, hsa⟩ := xstep P s hz IH Rin R δ1 hδ1 hRin hR hsmall T hT hTne u hviol
    have hposα : 0 < M (R.1.filter (fun x => ∀ i ∈ T, x i = u i), R.2) z :=
      lt_of_le_of_lt (mul_nonneg (by positivity) (M_nonneg _ _)) hviol
    obtain ⟨x0, hx0, hPx0⟩ := M_pos_fst_nonempty hposα
    set R' : GadgetRectangle h m := (R.1.filter (fun x => ¬ ∀ i ∈ T, x i = u i), R.2) with hR'
    have hlt : R'.1.card + R'.2.card < N := by
      rw [← hN]
      have : R'.1.card < R.1.card := Finset.card_lt_card
        (Finset.filter_ssubset.2 ⟨x0, hx0, not_not.2 hPx0⟩)
      simp only [hR'] at this ⊢; omega
    have hR'R : SubSides R' R := ⟨Finset.filter_subset _ _, subset_rfl⟩
    obtain ⟨qb, hqb, hsb⟩ := ih _ hlt R' rfl (hR'R.trans hR)
    have hRαR : SubSides (R.1.filter (fun x => ∀ i ∈ T, x i = u i), R.2) R :=
      ⟨Finset.filter_subset _ _, subset_rfl⟩
    have hd : DisjointRectangles (R.1.filter (fun x => ∀ i ∈ T, x i = u i), R.2) R' := by
      unfold DisjointRectangles; rw [Finset.disjoint_left]
      intro p hp hp'
      rw [mem_rectPoints] at hp hp'
      exact (Finset.mem_filter.1 hp'.1).2 (Finset.mem_filter.1 hp.1).2
    obtain ⟨hpk, hsum⟩ := pack_union (z := z) good_pos hqa hqb hRαR hR'R hd
    refine ⟨qa ∪ qb, hpk, ?_⟩
    rw [hsum]
    have hsplit := M_split_fst R.1 R.2 z (fun x => ∀ i ∈ T, x i = u i)
    have hRR : M (R.1, R.2) z = M R z := rfl
    rw [hRR] at hsplit
    rw [hsplit]
    nlinarith
  · -- y-side violation: transpose
    have hcnt : ((slice R z).filter (fun p => ∀ i ∈ T, p.2 i = u i)).card =
        (slice (R.1, R.2.filter (fun y => ∀ i ∈ T, y i = u i)) z).card := by
      rw [slice_filter_snd]
    have hviol : (2 : ℝ) ^ (-(0.8 * (h : ℝ) * T.card)) * M (rswap R) z <
        M ((rswap R).1.filter (fun x => ∀ i ∈ T, x i = u i), (rswap R).2) z := by
      rw [M_rswap]
      have : M ((rswap R).1.filter (fun x => ∀ i ∈ T, x i = u i), (rswap R).2) z =
          M (R.1, R.2.filter (fun y => ∀ i ∈ T, y i = u i)) z :=
        M_rswap (R.1, R.2.filter (fun y => ∀ i ∈ T, y i = u i)) z
      rw [this]; unfold M; rw [← hcnt]; exact hv
    have IH' : ChildIH (h := h) z δ c (freeSet (sswap s)).card := by
      rw [freeSet_sswap]; exact IH
    have hRin' : SubSides (rswap Rin) (sswap s).rectangle := by
      rw [rect_sswap]; exact subSides_rswap hRin
    have hmass' : δ1 * M (rswap Rin) z < M (rswap R) z := by
      rw [M_rswap, M_rswap]; exact hsmall
    rw [← freeSet_sswap] at hT
    obtain ⟨qa0, hqa0, hsa0⟩ := xstep P (sswap s) hz IH' (rswap Rin) (rswap R) δ1 hδ1 hRin'
      (subSides_rswap hR) hmass' T hT hTne u hviol
    rw [freeSet_sswap] at hsa0 hT
    have hqa0' : IsPack (rswap (R.1, R.2.filter (fun y => ∀ i ∈ T, y i = u i)))
        (Good (sswap s) z c δ1 (rswap Rin)) qa0 := hqa0
    obtain ⟨hqa1, hsum1⟩ := pack_rswap (z := z) hqa0'
    have hqa : IsPack (R.1, R.2.filter (fun y => ∀ i ∈ T, y i = u i)) (Good s z c δ1 Rin)
        (qa0.image rswap) := by
      refine ⟨hqa1.1, hqa1.2.1, fun Q hQ => ?_⟩
      have := good_rswap (hqa1.2.2 Q hQ)
      rwa [rswap_rswap] at this
    have hMα : M ((rswap R).1.filter (fun x => ∀ i ∈ T, x i = u i), (rswap R).2) z =
        M (R.1, R.2.filter (fun y => ∀ i ∈ T, y i = u i)) z :=
      M_rswap (R.1, R.2.filter (fun y => ∀ i ∈ T, y i = u i)) z
    rw [hMα] at hsa0 hviol
    have hposα : 0 < M (R.1, R.2.filter (fun y => ∀ i ∈ T, y i = u i)) z :=
      lt_of_le_of_lt (mul_nonneg (by positivity) (M_nonneg _ _)) hviol
    obtain ⟨y0, hy0, hPy0⟩ := M_pos_snd_nonempty hposα
    set R' : GadgetRectangle h m := (R.1, R.2.filter (fun y => ¬ ∀ i ∈ T, y i = u i)) with hR'
    have hlt : R'.1.card + R'.2.card < N := by
      rw [← hN]
      have : R'.2.card < R.2.card := Finset.card_lt_card
        (Finset.filter_ssubset.2 ⟨y0, hy0, not_not.2 hPy0⟩)
      simp only [hR'] at this ⊢; omega
    have hR'R : SubSides R' R := ⟨subset_rfl, Finset.filter_subset _ _⟩
    obtain ⟨qb, hqb, hsb⟩ := ih _ hlt R' rfl (hR'R.trans hR)
    have hRαR : SubSides (R.1, R.2.filter (fun y => ∀ i ∈ T, y i = u i)) R :=
      ⟨subset_rfl, Finset.filter_subset _ _⟩
    have hd : DisjointRectangles (R.1, R.2.filter (fun y => ∀ i ∈ T, y i = u i)) R' := by
      unfold DisjointRectangles; rw [Finset.disjoint_left]
      intro p hp hp'
      rw [mem_rectPoints] at hp hp'
      exact (Finset.mem_filter.1 hp'.2).2 (Finset.mem_filter.1 hp.2).2
    obtain ⟨hpk, hsum⟩ := pack_union (z := z) good_pos hqa hqb hRαR hR'R hd
    refine ⟨qa0.image rswap ∪ qb, hpk, ?_⟩
    rw [hsum, hsum1]
    have hsplit := M_split_snd R.1 R.2 z (fun y => ∀ i ∈ T, y i = u i)
    have hRR : M (R.1, R.2) z = M R z := rfl
    rw [hRR] at hsplit
    rw [hsplit]
    nlinarith

theorem claim {z : Fin m → Bool} {δ c : ℝ} (P : Params h m δ c) :
    ∀ f, ∀ s : GadgetStructure h m, (freeSet s).card = f → s.Agrees z →
    ∀ R, SubSides R s.rectangle → ∀ δ1 : ℝ, 0 < δ1 →
    ∃ qs, IsPack R (Good s z c δ1 R) qs ∧
      (1 - 2 * δ * (freeSet s).card) * (1 - δ) * M R z - δ1 * M R z ≤ ∑ Q ∈ qs, M Q z := by
  intro f
  induction f using Nat.strong_induction_on with
  | _ f ih =>
  intro s hf hz R hR δ1 hδ1
  have IH : ChildIH (h := h) z δ c (freeSet s).card := by
    intro s' hlt hz' R' hR'
    exact ih _ (hf ▸ hlt) s' rfl hz' R' hR' δ P.δpos
  exact loop P s hz IH R δ1 hδ1 hR _ R rfl (SubSides.refl R)


lemma params_ok (n m : ℕ) (hn : 2 ^ 10 ≤ n) (hm : m ≤ n) :
    Params (gadgetLength n) m (1 / (512 * (n : ℝ)))
      ((2 : ℝ) ^ (-(2 * (gadgetLength n : ℝ) - 4))) := by
  have hn' : (1024 : ℝ) ≤ n := by exact_mod_cast (show 1024 ≤ n by simpa using hn)
  have hnpos : (0 : ℝ) < n := by linarith
  have hmn : (m : ℝ) ≤ n := by exact_mod_cast hm
  set L := Nat.clog 2 n with hL
  have hhL : (gadgetLength n : ℝ) = 100 * (L : ℝ) := by
    unfold gadgetLength; push_cast; rfl
  have hL10 : (10 : ℝ) ≤ L := by
    have h1 := Nat.clog_mono_right 2 hn
    rw [Nat.clog_pow 2 10 (by norm_num)] at h1
    exact_mod_cast h1
  have hnL : (n : ℝ) ≤ (2 : ℝ) ^ L := by exact_mod_cast Nat.le_pow_clog (by norm_num) n
  refine ⟨by positivity, ?_, ?_, by positivity, ?_⟩
  · rw [div_le_iff₀ (by positivity)]; nlinarith
  · have : 2 * (1 / (512 * (n : ℝ))) * m = m / (256 * n) := by field_simp; ring
    rw [this, div_le_one (by positivity)]; linarith
  · have h1 : (2 : ℝ) ^ (-(2 * (gadgetLength n : ℝ) - 4)) ≤ (2 : ℝ) ^ (-(18 + 182 * (L : ℝ))) := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      rw [hhL]; linarith
    have h2 : (2 : ℝ) ^ (-(18 + 182 * (L : ℝ))) =
        (2 : ℝ) ^ (-(18 + 2 * (L : ℝ))) * (2 : ℝ) ^ (-(1.8 * (gadgetLength n : ℝ))) := by
      rw [← Real.rpow_add (by norm_num)]; congr 1; rw [hhL]; ring
    have h3 : (2 : ℝ) ^ (-(18 + 2 * (L : ℝ))) ≤ (1 / (512 * (n : ℝ))) ^ 2 := by
      have e1 : (2 : ℝ) ^ (-(18 + 2 * (L : ℝ))) = ((2 : ℝ) ^ (18 + 2 * L))⁻¹ := by
        rw [Real.rpow_neg (by norm_num), ← Real.rpow_natCast]; push_cast; rfl
      have e2 : (1 / (512 * (n : ℝ))) ^ 2 = ((512 * (n : ℝ)) ^ 2)⁻¹ := by
        rw [one_div, inv_pow]
      rw [e1, e2]
      apply inv_anti₀ (by positivity)
      have : (512 * (n : ℝ)) ≤ 2 ^ (9 + L) := by
        rw [pow_add]; nlinarith
      calc (512 * (n : ℝ)) ^ 2 ≤ ((2 : ℝ) ^ (9 + L)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) this 2
        _ = (2 : ℝ) ^ (18 + 2 * L) := by rw [← pow_mul]; ring_nf
    calc (2 : ℝ) ^ (-(2 * (gadgetLength n : ℝ) - 4)) ≤ (2 : ℝ) ^ (-(18 + 182 * (L : ℝ))) := h1
      _ = _ := h2
      _ ≤ (1 / (512 * (n : ℝ))) ^ 2 * (2 : ℝ) ^ (-(1.8 * (gadgetLength n : ℝ))) :=
          mul_le_mul_of_nonneg_right h3 (by positivity)

end WatsonPseudodeterminism.MASeparation.LB.CorePack

open WatsonPseudodeterminism.MASeparation WatsonPseudodeterminism.MASeparation.LB
open WatsonPseudodeterminism.MASeparation.LB.CorePack in
theorem solution (n m : ℕ) (hn : 2 ^ 10 ≤ n) (hm : m ≤ n)
    (s : GadgetStructure (gadgetLength n) m) (R : GadgetRectangle (gadgetLength n) m)
    (hR : Subrectangle R s.rectangle) (z : Fin m → Bool) (hz : s.Agrees z) :
    ∃ qs : Finset (GadgetRectangle (gadgetLength n) m),
      (∀ Q ∈ qs, Subrectangle Q R) ∧
      (∀ Q ∈ qs, ∀ Q' ∈ qs, Q ≠ Q' → DisjointRectangles Q Q') ∧
      (0.991 : ℝ) * ((slice R z).card : ℝ) ≤ ∑ Q ∈ qs, ((slice Q z).card : ℝ) ∧
      ∀ Q ∈ qs, ∃ s' : GadgetStructure (gadgetLength n) m, Extends s s' ∧ s'.Agrees z ∧
        Subrectangle Q s'.rectangle ∧ SliceDense 0.8 Q s' z ∧
        (1 / 200 : ℝ) * (2 : ℝ) ^ (-((2 * (gadgetLength n : ℝ) - 4) * ((s'.width : ℝ) - s.width))) *
          ((slice R z).card : ℝ) ≤ ((slice Q z).card : ℝ) := by
  classical
  by_cases hsides : R.1.Nonempty ∧ R.2.Nonempty
  · obtain ⟨⟨x0, hx0⟩, ⟨y0, hy0⟩⟩ := hsides
    have hSS : SubSides R s.rectangle := by
      constructor
      · intro x hx
        have : (x, y0) ∈ rectPoints s.rectangle := hR (by rw [mem_rectPoints]; exact ⟨hx, hy0⟩)
        exact (mem_rectPoints.1 this).1
      · intro y hy
        have : (x0, y) ∈ rectPoints s.rectangle := hR (by rw [mem_rectPoints]; exact ⟨hx0, hy⟩)
        exact (mem_rectPoints.1 this).2
    have P := params_ok n m hn hm
    obtain ⟨qs, hpk, hsum⟩ := claim (z := z) P _ s rfl hz R hSS (1 / 200) (by norm_num)
    refine ⟨qs, fun Q hQ => subrect_of_subSides (hpk.1 Q hQ), hpk.2.1, ?_, ?_⟩
    · have hn' : (1024 : ℝ) ≤ n := by exact_mod_cast (show 1024 ≤ n by simpa using hn)
      have hnpos : (0 : ℝ) < n := by linarith
      set δ : ℝ := 1 / (512 * (n : ℝ)) with hδ
      have hδ0 : 0 ≤ δ := by positivity
      have hf : ((freeSet s).card : ℝ) ≤ n := by
        have := card_freeSet_le s
        exact_mod_cast this.trans hm
      have hδn : δ * n = 1 / 512 := by rw [hδ]; field_simp
      have ha : 2 * δ * (freeSet s).card ≤ 1 / 256 := by nlinarith
      have ha0 : 0 ≤ 2 * δ * (freeSet s).card := by positivity
      have hδs : δ ≤ 1 / 524288 := by
        rw [hδ, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      have key : (0.991 : ℝ) ≤ (1 - 2 * δ * (freeSet s).card) * (1 - δ) - 1 / 200 := by
        nlinarith [mul_nonneg ha0 hδ0]
      have hM := M_nonneg R z
      have hsum' : ((1 - 2 * δ * (freeSet s).card) * (1 - δ) - 1 / 200) * M R z ≤
          ∑ Q ∈ qs, M Q z := by linarith
      calc (0.991 : ℝ) * ((slice R z).card : ℝ) = 0.991 * M R z := rfl
        _ ≤ ((1 - 2 * δ * (freeSet s).card) * (1 - δ) - 1 / 200) * M R z :=
            mul_le_mul_of_nonneg_right key hM
        _ ≤ ∑ Q ∈ qs, M Q z := hsum'
        _ = ∑ Q ∈ qs, ((slice Q z).card : ℝ) := rfl
    · intro Q hQ
      obtain ⟨_, s', he, ha, hss, hd, hmass⟩ := hpk.2.2 Q hQ
      refine ⟨s', he, ha, subrect_of_subSides hss, hd, ?_⟩
      have hk : ((s'.width - s.width : ℕ) : ℝ) = (s'.width : ℝ) - s.width :=
        Nat.cast_sub (Extends.width_le he)
      have hpow : (2 : ℝ) ^ (-((2 * (gadgetLength n : ℝ) - 4) * ((s'.width : ℝ) - s.width))) =
          ((2 : ℝ) ^ (-(2 * (gadgetLength n : ℝ) - 4))) ^ (s'.width - s.width) := by
        rw [← hk, ← Real.rpow_mul_natCast (by norm_num)]; congr 1; ring
      rw [hpow]
      exact hmass
  · refine ⟨∅, by simp, by simp, ?_, by simp⟩
    have : slice R z = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      rw [mem_slice] at hp
      exact hsides ⟨⟨p.1, hp.1⟩, ⟨p.2, hp.2.1⟩⟩
    rw [this]; simp
