-- Prove2me | solution 1 for GenTuranHard.S_ge_two
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T14:32:51.745162+00:00
-- url     : https://prove2.me/submissions/ca299eac-4832-4173-bd82-fc0087f0a095

import Mathlib
import Definitions.hex_39.hex_6e.Def_GenTuranHard_A0


open GenTuranHard

namespace GenTuranHardAuxS2

/-- Exactly one edge `pq` carries all adjacencies. -/
def Edge1 {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ p q, G.Adj p q ∧ ∀ a b, G.Adj a b → a = p ∨ a = q

/-- Every edge contains `c`, and `c` has a neighbour. -/
def Star {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ c y, G.Adj c y ∧ ∀ a b, G.Adj a b → a = c ∨ b = c

lemma edge1_comap {V : Type} {m : ℕ} (G : SimpleGraph V) (e : V ≃ Fin m) (h : Edge1 G) :
    Edge1 (G.comap e.symm) := by
  obtain ⟨p, q, hpq, hall⟩ := h
  refine ⟨e p, e q, by simpa using hpq, fun a b hab => ?_⟩
  rcases hall _ _ hab with h | h
  · left; rw [← h]; simp
  · right; rw [← h]; simp

lemma star_comap {V : Type} {m : ℕ} (G : SimpleGraph V) (e : V ≃ Fin m) (h : Star G) :
    Star (G.comap e.symm) := by
  obtain ⟨p, q, hpq, hall⟩ := h
  refine ⟨e p, e q, by simpa using hpq, fun a b hab => ?_⟩
  rcases hall _ _ hab with h | h
  · left; rw [← h]; simp
  · right; rw [← h]; simp

lemma pNon_of_edge1 (Q : FinGraph) (h : Edge1 Q.2) : pNon Q = 2 := by
  classical
  obtain ⟨p, q, hpq, hall⟩ := h
  unfold pNon
  have : (Finset.univ.filter (fun v : Fin Q.1 => ∃ w, Q.2.Adj v w)) = {p, q} := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨w, hw⟩; exact hall v w hw
    · rintro (rfl | rfl)
      · exact ⟨q, hpq⟩
      · exact ⟨p, hpq.symm⟩
  convert congrArg Finset.card this
  rw [Finset.card_pair hpq.ne]

lemma edge1_quot (Q : FinGraph) (J : Finset (Fin Q.1))
    (hr : ∀ a b, quotRel Q J a b → a = b) (p q : Fin Q.1) (hp : p ∉ J) (hq : q ∉ J)
    (hpq : Q.2.Adj p q)
    (hall : ∀ a b : Fin Q.1, a ∉ J → b ∉ J → Q.2.Adj a b → a = p ∨ a = q) :
    Edge1 (quotAdj Q J) := by
  have heq : ∀ a b, Relation.EqvGen (quotRel Q J) a b → a = b := by
    intro a b h
    induction h with
    | rel x y h => exact hr x y h
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  refine ⟨Sum.inl (Quotient.mk _ ⟨p, hp⟩), Sum.inl (Quotient.mk _ ⟨q, hq⟩),
    ⟨fun h => ?_, ⟨p, hp⟩, ⟨q, hq⟩, rfl, rfl, hpq⟩, ?_⟩
  · have := heq _ _ (Quotient.exact h)
    exact hpq.ne (congrArg Subtype.val this)
  · intro A B h
    match A, B, h with
    | Sum.inl _, Sum.inl _, ⟨_, a, b, ha, hb, hab⟩ =>
      subst ha hb
      rcases hall a.1 b.1 a.2 b.2 hab with h | h
      · left; congr 2; exact Subtype.ext h
      · right; congr 2; exact Subtype.ext h
    | Sum.inl _, Sum.inr _, h => exact h.elim
    | Sum.inr _, _, h => exact h.elim

lemma star_quot (Q : FinGraph) (col : Q.2.Coloring (Fin 2)) (u v : Fin Q.1)
    (huv : Q.2.Adj u v) :
    Star (quotAdj Q (Finset.univ.filter (fun w => col w = col u ∧ w ≠ u))) := by
  set J := Finset.univ.filter (fun w => col w = col u ∧ w ≠ u) with hJ
  have hcl : ∀ a b : {w : Fin Q.1 // w ∉ J},
      Relation.EqvGen (quotRel Q J) a b → col a.1 = col b.1 := by
    intro a b h
    induction h with
    | rel x y hr =>
      obtain ⟨w, -, hx, hy⟩ := hr
      have h1 := col.valid hx
      have h2 := col.valid hy
      omega
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  have hu : u ∉ J := by simp [hJ]
  have hv : v ∉ J := by simp [hJ, (col.valid huv).symm]
  refine ⟨Sum.inl (Quotient.mk _ ⟨u, hu⟩), Sum.inl (Quotient.mk _ ⟨v, hv⟩),
    ⟨fun h => ?_, ⟨u, hu⟩, ⟨v, hv⟩, rfl, rfl, huv⟩, ?_⟩
  · exact col.valid huv (hcl _ _ (Quotient.exact h))
  · intro A B h
    match A, B, h with
    | Sum.inl _, Sum.inl _, ⟨_, a, b, ha, hb, hab⟩ =>
      subst ha hb
      have hne := col.valid hab
      have ha2 := a.2
      have hb2 := b.2
      simp only [hJ, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_not] at ha2 hb2
      by_cases hca : col a.1 = col u
      · left; congr 2; exact Subtype.ext (ha2 hca)
      · have hcb : col b.1 = col u := by omega
        right; congr 2; exact Subtype.ext (hb2 hcb)
    | Sum.inl _, Sum.inr _, h => exact h.elim
    | Sum.inr _, _, h => exact h.elim

lemma filter_map_val (m : ℕ) (J : Finset (Fin m)) :
    (Finset.univ.filter (fun v : Fin m => v.val ∈ J.map Fin.valEmbedding)) = J := by
  ext v; simp [Fin.val_inj]

lemma quotN_map (Q : FinGraph) (J : Finset (Fin Q.1)) :
    quotN Q (J.map Fin.valEmbedding) = quotGraph Q J := by
  classical
  unfold quotN
  rw [filter_map_val]

lemma indep_map (Q : FinGraph) (J : Finset (Fin Q.1))
    (hJ : ∀ a ∈ J, ∀ b ∈ J, ¬ Q.2.Adj a b) : IsIndepN Q (J.map Fin.valEmbedding) := by
  refine ⟨fun x hx => ?_, fun a ha b hb ha' hb' => ?_⟩
  · simp only [Finset.mem_map, Fin.valEmbedding_apply] at hx
    obtain ⟨y, -, rfl⟩ := hx
    simp
  · simp only [Finset.mem_map, Fin.valEmbedding_apply] at ha hb
    obtain ⟨a', ha'J, rfl⟩ := ha
    obtain ⟨b', hb'J, rfl⟩ := hb
    exact hJ a' ha'J b' hb'J

lemma mem_cons (s : ℕ) (Q : FinGraph) (I : Finset ℕ) (Is : List (Finset ℕ))
    (hI : IsIndepN Q I) (hIs : Is ∈ validSeqs s (quotN Q I)) :
    I :: Is ∈ validSeqs (s + 1) Q := by
  classical
  simp only [validSeqs, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_powerset,
    Finset.mem_image]
  refine ⟨I, ⟨hI.1, ?_⟩, Is, ?_, rfl⟩
  · convert hI
  · convert hIs

lemma edge1_pad (k : ℕ) : ∀ Q : FinGraph, Edge1 Q.2 →
    ∃ Is ∈ validSeqs k Q, Edge1 (termGraph Q Is).2 := by
  induction k with
  | zero => intro Q h; exact ⟨[], by simp [validSeqs], h⟩
  | succ k ih =>
    intro Q h
    have hE : Edge1 (quotN Q ((∅ : Finset (Fin Q.1)).map Fin.valEmbedding)).2 := by
      rw [quotN_map]
      apply edge1_comap
      obtain ⟨p, q, hpq, hall⟩ := h
      exact edge1_quot Q ∅ (fun a b ⟨v, hv, _⟩ => by simp at hv) p q (by simp) (by simp) hpq
        (fun a b _ _ hab => hall a b hab)
    obtain ⟨Is, hIs, hE'⟩ := ih _ hE
    exact ⟨_ :: Is, mem_cons k Q _ Is (indep_map Q ∅ (by simp)) hIs, hE'⟩

lemma star_seq (k : ℕ) (Q : FinGraph) (h : Star Q.2) :
    ∃ Is ∈ validSeqs (k + 1) Q, Edge1 (termGraph Q Is).2 := by
  classical
  obtain ⟨c, y, hcy, hall⟩ := h
  set J := Finset.univ.filter (fun w => Q.2.Adj c w ∧ w ≠ y) with hJ
  have hind : ∀ a ∈ J, ∀ b ∈ J, ¬ Q.2.Adj a b := by
    intro a ha b hb hab
    simp only [hJ, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    rcases hall a b hab with h | h
    · subst h; exact ha.1.ne rfl
    · subst h; exact hb.1.ne rfl
  have hE : Edge1 (quotN Q (J.map Fin.valEmbedding)).2 := by
    rw [quotN_map]
    apply edge1_comap
    refine edge1_quot Q J ?_ c y (by simp [hJ]) (by simp [hJ]) hcy ?_
    · rintro a b ⟨v, hv, hva, hvb⟩
      simp only [hJ, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      have hvc : v ≠ c := hv.1.ne.symm
      have h1 : a.1 = c := (hall v a.1 hva).resolve_left hvc
      have h2 : b.1 = c := (hall v b.1 hvb).resolve_left hvc
      exact Subtype.ext (h1.trans h2.symm)
    · intro a b ha _ hab
      rcases hall a b hab with h | h
      · exact Or.inl h
      · subst h
        right
        simp only [hJ, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_not] at ha
        exact ha hab.symm
  obtain ⟨Is, hIs, hE'⟩ := edge1_pad k _ hE
  exact ⟨_ :: Is, mem_cons k Q _ Is (indep_map Q J hind) hIs, hE'⟩

lemma bip_seq (k : ℕ) (Q : FinGraph) (hQ : Q.2.IsBipartite) (u v : Fin Q.1)
    (huv : Q.2.Adj u v) :
    ∃ Is ∈ validSeqs (k + 2) Q, Edge1 (termGraph Q Is).2 := by
  classical
  obtain ⟨col⟩ := hQ
  set J := Finset.univ.filter (fun w => col w = col u ∧ w ≠ u) with hJ
  have hind : ∀ a ∈ J, ∀ b ∈ J, ¬ Q.2.Adj a b := by
    intro a ha b hb hab
    simp only [hJ, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    exact col.valid hab (ha.1.trans hb.1.symm)
  have hS : Star (quotN Q (J.map Fin.valEmbedding)).2 := by
    rw [quotN_map]
    exact star_comap _ _ (star_quot Q col u v huv)
  obtain ⟨Is, hIs, hE'⟩ := star_seq k _ hS
  exact ⟨_ :: Is, mem_cons (k + 1) Q _ Is (indep_map Q J hind) hIs, hE'⟩

lemma fin3_col (col : Fin 3 → Fin 2) (h : ∃ a b, col a ≠ col b) :
    ∃ c, ∀ x, col x = col c → x = c := by
  revert col
  decide

lemma star3 (G : SimpleGraph (Fin 3)) (col : G.Coloring (Fin 2)) (u v : Fin 3)
    (huv : G.Adj u v) : Star G := by
  obtain ⟨c, hc⟩ := fin3_col col ⟨u, v, col.valid huv⟩
  have key : ∀ a b, G.Adj a b → a = c ∨ b = c := by
    intro a b hab
    have hne := col.valid hab
    by_cases h : col a = col c
    · exact Or.inl (hc a h)
    · right; apply hc; omega
  have huv' := col.valid huv
  by_cases h : col u = col c
  · exact ⟨c, v, by rw [← hc u h]; exact huv, key⟩
  · have : col v = col c := by omega
    exact ⟨c, u, by rw [← hc v this]; exact huv.symm, key⟩

lemma star_of_three (Q : FinGraph) (h3 : Q.1 = 3) (hQ : Q.2.IsBipartite) (u v : Fin Q.1)
    (huv : Q.2.Adj u v) : Star Q.2 := by
  obtain ⟨m, G⟩ := Q
  simp only at h3
  subst h3
  obtain ⟨col⟩ := hQ
  exact star3 G col u v huv

lemma dList_length (t : ℕ) : ∀ s, (dList t s).length = s := by
  intro s
  induction s with
  | zero => rfl
  | succ s ih => simp [dList, ih]

lemma monoWeight_pos (x : List ℕ) (hx : ∀ a ∈ x, 0 < a) :
    ∀ Is : List (Finset ℕ), 0 < monoWeight x Is := by
  induction x with
  | nil => intro Is; simp [monoWeight]
  | cons a x ih =>
    intro Is
    cases Is with
    | nil => simp [monoWeight]
    | cons I Is =>
      have h1 := ih (fun b hb => hx b (by simp [hb])) Is
      have h2 : 0 < a := hx a (by simp)
      simp only [monoWeight, List.zipWith_cons_cons, List.prod_cons] at h1 ⊢
      exact Nat.mul_pos (Nat.pow_pos h2) h1

end GenTuranHardAuxS2

open GenTuranHardAuxS2 in
theorem solution {W : Type} [Fintype W] (T : SimpleGraph W) (hT : T.IsBipartite)
    (hTe : T.edgeSet.Nonempty) (n : ℕ) (hn : 1 ≤ n) :
    2 ≤ Sx T (xVec (Fintype.card W) n) n := by
  classical
  set t := Fintype.card W with ht
  set Q := toFin T with hQdef
  have hQ1 : Q.1 = t := rfl
  have hlen : (xVec t n).length = t - 2 := by simp [xVec, dList_length]
  obtain ⟨e, he⟩ := hTe
  induction e using Sym2.ind with
  | _ a b =>
  have hab : T.Adj a b := he
  let eq := Fintype.equivFin W
  have hQadj : ∀ x y : Fin t, Q.2.Adj x y ↔ T.Adj (eq.symm x) (eq.symm y) := fun x y => Iff.rfl
  have hQab : Q.2.Adj (eq a) (eq b) := by rw [hQadj]; simpa using hab
  obtain ⟨col⟩ := hT
  have hQbip : Q.2.IsBipartite :=
    ⟨SimpleGraph.Coloring.mk (fun x => col (eq.symm x)) (fun h => col.valid h)⟩
  have ht2 : 2 ≤ t := by
    have : 1 < t := Fintype.one_lt_card_iff_nontrivial.mpr ⟨a, b, hab.ne⟩
    omega
  -- a valid sequence of length `t - 2` ending in a single edge
  have hseq : ∃ Is ∈ validSeqs (t - 2) Q, Edge1 (termGraph Q Is).2 := by
    rcases Nat.lt_or_ge t 4 with h4 | h4
    · rcases (by omega : t = 2 ∨ t = 3) with h | h
      · rw [show t - 2 = 0 by omega]
        refine ⟨[], by simp [validSeqs], ?_⟩
        refine ⟨eq a, eq b, hQab, fun x y _ => ?_⟩
        have hT1 : (termGraph Q []).1 = t := rfl
        have hx : x.val < 2 := by have := x.isLt; omega
        have h1 : (eq a).val < 2 := by have := (eq a).isLt; omega
        have h2 : (eq b).val < 2 := by have := (eq b).isLt; omega
        have hne : (eq a).val ≠ (eq b).val := fun h => hQab.ne (Fin.ext h)
        rcases Nat.lt_or_ge x.val 1 with hh | hh
        · by_cases ha0 : (eq a).val = 0
          · left; exact Fin.ext (by omega)
          · right; exact Fin.ext (by omega)
        · by_cases ha0 : (eq a).val = 1
          · left; exact Fin.ext (by omega)
          · right; exact Fin.ext (by omega)
      · rw [show t - 2 = 0 + 1 by omega]
        exact star_seq 0 Q (star_of_three Q (by rw [hQ1, h]) hQbip _ _ hQab)
    · obtain ⟨k, hk⟩ : ∃ k, t - 2 = k + 2 := ⟨t - 4, by omega⟩
      rw [hk]
      exact bip_seq k Q hQbip _ _ hQab
  obtain ⟨Is, hIs, hE⟩ := hseq
  have hmem : Is ∈ (validSeqs (xVec t n).length (toFin T)).filter
      (fun Is => pNon (termGraph (toFin T) Is) = 2) := by
    rw [Finset.mem_filter, hlen]
    exact ⟨hIs, pNon_of_edge1 _ hE⟩
  unfold Sx
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem)
  have hm : 0 < monoWeight (xVec t n) Is := by
    apply monoWeight_pos
    intro d hd
    simp only [xVec, List.mem_map] at hd
    obtain ⟨_, _, rfl⟩ := hd
    exact Nat.pow_pos hn
  have hp : 0 < n ^ ((termGraph (toFin T) Is).1 - 2) := Nat.pow_pos hn
  nlinarith
