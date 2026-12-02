-- Prove2me | solution 1 for FreeReplExchange.lemma_3
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T04:02:03.112826+00:00
-- url     : https://prove2.me/submissions/7845826c-52a1-46ae-a70e-b982ef3be617

import Mathlib

section
namespace FreeReplExchange.Dev.L3

variable {L R : Type*} [DecidableEq L] [DecidableEq R]

def Mt (E K : Finset (L × R)) : Prop :=
  K ⊆ E ∧ Set.InjOn Prod.fst (K : Set (L × R)) ∧ Set.InjOn Prod.snd (K : Set (L × R))

def Nb (E : Finset (L × R)) (T : Finset R) : Finset L :=
  (E.filter fun e => e.2 ∈ T).image Prod.fst

lemma mem_Nb {E : Finset (L × R)} {T : Finset R} {l : L} :
    l ∈ Nb E T ↔ ∃ v ∈ T, (l, v) ∈ E := by
  unfold Nb
  simp only [Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨h1, h2⟩, rfl⟩
    exact ⟨b, h2, h1⟩
  · rintro ⟨v, hv, h⟩
    exact ⟨(l, v), ⟨h, hv⟩, rfl⟩

lemma Nb_mono {E : Finset (L × R)} {T T' : Finset R} (h : T ⊆ T') : Nb E T ⊆ Nb E T' := by
  intro l hl
  obtain ⟨v, hv, he⟩ := mem_Nb.1 hl
  exact mem_Nb.2 ⟨v, h hv, he⟩

lemma Nb_union (E : Finset (L × R)) (A B : Finset R) : Nb E (A ∪ B) = Nb E A ∪ Nb E B := by
  ext l
  simp only [mem_Nb, Finset.mem_union]
  constructor
  · rintro ⟨v, hv | hv, he⟩
    · exact Or.inl ⟨v, hv, he⟩
    · exact Or.inr ⟨v, hv, he⟩
  · rintro (⟨v, hv, he⟩ | ⟨v, hv, he⟩)
    · exact ⟨v, Or.inl hv, he⟩
    · exact ⟨v, Or.inr hv, he⟩

lemma Nb_inter (E : Finset (L × R)) (A B : Finset R) : Nb E (A ∩ B) ⊆ Nb E A ∩ Nb E B :=
  Finset.subset_inter (Nb_mono Finset.inter_subset_left) (Nb_mono Finset.inter_subset_right)

lemma hall_of_matching {E K : Finset (L × R)} (hK : Mt E K) :
    ∀ T ⊆ K.image Prod.snd, T.card ≤ (Nb E T).card := by
  intro T hT
  obtain ⟨hKE, hf, hs⟩ := hK
  set K' := K.filter fun e => e.2 ∈ T with hK'
  have h1 : K'.image Prod.snd = T := by
    ext v
    simp only [hK', Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨e, ⟨_, he⟩, rfl⟩; exact he
    · intro hv
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 (hT hv)
      exact ⟨e, ⟨he, hv⟩, rfl⟩
  have hsK' : Set.InjOn Prod.snd (K' : Set (L × R)) :=
    hs.mono (by intro x hx; exact (Finset.mem_filter.1 hx).1)
  have hfK' : Set.InjOn Prod.fst (K' : Set (L × R)) :=
    hf.mono (by intro x hx; exact (Finset.mem_filter.1 hx).1)
  have h2 : T.card = K'.card := by rw [← h1, Finset.card_image_of_injOn hsK']
  have h3 : K'.card = (K'.image Prod.fst).card := (Finset.card_image_of_injOn hfK').symm
  have h4 : K'.image Prod.fst ⊆ Nb E T := by
    intro l hl
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hl
    have he' := Finset.mem_filter.1 he
    exact mem_Nb.2 ⟨e.2, he'.2, hKE he'.1⟩
  rw [h2, h3]
  exact Finset.card_le_card h4

lemma matching_of_hall {E : Finset (L × R)} {S : Finset R}
    (h : ∀ T ⊆ S, T.card ≤ (Nb E T).card) : ∃ K, Mt E K ∧ K.image Prod.snd = S := by
  let t : {v // v ∈ S} → Finset L := fun v => Nb E {v.1}
  have hh : ∀ s : Finset {v // v ∈ S}, s.card ≤ (s.biUnion t).card := by
    intro s
    have e1 : s.biUnion t = Nb E (s.image Subtype.val) := by
      ext l
      simp only [t, Finset.mem_biUnion, mem_Nb, Finset.mem_image, Finset.mem_singleton]
      constructor
      · rintro ⟨v, hv, w, rfl, he⟩; exact ⟨v.1, ⟨v, hv, rfl⟩, he⟩
      · rintro ⟨w, ⟨v, hv, rfl⟩, he⟩; exact ⟨v, hv, v.1, rfl, he⟩
    rw [e1, ← Finset.card_image_of_injective s Subtype.val_injective]
    refine h _ ?_
    intro x hx
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.1 hx
    exact v.2
  obtain ⟨f, hfi, hft⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).1 hh
  refine ⟨S.attach.image fun v => (f v, v.1), ⟨?_, ?_, ?_⟩, ?_⟩
  · intro e he
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.1 he
    obtain ⟨w, hw, he⟩ := mem_Nb.1 (hft v)
    rw [Finset.mem_singleton] at hw
    subst hw
    exact he
  · intro a ha b hb hab
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 ha)
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hb)
    have := hfi hab
    subst this; rfl
  · intro a ha b hb hab
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 ha)
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hb)
    have : v = w := Subtype.ext hab
    subst this; rfl
  · ext v
    simp only [Finset.mem_image, Finset.mem_attach, true_and]
    constructor
    · rintro ⟨e, ⟨w, rfl⟩, rfl⟩; exact w.2
    · intro hv; exact ⟨(f ⟨v, hv⟩, v), ⟨⟨v, hv⟩, rfl⟩, rfl⟩

lemma tight_union {E : Finset (L × R)} {S : Finset R}
    (hS : ∀ T ⊆ S, T.card ≤ (Nb E T).card) {ι : Type*} [DecidableEq ι] (V : Finset ι)
    (C : ι → Finset R) (hCS : ∀ v ∈ V, C v ⊆ S)
    (hC : ∀ v ∈ V, (Nb E (C v)).card ≤ (C v).card) :
    (Nb E (V.biUnion C)).card ≤ (V.biUnion C).card := by
  induction V using Finset.induction_on with
  | empty => simp [Nb]
  | insert a V ha ih =>
    rw [Finset.biUnion_insert]
    have ih' := ih (fun v hv => hCS v (Finset.mem_insert_of_mem hv))
      (fun v hv => hC v (Finset.mem_insert_of_mem hv))
    have hCa := hC a (Finset.mem_insert_self a V)
    set A := C a
    set B := V.biUnion C
    have hBS : B ⊆ S := by
      intro x hx
      obtain ⟨v, hv, hxv⟩ := Finset.mem_biUnion.1 hx
      exact hCS v (Finset.mem_insert_of_mem hv) hxv
    have hAS : A ⊆ S := hCS a (Finset.mem_insert_self a V)
    have hint : (A ∩ B).card ≤ (Nb E (A ∩ B)).card :=
      hS _ (Finset.inter_subset_left.trans hAS)
    have hsub := Finset.card_le_card (Nb_inter E A B)
    have e1 := Finset.card_union_add_card_inter (Nb E A) (Nb E B)
    have e2 := Finset.card_union_add_card_inter A B
    rw [Nb_union]
    have e3 : (Nb E A ∩ Nb E B).card ≥ (Nb E (A ∩ B)).card := hsub
    omega

lemma exch {E : Finset (L × R)} {S S' : Finset R}
    (hS : ∀ T ⊆ S, T.card ≤ (Nb E T).card) (hS' : ∀ T ⊆ S', T.card ≤ (Nb E T).card)
    (hc : S.card < S'.card) :
    ∃ v ∈ S', v ∉ S ∧ ∀ T ⊆ insert v S, T.card ≤ (Nb E T).card := by
  by_contra hcon
  push Not at hcon
  set V := S' \ S with hV
  have hex : ∀ v ∈ V, ∃ C : Finset R, C ⊆ S ∧ (Nb E C).card ≤ C.card ∧ Nb E {v} ⊆ Nb E C := by
    intro v hv
    have hv' := Finset.mem_sdiff.1 hv
    obtain ⟨T, hTS, hT⟩ := hcon v hv'.1 hv'.2
    have hvT : v ∈ T := by
      by_contra hn
      have : T ⊆ S := by
        intro x hx
        rcases Finset.mem_insert.1 (hTS hx) with rfl | h
        · exact absurd hx hn
        · exact h
      exact absurd (hS T this) (not_le.2 hT)
    refine ⟨T.erase v, ?_, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.1 (hTS (Finset.mem_of_mem_erase hx)) with h | h
      · exact absurd h (Finset.ne_of_mem_erase hx)
      · exact h
    · have hTe : T = insert v (T.erase v) := (Finset.insert_erase hvT).symm
      have e1 : (T.erase v).card + 1 = T.card := Finset.card_erase_add_one hvT
      have hCS : T.erase v ⊆ S := by
        intro x hx
        rcases Finset.mem_insert.1 (hTS (Finset.mem_of_mem_erase hx)) with h | h
        · exact absurd h (Finset.ne_of_mem_erase hx)
        · exact h
      have h1 := hS _ hCS
      have h2 := Finset.card_le_card (Nb_mono (E := E) (Finset.erase_subset v T))
      omega
    · have hCS : T.erase v ⊆ S := by
        intro x hx
        rcases Finset.mem_insert.1 (hTS (Finset.mem_of_mem_erase hx)) with h | h
        · exact absurd h (Finset.ne_of_mem_erase hx)
        · exact h
      have e1 : (T.erase v).card + 1 = T.card := Finset.card_erase_add_one hvT
      have h1 := hS _ hCS
      have hTe : T = insert v (T.erase v) := (Finset.insert_erase hvT).symm
      have hu : Nb E T = Nb E {v} ∪ Nb E (T.erase v) := by
        conv_lhs => rw [hTe]
        rw [Finset.insert_eq, Nb_union]
      have h2 : Nb E (T.erase v) ⊆ Nb E T := Nb_mono (Finset.erase_subset v T)
      have heq : Nb E (T.erase v) = Nb E T :=
        Finset.eq_of_subset_of_card_le h2 (by omega)
      intro l hl
      have : l ∈ Nb E T := by rw [hu]; exact Finset.mem_union_left _ hl
      rwa [← heq] at this
  choose! C hCS hCt hCN using hex
  set W := V.biUnion C with hW
  have hWS : W ⊆ S := by
    intro x hx
    obtain ⟨v, hv, hxv⟩ := Finset.mem_biUnion.1 hx
    exact hCS v hv hxv
  have hWt := tight_union hS V C hCS hCt
  have hX : V ∪ (S' ∩ W) ⊆ S' := by
    intro x hx
    rcases Finset.mem_union.1 hx with h | h
    · exact (Finset.mem_sdiff.1 h).1
    · exact (Finset.mem_inter.1 h).1
  have hNX : Nb E (V ∪ (S' ∩ W)) ⊆ Nb E W := by
    intro l hl
    obtain ⟨v, hv, he⟩ := mem_Nb.1 hl
    rcases Finset.mem_union.1 hv with h | h
    · have : l ∈ Nb E {v} := mem_Nb.2 ⟨v, Finset.mem_singleton_self v, he⟩
      have h3 := hCN v h this
      exact Nb_mono (Finset.subset_biUnion_of_mem C h) h3
    · exact mem_Nb.2 ⟨v, (Finset.mem_inter.1 h).2, he⟩
  have h1 := hS' _ hX
  have h2 := Finset.card_le_card hNX
  have hdisj : Disjoint V (S' ∩ W) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    exact (Finset.mem_sdiff.1 hx).2 (hWS (Finset.mem_inter.1 hx').2)
  have h3 := Finset.card_union_of_disjoint hdisj
  have h4 := Finset.card_sdiff_add_card_inter W S'
  have h5 := Finset.card_sdiff_add_card_inter S' S
  have h6 := Finset.card_sdiff_add_card_inter S S'
  have h7 : (W \ S').card ≤ (S \ S').card := Finset.card_le_card (Finset.sdiff_subset_sdiff hWS le_rfl)
  have h8 : (S' ∩ W) = (W ∩ S') := Finset.inter_comm _ _
  have h9 : (S ∩ S') = (S' ∩ S) := Finset.inter_comm _ _
  rw [← h8] at h4
  rw [h9] at h6
  have hWt' : (Nb E W).card ≤ W.card := hWt
  have h10 : V.card = (S' \ S).card := rfl
  omega

lemma augment {E K M : Finset (L × R)} (hK : Mt E K) (hM : Mt E M) (hc : K.card < M.card) :
    ∃ K', Mt E K' ∧ K.image Prod.snd ⊆ K'.image Prod.snd ∧ K'.card = K.card + 1 := by
  have cK : (K.image Prod.snd).card = K.card := Finset.card_image_of_injOn hK.2.2
  have cM : (M.image Prod.snd).card = M.card := Finset.card_image_of_injOn hM.2.2
  obtain ⟨v, hvM, hvK, hh⟩ := exch (hall_of_matching hK) (hall_of_matching hM) (by omega)
  obtain ⟨K', hK', hi⟩ := matching_of_hall hh
  refine ⟨K', hK', ?_, ?_⟩
  · rw [hi]; exact Finset.subset_insert _ _
  · have : (K'.image Prod.snd).card = K'.card := Finset.card_image_of_injOn hK'.2.2
    rw [hi, Finset.card_insert_of_notMem hvK] at this
    omega

lemma extend {E D : Finset (L × R)} (hD : Mt E D)
    (hcard : ∀ K, Mt E K → K.card ≤ D.card) :
    ∀ n, ∀ K, Mt E K → D.card - K.card = n →
      ∃ K', Mt E K' ∧ K.image Prod.snd ⊆ K'.image Prod.snd ∧ K'.card = D.card := by
  intro n
  induction n with
  | zero =>
    intro K hK h
    exact ⟨K, hK, le_rfl, by have := hcard K hK; omega⟩
  | succ n ih =>
    intro K hK h
    have hlt : K.card < D.card := by omega
    obtain ⟨K1, hK1, hs1, hc1⟩ := augment hK hD hlt
    obtain ⟨K', hK', hs', hc'⟩ := ih K1 hK1 (by omega)
    exact ⟨K', hK', hs1.trans hs', hc'⟩

end FreeReplExchange.Dev.L3

namespace FreeReplExchange

theorem chk_lemma_3 {L R : Type*} [DecidableEq L] [DecidableEq R] (E : Finset (L × R)) (a : R → ℝ)
    (ha : ∀ v, 0 < a v) (D : Finset (L × R))
    (hD : D ⊆ E ∧ Set.InjOn Prod.fst (D : Set (L × R)) ∧ Set.InjOn Prod.snd (D : Set (L × R)))
    (hcard : ∀ K : Finset (L × R),
      K ⊆ E → Set.InjOn Prod.fst (K : Set (L × R)) → Set.InjOn Prod.snd (K : Set (L × R)) →
        K.card ≤ D.card)
    (hval : ∀ K : Finset (L × R),
      K ⊆ E → Set.InjOn Prod.fst (K : Set (L × R)) → Set.InjOn Prod.snd (K : Set (L × R)) →
        K.card = D.card → ∑ e ∈ K, a e.2 ≤ ∑ e ∈ D, a e.2) :
    ∀ K : Finset (L × R),
      K ⊆ E → Set.InjOn Prod.fst (K : Set (L × R)) → Set.InjOn Prod.snd (K : Set (L × R)) →
        ∑ e ∈ K, a e.2 ≤ ∑ e ∈ D, a e.2 := by
  intro K h1 h2 h3
  have hK : Dev.L3.Mt E K := ⟨h1, h2, h3⟩
  have hD' : Dev.L3.Mt E D := hD
  obtain ⟨K', hK', hs, hc⟩ := Dev.L3.extend hD' (fun K hK => hcard K hK.1 hK.2.1 hK.2.2) _ K hK rfl
  have e1 : ∑ e ∈ K, a e.2 = ∑ v ∈ K.image Prod.snd, a v :=
    (Finset.sum_image (fun x hx y hy h => h3 hx hy h)).symm
  have e2 : ∑ e ∈ K', a e.2 = ∑ v ∈ K'.image Prod.snd, a v :=
    (Finset.sum_image (fun x hx y hy h => hK'.2.2 hx hy h)).symm
  have : ∑ v ∈ K.image Prod.snd, a v ≤ ∑ v ∈ K'.image Prod.snd, a v :=
    Finset.sum_le_sum_of_subset_of_nonneg hs (fun v _ _ => (ha v).le)
  have := hval K' hK'.1 hK'.2.1 hK'.2.2 hc
  linarith

end FreeReplExchange
end

theorem solution : type_of% @FreeReplExchange.chk_lemma_3 := @FreeReplExchange.chk_lemma_3
