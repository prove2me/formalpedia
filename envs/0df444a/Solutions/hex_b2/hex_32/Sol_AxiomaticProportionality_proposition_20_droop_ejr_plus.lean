-- Prove2me | solution 1 for AxiomaticProportionality.proposition_20_droop_ejr_plus
-- status  : ACCEPTED   (prove)
-- author  : @Bo Chen
-- created : 2026-12-19T13:56:52.907921+00:00
-- url     : https://prove2.me/submissions/19e7504f-2360-43dd-bbf9-9f199818494f

import Definitions.hex_a8.hex_80.Def_AxiomaticProportionality_PartyList
import Definitions.hex_a6.hex_c0.Def_AxiomaticProportionality_Axioms
import Definitions.hex_d3.hex_a5.Def_AxiomaticProportionality_VariantNotions

open AxiomaticProportionality

private theorem in_support (I : Instance) (c : ℕ) (i : Fin I.n) :
    i ∈ I.supporters c ↔ c ∈ I.A i :=
  ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩

private theorem large_nonempty (I : Instance) (l : ℕ) (hl : 1 ≤ l) {S : Finset (Fin I.n)}
    (hh : I.IsLarge l S) : S.Nonempty := by
  by_contra hn
  have hp := Nat.mul_pos hl I.n_pos
  unfold Instance.IsLarge at hh
  rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.card_empty, mul_zero] at hh
  omega

private theorem local_card {I J : Instance} {N : Finset (Fin I.n)} {T : Finset (Fin J.n)}
    {φ : Fin I.n → Fin J.n} (h : Set.BijOn φ (N : Set (Fin I.n)) (T : Set (Fin J.n))) :
    N.card = T.card := by
  simpa using h.ncard_eq

private theorem selected_renaming {I J : Instance} {N : Finset (Fin I.n)} {W U : Finset ℕ}
    (φ : Fin I.n → Fin J.n) (σ : ℕ → ℕ)
    (hi : Set.InjOn σ (I.relevant W N : Set ℕ))
    (hw : W.image σ = U)
    (he : ∀ j ∈ N, ∀ c ∈ I.relevant W N, (c ∈ I.A j ↔ σ c ∈ J.A (φ j))) (i) (hin : i ∈ N) :
    (I.A i ∩ W).image σ = J.A (φ i) ∩ U ∧
      (I.A i ∩ W).card = (J.A (φ i) ∩ U).card := by
  have hs : W ⊆ I.relevant W N := Finset.subset_union_left
  have hx : (I.A i ∩ W).image σ = J.A (φ i) ∩ U := by
    ext c
    constructor
    · intro h
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨ha, hw'⟩ := Finset.mem_inter.mp ha
      exact Finset.mem_inter.mpr ⟨(he i hin a (hs hw')).mp ha, hw ▸ Finset.mem_image_of_mem _ hw'⟩
    · intro h
      obtain ⟨ha, hU⟩ := Finset.mem_inter.mp h
      rw [← hw] at hU
      obtain ⟨a, ha', rfl⟩ := Finset.mem_image.mp hU
      exact Finset.mem_image_of_mem _ (Finset.mem_inter.mpr ⟨(he i hin a (hs ha')).mpr ha, ha'⟩)
  refine ⟨hx, ?_⟩
  rw [← hx, Finset.card_image_of_injOn]
  exact hi.mono (fun _ h => hs (Finset.mem_inter.mp h).2)

private theorem loser_copy {I J : Instance} {N : Finset (Fin I.n)} {T : Finset (Fin J.n)} {W U : Finset ℕ}
    (φ : Fin I.n → Fin J.n) (σ : ℕ → ℕ)
    (hj : Set.BijOn φ (N : Set (Fin I.n)) (T : Set (Fin J.n)))
    (hi : Set.InjOn σ (I.relevant W N : Set ℕ)) (hw : W.image σ = U)
    (he : ∀ j ∈ N, ∀ c ∈ I.relevant W N, (c ∈ I.A j ↔ σ c ∈ J.A (φ j)))
    (c : ℕ) (hc : c ∈ I.C \ W) (hs : N ⊆ I.supporters c) (hn : N.Nonempty) :
    σ c ∈ J.C \ U ∧ T ⊆ J.supporters (σ c) := by
  obtain ⟨i,hin⟩ := hn
  have ha := (Finset.mem_filter.mp (hs hin)).2
  have hr : c ∈ I.relevant W N := Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,hin,ha⟩)
  refine ⟨Finset.mem_sdiff.mpr ⟨J.A_subset _ ((he i hin c hr).mp ha), ?_⟩, ?_⟩
  · intro h
    rw [← hw] at h
    obtain ⟨a, ha', hx⟩ := Finset.mem_image.mp h
    have e : a = c := hi (Finset.mem_union_left _ ha') hr hx
    exact (Finset.mem_sdiff.mp hc).2 (e ▸ ha')
  · intro j hj'
    obtain ⟨a, ha', rfl⟩ := hj.surjOn hj'
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (he a ha' c hr).mp (Finset.mem_filter.mp (hs ha')).2⟩

private theorem common_loser (I : Instance) (W : Finset ℕ) (N : Finset (Fin I.n))
    (c : ℕ) (hc : c ∈ I.C \ W) (hs : N ⊆ I.supporters c) :
    ∃ c, ∀ i ∈ N, c ∈ I.A i \ W :=
  ⟨c, fun _ hi => Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp (hs hi)).2, (Finset.mem_sdiff.mp hc).2⟩⟩

private theorem wit : IsWitnessFunction DroopEJRPlus wDroopEJRPlus := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · rintro I W _ ⟨l,hl,_,c,_,_,hn,_⟩
    simp at hn
  · intro I W hw
    constructor
    · intro h
      apply Set.eq_empty_of_forall_notMem
      rintro N ⟨l,hl,hk,c,hc,hs,hn,hb⟩
      obtain ⟨i,hi,hi'⟩ := h.2 l hl hk c hc N hs hn
      exact (hb i hi).not_ge hi'
    · intro he
      refine ⟨hw, ?_⟩
      intro l hl hk c hc N hs hn
      by_contra! hb
      have hm : N ∈ wDroopEJRPlus I W := ⟨l,hl,hk,c,hc,hs,hn,hb⟩
      rw [he] at hm
      exact hm
  · intro I J W U N T hsize hm emb
    obtain ⟨hk, _, _, φ, σ, hj, hi, _, hw, he⟩ := emb
    obtain ⟨l,hl,hlk,c,hc,hs,hn,hb⟩ := hm
    have hct : N.card = T.card := by simpa using hj.ncard_eq
    have hne : N.Nonempty := by
      by_contra! h
      simp [h] at hn
    obtain ⟨hcu,ht⟩ := loser_copy φ σ hj hi hw he c hc hs hne
    have hcard (i) (hin : i ∈ N) := (selected_renaming φ σ hi hw he i hin).2
    refine ⟨l, hl, hk.symm ▸ hlk, σ c, hcu, ht, ?_, ?_⟩
    · rwa [← hct, hsize, hk]
    · intro a ha
      obtain ⟨i,hi,rfl⟩ := hj.surjOn ha
      rw [← hcard i hi]
      exact hb i hi

theorem solution :
    CohesivenessBased DroopEJRPlus wDroopEJRPlus ∧
      IndividualDiscontentment DroopEJRPlus wDroopEJRPlus ∧ Monotonicity DroopEJRPlus ∧
      IndependenceOfApprovalSwaps DroopEJRPlus ∧ ¬LowerQuotaExtension DroopEJRPlus := by
  classical
  refine ⟨⟨wit, ?_⟩, ⟨wit, ?_⟩, ?_, ?_, ?_⟩
  · rintro I W _ _ N ⟨l,hl,hk,c,hc,hs,_⟩
    exact common_loser I W N c hc hs
  · rintro I W _ N ⟨l,hl,hk,c,hc,hs,hn,hb⟩ j hj
    let J := I.copyBallot N j
    have h (i) (hi : i ∈ N) : J.A i = I.A j := by
      simp [J, Instance.copyBallot, Instance.withProfile,hi]
    refine ⟨l,hl,hk,c,hc,?_,hn,?_⟩
    · intro i hi
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      change c ∈ J.A i
      rw [h i hi]
      exact (Finset.mem_filter.mp (hs hj)).2
    · intro a ha
      change (J.A a ∩ W).card < l
      rw [h a ha]
      exact hb j hj
  · intro I W hw A' hA hm
    refine ⟨hw.1,?_⟩
    intro l hl hk c hc N hs hn
    have hsub : N ⊆ I.supporters c := by
      intro i hi
      have ha : c ∈ A' i := (Finset.mem_filter.mp (hs hi)).2
      apply (in_support I c i).mpr
      by_contra he
      exact (Finset.mem_sdiff.mp hc).2 ((hm i).2 (Finset.mem_sdiff.mpr ⟨ha,he⟩))
    obtain ⟨i,hi,hb⟩ := hw.2 l hl hk c hc N hsub hn
    exact ⟨i,hi,hb.trans (Finset.card_le_card (Finset.inter_subset_inter_right (hm i).1))⟩
  · intro I W hw A' hA hm
    refine ⟨hw.1,?_⟩
    intro l hl hk c hc N hs hn
    have hsub : N ⊆ I.supporters c := by
      intro i hi
      have ha : c ∈ A' i := (Finset.mem_filter.mp (hs hi)).2
      have ht : c ∈ I.A i \ W :=
        (hm i).1 ▸ (Finset.mem_sdiff.mpr ⟨ha,(Finset.mem_sdiff.mp hc).2⟩ : c ∈ A' i \ W)
      exact (in_support I c i).mpr (Finset.mem_sdiff.mp ht).1
    obtain ⟨i,hi,hb⟩ := hw.2 l hl hk c hc N hsub hn
    refine ⟨i,hi,?_⟩
    change l ≤ (A' i ∩ W).card
    rwa [(hm i).2]
  · intro h
    let I : Instance := ⟨5, by decide, {0,1,2}, fun i => if i.val < 2 then {2} else {0,1},
      fun _ => by split <;> decide, 2, by decide, by decide⟩
    let W : Finset ℕ := {0,1}
    have hp : I.IsPartyList := by
      refine ⟨{{0,1},{2}}, ?_, ?_, by decide, ?_⟩
      · simp
      · intro a ha b hb hab
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> first | contradiction | decide
      · intro i
        change (if i.val < 2 then {2} else {0,1}) ∈ ({{0,1},{2}} : Finset (Finset ℕ))
        split <;> simp
    have hq : W ∈ I.LQ := by
      refine ⟨⟨by decide,by decide⟩, ?_⟩
      decide
    have hw : W ∈ DroopEJRPlus I := by rwa [h I hp]
    let T : Finset (Fin I.n) := {⟨0,by decide⟩,⟨1,by decide⟩}
    obtain ⟨i,hi,hb⟩ := hw.2 1 le_rfl (by decide) 2 (by decide) T
      (by unfold Instance.supporters; decide) (by decide)
    exact ((by decide : ∀ i ∈ T, (I.A i ∩ W).card < 1) i hi).not_ge hb
