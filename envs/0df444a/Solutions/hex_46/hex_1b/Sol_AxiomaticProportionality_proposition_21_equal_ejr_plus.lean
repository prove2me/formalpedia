-- Prove2me | solution 1 for AxiomaticProportionality.proposition_21_equal_ejr_plus
-- status  : ACCEPTED   (prove)
-- author  : @Bo Chen
-- created : 2026-12-19T13:57:00.43066+00:00
-- url     : https://prove2.me/submissions/182467c3-0c85-4132-a00f-d97d5eaff7d7

import Definitions.hex_a8.hex_80.Def_AxiomaticProportionality_PartyList
import Definitions.hex_a6.hex_c0.Def_AxiomaticProportionality_Axioms
import Definitions.hex_d3.hex_a5.Def_AxiomaticProportionality_VariantNotions

open AxiomaticProportionality

private theorem in_support (I : Instance) (c : ℕ) (i : Fin I.n) :
    i ∈ I.supporters c ↔ c ∈ I.A i :=
  ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩

private theorem party_group (I : Instance) (hp : I.IsPartyList) (i : Fin I.n) {c : ℕ}
    (hc : c ∈ I.A i) : I.supporters c = I.partyVoters i := by
  obtain ⟨P, _, hd, _, ha⟩ := hp
  ext j
  simp only [Instance.supporters, Instance.partyVoters, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hj
    by_contra hn
    have hdis : Disjoint (I.A j) (I.A i) := hd (ha j) (ha i) hn
    exact Finset.disjoint_left.mp hdis hj hc
  · intro h
    rwa [h]

private theorem party_floor (I : Instance) (hp : I.IsPartyList)
    (W : Finset ℕ) (hw : W ∈ I.LQ) (l : ℕ) (c : ℕ) (hc : c ∈ I.C \ W)
    (N : Finset (Fin I.n)) (hs : N ⊆ I.supporters c) (hn : I.IsLarge l N) :
    ∀ i ∈ N, l ≤ (I.A i ∩ W).card := by
  intro i hi
  have ha := (in_support I c i).mp (hs hi)
  have hlt : (I.A i ∩ W).card < (I.A i).card := by
    apply Finset.card_lt_card
    exact ⟨Finset.inter_subset_left, fun h => (Finset.mem_sdiff.mp hc).2 (Finset.mem_inter.mp (h ha)).2⟩
  have hf := hw.2 i
  rw [Finset.inter_comm] at hf
  rw [party_group I hp i ha] at hs
  have hq : l ≤ I.k * (I.partyVoters i).card / I.n :=
    (Nat.le_div_iff_mul_le I.n_pos).mpr (le_trans hn (Nat.mul_le_mul_left _ (Finset.card_le_card hs)))
  exact hq.trans ((min_le_iff.mp hf).resolve_right hlt.not_ge)

private theorem party_obstruction (I : Instance) (hp : I.IsPartyList)
    (W : Finset ℕ) (hw : I.IsCommittee W) (hn : W ∉ I.LQ) :
    ∃ (i : Fin I.n) (c : ℕ), c ∈ I.C \ W ∧ ∃ l, 1 ≤ l ∧ l ≤ I.k ∧
      I.IsLarge l (I.supporters c) ∧ (I.A i ∩ W).card < l ∧
      ∀ j ∈ I.supporters c, I.A j = I.A i := by
  classical
  have h : ¬ ∀ i : Fin I.n, min (I.k * (I.partyVoters i).card / I.n) (I.A i).card ≤
      (W ∩ I.A i).card := fun hx => hn ⟨hw,hx⟩
  push Not at h
  obtain ⟨i, hi⟩ := h
  rw [Finset.inter_comm] at hi
  obtain ⟨hm, hc⟩ := lt_min_iff.mp hi
  obtain ⟨c, ha, hn⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
  have hs := party_group I hp i ha
  have hu : (I.A i ∩ W).card < I.k := by
    by_contra! he
    have hcard : (I.partyVoters i).card ≤ I.n := by simpa using Finset.card_le_univ (I.partyVoters i)
    have hx := (Nat.le_div_iff_mul_le I.n_pos).mp (show (I.A i ∩ W).card + 1 ≤
      I.k * (I.partyVoters i).card / I.n from hm)
    have hy := Nat.mul_le_mul_left I.k hcard
    exact (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_of_le he) I.n_pos).not_ge (hx.trans hy)
  refine ⟨i, c, Finset.mem_sdiff.mpr ⟨I.A_subset i ha, fun h => hn (Finset.mem_inter.mpr ⟨ha,h⟩)⟩,
    (I.A i ∩ W).card + 1, by omega, hu, ?_, by omega, ?_⟩
  · rw [hs]
    exact (Nat.le_div_iff_mul_le I.n_pos).mp hm
  · rw [hs]
    exact fun j hj => (Finset.mem_filter.mp hj).2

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

private theorem wit : IsWitnessFunction EqualEJRPlus wEqualEJRPlus := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · rintro I W _ ⟨l,hl,_,c,_,_,hn,_⟩
    exact Finset.not_nonempty_empty (large_nonempty I l hl hn)
  · intro I W hw
    constructor
    · intro h
      apply Set.eq_empty_of_forall_notMem
      rintro N ⟨l,hl,hk,c,hc,hs,hn,he,i,hi,hb⟩
      exact hb.not_ge (h.2 l hl hk c hc N hs hn he i hi)
    · intro he
      refine ⟨hw, ?_⟩
      intro l hl hk c hc N hs hn heq i hi
      by_contra! hb
      have hm : N ∈ wEqualEJRPlus I W := ⟨l,hl,hk,c,hc,hs,hn,heq,i,hi,hb⟩
      rw [he] at hm
      exact hm
  · intro I J W U N T hsize hm emb
    obtain ⟨hk, _, _, φ, σ, hj, hi, _, hw, he⟩ := emb
    obtain ⟨l,hl,hlk,c,hc,hs,hn,heq,q,hq,hb⟩ := hm
    have hct : N.card = T.card := by simpa using hj.ncard_eq
    have hne : N.Nonempty := by
      exact ⟨q,hq⟩
    obtain ⟨hcu,ht⟩ := loser_copy φ σ hj hi hw he c hc hs hne
    have hcard (i) (hin : i ∈ N) := (selected_renaming φ σ hi hw he i hin).2
    refine ⟨l, hl, hk.symm ▸ hlk, σ c, hcu, ht, ?_, ?_, φ q, hj.mapsTo hq, ?_⟩
    · unfold Instance.IsLarge
      rwa [← hct, hsize, hk]
    · intro a ha b hb
      obtain ⟨i,hi,rfl⟩ := hj.surjOn ha
      obtain ⟨j,hj',rfl⟩ := hj.surjOn hb
      rw [← hcard i hi, ← hcard j hj', heq i hi j hj']
    · rwa [← hcard q hq]

theorem solution :
    CohesivenessBased EqualEJRPlus wEqualEJRPlus ∧
      IndividualDiscontentment EqualEJRPlus wEqualEJRPlus ∧
      IndependenceOfApprovalSwaps EqualEJRPlus ∧ LowerQuotaExtension EqualEJRPlus ∧
      ¬Monotonicity EqualEJRPlus := by
  classical
  refine ⟨⟨wit, ?_⟩, ⟨wit, ?_⟩, ?_, ?_, ?_⟩
  · rintro I W _ _ N ⟨l,hl,hk,c,hc,hs,_⟩
    exact common_loser I W N c hc hs
  · rintro I W _ N ⟨l,hl,hk,c,hc,hs,hn,he,q,hq,hb⟩ j hj
    let J := I.copyBallot N j
    have h (i) (hi : i ∈ N) : J.A i = I.A j := by
      simp [J, Instance.copyBallot, Instance.withProfile,hi]
    refine ⟨l,hl,hk,c,hc,?_,hn,?_,j,hj,?_⟩
    · intro i hi
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      change c ∈ J.A i
      rw [h i hi]
      exact (Finset.mem_filter.mp (hs hj)).2
    · intro a ha b hb'
      change (J.A a ∩ W).card = (J.A b ∩ W).card
      rw [h a ha,h b hb']
    · change (J.A j ∩ W).card < l
      rwa [h j hj, he j hj q hq]
  · intro I W hw A' hA hm
    refine ⟨hw.1,?_⟩
    intro l hl hk c hc N hs hn he q hq
    have hsub : N ⊆ I.supporters c := by
      intro i hi
      have ha : c ∈ A' i := (Finset.mem_filter.mp (hs hi)).2
      have ht : c ∈ I.A i \ W :=
        (hm i).1 ▸ (Finset.mem_sdiff.mpr ⟨ha,(Finset.mem_sdiff.mp hc).2⟩ : c ∈ A' i \ W)
      exact (in_support I c i).mpr (Finset.mem_sdiff.mp ht).1
    change l ≤ (A' q ∩ W).card
    rw [(hm q).2]
    apply hw.2 l hl hk c hc N hsub hn _ q hq
    intro i hi j hj
    rw [← (hm i).2, ← (hm j).2]
    exact he i hi j hj
  · intro I hp
    apply Set.Subset.antisymm
    · intro W hw
      by_contra hn
      obtain ⟨i,c,hc,l,hl,hk,hg,hb,he⟩ := party_obstruction I hp W hw.1 hn
      have hi : i ∈ I.supporters c := by
        obtain ⟨x,hx⟩ := large_nonempty I l hl hg
        have h := (in_support I c x).mp hx
        rw [he x hx] at h
        exact (in_support I c i).mpr h
      apply hb.not_ge
      apply hw.2 l hl hk c hc _ (Finset.Subset.refl _) hg _ i hi
      intro a ha b hb'
      rw [he a ha, he b hb']
    · intro W hw
      refine ⟨hw.1,?_⟩
      intro l _ _ c hc N hs hn _
      exact party_floor I hp W hw l c hc N hs hn
  · intro h
    let I : Instance := ⟨3, by decide, {0,1,2}, fun i => if i.val = 0 then {2} else {0,2},
      fun _ => by split <;> decide, 2, by decide, by decide⟩
    let W : Finset ℕ := {0,1}
    let x : Fin I.n := ⟨0,by decide⟩
    let y : Fin I.n := ⟨1,by decide⟩
    have hw : W ∈ EqualEJRPlus I := by
      refine ⟨⟨by decide,by decide⟩,?_⟩
      intro l hl hk c hc N _ hn he i hi
      change l ≤ 2 at hk
      change l * 3 ≤ 2 * N.card at hn
      by_cases h2 : l = 2
      · have hu : N = Finset.univ := by
          apply Finset.eq_univ_of_card
          have hcard := Finset.card_le_univ N
          rw [Fintype.card_fin] at hcard ⊢
          change N.card ≤ 3 at hcard
          change N.card = 3
          omega
        subst N
        have ha := he x (Finset.mem_univ _) y (Finset.mem_univ _)
        exact False.elim ((by decide : (I.A x ∩ W).card ≠ (I.A y ∩ W).card) ha)
      · have hs : ¬ N ⊆ {x} := fun hh => by
          have hq := Finset.card_le_card hh
          rw [Finset.card_singleton] at hq
          omega
        obtain ⟨j,hj,hjx⟩ := Finset.not_subset.mp hs
        rw [he i hi j hj]
        have ha : ∀ j : Fin I.n, j ∉ ({x} : Finset _) → 1 ≤ (I.A j ∩ W).card := by decide
        exact le_trans (by omega : l ≤ 1) (ha j hjx)
    let A' : Fin I.n → Finset ℕ := fun _ => {0,2}
    let hs : ∀ i, A' i ⊆ I.C := by decide
    have h' := (h I W hw A' hs (by decide)).2
    have hx := h' 2 (by decide) (by decide) 2 (by decide) Finset.univ
      (by unfold Instance.supporters; decide) (by unfold Instance.IsLarge; decide) (by decide) x (Finset.mem_univ _)
    exact (by decide : (A' x ∩ W).card < 2).not_ge hx
