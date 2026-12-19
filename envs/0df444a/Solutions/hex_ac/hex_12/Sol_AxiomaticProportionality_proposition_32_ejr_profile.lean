-- Prove2me | solution 1 for AxiomaticProportionality.proposition_32_ejr_profile
-- status  : ACCEPTED   (prove)
-- author  : @Bo Chen
-- created : 2026-12-19T14:06:07.869239+00:00
-- url     : https://prove2.me/submissions/33e4ba41-2298-45c3-97af-849c37f000aa

import Definitions.hex_a8.hex_80.Def_AxiomaticProportionality_PartyList
import Definitions.hex_a6.hex_c0.Def_AxiomaticProportionality_Axioms
import Definitions.hex_a2.hex_d5.Def_AxiomaticProportionality_NaturalWitnesses

import Theorems.hex_0e.hex_2f.Thm_AxiomaticProportionality_lemma_9_witness_based_axioms
import Theorems.hex_ec.hex_18.Thm_AxiomaticProportionality_proposition_1_party_list_coincide

open AxiomaticProportionality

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

private theorem common_copy {I J : Instance} {N : Finset (Fin I.n)} {T : Finset (Fin J.n)} {W : Finset ℕ}
    (φ : Fin I.n → Fin J.n) (σ : ℕ → ℕ)
    (hj : Set.BijOn φ (N : Set (Fin I.n)) (T : Set (Fin J.n)))
    (hi : Set.InjOn σ (I.relevant W N : Set ℕ))
    (he : ∀ j ∈ N, ∀ c ∈ I.relevant W N, (c ∈ I.A j ↔ σ c ∈ J.A (φ j)))
    (hn : N.Nonempty) :
    (I.commonApprovals N).card ≤ (J.commonApprovals T).card := by
  obtain ⟨i,hi'⟩ := hn
  have ha (c) (hc : c ∈ I.commonApprovals N) := (Finset.mem_filter.mp hc).2
  have hsub : I.commonApprovals N ⊆ I.relevant W N := by
    intro c hc
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,hi',ha c hc i hi'⟩)
  rw [← Finset.card_image_of_injOn (hi.mono (show (I.commonApprovals N : Set ℕ) ⊆ I.relevant W N from hsub))]
  apply Finset.card_le_card
  intro x hx
  obtain ⟨a,ha',rfl⟩ := Finset.mem_image.mp hx
  have hb (j) (hj' : j ∈ N) := (he j hj' a (hsub ha')).mp (ha a ha' j hj')
  refine Finset.mem_filter.mpr ⟨J.A_subset _ (hb i hi'), ?_⟩
  intro j hj'
  obtain ⟨k,hk,rfl⟩ := hj.surjOn hj'
  exact hb k hk

private theorem preserve_common (I : Instance) (N : Finset (Fin I.n)) (l : ℕ)
    (hc : I.IsCohesive l N) (A' : Fin I.n → Finset ℕ) (hA : ∀ i, A' i ⊆ I.C)
    (h : ∀ c ∈ I.commonApprovals N, ∀ i ∈ N, c ∈ A' i) :
    (I.withProfile A' hA).IsCohesive l N := by
  apply le_trans hc
  apply Finset.card_le_card
  intro c h'
  change c ∈ I.C.filter (fun a => ∀ i ∈ N, a ∈ A' i)
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h').1, h c h'⟩

private theorem has_loser (I : Instance) (W : Finset ℕ) (N : Finset (Fin I.n)) (l : ℕ)
    (hc : I.IsCohesive l N) (j : Fin I.n) (hj : j ∈ N) (hb : (I.A j ∩ W).card < l) :
    ∃ c, ∀ i ∈ N, c ∈ I.A i \ W := by
  obtain ⟨c,ha,hn⟩ := Finset.exists_mem_notMem_of_card_lt_card (lt_of_lt_of_le hb hc)
  have h := (Finset.mem_filter.mp ha).2
  exact ⟨c, fun i hi => Finset.mem_sdiff.mpr ⟨h i hi, fun hw => hn (Finset.mem_inter.mpr ⟨h j hj,hw⟩)⟩⟩

private theorem valid : IsWitnessFunction EJR wEJR := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · rintro I W _ ⟨l,hl,_,hn,_⟩
    exact Finset.not_nonempty_empty (large_nonempty I l hl hn)
  · intro I W hw
    constructor
    · intro h
      apply Set.eq_empty_of_forall_notMem
      rintro N ⟨l,hl,hk,hn,hc,hb⟩
      obtain ⟨i,hi,hi'⟩ := h.2 l hl hk N hn hc
      exact (hb i hi).not_ge hi'
    · intro he
      refine ⟨hw,?_⟩
      intro l hl hk N hn hc
      by_contra! hb
      have hm : N ∈ wEJR I W := ⟨l,hl,hk,hn,hc,hb⟩
      rw [he] at hm
      exact hm
  · rintro I J W U N T hsize ⟨l,hl,hlk,hn,hc,hb⟩ emb
    obtain ⟨hk, _, _, φ, σ, hj, hi, _, hw, he⟩ := emb
    have hct : N.card = T.card := by simpa using hj.ncard_eq
    refine ⟨l,hl,hk.symm ▸ hlk,?_,?_,?_⟩
    · unfold Instance.IsLarge
      rwa [← hct,hsize,hk]
    · exact le_trans hc (common_copy φ σ hj hi he (large_nonempty I l hl hn))
    · intro a ha
      obtain ⟨i,hi',rfl⟩ := hj.surjOn ha
      rw [← (selected_renaming φ σ hi hw he i hi').2]
      exact hb i hi'

theorem solution :
    WitnessBased EJR ∧ IndependenceOfLosers EJR ∧ RobustnessToFullySatisfied EJR ∧ LowerQuotaExtension EJR ∧
      CohesivenessBased EJR wEJR ∧ IndividualDiscontentment EJR wEJR ∧
      ¬MergeProofness EJR wEJR ∧ ¬Monotonicity EJR ∧ ¬IndependenceOfApprovalSwaps EJR := by
  classical
  have hcoh : CohesivenessBased EJR wEJR := by
    refine ⟨valid,?_⟩
    rintro I W _ _ N ⟨l,hl,hk,hn,hc,hb⟩
    obtain ⟨j,hj⟩ := large_nonempty I l hl hn
    exact has_loser I W N l hc j hj (hb j hj)
  have h := lemma_9_witness_based_axioms EJR wEJR valid
  refine ⟨⟨wEJR, valid⟩,h.1,h.2 hcoh,?_,hcoh,⟨valid,?_⟩,?_,?_,?_⟩
  · intro I hp
    obtain ⟨h1,h2,h3,_⟩ := proposition_1_party_list_coincide I hp
    exact (h1.trans (h2.trans h3)).symm
  · rintro I W _ N ⟨l,hl,hk,hn,hc,hb⟩ j hj
    let J := I.copyBallot N j
    have he (i) (hi : i ∈ N) : J.A i = I.A j := by
      simp [J,Instance.copyBallot,Instance.withProfile,hi]
    refine ⟨l,hl,hk,hn,?_,?_⟩
    · apply preserve_common I N l hc
      intro c ha i hi
      change c ∈ J.A i
      rw [he i hi]
      exact (Finset.mem_filter.mp ha).2 j hj
    · intro i hi
      change (J.A i ∩ W).card < l
      rw [he i hi]
      exact hb j hj
  · intro hm
    let I : Instance := ⟨2, by decide, {0,1,2,3}, fun i => if i.val = 0 then {0,2,3} else {1,2,3},
      fun _ => by split <;> decide, 2, by decide, by decide⟩
    let W : Finset ℕ := {0,1}
    let T : Finset (Fin I.n) := Finset.univ
    have hw : I.IsCommittee W := ⟨by decide,by decide⟩
    have hwit : T ∈ wEJR I W := by
      refine ⟨2,by decide,by decide,?_,?_,?_⟩
      · unfold Instance.IsLarge; decide
      · unfold Instance.IsCohesive; decide
      · decide
    let A' : Fin I.n → Finset ℕ := fun _ => I.C
    let hA : ∀ i, A' i ⊆ I.C := by decide
    obtain ⟨l,_,hk,_,_,hb⟩ := hm.2 I W hw T hwit A' hA
      (by intro i hi; exact False.elim (hi (Finset.mem_univ _))) (by decide)
    have hn := hb ⟨0,by decide⟩ (Finset.mem_univ _)
    exact hn.not_ge (show l ≤ 2 from hk |>.trans (by decide : 2 ≤ (A' ⟨0,by decide⟩ ∩ W).card))
  · intro h
    let I : Instance := ⟨3,by decide,{0,1,2},fun i => if i.val = 0 then {2} else {0,2},
      fun _ => by split <;> decide, 2,by decide,by decide⟩
    let W : Finset ℕ := {0,1}
    let x : Fin I.n := ⟨0,by decide⟩
    have hw : W ∈ EJR I := by
      refine ⟨⟨by decide,by decide⟩,?_⟩
      intro l hl hk N hn hc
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
        subst N l
        exact False.elim ((by unfold Instance.IsCohesive; decide : ¬I.IsCohesive 2 Finset.univ) hc)
      · have hs : ¬ N ⊆ {x} := fun hh => by
          have hq := Finset.card_le_card hh
          rw [Finset.card_singleton] at hq
          omega
        obtain ⟨j,hj,hjx⟩ := Finset.not_subset.mp hs
        have ha : ∀ j : Fin I.n, j ∉ ({x} : Finset _) → 1 ≤ (I.A j ∩ W).card := by decide
        have hle := le_trans (by omega : l ≤ 1) (ha j hjx)
        exact ⟨j,hj,hle⟩
    let A' : Fin I.n → Finset ℕ := fun _ => {0,2}
    let hs : ∀ i, A' i ⊆ I.C := by decide
    let J := I.withProfile A' hs
    have hx := (h I W hw A' hs (by decide)).2 2 (by decide) (by decide) Finset.univ
      (by unfold Instance.IsLarge; decide) (by unfold Instance.IsCohesive; decide)
    obtain ⟨i,_,hi⟩ := hx
    exact ((by decide : ∀ j : Fin I.n, (A' j ∩ W).card < 2) i).not_ge hi
  · intro h
    let I : Instance := ⟨3,by decide,{0,1,2},fun i => if i.val = 0 then {1,2} else {0,2},
      fun _ => by split <;> decide, 2,by decide,by decide⟩
    let W : Finset ℕ := {0,1}
    let x : Fin I.n := ⟨0,by decide⟩
    have hw : W ∈ EJR I := by
      refine ⟨⟨by decide,by decide⟩,?_⟩
      intro l hl hk N hn hc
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
        subst N l
        exact False.elim ((by unfold Instance.IsCohesive; decide : ¬I.IsCohesive 2 Finset.univ) hc)
      · have hs : ¬ N ⊆ {x} := fun hh => by
          have hq := Finset.card_le_card hh
          rw [Finset.card_singleton] at hq
          omega
        obtain ⟨j,hj,hjx⟩ := Finset.not_subset.mp hs
        have ha : ∀ j : Fin I.n, j ∉ ({x} : Finset _) → 1 ≤ (I.A j ∩ W).card := by decide
        have hle := le_trans (by omega : l ≤ 1) (ha j hjx)
        exact ⟨j,hj,hle⟩
    let A' : Fin I.n → Finset ℕ := fun _ => {0,2}
    let hs : ∀ i, A' i ⊆ I.C := by decide
    let J := I.withProfile A' hs
    have hx := (h I W hw A' hs (by decide)).2 2 (by decide) (by decide) Finset.univ
      (by unfold Instance.IsLarge; decide) (by unfold Instance.IsCohesive; decide)
    obtain ⟨i,_,hi⟩ := hx
    exact ((by decide : ∀ j : Fin I.n, (A' j ∩ W).card < 2) i).not_ge hi
