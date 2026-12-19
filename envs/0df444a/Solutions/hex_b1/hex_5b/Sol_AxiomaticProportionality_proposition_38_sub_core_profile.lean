-- Prove2me | solution 1 for AxiomaticProportionality.proposition_38_sub_core_profile
-- status  : ACCEPTED   (prove)
-- author  : @Bo Chen
-- created : 2026-12-19T14:16:23.446075+00:00
-- url     : https://prove2.me/submissions/eee6d566-8b1f-4029-8f27-c242accb449c

import Definitions.hex_a8.hex_80.Def_AxiomaticProportionality_PartyList
import Definitions.hex_a6.hex_c0.Def_AxiomaticProportionality_Axioms
import Definitions.hex_ca.hex_19.Def_AxiomaticProportionality_FullNotions

import Theorems.hex_0e.hex_2f.Thm_AxiomaticProportionality_lemma_9_witness_based_axioms
import Theorems.hex_ec.hex_18.Thm_AxiomaticProportionality_proposition_1_party_list_coincide
import Theorems.hex_d9.hex_63.Thm_AxiomaticProportionality_proposition_36_sub_core_equivalent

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

private theorem unchanged_witness {f : ProportionalityNotion} {w : WitnessFn}
    (h : IsWitnessFunction f w) (I : Instance) (W : Finset ℕ) (hw : I.IsCommittee W)
    (N : Finset (Fin I.n)) (hn : N ∈ w I W)
    (A' : Fin I.n → Finset ℕ) (hA : ∀ i, A' i ⊆ I.C)
    (he : ∀ i ∈ N, A' i = I.A i) : W ∉ f (I.withProfile A' hA) := by
  let J := I.withProfile A' hA
  have hem : I.LocallyEmbeds J N W N W := by
    refine ⟨rfl,hw,hw,id,id,Set.bijOn_id _,Set.injOn_id _,?_,by simp,?_⟩
    · intro a ha
      rcases Finset.mem_union.mp ha with ha|ha
      · exact Finset.mem_union_left _ ha
      obtain ⟨i,hi,hm⟩ := Finset.mem_biUnion.mp ha
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,hi,show a ∈ A' i by rwa [he i hi]⟩)
    · intro i hi a _
      change a ∈ I.A i ↔ a ∈ A' i
      rw [he i hi]
  have hh := h.2.2 I J W W N N rfl hn hem
  intro ha
  rw [(h.2.1 J W hw).mp ha] at hh
  exact hh

private theorem separate (I : Instance) (W : Finset ℕ)
    (hw : I.IsCommittee W) (hn : I.n = 2) (hk : I.k ≤ 3)
    (hrep : ∀ i, I.A i = ∅ ∨ 1 ≤ (I.A i ∩ W).card)
    (hd : ∀ i j, i ≠ j → Disjoint (I.A i) (I.A j)) : W ∈ Core I := by
  refine ⟨hw,?_⟩
  rintro ⟨N,T,⟨i,hi⟩,_,ha,hb⟩
  have htwo (j) (hj : j ∈ N) : 2 ≤ (I.A j ∩ T).card := by
    have h := hb j hj
    rcases hrep j with he|he
    · simp [he] at h
    · omega
  have hc : N.card ≤ 2 := (Finset.card_le_univ N).trans ((Fintype.card_fin _).trans hn).le
  have hcap : T.card * 2 ≤ 3 * N.card :=
    (congrArg (T.card * ·) hn.symm).le.trans (ha.trans (Nat.mul_le_mul_right N.card hk))
  have ht : 2 ≤ T.card := le_trans (htwo i hi) (Finset.card_le_card Finset.inter_subset_right)
  have hs : ¬ N ⊆ {i} := by
    intro he
    have heq := Finset.card_le_card he
    rw [Finset.card_singleton] at heq
    omega
  obtain ⟨j,hj,hne⟩ := Finset.not_subset.mp hs
  have hd' : Disjoint (I.A j ∩ T) (I.A i ∩ T) :=
    (hd j i (by simpa using hne)).mono Finset.inter_subset_left Finset.inter_subset_left
  have hu : (I.A j ∩ T ∪ I.A i ∩ T).card ≤ T.card := Finset.card_le_card
    (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)
  rw [Finset.card_union_of_disjoint hd'] at hu
  have hj2 := htwo j hj
  have hi2 := htwo i hi
  omega

private theorem two_necessary (f : ProportionalityNotion) (hcore : Refines Core f)
    (w : WitnessFn) (h : IsWitnessFunction f w)
    (I : Instance) (W : Finset ℕ) (hw : I.IsCommittee W)
    (hn : I.n = 2) (hk : I.k ≤ 3) (hr : ∀ i, 1 ≤ (I.A i ∩ W).card)
    (N : Finset (Fin I.n)) (hN : N ∈ w I W) : N = Finset.univ := by
  classical
  by_contra hne
  have hle : N.card ≤ 1 := by
    have hu : N.card < (Finset.univ : Finset (Fin I.n)).card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _,hne⟩)
    have hu' : N.card < 2 := lt_of_lt_of_eq hu ((Finset.card_univ.trans (Fintype.card_fin _)).trans hn)
    omega
  let A' := fun i : Fin I.n => if i ∈ N then I.A i else ∅
  let hA : ∀ i, A' i ⊆ I.C := fun i => by by_cases hi : i ∈ N <;> simp [A',hi,I.A_subset]
  apply unchanged_witness h I W hw N hN A' hA (fun i hi => by simp [A',hi])
  apply hcore
  apply separate (I.withProfile A' hA) W hw hn hk
  · change ∀ i : Fin I.n, A' i = ∅ ∨ 1 ≤ (A' i ∩ W).card
    intro i
    by_cases hi : i ∈ N
    · exact Or.inr (by simpa [A',hi] using hr i)
    · exact Or.inl (by simp [A',hi])
  · change ∀ i j : Fin I.n, i ≠ j → Disjoint (A' i) (A' j)
    intro i j hij
    by_cases hi : i ∈ N
    · have hj : j ∉ N := fun hj => hij (Finset.card_le_one.mp hle i hi j hj)
      simp [A',hj]
    · simp [A',hi]

private theorem core_ref : Refines Core SubCore := by
  intro I W h
  refine ⟨h.1,?_⟩
  rintro ⟨l,hl,hk,N,T,hT,hn,ht,hb⟩
  exact h.2 ⟨N,T,large_nonempty I l hl hn,hT,
    le_trans (Nat.mul_le_mul_right _ ht) hn,fun i hi => Finset.card_lt_card (hb i hi)⟩

private theorem negatives :
    ¬IndependenceOfApprovalSwaps SubCore ∧ ¬∃ w : WitnessFn, CohesivenessBased SubCore w := by
  classical
  let I : Instance := ⟨2,by decide,{0,1,2,3,4},fun i => if i.val = 0 then {0,3} else {1,4},
    fun _ => by split <;> decide,3,by decide,by decide⟩
  let W : Finset ℕ := {0,1,2}
  let A' : Fin I.n → Finset ℕ := fun i => if i.val = 0 then {0,3} else {0,4}
  let hA : ∀ i, A' i ⊆ I.C := by decide
  let J := I.withProfile A' hA
  let D : Finset ℕ := {0,3,4}
  let T : Finset (Fin J.n) := Finset.univ
  have hW : I.IsCommittee W := ⟨by decide,by decide⟩
  have hv : W ∈ SubCore I := core_ref I (separate I W hW rfl le_rfl (by decide) (by decide))
  have hf : W ∉ SubCore J := by
    intro he
    exact he.2 ⟨3,by decide,by decide,T,D,by decide,by unfold Instance.IsLarge; decide,by decide,by decide⟩
  constructor
  · exact fun h => hf (h I W hv A' hA (by decide))
  · rintro ⟨w,hw⟩
    obtain ⟨N,hN⟩ := Set.nonempty_iff_ne_empty.mpr (mt (hw.1.2.1 J W hW).mpr hf)
    have hu := two_necessary SubCore core_ref w hw.1 J W hW rfl le_rfl (by decide) N hN
    obtain ⟨c,hc⟩ := hw.2 J W hW hf N hN
    subst N
    let x : Fin J.n := ⟨0,by decide⟩
    let y : Fin J.n := ⟨1,by decide⟩
    exact Finset.disjoint_left.mp (by decide : Disjoint (J.A x \ W) (J.A y \ W))
      (hc x (Finset.mem_univ _)) (hc y (Finset.mem_univ _))

private theorem improves (A W D : Finset ℕ) :
    A ∩ W ⊂ A ∩ D ↔ A ∩ W ⊆ D ∧ ∃ c ∈ A ∩ D, c ∉ W := by
  constructor
  · intro h
    obtain ⟨c,hc,hn⟩ := (Finset.ssubset_iff_of_subset h.1).mp h
    exact ⟨h.1.trans Finset.inter_subset_right,c,hc,
      fun hw => hn (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hc).1,hw⟩)⟩
  · rintro ⟨hs,c,hc,hn⟩
    exact ⟨fun _ h => Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp h).1,hs h⟩,
      fun h => hn (Finset.mem_inter.mp (h hc)).2⟩

private theorem svalid : IsWitnessFunction SubCore wSubCore := by
  classical
  refine ⟨?_,?_,?_⟩
  · rintro I W _ ⟨l,hl,_,D,_,hn,_⟩
    exact Finset.not_nonempty_empty (large_nonempty I l hl hn)
  · intro I W hw
    constructor
    · intro h
      apply Set.eq_empty_of_forall_notMem
      rintro N ⟨l,hl,hk,D,hD,hn,ht,hb⟩
      exact h.2 ⟨l,hl,hk,N,D,hD,hn,ht,hb⟩
    · intro he
      refine ⟨hw,?_⟩
      rintro ⟨l,hl,hk,N,D,hD,hn,ht,hb⟩
      have hh : N ∈ wSubCore I W := ⟨l,hl,hk,D,hD,hn,ht,hb⟩
      rw [he] at hh
      exact hh
  · rintro I J W U N T hsize ⟨l,hl,hlk,D,_,hn,ht,hb⟩ hem
    obtain ⟨hk,_,hU,φ,σ,hj,hi,hm,hw,he⟩ := hem
    have hct : N.card = T.card := by simpa using hj.ncard_eq
    let R := I.relevant W N
    let B := (D ∩ R).image σ
    have hs : W ⊆ R := Finset.subset_union_left
    have hsub : J.relevant U T ⊆ J.C := Finset.union_subset hU.1
      (Finset.biUnion_subset.mpr (fun i _ => J.A_subset i))
    refine ⟨l,hl,hk.symm ▸ hlk,B,?_,?_,?_,?_⟩
    · intro c hc
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hc
      exact hsub (hm (Finset.mem_inter.mp ha).2)
    · unfold Instance.IsLarge
      rwa [← hct,hsize,hk]
    · exact Finset.card_image_le.trans ((Finset.card_le_card Finset.inter_subset_left).trans ht)
    · intro j hj'
      obtain ⟨i,hin,rfl⟩ := hj.surjOn hj'
      obtain ⟨hs',c,hc,hc'⟩ := (improves _ _ _).mp (hb i hin)
      apply (improves _ _ _).mpr
      constructor
      · rw [← (selected_renaming φ σ hi hw he i hin).1]
        exact Finset.image_subset_image (Finset.subset_inter hs' (Finset.inter_subset_right.trans hs))
      · obtain ⟨ha,hd⟩ := Finset.mem_inter.mp hc
        have hr : c ∈ R := Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,hin,ha⟩)
        refine ⟨σ c,Finset.mem_inter.mpr ⟨(he i hin c hr).mp ha,
          Finset.mem_image_of_mem σ (Finset.mem_inter.mpr ⟨hd,hr⟩)⟩,?_⟩
        intro hu
        rw [← hw] at hu
        obtain ⟨a,ha',hx⟩ := Finset.mem_image.mp hu
        have e : a = c := hi (hs ha') hr hx
        exact hc' (e ▸ ha')

private theorem smono : Monotonicity SubCore := by
  intro I W hw A' hA hm
  refine ⟨hw.1,?_⟩
  rintro ⟨l,hl,hk,N,D,hD,hn,ht,hb⟩
  apply hw.2
  refine ⟨l,hl,hk,N,D,hD,hn,ht,?_⟩
  intro i hi
  obtain ⟨hs,c,hc,hc'⟩ := (improves (A' i) W D).mp (hb i hi)
  obtain ⟨ha,hd⟩ := Finset.mem_inter.mp hc
  refine (improves _ _ _).mpr ⟨(Finset.inter_subset_inter_right (hm i).1).trans hs,
    c,Finset.mem_inter.mpr ⟨?_,hd⟩,hc'⟩
  by_contra he
  exact hc' ((hm i).2 (Finset.mem_sdiff.mpr ⟨ha,he⟩))

private theorem srob : RobustnessToFullySatisfied SubCore := by
  intro I W hw A' hA hm
  refine ⟨hw.1,?_⟩
  rintro ⟨l,hl,hk,N,D,hD,hn,ht,hb⟩
  apply hw.2
  refine ⟨l,hl,hk,N,D,hD,hn,ht,?_⟩
  intro i hi
  have hv : A' i ∩ W ⊂ A' i ∩ D := hb i hi
  rcases hm i with he|he
  · rwa [he] at hv
  · obtain ⟨_,c,hc,hc'⟩ := (improves _ _ _).mp hv
    exact False.elim (hc' (Finset.mem_inter.mp (he (Finset.mem_inter.mp hc).1)).2)

private theorem sind : IndividualDiscontentment SubCore wSubCore := by
  refine ⟨svalid,?_⟩
  rintro I W _ N ⟨l,hl,hk,D,hD,hn,ht,hb⟩ j hj
  refine ⟨l,hl,hk,D,hD,hn,ht,?_⟩
  intro i hi
  simp only [Instance.copyBallot,Instance.withProfile]
  split
  · exact hb j hj
  · rename_i hni
    exact False.elim (hni hi)

private theorem smerge : MergeProofness SubCore wSubCore := by
  refine ⟨svalid,?_⟩
  rintro I W _ N ⟨l,hl,hk,D,hD,hn,ht,hb⟩ A' hA _ hm
  refine ⟨l,hl,hk,D,hD,hn,ht,?_⟩
  intro i hi
  obtain ⟨_,c,hc,hc'⟩ := (improves _ _ _).mp (hb i hi)
  apply (improves (A' i) W D).mpr
  refine ⟨?_,c,Finset.inter_subset_inter_right (hm i hi).1 hc,hc'⟩
  intro a ha
  obtain ⟨ha',hw⟩ := Finset.mem_inter.mp ha
  obtain ⟨j,hj,hj'⟩ := Finset.mem_biUnion.mp ((hm i hi).2 ha')
  exact ((improves _ _ _).mp (hb j hj)).1 (Finset.mem_inter.mpr ⟨hj',hw⟩)

theorem solution :
    WitnessBased SubCore ∧ IndependenceOfLosers SubCore ∧ Monotonicity SubCore ∧
      RobustnessToFullySatisfied SubCore ∧ LowerQuotaExtension SubCore ∧
      IndividualDiscontentment SubCore wSubCore ∧ MergeProofness SubCore wSubCore ∧
      ¬IndependenceOfApprovalSwaps SubCore ∧ ¬∃ w : WitnessFn, CohesivenessBased SubCore w := by
  classical
  have hi := (lemma_9_witness_based_axioms SubCore wSubCore svalid).1
  refine ⟨⟨wSubCore,svalid⟩,hi,smono,srob,?_,sind,smerge,negatives.1,negatives.2⟩
  intro I hp
  obtain ⟨h1,h2,h3,h4,h5⟩ := proposition_1_party_list_coincide I hp
  apply Set.Subset.antisymm
  · intro W hw
    rw [h1,h2]
    refine ⟨hw.1,?_⟩
    intro l hl hk c hc N hs hn
    have ht : ({c} : Finset ℕ) ⊆ I.C \ W := Finset.singleton_subset_iff.mpr hc
    have hq := (proposition_36_sub_core_equivalent I W hw.1).mp hw {c} ht l hl hk N
    have hu : N ⊆ Finset.univ.filter (fun i => (I.A i ∩ {c}).Nonempty) := by
      intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, c,
        Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp (hs hi)).2,Finset.mem_singleton_self _⟩⟩
    have hx := hq hu hn
    rw [Finset.card_singleton] at hx
    omega
  · exact (h1.trans (h2.trans (h3.trans (h4.trans h5)))).subset.trans (core_ref I)
