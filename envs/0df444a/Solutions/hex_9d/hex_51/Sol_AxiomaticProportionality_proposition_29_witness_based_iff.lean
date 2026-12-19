-- Prove2me | solution 1 for AxiomaticProportionality.proposition_29_witness_based_iff
-- status  : ACCEPTED   (prove)
-- author  : @Bo Chen
-- created : 2026-12-19T14:22:20.356669+00:00
-- url     : https://prove2.me/submissions/e0b4b5d3-d658-4542-a616-8c1978aeb92f

import Definitions.hex_a6.hex_c0.Def_AxiomaticProportionality_Axioms
import Definitions.hex_e6.hex_ed.Def_AxiomaticProportionality_Witness

import Theorems.hex_0e.hex_2f.Thm_AxiomaticProportionality_lemma_9_witness_based_axioms

open AxiomaticProportionality

private theorem instance_eq {I J : Instance} (hn : I.n = J.n) (hk : I.k = J.k) (hc : I.C = J.C)
    (ha : ∀ i, I.A i = J.A (Fin.cast hn i)) : I = J := by
  cases I with
  | mk n hp C A hA k hk' hkC =>
    cases J with
    | mk m hm D B hB l hl hlD =>
      change n = m at hn
      change k = l at hk
      change C = D at hc
      subst m l D
      have he : A = B := funext ha
      subst B
      rfl

private theorem shrink (P : Instance → Prop) (W S : Finset ℕ) (hs : W ⊆ S)
    (step : ∀ J : Instance, J.IsCommittee W → S ⊆ J.C → ∀ c ∈ J.C \ S,
      ∀ hk : J.k ≤ (J.C.erase c).card, P J → P (J.restrict (J.C.erase c) hk))
    (I : Instance) (hw : I.IsCommittee W) (hS : S ⊆ I.C) (hk : I.k ≤ S.card)
    (h : P I) : P (I.restrict S hk) := by
  classical
  by_cases he : I.C ⊆ S
  · have h0 : I.restrict S hk = I := by
      apply @instance_eq (I.restrict S hk) I rfl rfl (Finset.Subset.antisymm hS he)
      intro i
      exact Finset.inter_eq_left.mpr ((I.A_subset i).trans he)
    rwa [h0]
  obtain ⟨c,hc,hn⟩ := Finset.not_subset.mp he
  have hsub : S ⊆ I.C.erase c := fun a ha =>
    Finset.mem_erase.mpr ⟨fun e => hn (e ▸ ha),hS ha⟩
  let hl := hk.trans (Finset.card_le_card hsub)
  let J := I.restrict (I.C.erase c) hl
  have hJ : J.IsCommittee W := ⟨hs.trans hsub,hw.2⟩
  have hp : P J := step I hw hS c (Finset.mem_sdiff.mpr ⟨hc,hn⟩) hl h
  have h0 : J.restrict S hk = I.restrict S hk := by
    apply @instance_eq (J.restrict S hk) (I.restrict S hk) rfl rfl rfl
    intro i
    change (I.A i ∩ I.C.erase c) ∩ S = I.A i ∩ S
    rw [Finset.inter_assoc, Finset.inter_eq_right.mpr hsub]
  rw [← h0]
  exact shrink P W S hs step J hJ hsub hk hp
termination_by I.C.card
decreasing_by exact Finset.card_erase_lt_of_mem hc

private theorem iso (f : ProportionalityNotion) (ha : Anonymity f) (hc : Neutrality f)
    (I J : Instance) (W : Finset ℕ) (hw : I.IsCommittee W) (hn : J.n = I.n) (hk : J.k = I.k)
    (e : Fin I.n ≃ Fin J.n) (σ : ℕ → ℕ) (hi : Set.InjOn σ (I.C : Set ℕ))
    (hC : I.C.image σ = J.C) (hA : ∀ i, (I.A i).image σ = J.A (e i)) :
    W ∈ f I ↔ W.image σ ∈ f J := by
  classical
  let K := I.rename σ hi
  let π : Equiv.Perm (Fin I.n) := e.trans (finCongr hn)
  have hK : K.IsCommittee (W.image σ) :=
    ⟨Finset.image_subset_image hw.1,(Finset.card_image_of_injOn (hi.mono hw.1)).trans hw.2⟩
  have he : K.permute π = J := by
    apply @instance_eq (K.permute π) J hn.symm hk.symm hC
    change ∀ i : Fin I.n, (I.A (π.symm i)).image σ = J.A (Fin.cast hn.symm i)
    intro i
    obtain ⟨j,rfl⟩ := π.surjective i
    rw [π.symm_apply_apply,hA j]
    congr 1
  exact (hc I σ hi W hw).trans (by simpa only [he] using ha K π _ hK)

private theorem forward_bad {f : ProportionalityNotion} {w : WitnessFn}
    (h : IsWitnessFunction f w) (I J : Instance) (W U : Finset ℕ)
    (hw : I.IsCommittee W) (hu : J.IsCommittee U) (hn : J.n = I.n)
    (hem : ∀ N, ∃ T, I.LocallyEmbeds J N W T U) (hb : W ∉ f I) : U ∉ f J := by
  obtain ⟨N,hN⟩ := Set.nonempty_iff_ne_empty.mpr (mt (h.2.1 I W hw).mpr hb)
  obtain ⟨T,hT⟩ := hem N
  have hh := h.2.2 I J W U N T hn hN hT
  intro ha
  rw [(h.2.1 J U hu).mp ha] at hh
  exact hh

private theorem vmove {f : ProportionalityNotion} {w : WitnessFn}
    (h : IsWitnessFunction f w) (I : Instance) (π : Equiv.Perm (Fin I.n))
    (W : Finset ℕ) (hw : I.IsCommittee W) : W ∉ f I → W ∉ f (I.permute π) := by
  classical
  apply forward_bad h I (I.permute π) W W hw hw rfl
  intro N
  refine ⟨N.image π,rfl,hw,hw,π,id,?_,Set.injOn_id _,?_,by simp,?_⟩
  · change Set.BijOn π (N : Set (Fin I.n)) ((N.image π) : Set (Fin I.n))
    rw [Finset.coe_image]
    exact π.bijOn_image
  · intro c hc
    rcases Finset.mem_union.mp hc with ha|ha
    · exact Finset.mem_union_left _ ha
    obtain ⟨i,hi,ha'⟩ := Finset.mem_biUnion.mp ha
    refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨π i,Finset.mem_image_of_mem π hi,?_⟩)
    change c ∈ I.A (π.symm (π i))
    rwa [π.symm_apply_apply]
  · intro i hi c _
    change c ∈ I.A i ↔ c ∈ I.A (π.symm (π i))
    rw [π.symm_apply_apply]

private theorem cmove {f : ProportionalityNotion} {w : WitnessFn}
    (h : IsWitnessFunction f w) (I : Instance) (σ : ℕ → ℕ)
    (hi : Set.InjOn σ (I.C : Set ℕ)) (W : Finset ℕ) (hw : I.IsCommittee W) :
    W ∉ f I → W.image σ ∉ f (I.rename σ hi) := by
  classical
  let J := I.rename σ hi
  have hu : J.IsCommittee (W.image σ) :=
    ⟨Finset.image_subset_image hw.1,(Finset.card_image_of_injOn (hi.mono hw.1)).trans hw.2⟩
  apply forward_bad h I J W _ hw hu rfl
  intro N
  have hr : I.relevant W N ⊆ I.C := Finset.union_subset hw.1
    (Finset.biUnion_subset.mpr (fun i _ => I.A_subset i))
  refine ⟨N,rfl,hw,hu,id,σ,Set.bijOn_id _,hi.mono hr,?_,rfl,?_⟩
  · intro c hc
    rcases Finset.mem_union.mp hc with ha|ha
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha)
    obtain ⟨i,hin,ha'⟩ := Finset.mem_biUnion.mp ha
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,hin,Finset.mem_image_of_mem σ ha'⟩)
  · intro i _ c hc
    refine ⟨fun h => Finset.mem_image_of_mem σ h, ?_⟩
    intro ht
    obtain ⟨a,ha,he⟩ := Finset.mem_image.mp ht
    exact (hi (I.A_subset i ha) (hr hc) he : a = c) ▸ ha

private theorem wb_necessity (f : ProportionalityNotion) (w : WitnessFn)
    (h : IsWitnessFunction f w) :
    Anonymity f ∧ Neutrality f ∧ IndependenceOfUnapprovedCandidates f ∧ IndependenceOfLosers f := by
  classical
  refine ⟨?_,?_,?_,(lemma_9_witness_based_axioms f w h).1⟩
  · intro I π W hw
    apply not_iff_not.mp
    refine ⟨vmove h I π W hw,?_⟩
    intro hn
    have hh := vmove h (I.permute π) π.symm W hw hn
    have he : (I.permute π).permute π.symm = I := by
      apply @instance_eq ((I.permute π).permute π.symm) I rfl rfl rfl
      change ∀ i : Fin I.n, I.A (π.symm (π i)) = I.A i
      intro i
      rw [π.symm_apply_apply]
    rwa [he] at hh
  · intro I σ hi W hw
    apply not_iff_not.mp
    refine ⟨cmove h I σ hi W hw,?_⟩
    let τ := Function.invFunOn σ (I.C : Set ℕ)
    have hl : Set.LeftInvOn τ σ (I.C : Set ℕ) := hi.leftInvOn_invFunOn
    let J := I.rename σ hi
    have hj : Set.InjOn τ (J.C : Set ℕ) := by
      intro a ha b hb he
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hb
      rw [hl hx,hl hy] at he
      rw [he]
    have he (S : Finset ℕ) (hs : S ⊆ I.C) : (S.image σ).image τ = S := by
      rw [Finset.image_image]
      exact Finset.image_congr (g := id) (fun _ hx => hl (hs hx)) |>.trans Finset.image_id
    have hu : J.IsCommittee (W.image σ) :=
      ⟨Finset.image_subset_image hw.1,(Finset.card_image_of_injOn (hi.mono hw.1)).trans hw.2⟩
    have hx : J.rename τ hj = I := by
      have ha : (fun i : Fin I.n => ((I.A i).image σ).image τ) = I.A :=
        funext fun i => he (I.A i) (I.A_subset i)
      simp only [J,Instance.rename,he I.C (Finset.Subset.refl _),ha]
    intro hn
    have hh := cmove h J τ hj _ hu hn
    rwa [hx,he W hw.1] at hh
  · intro I W hw c hc hzero hk
    let J := I.restrict (I.C.erase c) hk
    have hu : J.IsCommittee W := by
      refine ⟨?_,hw.2⟩
      exact fun a ha => Finset.mem_erase.mpr ⟨fun he => (Finset.mem_sdiff.mp hc).2 (he ▸ ha),hw.1 ha⟩
    have he (i : Fin I.n) : J.A i = I.A i := by
      apply Finset.inter_eq_left.mpr
      intro a ha
      exact Finset.mem_erase.mpr ⟨fun e => hzero i (e ▸ ha),I.A_subset i ha⟩
    apply forward_bad h I J W W hw hu rfl
    intro N
    refine ⟨N,rfl,hw,hu,id,id,Set.bijOn_id _,Set.injOn_id _,?_,by simp,?_⟩
    · intro a ha
      rcases Finset.mem_union.mp ha with ha|ha
      · exact Finset.mem_union_left _ ha
      obtain ⟨i,hi,ha⟩ := Finset.mem_biUnion.mp ha
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,hi,show a ∈ J.A i by rwa [he i]⟩)
    · intro i hi a _
      change a ∈ I.A i ↔ a ∈ J.A i
      rw [he i]

private theorem wb_sufficiency (f : ProportionalityNotion) (ha : Anonymity f) (hc : Neutrality f)
    (hu : IndependenceOfUnapprovedCandidates f) (hl : IndependenceOfLosers f) : WitnessBased f := by
  classical
  let w : WitnessFn := fun I W => {N | N = Finset.univ ∧ W ∉ f I}
  refine ⟨w,?_,?_,?_⟩
  · intro I W _ hx
    have he : (∅ : Finset (Fin I.n)) = Finset.univ := hx.1
    have hi : (⟨0,I.n_pos⟩ : Fin I.n) ∈ (∅ : Finset (Fin I.n)) := he.symm ▸ Finset.mem_univ _
    exact Finset.notMem_empty _ hi
  · intro I W _
    constructor
    · intro h
      exact Set.eq_empty_of_forall_notMem (fun N hn => hn.2 h)
    · intro he
      by_contra hn
      have hh : Finset.univ ∈ w I W := ⟨rfl,hn⟩
      rw [he] at hh
      exact hh
  · rintro I J W U N T hn ⟨rfl,hbad⟩ hem
    obtain ⟨hk,hw,hU,φ,σ,hj,hi,hm,himg,he⟩ := hem
    have hT : T = Finset.univ := by
      apply Finset.eq_univ_of_card
      have hct : (Finset.univ : Finset (Fin I.n)).card = T.card := by simpa using hj.ncard_eq
      rw [← hct,Finset.card_univ,Fintype.card_fin,Fintype.card_fin,hn]
    subst T
    refine ⟨rfl,?_⟩
    have hb : Function.Bijective φ := by
      constructor
      · exact fun _ _ h => hj.injOn (Finset.mem_univ _) (Finset.mem_univ _) h
      · intro y
        obtain ⟨x,_,hx⟩ := hj.surjOn (show y ∈ (Finset.univ : Finset (Fin J.n)) from Finset.mem_univ _)
        exact ⟨x,hx⟩
    let e := Equiv.ofBijective φ hb
    let R := I.relevant W Finset.univ
    let D := R.image σ
    have hs : W ⊆ R := Finset.subset_union_left
    have hR : R ⊆ I.C := Finset.union_subset hw.1 (Finset.biUnion_subset.mpr fun i _ => I.A_subset i)
    have haR (i : Fin I.n) : I.A i ⊆ R :=
      fun _ h => Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,h⟩)
    have ht : U ⊆ D := himg ▸ Finset.image_subset_image (f := σ) hs
    have hD : D ⊆ J.C := by
      have hr : J.relevant U Finset.univ ⊆ J.C :=
        Finset.union_subset hU.1 (Finset.biUnion_subset.mpr fun i _ => J.A_subset i)
      intro c h
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
      exact hr (hm ha)
    let hkr := hw.2.ge.trans (Finset.card_le_card hs)
    let hkd := hU.2.ge.trans (Finset.card_le_card ht)
    let L := I.restrict R hkr
    let M := J.restrict D hkd
    have hbadL : W ∉ f L := by
      let P := fun K : Instance => W ∉ f K ∧ ∀ i, K.A i ⊆ R
      have step : ∀ K : Instance, K.IsCommittee W → R ⊆ K.C → ∀ c ∈ K.C \ R,
          ∀ h : K.k ≤ (K.C.erase c).card, P K → P (K.restrict (K.C.erase c) h) := by
        rintro K hkw _ c h hc' ⟨hb,hs'⟩
        obtain ⟨h1,h2⟩ := Finset.mem_sdiff.mp h
        exact ⟨hu K W hkw c (Finset.mem_sdiff.mpr ⟨h1,fun hc => h2 (hs hc)⟩)
          (fun i hi => h2 (hs' i hi)) hc' hb, fun i => Finset.inter_subset_left.trans (hs' i)⟩
      exact (shrink P W R hs step I hw hR hkr ⟨hbad,haR⟩).1
    intro hgood
    have hgoodM : U ∈ f M := by
      apply shrink (fun K => U ∈ f K) U D ht _ J hU hD hkd hgood
      intro K _ _ c h hk' hg
      obtain ⟨h1,h2⟩ := Finset.mem_sdiff.mp h
      exact hl K U hg c (Finset.mem_sdiff.mpr ⟨h1,fun h => h2 (ht h)⟩) hk'
    have hA : ∀ i : Fin I.n, (L.A i).image σ = M.A (e i) := by
      intro i
      change (I.A i ∩ R).image σ = J.A (φ i) ∩ D
      rw [Finset.inter_eq_left.mpr (haR i)]
      ext c
      constructor
      · intro hh
        obtain ⟨a,ha',rfl⟩ := Finset.mem_image.mp hh
        exact Finset.mem_inter.mpr ⟨(he i (Finset.mem_univ _) a (haR i ha')).mp ha',
          Finset.mem_image_of_mem σ (haR i ha')⟩
      · intro hh
        obtain ⟨hc',hx⟩ := Finset.mem_inter.mp hh
        obtain ⟨a,ha',rfl⟩ := Finset.mem_image.mp hx
        exact Finset.mem_image_of_mem σ ((he i (Finset.mem_univ _) a ha').mpr hc')
    have heq := iso f ha hc L M W ⟨hs,hw.2⟩ hn hk e σ hi rfl hA
    rw [himg] at heq
    exact hbadL (heq.mpr hgoodM)

theorem solution (f : ProportionalityNotion) :
    WitnessBased f ↔
      Anonymity f ∧ Neutrality f ∧ IndependenceOfUnapprovedCandidates f ∧ IndependenceOfLosers f := by
  constructor
  · rintro ⟨w,h⟩
    exact wb_necessity f w h
  · rintro ⟨ha,hc,hu,hl⟩
    exact wb_sufficiency f ha hc hu hl
