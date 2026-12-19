-- Prove2me | solution 1 for AxiomaticProportionality.proposition_30_jr_profile
-- status  : ACCEPTED   (prove)
-- author  : @Bo Chen
-- created : 2026-12-19T13:45:41.048702+00:00
-- url     : https://prove2.me/submissions/8c493af3-ecbe-4e6f-bbb3-aef55cad1411

import Definitions.hex_a8.hex_80.Def_AxiomaticProportionality_PartyList
import Definitions.hex_a6.hex_c0.Def_AxiomaticProportionality_Axioms
import Definitions.hex_a2.hex_d5.Def_AxiomaticProportionality_NaturalWitnesses

import Theorems.hex_0e.hex_2f.Thm_AxiomaticProportionality_lemma_9_witness_based_axioms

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

private theorem jr_char (I : Instance) (W : Finset ℕ) (N : Finset (Fin I.n)) :
    N ∈ wJR I W ↔ I.IsLarge 1 N ∧
      (∃ c, ∀ i ∈ N, c ∈ I.A i \ W) ∧ ∀ i ∈ N, I.A i ∩ W = ∅ := by
  constructor
  · rintro ⟨hl, hc, he⟩
    obtain ⟨c, hc⟩ := Finset.card_pos.mp hc
    refine ⟨hl, ⟨c, ?_⟩, he⟩
    intro i hi
    have ha := (Finset.mem_filter.mp hc).2 i hi
    refine Finset.mem_sdiff.mpr ⟨ha, fun hw => ?_⟩
    have h : c ∈ I.A i ∩ W := Finset.mem_inter.mpr ⟨ha, hw⟩
    rw [he i hi] at h
    exact Finset.notMem_empty _ h
  · rintro ⟨hl, ⟨c, hc⟩, he⟩
    obtain ⟨i, hi⟩ := large_nonempty I 1 le_rfl hl
    refine ⟨hl, Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩, he⟩
    · exact I.A_subset i (Finset.mem_sdiff.mp (hc i hi)).1
    · exact fun j hj => (Finset.mem_sdiff.mp (hc j hj)).1

private theorem jr_witness : IsWitnessFunction JR wJR := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro I W _ h
    exact Finset.not_nonempty_empty (large_nonempty I 1 le_rfl h.1)
  · intro I W hW
    constructor
    · intro h
      apply Set.eq_empty_of_forall_notMem
      rintro S ⟨hl,hc,he⟩
      obtain ⟨i,hi,hw⟩ := h.2 S hl hc
      exact hw.ne_empty (he i hi)
    · intro he
      refine ⟨hW, ?_⟩
      intro S hl hc
      by_contra! hn
      have hs : S ∈ wJR I W := ⟨hl,hc,fun i hi => hn i hi⟩
      rw [he] at hs
      exact hs
  · intro I J W U N T hsize hn hm
    obtain ⟨hk, _, _, φ, σ, hj, hi, _, hw, he⟩ := hm
    obtain ⟨hl, ⟨c, hc⟩, hz⟩ := (jr_char I W N).mp hn
    have hct : N.card = T.card := by simpa using hj.ncard_eq
    have he' (i) (hin : i ∈ N) : J.A (φ i) ∩ U = ∅ := by
      rw [← (selected_renaming φ σ hi hw he i hin).1, hz i hin, Finset.image_empty]
    apply (jr_char J U T).mpr
    refine ⟨?_, ⟨σ c, ?_⟩, ?_⟩
    · unfold Instance.IsLarge
      rw [← hct, hsize, hk]
      exact hl
    · intro j hj'
      obtain ⟨i, hin, rfl⟩ := hj.surjOn hj'
      have ha := (Finset.mem_sdiff.mp (hc i hin)).1
      have hr : c ∈ I.relevant W N := Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,hin,ha⟩)
      have hm := (he i hin c hr).mp ha
      refine Finset.mem_sdiff.mpr ⟨hm, fun hu => ?_⟩
      have hx : σ c ∈ J.A (φ i) ∩ U := Finset.mem_inter.mpr ⟨hm,hu⟩
      rw [he' i hin] at hx
      exact Finset.notMem_empty _ hx
    · intro j hj'
      obtain ⟨i,hin,rfl⟩ := hj.surjOn hj'
      exact he' i hin

private theorem jr_transfer (I : Instance) (W : Finset ℕ) (hW : W ∈ JR I)
    (A' : Fin I.n → Finset ℕ) (hA : ∀ i, A' i ⊆ I.C)
    (hout : ∀ i, A' i \ W ⊆ I.A i \ W)
    (hzero : ∀ i, A' i ∩ W = ∅ → I.A i ∩ W = ∅) :
    W ∈ JR (I.withProfile A' hA) := by
  let J := I.withProfile A' hA
  apply (jr_witness.2.1 J W hW.1).mpr
  apply Set.eq_empty_of_forall_notMem
  intro N hn
  obtain ⟨hl, ⟨c, hc⟩, hz⟩ := (jr_char J W N).mp hn
  have h : N ∈ wJR I W := (jr_char I W N).mpr
    ⟨hl, ⟨c, fun i hi => hout i (hc i hi)⟩, fun i hi => hzero i (hz i hi)⟩
  rw [(jr_witness.2.1 I W hW.1).mp hW] at h
  exact h

theorem solution :
    WitnessBased JR ∧ IndependenceOfLosers JR ∧ Monotonicity JR ∧ RobustnessToFullySatisfied JR ∧
      IndependenceOfApprovalSwaps JR ∧ CohesivenessBased JR wJR ∧ IndividualDiscontentment JR wJR ∧
      MergeProofness JR wJR ∧ ¬LowerQuota JR := by
  classical
  have hc : CohesivenessBased JR wJR :=
    ⟨jr_witness, fun I W _ _ N hn => ((jr_char I W N).mp hn).2.1⟩
  have h := lemma_9_witness_based_axioms JR wJR jr_witness
  refine ⟨⟨wJR, jr_witness⟩, h.1, ?_, h.2 hc, ?_, hc, ⟨jr_witness, ?_⟩, ⟨jr_witness, ?_⟩, ?_⟩
  · intro I W hw A' hA hm
    apply jr_transfer I W hw A' hA
    · intro i c hc
      obtain ⟨ha, hn⟩ := Finset.mem_sdiff.mp hc
      exact Finset.mem_sdiff.mpr ⟨Classical.byContradiction fun he => hn ((hm i).2 (Finset.mem_sdiff.mpr ⟨ha,he⟩)), hn⟩
    · intro i he
      apply Finset.eq_empty_of_forall_notMem
      intro j hj
      have hx : j ∈ A' i ∩ W := Finset.inter_subset_inter (hm i).1 (Finset.Subset.refl W) hj
      rw [he] at hx
      exact Finset.notMem_empty _ hx
  · intro I W hw A' hA hm
    exact jr_transfer I W hw A' hA (fun i => (hm i).1.subset) (fun i he =>
      Finset.card_eq_zero.mp (by rw [← (hm i).2, he, Finset.card_empty]))
  · intro I W _ N hn j hj
    obtain ⟨hl, ⟨c, hu⟩, hz⟩ := (jr_char I W N).mp hn
    apply (jr_char _ _ _).mpr
    refine ⟨hl, ⟨c, ?_⟩, ?_⟩
    · intro i hi
      simp only [Instance.copyBallot, Instance.withProfile]
      split
      · exact hu j hj
      · rename_i hh
        exact False.elim (hh hi)
    · intro i hi
      simp only [Instance.copyBallot, Instance.withProfile]
      split
      · exact hz j hj
      · rename_i hh
        exact False.elim (hh hi)
  · intro I W _ N hn A' hA _ hm
    obtain ⟨hl, ⟨c, hu⟩, hz⟩ := (jr_char I W N).mp hn
    apply (jr_char _ _ _).mpr
    refine ⟨hl, ⟨c, ?_⟩, ?_⟩
    · intro i hi
      obtain ⟨ha,hw⟩ := Finset.mem_sdiff.mp (hu i hi)
      exact Finset.mem_sdiff.mpr ⟨(hm i hi).1 ha, hw⟩
    · intro i hi
      apply Finset.eq_empty_of_forall_notMem
      intro a ha
      obtain ⟨hA, hw⟩ := Finset.mem_inter.mp ha
      obtain ⟨j, hj, hj'⟩ := Finset.mem_biUnion.mp ((hm i hi).2 hA)
      have hx : a ∈ I.A j ∩ W := Finset.mem_inter.mpr ⟨hj', hw⟩
      rw [hz j hj] at hx
      exact Finset.notMem_empty _ hx
  · intro hq
    let I : Instance := ⟨1, by decide, {0,1,2}, fun _ => {0,1}, fun _ => by decide, 2, by decide, by decide⟩
    have hp : I.IsPartyList := by
      refine ⟨{{0,1},{2}}, ?_, ?_, by decide, ?_⟩
      · simp
      · intro a ha b hb hab
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> first | contradiction | decide
      · intro i
        change ({0,1} : Finset ℕ) ∈ {{0,1},{2}}
        simp
    have hh : ({0,2} : Finset ℕ) ∈ JR I := by
      refine ⟨⟨by decide, by decide⟩, ?_⟩
      intro N hl _
      obtain ⟨i, hi⟩ := large_nonempty I 1 le_rfl hl
      exact ⟨i, hi, 0, by change 0 ∈ ({0,1} : Finset ℕ) ∩ {0,2}; decide⟩
    have hx := (hq I hp hh).2 ⟨0,by decide⟩
    norm_num [I, Instance.partyVoters] at hx
