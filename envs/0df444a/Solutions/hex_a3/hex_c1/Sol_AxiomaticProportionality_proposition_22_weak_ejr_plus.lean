-- Prove2me | solution 1 for AxiomaticProportionality.proposition_22_weak_ejr_plus
-- status  : ACCEPTED   (prove)
-- author  : @Bo Chen
-- created : 2026-12-19T13:53:14.725171+00:00
-- url     : https://prove2.me/submissions/4c7c3c0a-24de-4043-936d-392af73a7943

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

private theorem incl (I : Instance) : EJRPlus I ⊆ WeakEJRPlus I := by
  intro W hw
  refine ⟨hw.1, ?_⟩
  rintro ⟨c,hc,l,hl,hk,hn,hb⟩
  obtain ⟨i,hi,hh⟩ := hw.2 l hl hk c hc _ (Finset.Subset.refl _) hn
  exact (hb i hi).not_ge hh

theorem solution :
    Monotonicity WeakEJRPlus ∧ IndependenceOfLosers WeakEJRPlus ∧
      IndependenceOfApprovalSwaps WeakEJRPlus ∧ LowerQuota WeakEJRPlus ∧
      ¬RobustnessToFullySatisfied WeakEJRPlus ∧ ∃ I : Instance, EJRPlus I ⊂ WeakEJRPlus I := by
  classical
  let I : Instance := ⟨2, by decide, {0,1,2}, fun i => if i.val = 0 then {2} else {0,1,2},
    fun i => by split <;> decide, 2, by decide, by decide⟩
  let W : Finset ℕ := {0,1}
  let x : Fin I.n := ⟨0, by decide⟩
  let y : Fin I.n := ⟨1, by decide⟩
  have hw : W ∈ WeakEJRPlus I := by
    refine ⟨⟨by decide, by decide⟩, ?_⟩
    rintro ⟨c,hc,l,hl,hk,hn,hbad⟩
    have heq : c = 2 := by
      simp [I, W] at hc
      omega
    subst c
    have h := hbad y (by decide)
    exact h.not_ge (hk.trans (by decide))
  have hx : W ∉ EJRPlus I := by
    intro h
    have hh := h.2 1 le_rfl (by decide) 2 (by decide) {x} (by unfold Instance.supporters; decide)
      (by unfold Instance.IsLarge; decide)
    obtain ⟨i, hi, hc⟩ := hh
    rw [Finset.mem_singleton] at hi
    subst i
    exact (by decide : (I.A x ∩ W).card < 1).not_ge hc
  have hn : ¬RobustnessToFullySatisfied WeakEJRPlus := by
    intro h
    let A' : Fin I.n → Finset ℕ := fun i => if i.val = 0 then {2} else W
    let hs : ∀ i, A' i ⊆ I.C := by decide
    have hh : ∀ i, A' i = I.A i ∨ A' i ⊆ I.A i ∩ W := by decide
    have ha := (h I W hw A' hs hh).2
    let J := I.withProfile A' hs
    apply ha
    refine ⟨2, by decide, 1, le_rfl, by decide, ?_, ?_⟩
    · unfold Instance.IsLarge; decide
    · change ∀ i ∈ J.supporters 2, (J.A i ∩ W).card < 1
      decide
  refine ⟨?_, ?_, ?_, ?_, hn, I, incl I, fun h => hx (h hw)⟩
  · intro I W hw A' hA hm
    let J := I.withProfile A' hA
    refine ⟨hw.1, ?_⟩
    rintro ⟨c,hc,l,hl,hk,hn,hbad⟩
    obtain ⟨hc', hcw⟩ := Finset.mem_sdiff.mp hc
    have hC : c ∈ I.C := hc'
    have heq : J.supporters c = I.supporters c := by
      ext i
      erw [in_support J, in_support I]
      change c ∈ A' i ↔ c ∈ I.A i
      exact ⟨fun h => Classical.byContradiction fun hne =>
        hcw ((hm i).2 (Finset.mem_sdiff.mpr ⟨h,hne⟩)), fun h => (hm i).1 h⟩
    have hsub (i : Fin I.n) : I.A i ∩ W ⊆ J.A i ∩ W := Finset.inter_subset_inter_right (hm i).1
    change J.IsLarge l (J.supporters c) at hn
    apply hw.2
    refine ⟨c, Finset.mem_sdiff.mpr ⟨hC,hcw⟩, l, hl, hk, ?_, ?_⟩
    · rw [← heq]
      exact hn
    · intro i hi
      rw [← heq] at hi
      exact (Finset.card_le_card (hsub i)).trans_lt (hbad i hi)
  · intro I W hw a ha hk'
    let J := I.restrict (I.C.erase a) hk'
    have hj : J.IsCommittee W := by
      refine ⟨?_, hw.1.2⟩
      intro b hb
      exact Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp ha).2 (h ▸ hb), hw.1.1 hb⟩
    refine ⟨hj, ?_⟩
    rintro ⟨c,hc,l,hl,hk,hn,hbad⟩
    obtain ⟨hc', hcw⟩ := Finset.mem_sdiff.mp hc
    have hC : c ∈ I.C := (Finset.mem_erase.mp hc').2
    have heq : J.supporters c = I.supporters c := by
      ext i
      erw [in_support J, in_support I]
      exact ⟨fun h => (Finset.mem_inter.mp h).1, fun h => Finset.mem_inter.mpr ⟨h,hc'⟩⟩
    have hsub (i : Fin I.n) : I.A i ∩ W ⊆ J.A i ∩ W := by
      intro b hb
      obtain ⟨ha', hb'⟩ := Finset.mem_inter.mp hb
      exact Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨ha', hj.1 hb'⟩, hb'⟩
    change J.IsLarge l (J.supporters c) at hn
    apply hw.2
    refine ⟨c, Finset.mem_sdiff.mpr ⟨hC,hcw⟩, l, hl, hk, ?_, ?_⟩
    · rw [← heq]
      exact hn
    · intro i hi
      rw [← heq] at hi
      exact (Finset.card_le_card (hsub i)).trans_lt (hbad i hi)
  · intro I W hw A' hA hm
    let J := I.withProfile A' hA
    refine ⟨hw.1, ?_⟩
    rintro ⟨c,hc,l,hl,hk,hn,hbad⟩
    obtain ⟨hc', hcw⟩ := Finset.mem_sdiff.mp hc
    have hC : c ∈ I.C := hc'
    have heq : J.supporters c = I.supporters c := by
      ext i
      erw [in_support J, in_support I]
      change c ∈ A' i ↔ c ∈ I.A i
      have h := Finset.ext_iff.mp (hm i).1 c
      simpa [hcw] using h
    change J.IsLarge l (J.supporters c) at hn
    apply hw.2
    refine ⟨c, Finset.mem_sdiff.mpr ⟨hC,hcw⟩, l, hl, hk, ?_, ?_⟩
    · rw [← heq]
      exact hn
    · intro i hi
      rw [← heq] at hi
      rw [← (hm i).2]
      exact hbad i hi
  · intro I hp W hw
    by_contra hn
    obtain ⟨i, c, hc, l, hl, hk, hn, hbad, hs⟩ := party_obstruction I hp W hw.1 hn
    apply hw.2
    refine ⟨c, hc, l, hl, hk, hn, ?_⟩
    intro j hj
    rwa [hs j hj]
