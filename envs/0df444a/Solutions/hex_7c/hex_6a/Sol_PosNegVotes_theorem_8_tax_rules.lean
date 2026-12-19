-- Prove2me | solution 1 for PosNegVotes.theorem_8_tax_rules
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:22:55.196586+00:00
-- url     : https://prove2.me/submissions/fcfaae10-1ebf-40b8-b11f-4860aba37194

import Mathlib
import Definitions.hex_57.hex_80.Def_PosNegVotes_TaxRules
import Definitions.hex_83.hex_35.Def_PosNegVotes_AsymmetricAxioms

set_option maxHeartbeats 1200000
open PosNegVotes Finset

variable {V C I : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C] [DecidableEq I]

private lemma boughtSucc (x : ℕ → I) (j : ℕ) : bought x (j+1) = insert (x j) (bought x j) := by
  simp [bought,range_add_one]

private lemma boughtMono (x : ℕ → I) {a b : ℕ} (h : a ≤ b) : bought x a ⊆ bought x b :=
  image_subset_image (range_mono h)

private lemma prevSucc (t : ℕ → ℝ) (j : ℕ) : prevTime t (j+1) = t j := by simp [prevTime]

private lemma prevLe (t : ℕ → ℝ) (r : ℕ) (ht : ∀ j < r, prevTime t j ≤ t j)
    {a b : ℕ} (h : a ≤ b) (h' : b ≤ r) : prevTime t a ≤ prevTime t b := by
  induction b, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => rw [prevSucc]; exact (ih (by omega)).trans (ht j h')

private lemma resetStep (H : I → Finset V) (x : ℕ → I) (t : ℕ → ℝ) (r : ℕ)
    (ht : ∀ j < r, prevTime t j ≤ t j) (i : V) (j : ℕ) (hj : j ≤ r) :
    0 ≤ lastReset H x t i j ∧ lastReset H x t i j ≤ prevTime t j ∧
    (j < r → lastReset H x t i (j+1) = if i ∈ H (x j) then t j else lastReset H x t i j) := by
  have aux (a : ℕ) (ha : a < r) (h : lastReset H x t i a ≤ prevTime t a) :
      lastReset H x t i (a+1) = if i ∈ H (x a) then t a else lastReset H x t i a := by
    have h' := h.trans (ht a ha)
    unfold lastReset at h' ⊢
    rw [range_add_one, filter_insert]
    split
    · rw [fold_insert_idem,max_eq_left h']
    · rfl
  suffices h : 0 ≤ lastReset H x t i j ∧ lastReset H x t i j ≤ prevTime t j from
    ⟨h.1,h.2,fun hj' => aux j hj' h.2⟩
  induction j with
  | zero => simp [lastReset,prevTime]
  | succ j ih =>
    obtain ⟨h₁,h₂⟩ := ih (by omega)
    rw [aux j hj h₂,prevSucc]
    split
    · exact ⟨h₁.trans (h₂.trans (ht j hj)),le_rfl⟩
    · exact ⟨h₁,h₂.trans (ht j hj)⟩

private noncomputable def quota (E : Election V C) : ℝ := (E.k : ℝ) / Fintype.card V

private lemma quota_nonneg (E : Election V C) : 0 ≤ quota E := by unfold quota; positivity

private lemma priceFacts (E : Election V C) (c : C) (hc : c ∈ E.taxCandidates) :
    1 ≤ E.taxPrice c ∧ (E.disapprovers c).card < (E.approvers c).card := by
  have hd := (mem_filter.mp hc).2
  have h : ((E.disapprovers c).card : ℝ) < (E.approvers c).card := by exact_mod_cast hd
  refine ⟨?_,hd⟩
  rw [Election.taxPrice,le_div_iff₀ (sub_pos.mpr h)]
  linarith [Nat.cast_nonneg (α := ℝ) (E.disapprovers c).card]

private def solvent (E : Election V C) (W : Finset C) : Prop :=
  W ⊆ E.taxCandidates ∧ ∀ (U : Finset V) (T : Finset C), (∀ c ∈ T, E.approvers c ⊆ U) →
    ∑ c ∈ W ∩ T, E.taxPrice c ≤ U.card * quota E

private lemma veto (E : Election V C) (W : Finset C) (hw : solvent E W) : E.ProvidesGroupVeto W := by
  intro ℓ hk T _ S h
  obtain ⟨hd,ha⟩ := h
  let U := E.approversOfSet T
  have hu (c : C) (hc : c ∈ T) : E.approvers c ⊆ U := by
    intro i hi; exact mem_filter.mpr ⟨mem_univ _,c,hc,(mem_filter.mp hi).2⟩
  have hs (c : C) (hc : c ∈ T) : S ⊆ E.disapprovers c := by
    intro i hi; exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (hd hc)).2 i hi⟩
  by_cases hnil : (W ∩ T).Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp hnil,card_empty]; omega
  obtain ⟨c,hc⟩ := hnil
  obtain ⟨hcw,hct⟩ := mem_inter.mp hc
  have hsu : (S.card : ℝ) < U.card := by
    exact_mod_cast (lt_of_le_of_lt (card_le_card (hs c hct)) (priceFacts E c (hw.1 hcw)).2).trans_le (card_le_card (hu c hct))
  have hu' : (0 : ℝ) < U.card := by linarith [Nat.cast_nonneg (α := ℝ) S.card]
  have hb (d : C) (hd' : d ∈ W ∩ T) : (U.card : ℝ) / (U.card - S.card : ℝ) ≤ E.taxPrice d := by
    obtain ⟨hdw,hdt⟩ := mem_inter.mp hd'
    have hdlt : ((E.disapprovers d).card : ℝ) < (E.approvers d).card := by
      exact_mod_cast (priceFacts E d (hw.1 hdw)).2
    have hs' : (S.card : ℝ) ≤ (E.disapprovers d).card := by exact_mod_cast card_le_card (hs d hdt)
    have ha' : ((E.approvers d).card : ℝ) ≤ U.card := by exact_mod_cast card_le_card (hu d hdt)
    rw [Election.taxPrice, div_le_div_iff₀ (sub_pos.mpr hsu) (sub_pos.mpr hdlt)]
    linarith [mul_le_mul_of_nonneg_left hs' hu'.le,
      mul_le_mul_of_nonneg_right ha' (Nat.cast_nonneg (α := ℝ) S.card)]
  have hp := (sum_le_sum hb).trans (hw.2 U T hu)
  rw [sum_const,nsmul_eq_mul,← mul_div_assoc,div_le_iff₀ (sub_pos.mpr hsu)] at hp
  have hcount : ((W ∩ T).card : ℝ) ≤ ((U.card : ℝ) - S.card) * quota E := by
    apply le_of_mul_le_mul_left _ hu'; linarith
  have hlast : ((U.card : ℝ) - S.card) * quota E ≤ ℓ := by
    by_cases hz : E.k = 0
    · simp [quota,hz]
    have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast E.voters_nonempty
    have hk' : (0 : ℝ) < E.k := by exact_mod_cast Nat.pos_of_ne_zero hz
    have hsub : (U.card : ℝ) - S.card ≤ ℓ * (Fintype.card V : ℝ) / E.k := by
      change (U.card : ℝ) - _ ≤ _ at ha; linarith
    rw [le_div_iff₀ hk'] at hsub
    unfold quota; rw [← mul_div_assoc,div_le_iff₀ hn]; exact hsub
  exact_mod_cast hcount.trans hlast

private lemma positivePrice (E : Election V C) (S : Finset V) (ℓ : ℕ) (hl : 1 ≤ ℓ) (hk : ℓ ≤ E.k)
    (c : C) (hc : c ∈ E.commonApproved S)
    (h : (ℓ : ℝ) * Fintype.card V / E.k ≤ (S.card : ℝ) - (E.disapprovers c).card) :
    c ∈ E.taxCandidates ∧ S ⊆ E.approvers c ∧ E.taxPrice c ≤ (S.card : ℝ)*(quota E / ℓ) := by
  have hs : S ⊆ E.approvers c := fun i hi => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hc).2 i hi⟩
  have hsa : (S.card : ℝ) ≤ (E.approvers c).card := by exact_mod_cast card_le_card hs
  have hl' : (0 : ℝ) < ℓ := by exact_mod_cast (show 0 < ℓ by omega)
  have hk' : (0 : ℝ) < E.k := by exact_mod_cast (show 0 < E.k by omega)
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast E.voters_nonempty
  have hsd : ((E.disapprovers c).card : ℝ) < S.card := sub_pos.mp (lt_of_lt_of_le (by positivity) h)
  have hda := hsd.trans_le hsa
  refine ⟨mem_filter.mpr ⟨mem_univ _,by exact_mod_cast hda⟩, hs, ?_⟩
  calc
    E.taxPrice c ≤ (S.card : ℝ) / ((S.card : ℝ) - (E.disapprovers c).card) := by
      rw [Election.taxPrice,div_le_div_iff₀ (sub_pos.mpr hda) (sub_pos.mpr hsd)]
      linarith [mul_le_mul_of_nonneg_right hsa (Nat.cast_nonneg (α := ℝ) (E.disapprovers c).card)]
    _ ≤ (S.card : ℝ) / ((ℓ : ℝ) * Fintype.card V / E.k) := div_le_div_of_nonneg_left (by positivity) (by positivity) h
    _ = _ := by unfold quota; field_simp

private lemma absent (E : Election V C) (W : Finset C) (S : Finset V) (ℓ : ℕ)
    (hl : 1 ≤ ℓ) (hk : ℓ ≤ E.k) (h : E.IsPositivelyCohesive S ℓ)
    (hnot : ¬ ∃ i ∈ S, ℓ ≤ (E.A i ∩ W).card) :
    ∃ c ∈ E.taxCandidates, c ∉ W ∧ S ⊆ E.approvers c ∧
        E.taxPrice c ≤ (S.card : ℝ) * (quota E / ℓ) := by
  obtain ⟨T,ht,hc,hd⟩ := h
  have hmissing : ¬ T ⊆ W := by
    intro hw
    obtain ⟨c,hm⟩ := card_pos.mp (show 0 < T.card by omega)
    obtain ⟨htax,hs,hp⟩ := positivePrice E S ℓ hl hk c (hc hm) (hd c hm)
    have hne : S.Nonempty := by
      by_contra hnil
      rw [not_nonempty_iff_eq_empty.mp hnil,card_empty,Nat.cast_zero,zero_mul] at hp
      linarith [(priceFacts E c htax).1]
    obtain ⟨i,hi⟩ := hne
    apply hnot
    exact ⟨i,hi,ht.trans (card_le_card (subset_inter (fun d h => (mem_filter.mp (hc h)).2 i hi) hw))⟩
  obtain ⟨c,hm,hw⟩ := not_subset.mp hmissing
  obtain ⟨htax,hs,hp⟩ := positivePrice E S ℓ hl hk c (hc hm) (hd c hm)
  exact ⟨c,htax,hw,hs,hp⟩

private lemma payments (E : Election V C) (x : ℕ → C) (r : ℕ) (b : ℕ → V → ℝ)
    (hmem : ∀ j < r, x j ∈ E.taxCandidates ∧ x j ∉ bought x j)
    (hinit : ∀ i, b 0 i = 0) (hcap : ∀ j ≤ r, ∀ i, b j i ≤ quota E)
    (hinc : ∀ j < r, ∀ i, b j i ≤ b (j+1) i)
    (hpay : ∀ j < r, ∑ i ∈ E.approvers (x j), (b (j+1) i - b j i) = E.taxPrice (x j)) :
    ∀ p ≤ r, solvent E (bought x p) ∧
      (∑ c ∈ bought x p, E.taxPrice c) ≤ ∑ i, b p i := by
  have bound (U : Finset V) (T : Finset C) (hT : ∀ c ∈ T, E.approvers c ⊆ U)
      (p : ℕ) (hp : p ≤ r) : ∑ c ∈ bought x p ∩ T, E.taxPrice c ≤ ∑ i ∈ U, b p i := by
    induction p with
    | zero => simp [bought,hinit]
    | succ j ih =>
      have h := ih (by omega)
      rw [boughtSucc]
      by_cases ht : x j ∈ T
      · have hd : E.taxPrice (x j) ≤ ∑ i ∈ U, (b (j+1) i - b j i) := by
          rw [← hpay j hp]
          exact sum_le_sum_of_subset_of_nonneg (hT _ ht) (fun i _ _ => sub_nonneg.mpr (hinc j hp i))
        rw [sum_sub_distrib] at hd
        rw [show insert (x j) (bought x j) ∩ T = insert (x j) (bought x j ∩ T) by ext; simp; grind,
          sum_insert (by simp [(hmem j hp).2])]
        linarith
      · rw [show insert (x j) (bought x j) ∩ T = bought x j ∩ T by ext; simp; grind]
        exact h.trans (sum_le_sum (fun i _ => hinc j hp i))
  intro p hp
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro c hc; obtain ⟨j,hj,rfl⟩ := mem_image.mp hc
    exact (hmem j ((mem_range.mp hj).trans_le hp)).1
  · intro U T hT
    apply le_trans (bound U T hT p hp)
    simpa using (sum_le_sum (s := U) (fun i _ => hcap p hp i))
  · simpa using bound univ univ (fun _ _ => subset_univ _) p hp

private lemma mesAffordable (E : Election V C) (S : Finset V) (b : V → ℝ) (c : C)
    (hc : c ∈ E.taxCandidates) (hs : S ⊆ E.approvers c) (q : ℝ) (hq : 0 ≤ q)
    (hp : E.taxPrice c ≤ S.card*q) (hb : ∀ i, 0 ≤ b i) (hl : ∀ i ∈ S, q ≤ b i) :
    ∃ z ≤ q, E.MESAffordable b c z := by
  let f := fun z : ℝ => ∑ i ∈ E.approvers c, min (b i) z
  have hf : Continuous f := by unfold f; fun_prop
  have hzero : f 0 = 0 := by
    unfold f; exact sum_eq_zero (fun i _ => min_eq_right (hb i))
  have htop : E.taxPrice c ≤ f q := by
    apply hp.trans
    have he : (S.card : ℝ)*q = ∑ i ∈ S, min (b i) q := by
      rw [show (S.card : ℝ)*q = ∑ _i ∈ S, q by simp]
      apply sum_congr rfl; intro i hi; exact (min_eq_right (hl i hi)).symm
    rw [he]; exact sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => le_min (hb i) hq)
  have hpos : 0 < E.taxPrice c := lt_of_lt_of_le zero_lt_one (priceFacts E c hc).1
  obtain ⟨z,hz,hval⟩ := intermediate_value_Icc hq hf.continuousOn (show E.taxPrice c ∈ Set.Icc (f 0) (f q) from
    ⟨by rw [hzero]; exact hpos.le, htop⟩)
  refine ⟨z,hz.2,lt_of_le_of_ne hz.1 ?_, hval⟩
  rintro rfl; exact hpos.ne' (hval.symm.trans hzero)

private lemma taxMES (E : Election V C) (W : Finset C) (h : E.IsTaxMESOutcome W) :
    E.ProvidesEJPR W ∧ E.ProvidesGroupVeto W := by
  obtain ⟨r,x,ρ,hs,he,rfl⟩ := h
  have hmem (j : ℕ) (hj : j < r) := And.intro (hs j hj).1 (hs j hj).2.1
  have hbn (j : ℕ) (hj : j ≤ r) (i : V) : 0 ≤ E.mesBudget x ρ j i := by
    induction j with
    | zero => exact quota_nonneg E
    | succ j ih =>
      simp only [Election.mesBudget]; split
      · exact sub_nonneg.mpr (min_le_left _ _)
      · exact ih (by omega)
  let b := fun j i => quota E - E.mesBudget x ρ j i
  have solv : solvent E (bought x r) := by
    have hinit (i : V) : b 0 i = 0 := by simp [b,quota,Election.mesBudget]
    have hcap (j : ℕ) (hj : j ≤ r) (i : V) : b j i ≤ quota E := sub_le_self _ (hbn j hj i)
    have hinc (j : ℕ) (hj : j < r) (i : V) : b j i ≤ b (j+1) i := by
      unfold b; simp only [Election.mesBudget]; split
      · exact sub_le_sub le_rfl (sub_le_self _ (le_min (hbn j hj.le i) (hs j hj).2.2.1.1.le))
      · exact le_rfl
    have hpay (j : ℕ) (hj : j < r) : ∑ i ∈ E.approvers (x j), (b (j+1) i - b j i) = E.taxPrice (x j) := by
      rw [← (hs j hj).2.2.1.2]
      apply sum_congr rfl; intro i hi
      unfold b; simp only [Election.mesBudget,if_pos hi]; ring
    exact (payments E x r b hmem hinit hcap hinc hpay r le_rfl).1
  refine ⟨?_,veto E _ solv⟩
  intro ℓ hl hk S hc
  by_contra hbad
  obtain ⟨c,ht,hc',hS,hprice⟩ := absent E _ S ℓ hl hk hc hbad
  let q := quota E / ℓ
  have hq : 0 ≤ q := div_nonneg (quota_nonneg E) (by positivity)
  have hfactor : (ℓ : ℝ)*q = quota E := by
    have hl' : (0 : ℝ) < ℓ := by exact_mod_cast (show 0 < ℓ by omega)
    unfold q; field_simp
  have hsmall (j : ℕ) (hj : j ≤ r) (i : V) (hi : i ∈ S) :
      (((E.A i ∩ bought x j).card : ℝ) + 1)*q ≤ quota E := by
    have hcard : (E.A i ∩ bought x j).card + 1 ≤ ℓ := by
      have hlt : (E.A i ∩ bought x r).card < ℓ := lt_of_not_ge (fun hle => hbad ⟨i,hi,hle⟩)
      exact lt_of_le_of_lt (card_le_card (inter_subset_inter (Subset.refl _) (boughtMono x hj))) hlt
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hq).trans_eq hfactor
  have afford (j : ℕ) (hj : j ≤ r) (hbudget : ∀ i ∈ S,
      quota E - ((E.A i ∩ bought x j).card : ℝ)*q ≤ E.mesBudget x ρ j i) :
      ∃ z ≤ q, E.MESAffordable (E.mesBudget x ρ j) c z := by
    apply mesAffordable E S _ c ht hS q hq hprice (hbn j hj)
    intro i hi; linarith [hbudget i hi,hsmall j hj i hi]
  have inv (j : ℕ) (hj : j ≤ r) : ∀ i ∈ S,
      quota E - ((E.A i ∩ bought x j).card : ℝ)*q ≤ E.mesBudget x ρ j i := by
    induction j with
    | zero => simp [bought,Election.mesBudget,quota]
    | succ j ih =>
      have hj' : j ≤ r := by omega
      obtain ⟨z,hz,ha⟩ := afford j hj' (ih hj')
      have hρ := ((hs j hj).2.2.2 c ht (fun h => hc' (boughtMono x hj' h)) z ha).trans hz
      intro i hi
      have hprev := ih hj' i hi
      rw [boughtSucc,Election.mesBudget]
      by_cases hxi : x j ∈ E.A i
      · have hia : i ∈ E.approvers (x j) := mem_filter.mpr ⟨mem_univ _,hxi⟩
        dsimp only
        rw [if_pos hia,show E.A i ∩ insert (x j) (bought x j) = insert (x j) (E.A i ∩ bought x j)
          by ext; simp; grind,card_insert_of_notMem (by simp [(hmem j hj).2]),Nat.cast_add,Nat.cast_one]
        linarith [min_le_right (E.mesBudget x ρ j i) (ρ j)]
      · have hia : i ∉ E.approvers (x j) := fun h => hxi (mem_filter.mp h).2
        dsimp only
        rw [if_neg hia,show E.A i ∩ insert (x j) (bought x j) = E.A i ∩ bought x j by ext; simp; grind]
        exact hprev
  obtain ⟨z,_,ha⟩ := afford r le_rfl (inv r le_rfl)
  exact he c ht hc' z ha

private lemma taxPhragmen (E : Election V C) (W : Finset C) (h : E.IsTaxPhragmenOutcome W) :
    E.ProvidesPJPR W ∧ E.ProvidesGroupVeto W := by
  obtain ⟨r,x,t,hr,rfl⟩ := h
  let b := fun j i => min (lastReset E.approvers x t i j) (quota E)
  have hmem (j : ℕ) (hj : j < r) := And.intro (hr.2.1 j hj).1 (hr.2.1 j hj).2.1
  have hinit (i : V) : b 0 i = 0 := by simp [b,lastReset,min_eq_left (quota_nonneg E)]
  have hcap (j : ℕ) (_ : j ≤ r) (i : V) : b j i ≤ quota E := min_le_right _ _
  have hstep (j : ℕ) (hj : j < r) (i : V) : b (j+1) i =
      if i ∈ E.approvers (x j) then min (t j) (quota E) else b j i := by
    unfold b; rw [(resetStep E.approvers x t r hr.1 i j hj.le).2.2 hj]; split <;> rfl
  have hle (j : ℕ) (hj : j < r) (i : V) : b j i ≤ min (t j) (quota E) := by
    exact min_le_min ((resetStep E.approvers x t r hr.1 i j hj.le).2.1.trans (hr.1 j hj)) le_rfl
  have hinc (j : ℕ) (hj : j < r) (i : V) : b j i ≤ b (j+1) i := by
    rw [hstep j hj]; split
    · exact hle j hj i
    · exact le_rfl
  have hpay (j : ℕ) (hj : j < r) : ∑ i ∈ E.approvers (x j), (b (j+1) i - b j i) = E.taxPrice (x j) := by
    rw [← hr.2.2.1 j hj]
    unfold money; apply sum_congr rfl; intro i hi
    rw [hstep j hj,if_pos hi]; rfl
  obtain ⟨hsol,hpaid⟩ := payments E x r b hmem hinit hcap hinc hpay r le_rfl
  refine ⟨?_,veto E _ hsol⟩
  intro ℓ hl hk S hc
  let G := S.biUnion E.A
  by_contra hbad
  have hmissing : ¬ ∃ i ∈ S, ℓ ≤ (E.A i ∩ bought x r).card := by
    rintro ⟨i,hi,hle⟩
    exact hbad (hle.trans (card_le_card (inter_subset_inter (fun c h => mem_biUnion.mpr ⟨i,hi,h⟩) (Subset.refl _))))
  obtain ⟨c,ht,hc',hS,hprice⟩ := absent E _ S ℓ hl hk hc hmissing
  have hcj (j : ℕ) (hj : j < r) : E.taxPhragmenAvail (bought x j) c :=
    ⟨ht,fun h => hc' (boughtMono x hj.le h),(hr.2.1 j hj).2.2⟩
  have hinv (j : ℕ) (hj : j ≤ r) :
      ∑ i ∈ S, b j i ≤ ((G ∩ bought x j).card : ℝ) * E.taxPrice c := by
    induction j with
    | zero => simp [bought,hinit]
    | succ j ih =>
      have hprev := ih (by omega)
      rw [boughtSucc]
      by_cases hG : x j ∈ G
      · have hdiff : ∑ i ∈ S, (b (j+1) i - b j i) ≤ E.taxPrice c := by
          have hcash := (hr.2.2.2.1 j hj c (hcj j hj)).1
          apply le_trans _ hcash
          calc
            _ ≤ ∑ i ∈ S, (min (t j) (quota E) - b j i) := by
              apply sum_le_sum; intro i _
              rw [hstep j hj]; split
              · exact le_rfl
              · exact sub_le_sub (hle j hj i) le_rfl
            _ ≤ _ := sum_le_sum_of_subset_of_nonneg hS (fun i _ _ => sub_nonneg.mpr (hle j hj i))
        rw [sum_sub_distrib] at hdiff
        rw [show G ∩ insert (x j) (bought x j) = insert (x j) (G ∩ bought x j) by ext; simp; grind,
          card_insert_of_notMem (by simp [(hmem j hj).2]),Nat.cast_add,Nat.cast_one]
        linarith
      · have he : (∑ i ∈ S, b (j+1) i) = ∑ i ∈ S, b j i := by
          apply sum_congr rfl; intro i hi
          rw [hstep j hj,if_neg (show i ∉ E.approvers (x j) from
            fun h => hG (mem_biUnion.mpr ⟨i,hi,(mem_filter.mp h).2⟩))]
        rw [he,show G ∩ insert (x j) (bought x j) = G ∩ bought x j by ext; simp; grind]
        exact hprev
  have hfinal : (S.card : ℝ)*quota E - ∑ i ∈ S, b r i < E.taxPrice c := by
    by_cases hfull : (bought x r).card < E.k
    · let τ := max (prevTime t r) (quota E)
      have hτ : min τ (quota E) = quota E := min_eq_right (le_max_right _ _)
      apply lt_of_le_of_lt _ (hr.2.2.2.2 c ⟨ht,hc',hfull⟩ τ (le_max_left _ _))
      change _ ≤ ∑ i ∈ E.approvers c, (min τ (quota E) - b r i)
      rw [hτ,show (S.card : ℝ)*quota E = ∑ _i ∈ S, quota E by simp,← sum_sub_distrib]
      exact sum_le_sum_of_subset_of_nonneg hS (fun i _ _ => sub_nonneg.mpr (hcap r le_rfl i))
    · have hk' : (E.k : ℝ) ≤ ∑ i, b r i := by
        have hcount : (E.k : ℝ) ≤ (bought x r).card := by exact_mod_cast le_of_not_gt hfull
        apply le_trans hcount
        have h₁ : ∑ _c ∈ bought x r, (1 : ℝ) ≤ ∑ d ∈ bought x r, E.taxPrice d :=
          sum_le_sum (fun d hd => (priceFacts E d (hsol.1 hd)).1)
        simpa using h₁.trans hpaid
      have hsum := sum_add_sum_compl S (b r)
      have hcap' : (∑ i ∈ Sᶜ, b r i) ≤ ((Fintype.card V : ℝ) - S.card)*quota E := by
        have h' := sum_le_sum (s := Sᶜ) (fun i _ => hcap r le_rfl i)
        rwa [sum_const,nsmul_eq_mul,card_compl,Nat.cast_sub S.card_le_univ] at h'
      have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast E.voters_nonempty
      have he : (Fintype.card V : ℝ)*quota E = E.k := by unfold quota; field_simp
      linarith [(priceFacts E c ht).1]
  have hpos : 0 ≤ E.taxPrice c := zero_le_one.trans (priceFacts E c ht).1
  have hcard : ((G ∩ bought x r).card : ℝ)+1 ≤ ℓ := by
    exact_mod_cast (show (G ∩ bought x r).card+1 ≤ ℓ from lt_of_not_ge hbad)
  have hmult := mul_le_mul_of_nonneg_right hcard hpos
  have hl' : (0 : ℝ) < ℓ := by exact_mod_cast (show 0 < ℓ by omega)
  have hcost : (ℓ : ℝ)*E.taxPrice c ≤ S.card * quota E := by
    apply le_trans (mul_le_mul_of_nonneg_left hprice hl'.le)
    field_simp; exact le_rfl
  linarith [hinv r le_rfl]

theorem solution {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V]
    [DecidableEq C] (E : Election V C) (W : Finset C) :
    (E.IsTaxMESOutcome W → E.ProvidesEJPR W ∧ E.ProvidesGroupVeto W) ∧
      (E.IsTaxPhragmenOutcome W → E.ProvidesPJPR W ∧ E.ProvidesGroupVeto W) := by
  exact ⟨taxMES E W, taxPhragmen E W⟩
