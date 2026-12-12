-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Extend50.P34.structure_constants_cycle_probability
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T04:06:16.251595+00:00
-- url     : https://prove2.me/submissions/4261bc61-13fa-4467-bd71-5c792414814a

import Definitions.hex_0f.hex_a7.Def_QAlgorithms_Papers_Independent_Extend50_P34

noncomputable section

open QAlgorithms.Papers.Independent.Extend50.P34
open scoped BigOperators

namespace CycleProbability

open Equiv.Perm

attribute [local instance] Classical.propDecidable

private lemma rows_sum (μ : YoungDiagram) : (μ.rowLens : Multiset ℕ).sum = μ.card := by
  unfold YoungDiagram.rowLens
  rw [Multiset.sum_coe, ← List.sum_toFinset _ List.nodup_range]
  have hr : (List.range (μ.colLen 0)).toFinset = Finset.range (μ.colLen 0) := by
    ext i
    simp
  rw [hr]
  change _ = μ.cells.card
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.range (μ.colLen 0))]
  · exact Finset.sum_congr rfl fun _ _ => μ.rowLen_eq_card
  · intro x hx
    apply Finset.mem_range.mpr
    exact YoungDiagram.mem_iff_lt_colLen.mp (μ.up_left_mem le_rfl (Nat.zero_le _) hx)

private def nontrivialParts (μ : YoungDiagram) : Multiset ℕ :=
  (μ.rowLens : Multiset ℕ).filter (fun j => 2 ≤ j)

private lemma rows_split (μ : YoungDiagram) :
    nontrivialParts μ + Multiset.replicate (μ.rowLens.count 1) 1 = (μ.rowLens : Multiset ℕ) := by
  rw [nontrivialParts, ← Multiset.coe_count, ← Multiset.filter_eq']
  calc
    _ = Multiset.filter (fun j : ℕ => 2 ≤ j) (μ.rowLens : Multiset ℕ) +
        Multiset.filter (fun j : ℕ => ¬2 ≤ j) (μ.rowLens : Multiset ℕ) := by
      congr 1
      apply Multiset.filter_congr
      intro j hj
      have := μ.pos_of_mem_rowLens j (by simpa using hj)
      omega
    _ = _ := Multiset.filter_add_not _ _

private lemma rows_nontrivial_sum (μ : YoungDiagram) :
    (nontrivialParts μ).sum + μ.rowLens.count 1 = μ.card := by
  simpa using (congrArg Multiset.sum (rows_split μ)).trans (rows_sum μ)

private lemma parts_ge_two (μ : YoungDiagram) {j : ℕ} (hj : j ∈ nontrivialParts μ) : 2 ≤ j :=
  (Multiset.mem_filter.mp hj).2

private lemma row_index (μ : YoungDiagram) {j : ℕ} (hj : j ∈ (μ.rowLens : Multiset ℕ)) :
    j ∈ Finset.Icc 1 μ.card := by
  apply Finset.mem_Icc.mpr
  exact ⟨μ.pos_of_mem_rowLens j (by simpa using hj), rows_sum μ ▸ Multiset.le_sum_of_mem hj⟩

private lemma classZ_parts (μ : YoungDiagram) (hμ : 0 < μ.card) :
    classZ μ =
      (μ.card - (nontrivialParts μ).sum).factorial * (nontrivialParts μ).prod *
        ∏ j ∈ (nontrivialParts μ).toFinset, ((nontrivialParts μ).count j).factorial := by
  let m : Multiset ℕ := μ.rowLens
  let c := nontrivialParts μ
  let I := Finset.Icc 1 μ.card
  have hmI : m.toFinset ⊆ I := fun _ hj => row_index μ (Multiset.mem_toFinset.mp hj)
  have hcI : c.toFinset ⊆ I.erase 1 := by
    intro j hj
    have hcj := Multiset.mem_toFinset.mp hj
    exact Finset.mem_erase.mpr ⟨by have := parts_ge_two μ hcj; omega,
      row_index μ (Multiset.mem_filter.mp hcj).1⟩
  have hcount {j : ℕ} (hj : 2 ≤ j) : c.count j = m.count j :=
    Multiset.count_filter_of_pos hj
  have hp : m.prod = c.prod := by
    have hp' := congrArg Multiset.prod (rows_split μ)
    simpa only [Multiset.prod_add, Multiset.prod_replicate, one_pow, mul_one] using hp'.symm
  have h1 : 1 ∈ I := Finset.mem_Icc.mpr ⟨le_rfl, hμ⟩
  have hf : (∏ j ∈ I.erase 1, (m.count j).factorial) =
      ∏ j ∈ c.toFinset, (c.count j).factorial := by
    rw [← Finset.prod_subset (f := fun j => (m.count j).factorial) hcI]
    · exact Finset.prod_congr rfl fun j hj => by rw [hcount (parts_ge_two μ (Multiset.mem_toFinset.mp hj))]
    · intro j hj hnot
      have hj' := Finset.mem_erase.mp hj
      have hj'' := (Finset.mem_Icc.mp hj'.2).1
      have hge : 2 ≤ j := by omega
      rw [← hcount hge, Multiset.count_eq_zero_of_notMem (fun hcj => hnot (Multiset.mem_toFinset.mpr hcj))]
      rfl
  have hsub : μ.card - c.sum = m.count 1 := by
    change μ.card - (nontrivialParts μ).sum = (μ.rowLens : Multiset ℕ).count 1
    rw [Multiset.coe_count]
    have := rows_nontrivial_sum μ
    omega
  unfold classZ
  simp only [← Multiset.coe_count, Finset.prod_mul_distrib]
  change (∏ j ∈ I, j ^ m.count j) * (∏ j ∈ I, (m.count j).factorial) = _
  rw [← Finset.prod_multiset_count_of_subset m I hmI, hp,
    ← Finset.prod_erase_mul I (fun j => (m.count j).factorial) h1, hf, hsub]
  ac_rfl

private lemma full_parts_iff {α : Type} [Fintype α] [DecidableEq α] (w : Equiv.Perm α)
    (μ : YoungDiagram) (hcard : Fintype.card α = μ.card) :
    w.cycleType + Multiset.replicate (Fintype.card α - w.support.card) 1 =
      (μ.rowLens : Multiset ℕ) ↔ w.cycleType = nontrivialParts μ := by
  constructor
  · intro hw
    have he := congrArg (Multiset.filter (fun j : ℕ => 2 ≤ j)) hw
    rw [Multiset.filter_add, Multiset.filter_eq_self.mpr (fun _ hj => two_le_of_mem_cycleType hj),
      Multiset.filter_eq_nil.mpr (by
        intro a ha
        have : a = 1 := (Multiset.mem_replicate.mp ha).2
        omega), add_zero] at he
    exact he
  · intro hw
    rw [hcard, ← w.sum_cycleType, hw]
    have hsub : μ.card - (nontrivialParts μ).sum = μ.rowLens.count 1 := by
      have := rows_nontrivial_sum μ
      omega
    rw [hsub, rows_split]

private lemma classOn_card_mul {t : ℕ} (R : Finset (Fin t)) (μ : YoungDiagram)
    (hμ : 0 < μ.card) (hR : R.card = μ.card) : (classOn R μ).card * classZ μ = μ.card.factorial := by
  let e := Equiv.Perm.subtypeEquivSubtypePerm (fun x : Fin t => x ∈ R)
  have hcard : Fintype.card (↑R : Type) = μ.card := by simpa using hR
  let K : Finset (Equiv.Perm (↑R : Type)) := Finset.univ.filter
    (fun w => w.cycleType = nontrivialParts μ)
  have he (w : Equiv.Perm (↑R : Type)) : w ∈ K ↔ Equiv.Perm.ofSubtype w ∈ classOn R μ := by
    simp only [K, Finset.mem_filter, Finset.mem_univ, true_and, classOn, groupOn]
    rw [restrictedCycle, ← sum_cycleType, cycleType_ofSubtype, sum_cycleType w, hR, ← hcard]
    have hfix : ∀ i, i ∉ R → Equiv.Perm.ofSubtype w i = i :=
      fun _ hi => w.ofSubtype_apply_of_not_mem hi
    constructor
    · intro h
      exact ⟨fun i hi => hfix i hi, (full_parts_iff w μ hcard).mpr h⟩
    · rintro ⟨_, h⟩
      exact (full_parts_iff w μ hcard).mp h
  have hK : K.card = (classOn R μ).card := by
    refine Finset.card_nbij Equiv.Perm.ofSubtype (fun w hw => (he w).mp hw)
      Equiv.Perm.ofSubtype_injective.injOn ?_
    intro w hw
    have hfix := (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2
    let w' : Equiv.Perm (↑R : Type) := e.symm ⟨w, hfix⟩
    have hw' : Equiv.Perm.ofSubtype w' = w :=
      congrArg Subtype.val (e.apply_symm_apply ⟨w, hfix⟩)
    exact ⟨w', (he w').mpr (hw' ▸ hw), hw'⟩
  have hle : (nontrivialParts μ).sum ≤ Fintype.card (↑R : Type) := by
    rw [hcard]
    have := rows_nontrivial_sum μ
    omega
  have h := card_of_cycleType_mul_eq (↑R : Type) (nontrivialParts μ)
  rw [if_pos ⟨hle, fun _ hj => parts_ge_two μ hj⟩, hcard, ← classZ_parts μ hμ] at h
  exact hK ▸ h

private def coveringPairs (t r s : ℕ) : Finset (Finset (Fin t) × Finset (Fin t)) :=
  Finset.univ.filter (fun p => p.1 ∪ p.2 = Finset.univ ∧ p.1.card = r ∧ p.2.card = s)

private lemma mem_coveringPairs {t r s : ℕ} {R S : Finset (Fin t)} :
    (R, S) ∈ coveringPairs t r s ↔ R ∪ S = Finset.univ ∧ R.card = r ∧ S.card = s := by
  simp [coveringPairs]

private lemma compl_subset_iff_cover {t : ℕ} (R S : Finset (Fin t)) :
    Sᶜ ⊆ R ↔ R ∪ S = Finset.univ := by
  simp only [Finset.subset_iff, Finset.mem_compl, Finset.eq_univ_iff_forall, Finset.mem_union]
  constructor
  · intro h x
    exact (em (x ∈ S)).elim Or.inr (fun hx => Or.inl (h hx))
  · intro h x hx
    exact (h x).resolve_right hx

private lemma coveringPairs_card {t r s : ℕ} (hs : s ≤ t) :
    (coveringPairs t r s).card = t.choose r * r.choose (t - s) := by
  let P : Finset (Finset (Fin t)) := Finset.univ.powersetCard r
  let Q := P.sigma (fun R => R.powersetCard (t - s))
  have hQ : Q.card = (coveringPairs t r s).card := by
    refine Finset.card_nbij' (fun p => (p.1, p.2ᶜ)) (fun p => ⟨p.1, p.2ᶜ⟩) ?_ ?_ ?_ ?_
    · rintro ⟨R, B⟩ hp
      obtain ⟨hR, hB⟩ := Finset.mem_sigma.mp hp
      obtain ⟨hBR, hBc⟩ := Finset.mem_powersetCard.mp hB
      refine mem_coveringPairs.mpr ⟨(compl_subset_iff_cover R Bᶜ).mp (by simpa using hBR),
        (Finset.mem_powersetCard.mp hR).2, ?_⟩
      rw [Finset.card_compl, Fintype.card_fin, hBc, Nat.sub_sub_self hs]
    · rintro ⟨R, S⟩ hp
      rcases mem_coveringPairs.mp hp with ⟨hcover, hR, hS⟩
      exact Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hR⟩,
        Finset.mem_powersetCard.mpr ⟨(compl_subset_iff_cover R S).mpr hcover, by
          rw [Finset.card_compl, Fintype.card_fin, hS]⟩⟩
    · rintro ⟨R, B⟩ _
      simp
    · rintro ⟨R, S⟩ _
      simp
  rw [← hQ, Finset.card_sigma]
  calc
    _ = ∑ _R ∈ P, r.choose (t - s) := by
      apply Finset.sum_congr rfl
      intro R hR
      rw [Finset.card_powersetCard, (Finset.mem_powersetCard.mp hR).2]
    _ = _ := by simp [P, Finset.card_powersetCard]

private lemma coveringPairs_factorials {t r s : ℕ} (hr : r ≤ t) (hs : s ≤ t) (hu : t ≤ r + s) :
    (coveringPairs t r s).card * ((t-r).factorial * (t-s).factorial * (r+s-t).factorial) =
      t.factorial := by
  have hsr : t - s ≤ r := by omega
  have hdiff : r + s - t = r - (t - s) := by omega
  rw [coveringPairs_card hs, hdiff]
  calc
    _ = t.choose r * (r.choose (t-s) * (t-s).factorial * (r-(t-s)).factorial) * (t-r).factorial := by ac_rfl
    _ = _ := by rw [Nat.choose_mul_factorial_mul_factorial hsr, Nat.choose_mul_factorial_mul_factorial hr]

private lemma card_subtype_filter {t : ℕ} (R : Finset (Fin t)) (p : Fin t → Prop)
    [DecidablePred p] : Fintype.card {x : ↑R // p x.val} = (R.filter p).card := by
  let e := Equiv.subtypeSubtypeEquivSubtypeInter (fun x => x ∈ R) p
  let e' : {x : Fin t // x ∈ R ∧ p x} ≃ ↥(R.filter p) :=
    Equiv.subtypeEquivRight fun _ => Finset.mem_filter.symm
  exact (Fintype.card_congr (e.trans e')).trans (Fintype.card_coe _)

-- A covering pair is determined up to simultaneous relabeling by its two sizes.
private lemma relabel_cover {t : ℕ} (R S U V : Finset (Fin t))
    (hRS : R ∪ S = Finset.univ) (hUV : U ∪ V = Finset.univ)
    (hR : R.card = U.card) (hS : S.card = V.card) :
    ∃ e : Equiv.Perm (Fin t), (∀ x, e x ∈ U ↔ x ∈ R) ∧ (∀ x, e x ∈ V ↔ x ∈ S) := by
  have hI : (R ∩ S).card = (U ∩ V).card := by
    have a := Finset.card_inter_add_card_union R S
    have b := Finset.card_inter_add_card_union U V
    rw [hRS, hR, hS] at a
    rw [hUV] at b
    omega
  have hD : (R \ S).card = (U \ V).card := by
    have a := Finset.card_sdiff_add_card_inter R S
    have b := Finset.card_sdiff_add_card_inter U V
    omega
  let p (x : ↑R) := x.val ∈ S
  let q (x : ↑U) := x.val ∈ V
  let ei : {x // p x} ≃ {x // q x} := Fintype.equivOfCardEq (by
    change Fintype.card {x : ↑R // x.val ∈ S} = Fintype.card {x : ↑U // x.val ∈ V}
    rw [card_subtype_filter R (· ∈ S), card_subtype_filter U (· ∈ V),
      Finset.filter_mem_eq_inter, Finset.filter_mem_eq_inter, hI])
  let ed : {x // ¬p x} ≃ {x // ¬q x} := Fintype.equivOfCardEq (by
    change Fintype.card {x : ↑R // x.val ∉ S} = Fintype.card {x : ↑U // x.val ∉ V}
    rw [card_subtype_filter R (· ∉ S), card_subtype_filter U (· ∉ V),
      Finset.filter_notMem_eq_sdiff, Finset.filter_notMem_eq_sdiff, hD])
  let eR : (↑R : Type) ≃ ↑U := (Equiv.sumCompl p).symm.trans
    ((ei.sumCongr ed).trans (Equiv.sumCompl q))
  have heR (x : ↑R) : q (eR x) ↔ p x := by
    by_cases hx : p x
    · rw [Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos hx]
      exact iff_of_true (ei ⟨x, hx⟩).2 hx
    · rw [Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_neg hx]
      exact iff_of_false (ed ⟨x, hx⟩).2 hx
  refine ⟨eR.extendSubtype, ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ R
    · exact iff_of_true (eR.extendSubtype_mem x hx) hx
    · exact iff_of_false (by rw [eR.extendSubtype_apply_of_not_mem x hx]; exact (eR.toCompl ⟨x, hx⟩).2) hx
  · intro x
    by_cases hx : x ∈ R
    · rw [eR.extendSubtype_apply_of_mem x hx]
      exact heR ⟨x, hx⟩
    · have hxU : eR.extendSubtype x ∉ U := by
        rw [eR.extendSubtype_apply_of_not_mem x hx]
        exact (eR.toCompl ⟨x, hx⟩).2
      have hxS : x ∈ S := by simpa [Finset.mem_union, hx] using Finset.eq_univ_iff_forall.mp hRS x
      have hxV : eR.extendSubtype x ∈ V := by
        simpa [Finset.mem_union, hxU] using Finset.eq_univ_iff_forall.mp hUV (eR.extendSubtype x)
      exact iff_of_true hxV hxS

private lemma classOn_conj_iff {t : ℕ} {R U : Finset (Fin t)} (e w : Equiv.Perm (Fin t))
    (hU : ∀ x, e x ∈ U ↔ x ∈ R) (hcard : U.card = R.card) (μ : YoungDiagram) :
    (MulAut.conj e w) ∈ classOn U μ ↔ w ∈ classOn R μ := by
  rw [classOn, classOn, Finset.mem_filter, Finset.mem_filter, groupOn, groupOn,
    Finset.mem_filter, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, restrictedCycle, MulAut.conj_apply,
    cycleType_conj, card_support_conj, hcard]
  refine and_congr_left' ?_
  constructor
  · intro h x hx
    have hh := h (e x) (fun hm => hx ((hU x).mp hm))
    rw [mul_apply, mul_apply, inv_def, e.symm_apply_apply] at hh
    exact e.injective hh
  · intro h x hx
    rw [mul_apply, mul_apply, inv_def, h _ (fun hm => hx (by simpa using (hU (e.symm x)).mpr hm))]
    exact e.apply_symm_apply x

private lemma fullCycle_conj {t : ℕ} (e w : Equiv.Perm (Fin t)) :
    fullCycle (MulAut.conj e w) = fullCycle w := by
  simp only [fullCycle, MulAut.conj_apply, cycleType_conj, card_support_conj]

private def goodProducts (mu nu tau : YoungDiagram) (R S : Finset (Fin tau.card)) :
    Finset (Equiv.Perm (Fin tau.card) × Equiv.Perm (Fin tau.card)) :=
  ((classOn R mu).product (classOn S nu)).filter
    (fun w => fullCycle (w.1 * w.2) = (tau.rowLens : Multiset ℕ))

private lemma goodProducts_card_eq (mu nu tau : YoungDiagram) (R S U V : Finset (Fin tau.card))
    (hRS : R ∪ S = Finset.univ) (hUV : U ∪ V = Finset.univ)
    (hR : R.card = U.card) (hS : S.card = V.card) :
    (goodProducts mu nu tau R S).card = (goodProducts mu nu tau U V).card := by
  obtain ⟨e, heU, heV⟩ := relabel_cover R S U V hRS hUV hR hS
  apply Finset.card_equiv ((MulAut.conj e).toEquiv.prodCongr (MulAut.conj e).toEquiv)
  rintro ⟨w₁, w₂⟩
  change (w₁, w₂) ∈ goodProducts mu nu tau R S ↔
    (MulAut.conj e w₁, MulAut.conj e w₂) ∈ goodProducts mu nu tau U V
  rw [goodProducts, goodProducts, Finset.mem_filter, Finset.mem_filter,
    Finset.product_eq_sprod, Finset.product_eq_sprod, Finset.mem_product, Finset.mem_product]
  simp only [classOn_conj_iff e w₁ heU hR.symm, classOn_conj_iff e w₂ heV hS.symm,
    ← map_mul, fullCycle_conj]

private abbrev PartialPair (t : ℕ) :=
  (Finset (Fin t) × Equiv.Perm (Fin t)) × (Finset (Fin t) × Equiv.Perm (Fin t))

private def supports {t : ℕ} (p : PartialPair t) := (p.1.1, p.2.1)

private def factors {t : ℕ} (p : PartialPair t) := (p.1.2, p.2.2)

private def product {t : ℕ} (p : PartialPair t) := p.1.2 * p.2.2

private def outputs (tau : YoungDiagram) : Finset (Equiv.Perm (Fin tau.card)) :=
  Finset.univ.filter (fun w => fullCycle w = (tau.rowLens : Multiset ℕ))

private lemma outputs_card_mul (tau : YoungDiagram) (hτ : 0 < tau.card) :
    (outputs tau).card * classZ tau = tau.card.factorial := by
  have h : classOn (Finset.univ : Finset (Fin tau.card)) tau = outputs tau := by
    ext w
    rw [classOn, groupOn, outputs, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter,
      restrictedCycle, Finset.card_univ, Fintype.card_fin]
    simp [fullCycle]
  rw [← h]
  exact classOn_card_mul _ tau hτ (by simp)

private def goodFactorizations (mu nu tau : YoungDiagram) : Finset (PartialPair tau.card) :=
  Finset.univ.filter (fun p => supports p ∈ coveringPairs tau.card mu.card nu.card ∧
    p.1.2 ∈ classOn p.1.1 mu ∧ p.2.2 ∈ classOn p.2.1 nu ∧ product p ∈ outputs tau)

private lemma goodFactorizations_count_outputs (mu nu tau : YoungDiagram) :
    (goodFactorizations mu nu tau).card = ∑ w ∈ outputs tau, factorizationCount mu nu tau w := by
  have hMap : (goodFactorizations mu nu tau : Set (PartialPair tau.card)).MapsTo product (outputs tau) := by
    intro p hp
    exact (Finset.mem_filter.mp hp).2.2.2.2
  rw [Finset.card_eq_sum_card_fiberwise hMap]
  apply Finset.sum_congr rfl
  intro w hw
  congr 1
  ext p
  simp only [goodFactorizations, Finset.mem_filter, Finset.mem_univ, true_and,
    supports, mem_coveringPairs, product]
  constructor
  · rintro ⟨⟨⟨ha, hb, hc⟩, hd, he, _⟩, hf⟩
    exact ⟨ha, hb, hc, hd, he, hf⟩
  · rintro ⟨ha, hb, hc, hd, he, rfl⟩
    exact ⟨⟨⟨ha, hb, hc⟩, hd, he, hw⟩, rfl⟩

private lemma goodFactorizations_count_supports (mu nu tau : YoungDiagram) :
    (goodFactorizations mu nu tau).card =
      ∑ p ∈ coveringPairs tau.card mu.card nu.card, (goodProducts mu nu tau p.1 p.2).card := by
  have hMap : (goodFactorizations mu nu tau : Set (PartialPair tau.card)).MapsTo supports
      (coveringPairs tau.card mu.card nu.card) := by
    intro p hp
    exact (Finset.mem_filter.mp hp).2.1
  rw [Finset.card_eq_sum_card_fiberwise hMap]
  apply Finset.sum_congr rfl
  rintro ⟨R, S⟩ hRS
  refine Finset.card_nbij' factors (fun w => ((R, w.1), (S, w.2))) ?_ ?_ ?_ ?_
  · intro p hp
    have ⟨hm, he⟩ := Finset.mem_filter.mp hp
    obtain ⟨_, h1, h2, hprod⟩ := Finset.mem_filter.mp hm |>.2
    have he1 := congrArg Prod.fst he
    have he2 := congrArg Prod.snd he
    change p.1.1 = R at he1
    change p.2.1 = S at he2
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨he1 ▸ h1, he2 ▸ h2⟩,
      (Finset.mem_filter.mp hprod).2⟩
  · intro w hw
    obtain ⟨hp, hc⟩ := Finset.mem_filter.mp hw
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hRS, h1, h2,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩⟩, rfl⟩
  · rintro ⟨⟨R', w₁⟩, ⟨S', w₂⟩⟩ hp
    have he := (Finset.mem_filter.mp hp).2
    change (R', S') = (R, S) at he
    cases Prod.mk.inj he with
    | intro he1 he2 => cases he1; cases he2; rfl
  · intro w _
    rfl

private def leftSupport (t r : ℕ) : Finset (Fin t) := Finset.univ.filter (fun i => i.val < r)

private def rightSupport (t s : ℕ) : Finset (Fin t) := Finset.univ.filter (fun i => t-s ≤ i.val)

private lemma leftSupport_card {t r : ℕ} (h : r ≤ t) : (leftSupport t r).card = r := by
  rw [leftSupport, Fin.card_filter_val_lt, min_eq_right h]

private lemma rightSupport_card {t s : ℕ} (h : s ≤ t) : (rightSupport t s).card = s := by
  have hc := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin t)))
    (fun i => i.val < t - s)
  have he : (Finset.univ : Finset (Fin t)).filter (fun i => ¬ i.val < t - s) = rightSupport t s := by
    ext i
    simp [rightSupport]
  rw [he, Fin.card_filter_val_lt, min_eq_right (Nat.sub_le t s), Finset.card_univ, Fintype.card_fin] at hc
  omega

private lemma standard_cover {t r s : ℕ} (h : t ≤ r + s) :
    leftSupport t r ∪ rightSupport t s = Finset.univ := by
  rw [Finset.eq_univ_iff_forall]
  intro i
  simp only [Finset.mem_union, leftSupport, rightSupport, Finset.mem_filter_univ]
  omega

private lemma coveringPairs_empty (mu nu tau : YoungDiagram)
    (hm : 0 < mu.card) (hn : 0 < nu.card) (ht : 0 < tau.card)
    (h : ¬OverlapRange mu.card nu.card tau.card) : coveringPairs tau.card mu.card nu.card = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  rintro ⟨R, S⟩ hp
  obtain ⟨hu, hR, hS⟩ := mem_coveringPairs.mp hp
  have hr := Finset.card_le_univ R
  have hs := Finset.card_le_univ S
  have ht' := Finset.card_union_le R S
  rw [hu, Finset.card_univ, Fintype.card_fin, hR, hS] at ht'
  exact h ⟨hm, hn, ht, by simpa [hR] using hr, by simpa [hS] using hs, ht'⟩

end CycleProbability

open CycleProbability

attribute [local instance] Classical.propDecidable

theorem solution (mu nu tau : YoungDiagram) (hmu : 0 < mu.card)
    (hnu : 0 < nu.card) (htau : 0 < tau.card) :
    (∀ h : OverlapRange mu.card nu.card tau.card,
      structureConstant mu nu tau = overlapCoefficient mu.card nu.card tau.card *
        classProductProbability mu nu tau h) ∧
    (¬ OverlapRange mu.card nu.card tau.card → structureConstant mu nu tau = 0) := by
  let T := outputs tau
  let C := coveringPairs tau.card mu.card nu.card
  have hcount : ((goodFactorizations mu nu tau).card : ℝ) =
      ∑ w ∈ T, (factorizationCount mu nu tau w : ℝ) := by
    exact_mod_cast goodFactorizations_count_outputs mu nu tau
  constructor
  · intro h
    have hbounds := h
    obtain ⟨_, _, _, hmt, hnt, htmn⟩ := hbounds
    let R := leftSupport tau.card mu.card
    let S := rightSupport tau.card nu.card
    let A := classOn R mu
    let B := classOn S nu
    let N := (goodProducts mu nu tau R S).card
    let D := (tau.card-mu.card).factorial * (tau.card-nu.card).factorial *
      (mu.card+nu.card-tau.card).factorial
    have hR : R.card = mu.card := leftSupport_card hmt
    have hS : S.card = nu.card := rightSupport_card hnt
    have hRS : R ∪ S = Finset.univ := standard_cover htmn
    have hsum : (goodFactorizations mu nu tau).card = C.card * N := by
      rw [goodFactorizations_count_supports]
      calc
        _ = ∑ _p ∈ C, N := by
          apply Finset.sum_congr rfl
          rintro ⟨U, V⟩ hp
          obtain ⟨hUV, hU, hV⟩ := mem_coveringPairs.mp hp
          exact goodProducts_card_eq mu nu tau U V R S hUV hRS (hU.trans hR.symm) (hV.trans hS.symm)
        _ = C.card * N := by simp
    have hsum' : ((goodFactorizations mu nu tau).card : ℝ) = (C.card : ℝ) * N := by
      exact_mod_cast hsum
    have hA : (A.card : ℝ) * classZ mu = mu.card.factorial := by
      exact_mod_cast classOn_card_mul R mu hmu hR
    have hB : (B.card : ℝ) * classZ nu = nu.card.factorial := by
      exact_mod_cast classOn_card_mul S nu hnu hS
    have hT : (T.card : ℝ) * classZ tau = tau.card.factorial := by
      exact_mod_cast outputs_card_mul tau htau
    have hD : (C.card : ℝ) * D = tau.card.factorial := by
      exact_mod_cast coveringPairs_factorials hmt hnt htmn
    have hC : (C.card : ℝ) ≠ 0 := by
      intro hz
      rw [hz, zero_mul] at hD
      exact (by positivity : (0 : ℝ) < tau.card.factorial).ne hD
    have hAB : (A.card : ℝ) * B.card ≠ 0 := by
      apply mul_ne_zero
      · intro hz
        rw [hz, zero_mul] at hA
        exact (by positivity : (0 : ℝ) < mu.card.factorial).ne hA
      · intro hz
        rw [hz, zero_mul] at hB
        exact (by positivity : (0 : ℝ) < nu.card.factorial).ne hB
    rw [overlapCoefficient, if_pos h]
    change ((classZ mu : ℝ) * classZ nu / classZ tau) *
        ((∑ w ∈ T, (factorizationCount mu nu tau w : ℝ)) / T.card) =
      ((mu.card.factorial : ℝ) * nu.card.factorial / D) * ((N : ℝ) / ((A.card : ℝ) * B.card))
    rw [← hcount, hsum', div_mul_div_comm, div_mul_div_comm, mul_comm (classZ tau : ℝ), hT, ← hD,
      ← hA, ← hB]
    calc
      _ = (((classZ mu : ℝ) * classZ nu * N) * C.card) / ((D : ℝ) * C.card) := by
        congr 1 <;> ring
      _ = ((classZ mu : ℝ) * classZ nu * N) / D := mul_div_mul_right _ _ hC
      _ = (((classZ mu : ℝ) * classZ nu * N) * ((A.card : ℝ) * B.card)) / (D * (A.card * (B.card : ℝ))) :=
        (mul_div_mul_right _ _ hAB).symm
      _ = _ := by
        congr 1
        ring
  · intro h
    have hz : (goodFactorizations mu nu tau).card = 0 := by
      rw [goodFactorizations_count_supports, coveringPairs_empty mu nu tau hmu hnu htau h, Finset.sum_empty]
    change ((classZ mu : ℝ) * classZ nu / classZ tau) *
        ((∑ w ∈ T, (factorizationCount mu nu tau w : ℝ)) / T.card) = 0
    rw [← hcount, hz]
    simp
