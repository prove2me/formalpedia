-- Prove2me | solution 1 for PigeonholeDesign.Matching.discrepancyOn_le_hierarchical
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T01:53:44.055801+00:00
-- url     : https://prove2.me/submissions/8a822d09-de4f-4498-a89b-c4d51a8fbe3e

import Mathlib
import Definitions.hex_51.hex_75.Def_PigeonholeDesign_Upper_Setting

open PigeonholeDesign.Upper

namespace HierMatchAux

variable {E : Type*} [PseudoMetricSpace E] {T : ℕ} (x : Fin T → E) (w : Fin T → Bool)

lemma card_sub (R : Finset (Fin T)) (c : Bool) :
    Fintype.card {t // t ∈ R ∧ w t = c} = (R.filter (fun t => w t = c)).card := by
  rw [Fintype.card_subtype]
  congr 1; ext t; simp

lemma discOn_le (R : Finset (Fin T)) (e : {t // t ∈ R ∧ w t = false} ≃ {t // t ∈ R ∧ w t = true}) :
    discrepancyOn x w R ≤ ∑ a : {t // t ∈ R ∧ w t = false}, dist (x a) (x (e a)) := by
  unfold discrepancyOn
  exact ciInf_le ⟨0, by rintro _ ⟨e, rfl⟩; exact Finset.sum_nonneg (fun _ _ => (dist_nonneg : (0:ℝ) ≤ _))⟩ e

lemma discOn_empty : discrepancyOn x w (∅ : Finset (Fin T)) ≤ 0 := by
  have h : Fintype.card {t // t ∈ (∅ : Finset (Fin T)) ∧ w t = false} =
      Fintype.card {t // t ∈ (∅ : Finset (Fin T)) ∧ w t = true} := by
    rw [card_sub, card_sub]; simp
  refine (discOn_le x w ∅ (Fintype.equivOfCardEq h)).trans (le_of_eq ?_)
  apply Finset.sum_eq_zero
  rintro ⟨t, ht⟩; simp at ht

lemma card_filter_erase (R : Finset (Fin T)) (a : Fin T) (ha : a ∈ R) (p : Fin T → Prop)
    [DecidablePred p] :
    (R.filter p).card = ((R.erase a).filter p).card + if p a then 1 else 0 := by
  rw [Finset.filter_erase]
  by_cases hp : p a
  · rw [if_pos hp, Finset.card_erase_of_mem (by simp [ha, hp])]
    have : 0 < (R.filter p).card := Finset.card_pos.2 ⟨a, by simp [ha, hp]⟩
    omega
  · rw [if_neg hp, Finset.erase_eq_of_notMem (by simp [hp])]; simp

lemma discOn_step (R : Finset (Fin T)) (a b : Fin T) (ha : a ∈ R) (hb : b ∈ R)
    (hwa : w a = false) (hwb : w b = true)
    (hbal : (R.filter (fun t => w t = false)).card = (R.filter (fun t => w t = true)).card) :
    discrepancyOn x w R ≤ dist (x a) (x b) + discrepancyOn x w ((R.erase a).erase b) := by
  have hab : a ≠ b := by rintro rfl; rw [hwa] at hwb; exact absurd hwb (by simp)
  have hbR : b ∈ R.erase a := Finset.mem_erase.2 ⟨hab.symm, hb⟩
  have hc1 := card_filter_erase R a ha (fun t => w t = false)
  have hc2 := card_filter_erase (R.erase a) b hbR (fun t => w t = false)
  have hc3 := card_filter_erase R a ha (fun t => w t = true)
  have hc4 := card_filter_erase (R.erase a) b hbR (fun t => w t = true)
  simp only [hwa, hwb, if_true, Bool.false_eq_true, Bool.true_eq_false, if_false] at hc1 hc2 hc3 hc4
  have hcard' : Fintype.card {t // t ∈ ((R.erase a).erase b) ∧ w t = false} =
      Fintype.card {t // t ∈ ((R.erase a).erase b) ∧ w t = true} := by
    rw [card_sub, card_sub]; omega
  have : Nonempty ({t // t ∈ ((R.erase a).erase b) ∧ w t = false} ≃ {t // t ∈ ((R.erase a).erase b) ∧ w t = true}) :=
    ⟨Fintype.equivOfCardEq hcard'⟩
  obtain ⟨e0, he0⟩ := exists_eq_ciInf_of_finite
    (f := fun e : {t // t ∈ ((R.erase a).erase b) ∧ w t = false} ≃ {t // t ∈ ((R.erase a).erase b) ∧ w t = true} =>
      ∑ a : {t // t ∈ ((R.erase a).erase b) ∧ w t = false}, dist (x a) (x (e a)))
  have hmem : ∀ f : {t // t ∈ R ∧ w t = false}, f.1 ≠ a → f.1 ∈ ((R.erase a).erase b) := by
    intro f hf
    refine Finset.mem_erase.2 ⟨?_, Finset.mem_erase.2 ⟨hf, f.2.1⟩⟩
    rintro h; have := f.2.2; rw [h, hwb] at this; exact absurd this (by simp)
  have hsubR : ∀ t, t ∈ ((R.erase a).erase b) → t ∈ R := fun t ht =>
    (Finset.mem_erase.1 (Finset.mem_erase.1 ht).2).2
  let g : {t // t ∈ R ∧ w t = false} → {t // t ∈ R ∧ w t = true} := fun f =>
    if h : f.1 = a then ⟨b, hb, hwb⟩ else
      ⟨(e0 ⟨f.1, hmem f h, f.2.2⟩).1, hsubR _ (e0 ⟨f.1, hmem f h, f.2.2⟩).2.1,
        (e0 ⟨f.1, hmem f h, f.2.2⟩).2.2⟩
  have hb_notin : ∀ y : {t // t ∈ ((R.erase a).erase b) ∧ w t = true}, y.1 ≠ b := by
    intro y hy; have := y.2.1; rw [hy] at this; simp at this
  have ginj : Function.Injective g := by
    intro f1 f2 h
    by_cases h1 : f1.1 = a <;> by_cases h2 : f2.1 = a
    · exact Subtype.ext (h1.trans h2.symm)
    · simp only [g, dif_pos h1, dif_neg h2] at h
      exact absurd (congrArg Subtype.val h).symm (hb_notin _)
    · simp only [g, dif_pos h2, dif_neg h1] at h
      exact absurd (congrArg Subtype.val h) (hb_notin _)
    · simp only [g, dif_neg h1, dif_neg h2] at h
      have h' := congrArg Subtype.val h
      simp only at h'
      have := e0.injective (Subtype.ext h')
      exact Subtype.ext (by simpa using congrArg Subtype.val this)
  have hcard : Fintype.card {t // t ∈ R ∧ w t = false} = Fintype.card {t // t ∈ R ∧ w t = true} := by
    rw [card_sub, card_sub]; exact hbal
  let e : {t // t ∈ R ∧ w t = false} ≃ {t // t ∈ R ∧ w t = true} :=
    Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).2 ⟨ginj, hcard⟩)
  refine (discOn_le x w R e).trans (le_of_eq ?_)
  have ha' : a ∈ R ∧ w a = false := ⟨ha, hwa⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨a, ha'⟩ : {t // t ∈ R ∧ w t = false}))]
  congr 1
  · simp [e, g]
  · unfold discrepancyOn
    rw [← he0]
    refine Finset.sum_bij' (fun f hf => ⟨f.1, hmem f (fun h => by
        simp at hf; exact hf (Subtype.ext h)), f.2.2⟩)
      (fun f _ => ⟨f.1, hsubR _ f.2.1, f.2.2⟩) ?_ ?_ ?_ ?_ ?_
    · intros; exact Finset.mem_univ _
    · intro f _
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq]
      intro h
      have := f.2.1; rw [congrArg Subtype.val h] at this; simp at this
    · intros; rfl
    · intros; rfl
    · intro f hf
      have hfa : f.1 ≠ a := fun h => by simp at hf; exact hf (Subtype.ext h)
      simp [e, g, dif_neg hfa]


section Lvl
variable {κ : Type*} [DecidableEq κ]

/-- the imbalance sum at one level -/
noncomputable def lvl (key : Fin T → κ) (R : Finset (Fin T)) : ℝ :=
  ∑ v ∈ R.image key, |((R.filter (fun t => key t = v ∧ w t = false)).card : ℝ) -
        (R.filter (fun t => key t = v ∧ w t = true)).card|

lemma lvl_eq_sum (key : Fin T → κ) (R S : Finset (Fin T)) (hS : S ⊆ R) :
    lvl w key S = ∑ v ∈ R.image key, |((S.filter (fun t => key t = v ∧ w t = false)).card : ℝ) -
        (S.filter (fun t => key t = v ∧ w t = true)).card| := by
  unfold lvl
  apply Finset.sum_subset (Finset.image_subset_image hS)
  intro v _ hv
  have h1 : S.filter (fun t => key t = v ∧ w t = false) = ∅ := by
    ext t; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
    intro ht hk; exact absurd (Finset.mem_image.2 ⟨t, ht, hk⟩) hv
  have h2 : S.filter (fun t => key t = v ∧ w t = true) = ∅ := by
    ext t; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
    intro ht hk; exact absurd (Finset.mem_image.2 ⟨t, ht, hk⟩) hv
  simp [h1, h2]

lemma cnt_erase2 (R : Finset (Fin T)) (a b : Fin T) (ha : a ∈ R) (hb : b ∈ R) (hab : a ≠ b)
    (p : Fin T → Prop) [DecidablePred p] :
    ((R.filter p).card : ℝ) = (((R.erase a).erase b).filter p).card + (if p a then 1 else 0) +
      (if p b then 1 else 0) := by
  have h1 := card_filter_erase R a ha p
  have h2 := card_filter_erase (R.erase a) b (Finset.mem_erase.2 ⟨hab.symm, hb⟩) p
  rw [h1, h2]; push_cast; split_ifs <;> simp

lemma lvl_erase_same (key : Fin T → κ) (R : Finset (Fin T)) (a b : Fin T) (ha : a ∈ R)
    (hb : b ∈ R) (hwa : w a = false) (hwb : w b = true) (hk : key a = key b) :
    lvl w key ((R.erase a).erase b) = lvl w key R := by
  have hab : a ≠ b := by rintro rfl; rw [hwa] at hwb; exact absurd hwb (by simp)
  rw [lvl_eq_sum w key R _ ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))]
  unfold lvl
  apply Finset.sum_congr rfl
  intro v _
  rw [cnt_erase2 R a b ha hb hab (fun t => key t = v ∧ w t = false),
    cnt_erase2 R a b ha hb hab (fun t => key t = v ∧ w t = true)]
  simp only [hwa, hwb, and_true, and_false, if_false, Bool.false_eq_true, Bool.true_eq_false, hk]
  congr 1; ring

lemma lvl_erase_sep (key : Fin T → κ) (R : Finset (Fin T)) (a b : Fin T) (ha : a ∈ R)
    (hb : b ∈ R) (hwa : w a = false) (hwb : w b = true)
    (hsep : ∀ a' ∈ R, ∀ b' ∈ R, w a' = false → w b' = true → key a' ≠ key b') :
    lvl w key ((R.erase a).erase b) + 2 = lvl w key R := by
  have hab : a ≠ b := by rintro rfl; rw [hwa] at hwb; exact absurd hwb (by simp)
  have hkab : key a ≠ key b := hsep a ha b hb hwa hwb
  rw [lvl_eq_sum w key R _ ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))]
  unfold lvl
  have hva : key a ∈ R.image key := Finset.mem_image_of_mem _ ha
  have hvb : key b ∈ R.image key := Finset.mem_image_of_mem _ hb
  have key_eq : ∀ v ∈ R.image key,
      |((R.filter (fun t => key t = v ∧ w t = false)).card : ℝ) -
        (R.filter (fun t => key t = v ∧ w t = true)).card| =
      |((((R.erase a).erase b).filter (fun t => key t = v ∧ w t = false)).card : ℝ) -
        (((R.erase a).erase b).filter (fun t => key t = v ∧ w t = true)).card| +
        ((if v = key a then 1 else 0) + (if v = key b then 1 else 0)) := by
    intro v _
    have e1 := cnt_erase2 R a b ha hb hab (fun t => key t = v ∧ w t = false)
    have e2 := cnt_erase2 R a b ha hb hab (fun t => key t = v ∧ w t = true)
    simp only [hwa, hwb, and_true, and_false, if_false, Bool.false_eq_true,
      Bool.true_eq_false] at e1 e2
    by_cases hva' : v = key a
    · subst hva'
      have hz : ((R.filter (fun t => key t = key a ∧ w t = true)).card : ℝ) = 0 := by
        norm_cast; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        rintro t ht ⟨hk, hw⟩; exact hsep a ha t ht hwa hw hk.symm
      simp only [if_neg (Ne.symm hkab), if_neg hkab, add_zero, ↓reduceIte] at e1 e2 ⊢
      rw [hz] at e2
      rw [e1, hz, ← e2, sub_zero, sub_zero, abs_of_nonneg (by positivity),
        abs_of_nonneg (by positivity)]
    · by_cases hvb' : v = key b
      · subst hvb'
        have hz : ((R.filter (fun t => key t = key b ∧ w t = false)).card : ℝ) = 0 := by
          norm_cast; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          rintro t ht ⟨hk, hw⟩; exact hsep t ht b hb hw hwb hk
        simp only [if_neg hva', if_neg hkab, add_zero, ↓reduceIte] at e1 e2 ⊢
        rw [hz] at e1
        rw [e2, hz, ← e1]
        rw [zero_sub, zero_sub, abs_neg, abs_neg, abs_of_nonneg (by positivity),
          abs_of_nonneg (by positivity)]; ring
      · rw [e1, e2, if_neg hva', if_neg hvb']
        simp only [if_neg (Ne.symm hva'), if_neg (Ne.symm hvb'), add_zero]
  rw [Finset.sum_congr rfl key_eq, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_ite_eq' _ _ (fun _ => (1 : ℝ)), Finset.sum_ite_eq' _ _ (fun _ => (1 : ℝ)),
    if_pos hva, if_pos hvb]
  ring

end Lvl

end HierMatchAux

open HierMatchAux in
theorem solution {E κ : Type*} [PseudoMetricSpace E] [DecidableEq κ] {T : ℕ}
    (x : Fin T → E) (w : Fin T → Bool) (R : Finset (Fin T)) (J : ℕ) (key : ℕ → Fin T → κ)
    (δ : ℕ → ℝ)
    (hnest : ∀ j t s, key j t = key j s → key (j + 1) t = key (j + 1) s)
    (htop : ∀ t s, key J t = key J s)
    (hδ : ∀ j t s, t ∈ R → s ∈ R → key j t = key j s → dist (x t) (x s) ≤ δ j)
    (hbal : (R.filter (fun t => w t = false)).card = (R.filter (fun t => w t = true)).card) :
    discrepancyOn x w R ≤ (δ 0 * R.card + ∑ j ∈ Finset.range J, δ (j + 1) *
      ∑ v ∈ R.image (key j), |((R.filter (fun t => key j t = v ∧ w t = false)).card : ℝ) -
        (R.filter (fun t => key j t = v ∧ w t = true)).card|) / 2 := by
  classical
  induction h : R.card using Nat.strong_induction_on generalizing R with
  | _ n ih =>
  rw [← h]
  change discrepancyOn x w R ≤ (δ 0 * R.card + ∑ j ∈ Finset.range J, δ (j + 1) *
      lvl w (key j) R) / 2
  rcases R.eq_empty_or_nonempty with hR | ⟨t0, ht0⟩
  · subst hR
    refine (discOn_empty x w).trans (le_of_eq ?_)
    simp [lvl]
  have hδ0 : ∀ j, 0 ≤ δ j := fun j => (dist_nonneg).trans (hδ j t0 t0 ht0 ht0 rfl)
  have hsplit : (R.filter (fun t => w t = false)).card + (R.filter (fun t => w t = true)).card =
      R.card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.2 (fun t _ h1 h2 => by
      rw [h1] at h2; exact absurd h2 (by simp)))]
    congr 1; ext t; simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h; cases hw : w t
      · exact Or.inl ⟨h, rfl⟩
      · exact Or.inr ⟨h, rfl⟩
  have hpos : 0 < R.card := Finset.card_pos.2 ⟨t0, ht0⟩
  obtain ⟨a0, ha0⟩ : (R.filter (fun t => w t = false)).Nonempty := by
    rw [← Finset.card_pos]; omega
  obtain ⟨b0, hb0⟩ : (R.filter (fun t => w t = true)).Nonempty := by
    rw [← Finset.card_pos]; omega
  rw [Finset.mem_filter] at ha0 hb0
  have hP : ∃ j, ∃ a ∈ R, ∃ b ∈ R, w a = false ∧ w b = true ∧ key j a = key j b :=
    ⟨J, a0, ha0.1, b0, hb0.1, ha0.2, hb0.2, htop _ _⟩
  set js := Nat.find hP with hjs
  obtain ⟨a, ha, b, hb, hwa, hwb, hkab⟩ := Nat.find_spec hP
  have hjsJ : js ≤ J := Nat.find_min' hP ⟨a0, ha0.1, b0, hb0.1, ha0.2, hb0.2, htop _ _⟩
  have hsep : ∀ j < js, ∀ a' ∈ R, ∀ b' ∈ R, w a' = false → w b' = true →
      key j a' ≠ key j b' := by
    intro j hj a' ha' b' hb' h1 h2 hk
    exact Nat.find_min hP hj ⟨a', ha', b', hb', h1, h2, hk⟩
  have hsame : ∀ j, js ≤ j → key j a = key j b := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact hkab
    | succ j _ ihj => exact hnest j a b ihj
  have hab : a ≠ b := by rintro rfl; rw [hwa] at hwb; exact absurd hwb (by simp)
  set R' := (R.erase a).erase b with hR'
  have hcR : (R.card : ℝ) = R'.card + 2 := by
    rw [hR', Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hab.symm, hb⟩),
      Finset.card_erase_of_mem ha]
    have : 2 ≤ R.card := by
      have := Finset.card_le_card (show ({a, b} : Finset (Fin T)) ⊆ R by
        intro t ht; simp at ht; rcases ht with rfl | rfl <;> assumption)
      rw [Finset.card_pair hab] at this; exact this
    push_cast [Nat.cast_sub (show 1 ≤ R.card by omega),
      Nat.cast_sub (show 1 ≤ R.card - 1 by omega)]
    ring
  have hbal' : (R'.filter (fun t => w t = false)).card = (R'.filter (fun t => w t = true)).card := by
    have e1 := cnt_erase2 R a b ha hb hab (fun t => w t = false)
    have e2 := cnt_erase2 R a b ha hb hab (fun t => w t = true)
    simp only [hwa, hwb, if_true, Bool.false_eq_true, Bool.true_eq_false, if_false] at e1 e2
    have : ((R.filter (fun t => w t = false)).card : ℝ) = (R.filter (fun t => w t = true)).card := by
      exact_mod_cast hbal
    have : ((R'.filter (fun t => w t = false)).card : ℝ) = (R'.filter (fun t => w t = true)).card := by
      linarith
    exact_mod_cast this
  have hR'card : R'.card < n := by
    have : (R'.card : ℝ) < R.card := by linarith
    rw [← h]; exact_mod_cast this
  have hIH := ih R'.card hR'card R' (fun j t s ht hs hk => hδ j t s
    ((Finset.mem_erase.1 (Finset.mem_erase.1 ht).2).2)
    ((Finset.mem_erase.1 (Finset.mem_erase.1 hs).2).2) hk) hbal' rfl
  change discrepancyOn x w R' ≤ (δ 0 * R'.card + ∑ j ∈ Finset.range J, δ (j + 1) *
      lvl w (key j) R') / 2 at hIH
  have hstep := discOn_step x w R a b ha hb hwa hwb hbal
  have hd : dist (x a) (x b) ≤ δ js := hδ js a b ha hb hkab
  have hlvl : ∀ j, lvl w (key j) R = lvl w (key j) R' + if j < js then 2 else 0 := by
    intro j
    split_ifs with hj
    · exact (lvl_erase_sep w (key j) R a b ha hb hwa hwb (hsep j hj)).symm
    · rw [add_zero]; exact (lvl_erase_same w (key j) R a b ha hb hwa hwb
        (hsame j (not_lt.1 hj))).symm
  have hsum : ∑ j ∈ Finset.range J, δ (j + 1) * lvl w (key j) R =
      ∑ j ∈ Finset.range J, δ (j + 1) * lvl w (key j) R' +
        ∑ j ∈ Finset.range J, δ (j + 1) * (if j < js then 2 else 0) := by
    rw [← Finset.sum_add_distrib]; congr 1; ext j; rw [hlvl j]; ring
  have hextra : δ js ≤ δ 0 + (∑ j ∈ Finset.range J, δ (j + 1) * (if j < js then 2 else 0)) / 2 := by
    have hnn : ∀ j ∈ Finset.range J, 0 ≤ δ (j + 1) * (if j < js then (2 : ℝ) else 0) := by
      intro j _; split_ifs <;> nlinarith [hδ0 (j + 1)]
    rcases Nat.eq_zero_or_pos js with h0 | h0
    · have h1 : δ js = δ 0 := by rw [h0]
      have := Finset.sum_nonneg hnn; linarith
    · have hmem : js - 1 ∈ Finset.range J := Finset.mem_range.2 (by omega)
      have := Finset.single_le_sum hnn hmem
      rw [if_pos (by omega), Nat.sub_add_cancel h0] at this
      linarith [hδ0 0]
  calc discrepancyOn x w R ≤ dist (x a) (x b) + discrepancyOn x w R' := hstep
    _ ≤ δ js + (δ 0 * R'.card + ∑ j ∈ Finset.range J, δ (j + 1) * lvl w (key j) R') / 2 := by
        linarith
    _ ≤ _ := by rw [hsum, hcR]; linarith
