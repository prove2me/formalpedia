-- Prove2me | solution 1 for IdentifyControl.KR.theorem_2_3_mono
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T11:01:23.329481+00:00
-- url     : https://prove2.me/submissions/ee651231-6350-4aff-bf84-1927f10d89fb

import Definitions.hex_1b.hex_04.Def_IdentifyControl_KRBiased

set_option autoImplicit false

-- ===== Solutions/IC41A.lean =====
section

set_option autoImplicit false

/-! # Biased measures on finite universes: product formula and elementary bounds -/

namespace IC41

open IdentifyControl.KR Finset

section general
variable {α : Type} [DecidableEq α]

/-- weight of a set `H ⊆ S` -/
noncomputable def w (p : ℝ) (S H : Finset α) : ℝ := p ^ H.card * (1 - p) ^ (S.card - H.card)

lemma muS_eq (p : ℝ) (S : Finset α) (𝓗 : Finset (Finset α)) :
    muS p S 𝓗 = ∑ H ∈ S.powerset.filter (· ∈ 𝓗), w p S H := by
  unfold muS w
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext H; simp [and_comm]

lemma muS_eq_ite (p : ℝ) (S : Finset α) (𝓗 : Finset (Finset α)) :
    muS p S 𝓗 = ∑ H ∈ S.powerset, if H ∈ 𝓗 then w p S H else 0 := by
  rw [muS_eq, Finset.sum_filter]

lemma muS_pfilter (p : ℝ) (S : Finset α) (P : Finset α → Prop) [DecidablePred P] :
    muS p S (S.powerset.filter P) = ∑ H ∈ S.powerset, if P H then w p S H else 0 := by
  rw [muS_eq_ite]
  apply Finset.sum_congr rfl
  intro H hH
  simp only [Finset.mem_filter, hH, true_and]

lemma w_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (S H : Finset α) : 0 ≤ w p S H := by
  unfold w
  exact mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (by linarith) _)

lemma sum_w (p : ℝ) (S : Finset α) : ∑ H ∈ S.powerset, w p S H = 1 := by
  unfold w
  rw [Finset.sum_pow_mul_eq_add_pow]
  simp

lemma muS_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (S : Finset α) (𝓗 : Finset (Finset α)) :
    0 ≤ muS p S 𝓗 := by
  rw [muS_eq]
  exact Finset.sum_nonneg (fun H _ => w_nonneg hp0 hp1 S H)

lemma muS_le_muS {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (S : Finset α) {𝓗 𝓗' : Finset (Finset α)}
    (h : ∀ H, H ⊆ S → H ∈ 𝓗 → H ∈ 𝓗') : muS p S 𝓗 ≤ muS p S 𝓗' := by
  rw [muS_eq_ite, muS_eq_ite]
  apply Finset.sum_le_sum
  intro H hH
  rw [Finset.mem_powerset] at hH
  by_cases h1 : H ∈ 𝓗
  · rw [if_pos h1, if_pos (h H hH h1)]
  · rw [if_neg h1]
    split_ifs
    · exact w_nonneg hp0 hp1 S H
    · exact le_rfl

lemma muS_congr (p : ℝ) (S : Finset α) {𝓗 𝓗' : Finset (Finset α)}
    (h : ∀ H, H ⊆ S → (H ∈ 𝓗 ↔ H ∈ 𝓗')) : muS p S 𝓗 = muS p S 𝓗' := by
  rw [muS_eq_ite, muS_eq_ite]
  apply Finset.sum_congr rfl
  intro H hH
  rw [Finset.mem_powerset] at hH
  by_cases h1 : H ∈ 𝓗
  · rw [if_pos h1, if_pos ((h H hH).1 h1)]
  · rw [if_neg h1, if_neg (fun h2 => h1 ((h H hH).2 h2))]

lemma muS_le_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (S : Finset α) (𝓗 : Finset (Finset α)) :
    muS p S 𝓗 ≤ 1 := by
  rw [muS_eq_ite, ← sum_w p S]
  apply Finset.sum_le_sum
  intro H _
  split_ifs
  · exact le_rfl
  · exact w_nonneg hp0 hp1 S H

/-- the measure of the complement -/
lemma muS_compl (p : ℝ) (S : Finset α) (𝓗 : Finset (Finset α)) :
    muS p S (S.powerset.filter (· ∉ 𝓗)) = 1 - muS p S 𝓗 := by
  rw [muS_pfilter, muS_eq_ite, ← sum_w p S, eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro H _
  by_cases h : H ∈ 𝓗 <;> simp [h]

lemma muS_union_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (S : Finset α) (𝓗₁ 𝓗₂ : Finset (Finset α)) :
    muS p S (𝓗₁ ∪ 𝓗₂) ≤ muS p S 𝓗₁ + muS p S 𝓗₂ := by
  rw [muS_eq_ite, muS_eq_ite, muS_eq_ite, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro H _
  have := w_nonneg hp0 hp1 S H
  by_cases h1 : H ∈ 𝓗₁ <;> by_cases h2 : H ∈ 𝓗₂ <;> simp [h1, h2] <;> linarith

lemma muS_inter_ge {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (S : Finset α) (𝓗₁ 𝓗₂ : Finset (Finset α)) :
    muS p S 𝓗₁ + muS p S 𝓗₂ - 1 ≤ muS p S (𝓗₁ ∩ 𝓗₂) := by
  rw [muS_eq_ite, muS_eq_ite, muS_eq_ite, ← sum_w p S, sub_le_iff_le_add, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro H _
  have := w_nonneg hp0 hp1 S H
  by_cases h1 : H ∈ 𝓗₁ <;> by_cases h2 : H ∈ 𝓗₂ <;> simp [h1, h2] <;> linarith

lemma muS_sdiff {p : ℝ} (S : Finset α) {𝓗 𝓗' : Finset (Finset α)} (h : 𝓗' ⊆ 𝓗) :
    muS p S (𝓗 \ 𝓗') = muS p S 𝓗 - muS p S 𝓗' := by
  rw [eq_sub_iff_add_eq, muS_eq_ite, muS_eq_ite, muS_eq_ite, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro H _
  by_cases h1 : H ∈ 𝓗'
  · simp [h1, h h1]
  · simp [h1]

/-- **product formula** for a universe split into two disjoint parts -/
lemma muS_prod (p : ℝ) (A B : Finset α) (hAB : Disjoint A B) (𝓖 : Finset (Finset α)) :
    muS p (A ∪ B) 𝓖 =
      ∑ U ∈ A.powerset, w p A U * muS p B (B.powerset.filter fun D => U ∪ D ∈ 𝓖) := by
  have hR : ∀ U ∈ A.powerset, w p A U * muS p B (B.powerset.filter fun D => U ∪ D ∈ 𝓖) =
      ∑ D ∈ B.powerset, if U ∪ D ∈ 𝓖 then w p A U * w p B D else 0 := by
    intro U _
    rw [muS_pfilter, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro D _
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hR, ← Finset.sum_product', muS_eq_ite]
  apply Finset.sum_nbij' (fun H => (H ∩ A, H ∩ B)) (fun x => x.1 ∪ x.2)
  · intro H hH
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_powerset]
    exact ⟨Finset.inter_subset_right, Finset.inter_subset_right⟩
  · intro x hx
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_powerset] at hx ⊢
    exact Finset.union_subset_union hx.1 hx.2
  · intro H hH
    simp only [Finset.mem_coe, Finset.mem_powerset] at hH
    rw [← Finset.inter_union_distrib_left]
    exact Finset.inter_eq_left.2 hH
  · intro x hx
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_powerset] at hx
    have h1 : (x.1 ∪ x.2) ∩ A = x.1 := by
      rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.2 hx.1]
      have : x.2 ∩ A = ∅ := by
        rw [← Finset.disjoint_iff_inter_eq_empty]
        exact (hAB.mono_right hx.2).symm
      rw [this, Finset.union_empty]
    have h2 : (x.1 ∪ x.2) ∩ B = x.2 := by
      rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.2 hx.2]
      have : x.1 ∩ B = ∅ := by
        rw [← Finset.disjoint_iff_inter_eq_empty]
        exact hAB.mono_left hx.1
      rw [this, Finset.empty_union]
    rw [h1, h2]
  · intro H hH
    simp only [Finset.mem_coe, Finset.mem_powerset] at hH
    have hU : H ∩ A ∪ H ∩ B = H := by
      rw [← Finset.inter_union_distrib_left]; exact Finset.inter_eq_left.2 hH
    simp only [hU]
    split_ifs
    · unfold w
      have hc : H.card = (H ∩ A).card + (H ∩ B).card := by
        rw [← Finset.card_union_of_disjoint, hU]
        exact hAB.mono Finset.inter_subset_right Finset.inter_subset_right
      have hcA : (H ∩ A).card ≤ A.card := Finset.card_le_card Finset.inter_subset_right
      have hcB : (H ∩ B).card ≤ B.card := Finset.card_le_card Finset.inter_subset_right
      rw [Finset.card_union_of_disjoint hAB, hc]
      rw [show A.card + B.card - ((H ∩ A).card + (H ∩ B).card) =
        (A.card - (H ∩ A).card) + (B.card - (H ∩ B).card) by omega, pow_add, pow_add]
      ring
    · rfl

/-- membership depending only on the part inside `B₁` -/
lemma muS_indep (p : ℝ) (B₁ B₂ : Finset α) (hB : Disjoint B₁ B₂) (𝓚 : Finset (Finset α))
    (h : ∀ D, D ⊆ B₁ ∪ B₂ → (D ∈ 𝓚 ↔ D ∩ B₁ ∈ 𝓚)) :
    muS p (B₁ ∪ B₂) 𝓚 = muS p B₁ 𝓚 := by
  rw [muS_prod p B₁ B₂ hB, muS_eq_ite]
  apply Finset.sum_congr rfl
  intro H hH
  rw [Finset.mem_powerset] at hH
  have : ∀ E, E ⊆ B₂ → (H ∪ E ∈ 𝓚 ↔ H ∈ 𝓚) := by
    intro E hE
    have hsub : H ∪ E ⊆ B₁ ∪ B₂ := Finset.union_subset_union hH hE
    rw [h _ hsub]
    have : (H ∪ E) ∩ B₁ = H := by
      rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.2 hH]
      have : E ∩ B₁ = ∅ := by
        rw [← Finset.disjoint_iff_inter_eq_empty]
        exact (hB.mono_right hE).symm
      rw [this, Finset.union_empty]
    rw [this]
  by_cases hK : H ∈ 𝓚
  · rw [if_pos hK]
    have : B₂.powerset.filter (fun E => H ∪ E ∈ 𝓚) = B₂.powerset := by
      apply Finset.filter_true_of_mem
      intro E hE
      exact (this E (Finset.mem_powerset.1 hE)).2 hK
    rw [this]
    have h1 : muS p B₂ B₂.powerset = 1 := by
      rw [muS_eq_ite, ← sum_w p B₂]
      apply Finset.sum_congr rfl
      intro E hE; rw [if_pos hE]
    rw [h1, mul_one]
  · rw [if_neg hK]
    have : B₂.powerset.filter (fun E => H ∪ E ∈ 𝓚) = ∅ := by
      apply Finset.filter_false_of_mem
      intro E hE
      exact fun h' => hK ((this E (Finset.mem_powerset.1 hE)).1 h')
    rw [this]
    simp [muS]

end general

section finN
variable {N : ℕ}

lemma muS_univ (p : ℝ) (𝓕 : Finset (Finset (Fin N))) : muS p Finset.univ 𝓕 = muP p 𝓕 := by
  unfold muS muP
  rw [Finset.card_univ, Fintype.card_fin]
  congr 1
  apply Finset.filter_true_of_mem
  intro F _; exact Finset.subset_univ F

end finN

end IC41

end

-- ===== Solutions/IC41M.lean =====
section

set_option autoImplicit false

/-! # Russo–Margulis, monotone part: `μ_p` of a monotone family is non-decreasing in `p` -/

namespace IC41

open IdentifyControl.KR Finset

variable {α : Type} [DecidableEq α]

lemma muS_single_split (p : ℝ) (a : α) (S : Finset α) (ha : a ∉ S) (𝓗 : Finset (Finset α)) :
    muS p (insert a S) 𝓗 = (1 - p) * muS p S (S.powerset.filter fun D => D ∈ 𝓗) +
      p * muS p S (S.powerset.filter fun D => insert a D ∈ 𝓗) := by
  have hdis : Disjoint ({a} : Finset α) S := Finset.disjoint_singleton_left.2 ha
  have hps : ({a} : Finset α).powerset = {∅, {a}} := by
    ext U; simp [Finset.subset_singleton_iff]
  rw [Finset.insert_eq, muS_prod p {a} S hdis, hps, Finset.sum_pair
    (by simp : (∅ : Finset α) ≠ {a})]
  simp only [w, Finset.card_empty, Finset.card_singleton, pow_zero, Nat.sub_zero, pow_one, one_mul,
    Nat.sub_self, mul_one, Finset.empty_union]
  congr 2

theorem mono_main (S : Finset α) : ∀ (𝓗 : Finset (Finset α)),
    (∀ F ∈ 𝓗, ∀ G, G ⊆ S → F ⊆ G → G ∈ 𝓗) → ∀ {p q : ℝ}, 0 ≤ p → p ≤ q → q ≤ 1 →
    muS p S 𝓗 ≤ muS q S 𝓗 := by
  induction S using Finset.induction_on with
  | empty =>
    intro 𝓗 _ p q _ _ _
    by_cases h : (∅ : Finset α) ∈ 𝓗
    · have e : ∀ r : ℝ, muS r ∅ 𝓗 = 1 := by
        intro r
        rw [muS_eq_ite, Finset.powerset_empty, Finset.sum_singleton, if_pos h]
        simp [w]
      rw [e, e]
    · have e : ∀ r : ℝ, muS r ∅ 𝓗 = 0 := by
        intro r
        rw [muS_eq_ite, Finset.powerset_empty, Finset.sum_singleton, if_neg h]
      rw [e, e]
  | insert a S ha ih =>
    intro 𝓗 hm p q hp hpq hq
    rw [muS_single_split p a S ha, muS_single_split q a S ha]
    set 𝓐 := S.powerset.filter fun D => D ∈ 𝓗 with h𝓐
    set 𝓑 := S.powerset.filter fun D => insert a D ∈ 𝓗 with h𝓑
    have hmA : ∀ F ∈ 𝓐, ∀ G, G ⊆ S → F ⊆ G → G ∈ 𝓐 := by
      intro F hF G hG hFG
      simp only [h𝓐, Finset.mem_filter, Finset.mem_powerset] at hF ⊢
      exact ⟨hG, hm F hF.2 G (hG.trans (Finset.subset_insert _ _)) hFG⟩
    have hmB : ∀ F ∈ 𝓑, ∀ G, G ⊆ S → F ⊆ G → G ∈ 𝓑 := by
      intro F hF G hG hFG
      simp only [h𝓑, Finset.mem_filter, Finset.mem_powerset] at hF ⊢
      exact ⟨hG, hm _ hF.2 _ (Finset.insert_subset_insert _ hG) (Finset.insert_subset_insert _ hFG)⟩
    have hAB : ∀ r : ℝ, 0 ≤ r → r ≤ 1 → muS r S 𝓐 ≤ muS r S 𝓑 := by
      intro r hr0 hr1
      apply muS_le_muS hr0 hr1
      intro H hH hA
      simp only [h𝓐, h𝓑, Finset.mem_filter, Finset.mem_powerset] at hA ⊢
      exact ⟨hH, hm H hA.2 _ (Finset.insert_subset_insert _ hH) (Finset.subset_insert _ _)⟩
    have hA := ih 𝓐 hmA hp hpq hq
    have hB := ih 𝓑 hmB hp hpq hq
    have hAq := hAB q (hp.trans hpq) hq
    have hp1 : p ≤ 1 := hpq.trans hq
    nlinarith

end IC41

end

open IdentifyControl.KR

theorem solution {α : Type} [DecidableEq α] (S : Finset α) (𝓗 : Finset (Finset α))
    (hmono : ∀ F ∈ 𝓗, ∀ G, G ⊆ S → F ⊆ G → G ∈ 𝓗) {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1) :
    muS p S 𝓗 ≤ muS q S 𝓗 :=
  IC41.mono_main S 𝓗 hmono hp hpq hq
