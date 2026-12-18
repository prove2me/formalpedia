-- Prove2me | solution 1 for IdentifyControl.KR.lemma_2_9_two
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T11:06:43.061576+00:00
-- url     : https://prove2.me/submissions/e38ffb9c-87f1-494e-b8ab-3de69c698e32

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

-- ===== Solutions/IC41P.lean =====
section

set_option autoImplicit false

/-! # Khot–Regev Lemma 2.9 for `k = 2`: intersecting families have `μ_p < 1/2` for `p < 1/2` -/

namespace IC41

open IdentifyControl.KR Finset

variable {α : Type} [DecidableEq α]

lemma muS_pos_of_mem {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) (S : Finset α) (𝓗 : Finset (Finset α))
    (hm : ∀ F ∈ 𝓗, ∀ G, G ⊆ S → F ⊆ G → G ∈ 𝓗) (H : Finset α) (hH : H ∈ 𝓗) (hHS : H ⊆ S) :
    0 < muS q S 𝓗 := by
  -- the full set `S` is in `𝓗`, of weight `q ^ |S|`
  have hS : S ∈ 𝓗 := hm H hH S le_rfl hHS
  rw [muS_eq_ite]
  have hpos : 0 < w q S S := by unfold w; simp; exact pow_pos hq0 _
  calc (0 : ℝ) < w q S S := hpos
    _ = if S ∈ 𝓗 then w q S S else 0 := by rw [if_pos hS]
    _ ≤ ∑ H ∈ S.powerset, if H ∈ 𝓗 then w q S H else 0 := by
      apply Finset.single_le_sum (f := fun H => if H ∈ 𝓗 then w q S H else 0) _
        (Finset.mem_powerset.2 le_rfl)
      intro H _
      split_ifs
      · exact w_nonneg hq0.le hq1 S H
      · exact le_rfl

/-- strict monotonicity in the bias for nontrivial monotone families -/
theorem strict_mono_main (S : Finset α) : ∀ (𝓗 : Finset (Finset α)),
    (∀ F ∈ 𝓗, ∀ G, G ⊆ S → F ⊆ G → G ∈ 𝓗) → (∃ H ∈ 𝓗, H ⊆ S) → (∅ : Finset α) ∉ 𝓗 →
    ∀ {p q : ℝ}, 0 ≤ p → p < q → q ≤ 1 → muS p S 𝓗 < muS q S 𝓗 := by
  induction S using Finset.induction_on with
  | empty =>
    intro 𝓗 _ hne h0
    obtain ⟨H, hH, hHS⟩ := hne
    rw [Finset.subset_empty] at hHS
    exact absurd (hHS ▸ hH) h0
  | insert a S ha ih =>
    intro 𝓗 hm hne h0 p q hp hpq hq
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
    have hp1 : p ≤ 1 := hpq.le.trans hq
    have hq0 : 0 < q := lt_of_le_of_lt hp hpq
    have hA := mono_main S 𝓐 hmA hp hpq.le hq
    have hB := mono_main S 𝓑 hmB hp hpq.le hq
    have hAq := hAB q hq0.le hq
    have hAp0 : 0 ≤ muS p S 𝓐 := muS_nonneg hp hp1 S 𝓐
    by_cases hAne : ∃ H ∈ 𝓐, H ⊆ S
    · have h0A : (∅ : Finset α) ∉ 𝓐 := by
        simp only [h𝓐, Finset.mem_filter]; exact fun h => h0 h.2
      have hAs := ih 𝓐 hmA hAne h0A hp hpq hq
      have h1p : 0 < 1 - p := by linarith
      nlinarith
    · -- `𝓐` is empty on `S`, so `𝓑` carries the family
      push Not at hAne
      have hA0 : ∀ r : ℝ, muS r S 𝓐 = 0 := by
        intro r
        rw [muS_eq_ite]
        apply Finset.sum_eq_zero
        intro H hH
        rw [if_neg (fun h => hAne H h (Finset.mem_powerset.1 hH))]
      obtain ⟨H, hH, hHS⟩ := hne
      have hBne : H.erase a ∈ 𝓑 ∧ H.erase a ⊆ S := by
        have haH : a ∈ H := by
          by_contra haH
          have hHS' : H ⊆ S := by
            intro x hx
            rcases Finset.mem_insert.1 (hHS hx) with h | h
            · exact absurd (h ▸ hx) haH
            · exact h
          have : H ∈ 𝓐 := by simp only [h𝓐, Finset.mem_filter, Finset.mem_powerset]; exact ⟨hHS', hH⟩
          exact hAne H this hHS'
        have hsub : H.erase a ⊆ S := by
          intro x hx
          rcases Finset.mem_insert.1 (hHS (Finset.mem_of_mem_erase hx)) with h | h
          · exact absurd h (Finset.ne_of_mem_erase hx)
          · exact h
        refine ⟨?_, hsub⟩
        simp only [h𝓑, Finset.mem_filter, Finset.mem_powerset]
        exact ⟨hsub, by rw [Finset.insert_erase haH]; exact hH⟩
      have hBq : 0 < muS q S 𝓑 := muS_pos_of_mem hq0 hq S 𝓑 hmB _ hBne.1 hBne.2
      rw [hA0 p, hA0 q] at *
      nlinarith

/-- an intersecting family has measure at most `1/2` at `p = 1/2` -/
lemma half_le (S : Finset α) (𝓗 : Finset (Finset α))
    (hint : ∀ F ∈ 𝓗, ∀ G ∈ 𝓗, F ⊆ S → G ⊆ S → ¬ Disjoint F G) :
    muS (1 / 2) S 𝓗 ≤ 1 / 2 := by
  have hc := muS_compl (1 / 2) S 𝓗
  have hw : ∀ H ∈ S.powerset, w (1 / 2 : ℝ) S H = (1 / 2) ^ S.card := by
    intro H hH
    have hc : H.card ≤ S.card := Finset.card_le_card (Finset.mem_powerset.1 hH)
    unfold w
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← pow_add, Nat.add_sub_cancel' hc]
  have hle : muS (1 / 2) S 𝓗 ≤ muS (1 / 2) S (S.powerset.filter (· ∉ 𝓗)) := by
    rw [muS_eq, muS_eq]
    rw [Finset.sum_congr rfl (fun H hH => hw H (Finset.mem_filter.1 hH).1),
      Finset.sum_congr rfl (fun H hH => hw H (Finset.mem_filter.1 hH).1), Finset.sum_const,
      Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    norm_cast
    apply Finset.card_le_card_of_injOn (fun H => S \ H)
    · intro H hH
      simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_powerset] at hH
      simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_filter, Finset.mem_powerset]
      refine ⟨Finset.sdiff_subset, Finset.sdiff_subset, fun h => ?_⟩
      exact hint H hH.2 _ h hH.1 Finset.sdiff_subset Finset.disjoint_sdiff
    · intro H₁ h₁ H₂ h₂ h
      simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_powerset] at h₁ h₂
      simp only at h
      rw [← Finset.sdiff_sdiff_eq_self h₁.1, ← Finset.sdiff_sdiff_eq_self h₂.1, h]
  linarith

/-- **Lemma 2.9** of Khot–Regev for `k = 2` (with `n₀ = 0`) -/
theorem lemma_2_9_main (ε : ℝ) (hε : 0 < ε) (hε2 : ε < 1 / 2) :
    ∃ n₀ : ℕ, ∀ {α : Type} [DecidableEq α] (S : Finset α), n₀ ≤ S.card →
      ∀ 𝓗 : Finset (Finset α), 1 / 2 ≤ muS (1 / 2 - ε) S 𝓗 →
        ∃ H₁ ∈ 𝓗, ∃ H₂ ∈ 𝓗, H₁ ⊆ S ∧ H₂ ⊆ S ∧ Disjoint H₁ H₂ := by
  refine ⟨0, fun {β} _ S _ 𝓗 h => ?_⟩
  by_contra hcon
  push Not at hcon
  set cl := S.powerset.filter (fun G => ∃ F ∈ 𝓗, F ⊆ S ∧ F ⊆ G) with hcl
  have hint : ∀ F ∈ cl, ∀ G ∈ cl, F ⊆ S → G ⊆ S → ¬ Disjoint F G := by
    intro F hF G hG _ _ hd
    simp only [hcl, Finset.mem_filter, Finset.mem_powerset] at hF hG
    obtain ⟨F0, hF0, hF0S, hF0F⟩ := hF.2
    obtain ⟨G0, hG0, hG0S, hG0G⟩ := hG.2
    exact hcon F0 hF0 G0 hG0 hF0S hG0S (hd.mono hF0F hG0G)
  have hmono : ∀ F ∈ cl, ∀ G, G ⊆ S → F ⊆ G → G ∈ cl := by
    intro F hF G hGS hFG
    simp only [hcl, Finset.mem_filter, Finset.mem_powerset] at hF ⊢
    obtain ⟨F0, hF0, hF0S, hF0F⟩ := hF.2
    exact ⟨hGS, F0, hF0, hF0S, hF0F.trans hFG⟩
  have hp0 : 0 ≤ 1 / 2 - ε := by linarith
  have hp1 : 1 / 2 - ε ≤ 1 := by linarith
  have hge : muS (1 / 2 - ε) S 𝓗 ≤ muS (1 / 2 - ε) S cl := by
    apply muS_le_muS hp0 hp1
    intro H hHS hH
    simp only [hcl, Finset.mem_filter, Finset.mem_powerset]
    exact ⟨hHS, H, hH, hHS, le_rfl⟩
  have hne : ∃ H ∈ cl, H ⊆ S := by
    by_contra hno
    push Not at hno
    have : muS (1 / 2 - ε) S 𝓗 = 0 := by
      rw [muS_eq_ite]
      apply Finset.sum_eq_zero
      intro H hH
      rw [Finset.mem_powerset] at hH
      rw [if_neg]
      intro hH'
      apply hno H _ hH
      simp only [hcl, Finset.mem_filter, Finset.mem_powerset]
      exact ⟨hH, H, hH', hH, le_rfl⟩
    linarith
  have h0 : (∅ : Finset β) ∉ cl := by
    intro h0
    simp only [hcl, Finset.mem_filter, Finset.mem_powerset] at h0
    obtain ⟨F0, hF0, hF0S, hF0e⟩ := h0.2
    rw [Finset.subset_empty] at hF0e
    subst hF0e
    exact hcon _ hF0 _ hF0 hF0S hF0S (Finset.disjoint_empty_left _)
  have hstrict := strict_mono_main S cl hmono hne h0 hp0 (by linarith : 1 / 2 - ε < 1 / 2) (by norm_num)
  have hhalf := half_le S cl hint
  linarith

end IC41

end

open IdentifyControl.KR

theorem solution (ε : ℝ) (hε : 0 < ε) (hε2 : ε < 1 / 2) :
    ∃ n₀ : ℕ, ∀ {α : Type} [DecidableEq α] (S : Finset α), n₀ ≤ S.card →
      ∀ 𝓗 : Finset (Finset α), 1 / 2 ≤ muS (1 / 2 - ε) S 𝓗 →
        ∃ H₁ ∈ 𝓗, ∃ H₂ ∈ 𝓗, H₁ ⊆ S ∧ H₂ ⊆ S ∧ Disjoint H₁ H₂ :=
  IC41.lemma_2_9_main ε hε hε2
