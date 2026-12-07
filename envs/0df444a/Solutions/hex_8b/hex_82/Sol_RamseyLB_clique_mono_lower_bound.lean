-- Prove2me | solution 1 for RamseyLB.clique_mono_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-12-07T07:35:47.803481+00:00
-- url     : https://prove2.me/submissions/812ad170-2c47-40da-9781-81e58ca5e8df

import Mathlib
import Definitions.hex_24.hex_08.Def_ramsey_lb_core

set_option autoImplicit false


/-! ### Part1_BernoulliJanson -/
section Part1_BernoulliJanson


namespace CKRCliqueLB

open Finset BigOperators

/-! ## Finite Product Bernoulli Probability Space on `Finset ι` -/

section Bernoulli

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Weight of a subset `S ⊆ Finset.univ` under independent coordinate probabilities `w : ι → ℝ`. -/
def bernWeight (w : ι → ℝ) (S : Finset ι) : ℝ :=
  (∏ i ∈ S, w i) * (∏ i ∈ Finset.univ \ S, (1 - w i))

/-- Probability of a decidable event `E : Finset ι → Prop`. -/
def bernProb (w : ι → ℝ) (E : Finset ι → Prop) [DecidablePred E] : ℝ :=
  ∑ S ∈ Finset.univ.filter E, bernWeight w S

/-- Expectation of a real-valued function `f : Finset ι → ℝ`. -/
def bernExp (w : ι → ℝ) (f : Finset ι → ℝ) : ℝ :=
  ∑ S : Finset ι, bernWeight w S * f S

theorem bernWeight_nonneg {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1) (S : Finset ι) :
    0 ≤ bernWeight w S := by
  unfold bernWeight
  apply mul_nonneg
  · exact Finset.prod_nonneg fun i _ => (hw i).1
  · exact Finset.prod_nonneg fun i _ => by linarith [(hw i).2]

theorem sum_bernWeight_powerset (w : ι → ℝ) (U : Finset ι) :
    ∑ S ∈ U.powerset, (∏ i ∈ S, w i) * (∏ i ∈ U \ S, (1 - w i)) = 1 := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert a U ha ih =>
      rw [Finset.powerset_insert, Finset.sum_union]
      · have h1 : ∑ S ∈ U.powerset, (∏ i ∈ S, w i) * (∏ i ∈ insert a U \ S, (1 - w i)) =
            (1 - w a) * ∑ S ∈ U.powerset, (∏ i ∈ S, w i) * (∏ i ∈ U \ S, (1 - w i)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun S hS => ?_
          have haS : a ∉ S := fun h => ha (Finset.mem_powerset.mp hS h)
          have hdiff : insert a U \ S = insert a (U \ S) := by
            ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | hxU, hxS⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨hxU, hxS⟩
            · rintro (rfl | ⟨hxU, hxS⟩)
              · exact ⟨Or.inl rfl, haS⟩
              · exact ⟨Or.inr hxU, hxS⟩
          rw [hdiff, Finset.prod_insert (by simp [ha])]
          ring
        have h2 : ∑ S ∈ U.powerset.image (insert a), (∏ i ∈ S, w i) * (∏ i ∈ insert a U \ S, (1 - w i)) =
            w a * ∑ S ∈ U.powerset, (∏ i ∈ S, w i) * (∏ i ∈ U \ S, (1 - w i)) := by
          rw [Finset.sum_image, Finset.mul_sum]
          · refine Finset.sum_congr rfl fun S hS => ?_
            have haS : a ∉ S := fun h => ha (Finset.mem_powerset.mp hS h)
            have hdiff : insert a U \ insert a S = U \ S := by
              ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, not_or]
              constructor
              · rintro ⟨rfl | hxU, hxa, hxS⟩
                · exact (hxa rfl).elim
                · exact ⟨hxU, hxS⟩
              · rintro ⟨hxU, hxS⟩
                exact ⟨Or.inr hxU, fun h => ha (h ▸ hxU), hxS⟩
            rw [Finset.prod_insert haS, hdiff]; ring
          · intro S₁ hS₁ S₂ hS₂ hEq
            have ha1 : a ∉ S₁ := fun h => ha (Finset.mem_powerset.mp hS₁ h)
            have ha2 : a ∉ S₂ := fun h => ha (Finset.mem_powerset.mp hS₂ h)
            have := congrArg (fun T => T.erase a) hEq
            simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using this
        rw [h1, h2, ih]; ring
      · rw [Finset.disjoint_left]
        intro S hS1 hS2
        have ha1 : a ∉ S := fun h => ha (Finset.mem_powerset.mp hS1 h)
        rcases Finset.mem_image.mp hS2 with ⟨T, _, rfl⟩
        exact ha1 (Finset.mem_insert_self a T)

theorem sum_bernWeight_eq_one (w : ι → ℝ) :
    ∑ S : Finset ι, bernWeight w S = 1 := by
  simpa [bernWeight] using sum_bernWeight_powerset w Finset.univ

theorem bernProb_nonneg {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1)
    (E : Finset ι → Prop) [DecidablePred E] : 0 ≤ bernProb w E :=
  Finset.sum_nonneg fun S _ => bernWeight_nonneg hw S

theorem bernProb_le_one {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1)
    (E : Finset ι → Prop) [DecidablePred E] : bernProb w E ≤ 1 := by
  calc bernProb w E ≤ ∑ S : Finset ι, bernWeight w S :=
        Finset.sum_le_univ_sum_of_nonneg (bernWeight_nonneg hw)
    _ = 1 := sum_bernWeight_eq_one w

theorem bernProb_mono {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1)
    {E₁ E₂ : Finset ι → Prop} [DecidablePred E₁] [DecidablePred E₂]
    (h : ∀ S, E₁ S → E₂ S) : bernProb w E₁ ≤ bernProb w E₂ :=
  Finset.sum_le_sum_of_subset_of_nonneg
    (fun S hS => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
      exact h S hS)
    (fun S _ _ => bernWeight_nonneg hw S)

theorem bernProb_compl (w : ι → ℝ) (E : Finset ι → Prop) [DecidablePred E] :
    bernProb w (fun S => ¬ E S) = 1 - bernProb w E := by
  have hadd := Finset.sum_filter_add_sum_filter_not Finset.univ E (bernWeight w)
  rw [sum_bernWeight_eq_one] at hadd
  unfold bernProb; linarith

theorem bernProb_subset (w : ι → ℝ) (A : Finset ι) :
    bernProb w (fun S => A ⊆ S) = ∏ i ∈ A, w i := by
  -- Bijection between {S : A ⊆ S} and (univ \ A).powerset via T ↦ A ∪ T
  have hbi : ∑ S ∈ Finset.univ.filter (fun S => A ⊆ S), bernWeight w S =
      ∑ T ∈ (Finset.univ \ A).powerset, bernWeight w (A ∪ T) := by
    refine Finset.sum_bij (fun S _ => S \ A) ?_ ?_ ?_ ?_
    · intro S hS
      simp only [Finset.mem_powerset, Finset.subset_iff, Finset.mem_sdiff, Finset.mem_univ, true_and]
      intro x hx; exact hx.2
    · intro S₁ hS₁ S₂ hS₂ hEq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS₁ hS₂
      rw [← Finset.union_sdiff_of_subset hS₁, ← Finset.union_sdiff_of_subset hS₂, hEq]
    · intro T hT
      have hdisj : Disjoint A T := by
        rw [Finset.disjoint_left]
        intro x hxA hxT
        have := Finset.mem_powerset.mp hT hxT
        simp at this; exact this hxA
      refine ⟨A ∪ T, by simp [Finset.subset_union_left], ?_⟩
      ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨hxA | hxT, hnxA⟩
        · exact (hnxA hxA).elim
        · exact hxT
      · intro hxT; exact ⟨Or.inr hxT, fun hxA => Finset.disjoint_left.mp hdisj hxA hxT⟩
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
      rw [Finset.union_sdiff_of_subset hS]
  unfold bernProb; rw [hbi]
  have hfac : ∀ T ∈ (Finset.univ \ A).powerset,
      bernWeight w (A ∪ T) = (∏ i ∈ A, w i) * ((∏ i ∈ T, w i) * (∏ i ∈ (Finset.univ \ A) \ T, (1 - w i))) := by
    intro T hT
    have hdisj : Disjoint A T := by
      rw [Finset.disjoint_left]; intro x hxA hxT
      have := Finset.mem_powerset.mp hT hxT; simp at this; exact this hxA
    have hdiff : Finset.univ \ (A ∪ T) = (Finset.univ \ A) \ T := by
      ext x; simp [not_or]
    unfold bernWeight
    rw [Finset.prod_union hdisj, hdiff]; ring
  rw [Finset.sum_congr rfl hfac, ← Finset.mul_sum]
  rw [sum_bernWeight_powerset w (Finset.univ \ A), mul_one]

/-- Harris's / FKG inequality on any finite subset `U` of coordinates:
for any two monotone functions `f g : Finset ι → ℝ` (or two antitone functions), `E[f * g] ≥ E[f] * E[g]`. -/
theorem harris_powerset (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1) (U : Finset ι) :
    ∀ (f g : Finset ι → ℝ),
      (∀ S T, S ⊆ T → f S ≤ f T) →
      (∀ S T, S ⊆ T → g S ≤ g T) →
      (∑ S ∈ U.powerset, ((∏ i ∈ S, w i) * (∏ i ∈ U \ S, (1 - w i))) * (f S * g S)) ≥
      (∑ S ∈ U.powerset, ((∏ i ∈ S, w i) * (∏ i ∈ U \ S, (1 - w i))) * f S) *
      (∑ S ∈ U.powerset, ((∏ i ∈ S, w i) * (∏ i ∈ U \ S, (1 - w i))) * g S) := by
  induction U using Finset.induction_on with
  | empty => intro f g _ _; simp
  | @insert a U ha ih =>
      intro f g hf hg
      let W : Finset ι → ℝ := fun S => (∏ i ∈ S, w i) * (∏ i ∈ U \ S, (1 - w i))
      have hsplit : ∀ h : Finset ι → ℝ,
          ∑ S ∈ (insert a U).powerset, ((∏ i ∈ S, w i) * (∏ i ∈ insert a U \ S, (1 - w i))) * h S =
          (1 - w a) * (∑ S ∈ U.powerset, W S * h S) +
          w a * (∑ S ∈ U.powerset, W S * h (insert a S)) := by
        intro h
        rw [Finset.powerset_insert, Finset.sum_union]
        · congr 1
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun S hS => ?_
            have haS : a ∉ S := fun hm => ha (Finset.mem_powerset.mp hS hm)
            have hdiff : insert a U \ S = insert a (U \ S) := by
              ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]
              constructor
              · rintro ⟨rfl | hxU, hxS⟩; exact Or.inl rfl; exact Or.inr ⟨hxU, hxS⟩
              · rintro (rfl | ⟨hxU, hxS⟩); exact ⟨Or.inl rfl, haS⟩; exact ⟨Or.inr hxU, hxS⟩
            rw [hdiff, Finset.prod_insert (by simp [ha])]; dsimp [W]; ring
          · rw [Finset.sum_image, Finset.mul_sum]
            · refine Finset.sum_congr rfl fun S hS => ?_
              have haS : a ∉ S := fun hm => ha (Finset.mem_powerset.mp hS hm)
              have hdiff : insert a U \ insert a S = U \ S := by
                ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, not_or]
                constructor
                · rintro ⟨rfl | hxU, hxa, hxS⟩; exact (hxa rfl).elim; exact ⟨hxU, hxS⟩
                · rintro ⟨hxU, hxS⟩; exact ⟨Or.inr hxU, fun h => ha (h ▸ hxU), hxS⟩
              rw [Finset.prod_insert haS, hdiff]; dsimp [W]; ring
            · intro S₁ hS₁ S₂ hS₂ hEq
              have ha1 : a ∉ S₁ := fun hm => ha (Finset.mem_powerset.mp hS₁ hm)
              have ha2 : a ∉ S₂ := fun hm => ha (Finset.mem_powerset.mp hS₂ hm)
              have := congrArg (fun T => T.erase a) hEq
              simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using this
        · rw [Finset.disjoint_left]; intro S hS1 hS2
          have ha1 : a ∉ S := fun hm => ha (Finset.mem_powerset.mp hS1 hm)
          rcases Finset.mem_image.mp hS2 with ⟨T, _, rfl⟩
          exact ha1 (Finset.mem_insert_self a T)
      rw [hsplit (fun S => f S * g S), hsplit f, hsplit g]
      set f0 := ∑ S ∈ U.powerset, W S * f S
      set f1 := ∑ S ∈ U.powerset, W S * f (insert a S)
      set g0 := ∑ S ∈ U.powerset, W S * g S
      set g1 := ∑ S ∈ U.powerset, W S * g (insert a S)
      have h0 : ∑ S ∈ U.powerset, W S * (f S * g S) ≥ f0 * g0 := ih f g hf hg
      have h1 : ∑ S ∈ U.powerset, W S * (f (insert a S) * g (insert a S)) ≥ f1 * g1 :=
        ih (fun S => f (insert a S)) (fun S => g (insert a S))
          (fun S T hST => hf _ _ (Finset.insert_subset_insert a hST))
          (fun S T hST => hg _ _ (Finset.insert_subset_insert a hST))
      have hWnn : ∀ S ∈ U.powerset, 0 ≤ W S := fun S _ =>
        mul_nonneg (Finset.prod_nonneg fun i _ => (hw i).1)
          (Finset.prod_nonneg fun i _ => by linarith [(hw i).2])
      have hf01 : f0 ≤ f1 := Finset.sum_le_sum fun S hS =>
        mul_le_mul_of_nonneg_left (hf S (insert a S) (Finset.subset_insert a S)) (hWnn S hS)
      have hg01 : g0 ≤ g1 := Finset.sum_le_sum fun S hS =>
        mul_le_mul_of_nonneg_left (hg S (insert a S) (Finset.subset_insert a S)) (hWnn S hS)
      have hwa0 : 0 ≤ w a := (hw a).1
      have hwa1 : 0 ≤ 1 - w a := by linarith [(hw a).2]
      have hcov : (1 - w a) * (f0 * g0) + w a * (f1 * g1) -
          ((1 - w a) * f0 + w a * f1) * ((1 - w a) * g0 + w a * g1) =
          w a * (1 - w a) * (f1 - f0) * (g1 - g0) := by ring
      have hcov_nn : 0 ≤ w a * (1 - w a) * (f1 - f0) * (g1 - g0) :=
        mul_nonneg (mul_nonneg (mul_nonneg hwa0 hwa1) (by linarith)) (by linarith)
      nlinarith

/-- Harris's inequality for two decreasing (antitone) events. -/
theorem harris_antitone {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1)
    {E₁ E₂ : Finset ι → Prop} [DecidablePred E₁] [DecidablePred E₂]
    (h1 : ∀ S T, S ⊆ T → E₁ T → E₁ S)
    (h2 : ∀ S T, S ⊆ T → E₂ T → E₂ S) :
    bernProb w (fun S => E₁ S ∧ E₂ S) ≥ bernProb w E₁ * bernProb w E₂ := by
  let f : Finset ι → ℝ := fun S => if E₁ S then -1 else 0
  let g : Finset ι → ℝ := fun S => if E₂ S then -1 else 0
  have hf : ∀ S T, S ⊆ T → f S ≤ f T := by
    intro S T hST; dsimp [f]
    by_cases hT : E₁ T
    · simp [hT, h1 S T hST hT]
    · by_cases hS : E₁ S <;> simp [hT, hS]
  have hg : ∀ S T, S ⊆ T → g S ≤ g T := by
    intro S T hST; dsimp [g]
    by_cases hT : E₂ T
    · simp [hT, h2 S T hST hT]
    · by_cases hS : E₂ S <;> simp [hT, hS]
  have hfk := harris_powerset w hw Finset.univ f g hf hg
  have hconv : ∀ (P : Finset ι → Prop) [DecidablePred P],
      ∑ S ∈ Finset.univ.powerset, ((∏ i ∈ S, w i) * (∏ i ∈ Finset.univ \ S, (1 - w i))) * (if P S then (-1 : ℝ) else 0) =
      - bernProb w P := by
    intro P _
    rw [Finset.powerset_univ, ← Finset.sum_filter_add_sum_filter_not Finset.univ P]
    have hfalse : ∑ S ∈ Finset.univ.filter (fun S => ¬ P S),
        ((∏ i ∈ S, w i) * (∏ i ∈ Finset.univ \ S, (1 - w i))) * (if P S then (-1 : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun S hS => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS; simp [hS]
    rw [hfalse, add_zero, bernProb, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun S hS => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
      simp [hS, bernWeight]
  have hconv2 : ∑ S ∈ Finset.univ.powerset,
      ((∏ i ∈ S, w i) * (∏ i ∈ Finset.univ \ S, (1 - w i))) * (f S * g S) =
      bernProb w (fun S => E₁ S ∧ E₂ S) := by
    rw [Finset.powerset_univ, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S => E₁ S ∧ E₂ S)]
    have hfalse : ∑ S ∈ Finset.univ.filter (fun S => ¬ (E₁ S ∧ E₂ S)),
        ((∏ i ∈ S, w i) * (∏ i ∈ Finset.univ \ S, (1 - w i))) * (f S * g S) = 0 :=
      Finset.sum_eq_zero fun S hS => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and_or] at hS
        rcases hS with h | h <;> simp [f, g, h]
    rw [hfalse, add_zero, bernProb]
    refine Finset.sum_congr rfl fun S hS => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
      simp [f, g, hS.1, hS.2, bernWeight]
  rw [hconv2, hconv E₁, hconv E₂] at hfk
  linarith

/-- Independence of two events that depend only on disjoint coordinate sets `U₁` and `U₂`. -/
theorem bernProb_disjoint_indep (w : ι → ℝ) {U₁ U₂ : Finset ι} (hdisj : Disjoint U₁ U₂)
    {E₁ E₂ : Finset ι → Prop} [DecidablePred E₁] [DecidablePred E₂]
    (h1 : ∀ S, E₁ S ↔ E₁ (S ∩ U₁)) (h2 : ∀ S, E₂ S ↔ E₂ (S ∩ U₂)) :
    bernProb w (fun S => E₁ S ∧ E₂ S) = bernProb w E₁ * bernProb w E₂ := by
  -- Express as product over U₁, U₂, and rest = univ \ (U₁ ∪ U₂)
  let R := Finset.univ \ (U₁ ∪ U₂)
  have hpart : ∀ (f : Finset ι → ℝ),
      ∑ S : Finset ι, bernWeight w S * f S =
      ∑ A ∈ U₁.powerset, ∑ B ∈ U₂.powerset, ∑ C ∈ R.powerset,
        ((∏ i ∈ A, w i) * (∏ i ∈ U₁ \ A, (1 - w i))) *
        ((∏ i ∈ B, w i) * (∏ i ∈ U₂ \ B, (1 - w i))) *
        ((∏ i ∈ C, w i) * (∏ i ∈ R \ C, (1 - w i))) * f (A ∪ B ∪ C) := by
    intro f
    -- Bijection S ↦ ((S ∩ U₁, S ∩ U₂), S ∩ R)
    let φ : Finset ι → (Finset ι × Finset ι) × Finset ι := fun S => ((S ∩ U₁, S ∩ U₂), S ∩ R)
    have hdisj1R : Disjoint U₁ R := Finset.disjoint_left.mpr fun x hx1 hxR => (Finset.mem_sdiff.mp hxR).2 (Finset.mem_union_left _ hx1)
    have hdisj2R : Disjoint U₂ R := Finset.disjoint_left.mpr fun x hx2 hxR => (Finset.mem_sdiff.mp hxR).2 (Finset.mem_union_right _ hx2)
    rw [← Finset.sum_product', ← Finset.sum_product']
    refine Finset.sum_bij (fun S _ => φ S) ?_ ?_ ?_ ?_
    · intro S _
      simp only [φ, Finset.mem_product, Finset.mem_powerset]
      exact ⟨⟨Finset.inter_subset_right, Finset.inter_subset_right⟩, Finset.inter_subset_right⟩
    · intro S₁ _ S₂ _ hEq
      simp only [φ, Prod.mk.injEq] at hEq
      ext x
      by_cases hx1 : x ∈ U₁
      · have := Finset.ext_iff.mp hEq.1.1 x; simpa [hx1] using this
      · by_cases hx2 : x ∈ U₂
        · have := Finset.ext_iff.mp hEq.1.2 x; simpa [hx2] using this
        · have hxR : x ∈ R := by simp [R, hx1, hx2]
          have := Finset.ext_iff.mp hEq.2 x; simpa [hxR] using this
    · rintro ⟨⟨A, B⟩, C⟩ hABC
      simp only [Finset.mem_product, Finset.mem_powerset] at hABC
      refine ⟨A ∪ B ∪ C, Finset.mem_univ _, ?_⟩
      simp only [φ, Prod.mk.injEq]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · ext x; simp only [Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨(hxA | hxB) | hxC, hx1⟩
          · exact hxA
          · exact (Finset.disjoint_left.mp hdisj hx1 (hABC.1.2 hxB)).elim
          · exact (Finset.disjoint_left.mp hdisj1R hx1 (hABC.2 hxC)).elim
        · intro hxA; exact ⟨Or.inl (Or.inl hxA), hABC.1.1 hxA⟩
      · ext x; simp only [Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨(hxA | hxB) | hxC, hx2⟩
          · exact (Finset.disjoint_left.mp hdisj (hABC.1.1 hxA) hx2).elim
          · exact hxB
          · exact (Finset.disjoint_left.mp hdisj2R hx2 (hABC.2 hxC)).elim
        · intro hxB; exact ⟨Or.inl (Or.inr hxB), hABC.1.2 hxB⟩
      · ext x; simp only [Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨(hxA | hxB) | hxC, hxR⟩
          · exact (Finset.disjoint_left.mp hdisj1R (hABC.1.1 hxA) hxR).elim
          · exact (Finset.disjoint_left.mp hdisj2R (hABC.1.2 hxB) hxR).elim
          · exact hxC
        · intro hxC; exact ⟨Or.inr hxC, hABC.2 hxC⟩
    · intro S _
      have hSeq : S = (S ∩ U₁) ∪ (S ∩ U₂) ∪ (S ∩ R) := by
        ext x; simp only [Finset.mem_union, Finset.mem_inter, R, Finset.mem_sdiff, Finset.mem_univ, true_and, not_or]
        tauto
      have hcomp : Finset.univ \ S = (U₁ \ (S ∩ U₁)) ∪ (U₂ \ (S ∩ U₂)) ∪ (R \ (S ∩ R)) := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_inter, R, not_or]
        tauto
      have hd12 : Disjoint (S ∩ U₁) (S ∩ U₂) := hdisj.mono Finset.inter_subset_right Finset.inter_subset_right
      have hd12R : Disjoint ((S ∩ U₁) ∪ (S ∩ U₂)) (S ∩ R) :=
        Finset.disjoint_union_left.mpr ⟨hdisj1R.mono Finset.inter_subset_right Finset.inter_subset_right,
          hdisj2R.mono Finset.inter_subset_right Finset.inter_subset_right⟩
      have hdc12 : Disjoint (U₁ \ (S ∩ U₁)) (U₂ \ (S ∩ U₂)) := hdisj.mono Finset.sdiff_subset Finset.sdiff_subset
      have hdc12R : Disjoint ((U₁ \ (S ∩ U₁)) ∪ (U₂ \ (S ∩ U₂))) (R \ (S ∩ R)) :=
        Finset.disjoint_union_left.mpr ⟨hdisj1R.mono Finset.sdiff_subset Finset.sdiff_subset,
          hdisj2R.mono Finset.sdiff_subset Finset.sdiff_subset⟩
      dsimp only [φ]
      have hp1 : ∏ i ∈ S, w i = (∏ i ∈ S ∩ U₁, w i) * (∏ i ∈ S ∩ U₂, w i) * (∏ i ∈ S ∩ R, w i) := by
        conv_lhs => rw [hSeq]
        rw [Finset.prod_union hd12R, Finset.prod_union hd12]
      have hp2 : ∏ i ∈ Finset.univ \ S, (1 - w i) =
          (∏ i ∈ U₁ \ (S ∩ U₁), (1 - w i)) * (∏ i ∈ U₂ \ (S ∩ U₂), (1 - w i)) * (∏ i ∈ R \ (S ∩ R), (1 - w i)) := by
        rw [hcomp, Finset.prod_union hdc12R, Finset.prod_union hdc12]
      rw [← hSeq]; unfold bernWeight; rw [hp1, hp2]; ring
  have hsum1 : ∀ (U : Finset ι), ∑ T ∈ U.powerset, (∏ i ∈ T, w i) * (∏ i ∈ U \ T, (1 - w i)) = 1 :=
    sum_bernWeight_powerset w
  have hprob_eq : ∀ (P : Finset ι → Prop) [DecidablePred P],
      bernProb w P = ∑ S : Finset ι, bernWeight w S * (if P S then (1 : ℝ) else 0) := by
    intro P _
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ P]
    have h0 : ∑ S ∈ Finset.univ.filter (fun S => ¬ P S), bernWeight w S * (if P S then (1 : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun S hS => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS; simp [hS]
    rw [h0, add_zero, bernProb]
    refine Finset.sum_congr rfl fun S hS => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS; simp [hS]
  have hdisj1R : Disjoint U₁ R := Finset.disjoint_left.mpr fun x hx1 hxR => (Finset.mem_sdiff.mp hxR).2 (Finset.mem_union_left _ hx1)
  have hdisj2R : Disjoint U₂ R := Finset.disjoint_left.mpr fun x hx2 hxR => (Finset.mem_sdiff.mp hxR).2 (Finset.mem_union_right _ hx2)
  have hE1_abc : ∀ A ∈ U₁.powerset, ∀ B ∈ U₂.powerset, ∀ C ∈ R.powerset, (E₁ (A ∪ B ∪ C) ↔ E₁ A) := by
    intro A hA B hB C hC
    rw [h1 (A ∪ B ∪ C), h1 A]
    have hA' : A ⊆ U₁ := Finset.mem_powerset.mp hA
    have hB' : B ⊆ U₂ := Finset.mem_powerset.mp hB
    have hC' : C ⊆ R := Finset.mem_powerset.mp hC
    have heq : (A ∪ B ∪ C) ∩ U₁ = A ∩ U₁ := by
      ext x; simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨(hxA | hxB) | hxC, hx1⟩
        · exact ⟨hxA, hx1⟩
        · exact (Finset.disjoint_left.mp hdisj hx1 (hB' hxB)).elim
        · exact (Finset.disjoint_left.mp hdisj1R hx1 (hC' hxC)).elim
      · rintro ⟨hxA, hx1⟩; exact ⟨Or.inl (Or.inl hxA), hx1⟩
    rw [heq]
  have hE2_abc : ∀ A ∈ U₁.powerset, ∀ B ∈ U₂.powerset, ∀ C ∈ R.powerset, (E₂ (A ∪ B ∪ C) ↔ E₂ B) := by
    intro A hA B hB C hC
    rw [h2 (A ∪ B ∪ C), h2 B]
    have hA' : A ⊆ U₁ := Finset.mem_powerset.mp hA
    have hB' : B ⊆ U₂ := Finset.mem_powerset.mp hB
    have hC' : C ⊆ R := Finset.mem_powerset.mp hC
    have heq : (A ∪ B ∪ C) ∩ U₂ = B ∩ U₂ := by
      ext x; simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨(hxA | hxB) | hxC, hx2⟩
        · exact (Finset.disjoint_left.mp hdisj (hA' hxA) hx2).elim
        · exact ⟨hxB, hx2⟩
        · exact (Finset.disjoint_left.mp hdisj2R hx2 (hC' hxC)).elim
      · rintro ⟨hxB, hx2⟩; exact ⟨Or.inl (Or.inr hxB), hx2⟩
    rw [heq]
  rw [hprob_eq (fun S => E₁ S ∧ E₂ S), hprob_eq E₁, hprob_eq E₂, hpart, hpart, hpart]
  -- Collapse R sums to 1 and factor A and B sums!
  have collapse : ∀ (g : Finset ι → Finset ι → ℝ),
      (∑ A ∈ U₁.powerset, ∑ B ∈ U₂.powerset, ∑ C ∈ R.powerset,
        ((∏ i ∈ A, w i) * (∏ i ∈ U₁ \ A, (1 - w i))) *
        ((∏ i ∈ B, w i) * (∏ i ∈ U₂ \ B, (1 - w i))) *
        ((∏ i ∈ C, w i) * (∏ i ∈ R \ C, (1 - w i))) * g A B) =
      ∑ A ∈ U₁.powerset, ∑ B ∈ U₂.powerset,
        ((∏ i ∈ A, w i) * (∏ i ∈ U₁ \ A, (1 - w i))) *
        ((∏ i ∈ B, w i) * (∏ i ∈ U₂ \ B, (1 - w i))) * g A B := by
    intro g
    refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => ?_
    have hrew : ∀ C : Finset ι,
        ((∏ i ∈ A, w i) * (∏ i ∈ U₁ \ A, (1 - w i))) *
        ((∏ i ∈ B, w i) * (∏ i ∈ U₂ \ B, (1 - w i))) *
        ((∏ i ∈ C, w i) * (∏ i ∈ R \ C, (1 - w i))) * g A B =
        (((∏ i ∈ A, w i) * (∏ i ∈ U₁ \ A, (1 - w i))) *
        ((∏ i ∈ B, w i) * (∏ i ∈ U₂ \ B, (1 - w i))) * g A B) *
        ((∏ i ∈ C, w i) * (∏ i ∈ R \ C, (1 - w i))) := fun C => by ring
    simp_rw [hrew, ← Finset.mul_sum, hsum1 R, mul_one]
  have hL : (∑ A ∈ U₁.powerset, ∑ B ∈ U₂.powerset, ∑ C ∈ R.powerset,
      ((∏ i ∈ A, w i) * (∏ i ∈ U₁ \ A, (1 - w i))) *
      ((∏ i ∈ B, w i) * (∏ i ∈ U₂ \ B, (1 - w i))) *
      ((∏ i ∈ C, w i) * (∏ i ∈ R \ C, (1 - w i))) * (if E₁ (A ∪ B ∪ C) ∧ E₂ (A ∪ B ∪ C) then (1 : ℝ) else 0)) =
      (∑ A ∈ U₁.powerset, ((∏ i ∈ A, w i) * (∏ i ∈ U₁ \ A, (1 - w i))) * (if E₁ A then (1 : ℝ) else 0)) *
      (∑ B ∈ U₂.powerset, ((∏ i ∈ B, w i) * (∏ i ∈ U₂ \ B, (1 - w i))) * (if E₂ B then (1 : ℝ) else 0)) := by
    trans ∑ A ∈ U₁.powerset, ∑ B ∈ U₂.powerset, ∑ C ∈ R.powerset,
        ((∏ i ∈ A, w i) * (∏ i ∈ U₁ \ A, (1 - w i))) *
        ((∏ i ∈ B, w i) * (∏ i ∈ U₂ \ B, (1 - w i))) *
        ((∏ i ∈ C, w i) * (∏ i ∈ R \ C, (1 - w i))) * ((if E₁ A then (1 : ℝ) else 0) * (if E₂ B then (1 : ℝ) else 0))
    · refine Finset.sum_congr rfl fun A hA => Finset.sum_congr rfl fun B hB => Finset.sum_congr rfl fun C hC => ?_
      congr 1
      have he1 := hE1_abc A hA B hB C hC
      have he2 := hE2_abc A hA B hB C hC
      by_cases h1a : E₁ A <;> by_cases h2b : E₂ B
      · rw [if_pos ⟨he1.mpr h1a, he2.mpr h2b⟩, if_pos h1a, if_pos h2b, mul_one]
      · rw [if_neg (fun h => h2b (he2.mp h.2)), if_pos h1a, if_neg h2b, mul_zero]
      · rw [if_neg (fun h => h1a (he1.mp h.1)), if_neg h1a, zero_mul]
      · rw [if_neg (fun h => h1a (he1.mp h.1)), if_neg h1a, zero_mul]
    · rw [collapse, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => by ring
  have hR1 : (∑ A ∈ U₁.powerset, ∑ B ∈ U₂.powerset, ∑ C ∈ R.powerset,
      ((∏ i ∈ A, w i) * (∏ i ∈ U₁ \ A, (1 - w i))) *
      ((∏ i ∈ B, w i) * (∏ i ∈ U₂ \ B, (1 - w i))) *
      ((∏ i ∈ C, w i) * (∏ i ∈ R \ C, (1 - w i))) * (if E₁ (A ∪ B ∪ C) then (1 : ℝ) else 0)) =
      ∑ A ∈ U₁.powerset, ((∏ i ∈ A, w i) * (∏ i ∈ U₁ \ A, (1 - w i))) * (if E₁ A then (1 : ℝ) else 0) := by
    trans ∑ A ∈ U₁.powerset, ∑ B ∈ U₂.powerset, ∑ C ∈ R.powerset,
        ((∏ i ∈ A, w i) * (∏ i ∈ U₁ \ A, (1 - w i))) *
        ((∏ i ∈ B, w i) * (∏ i ∈ U₂ \ B, (1 - w i))) *
        ((∏ i ∈ C, w i) * (∏ i ∈ R \ C, (1 - w i))) * (if E₁ A then (1 : ℝ) else 0)
    · refine Finset.sum_congr rfl fun A hA => Finset.sum_congr rfl fun B hB => Finset.sum_congr rfl fun C hC => ?_
      congr 1
      have he1 := hE1_abc A hA B hB C hC
      by_cases h1a : E₁ A
      · rw [if_pos (he1.mpr h1a), if_pos h1a]
      · rw [if_neg (fun h => h1a (he1.mp h)), if_neg h1a]
    · rw [collapse]
      refine Finset.sum_congr rfl fun A _ => ?_
      have hr : ∀ B : Finset ι,
          ((∏ i ∈ A, w i) * (∏ i ∈ U₁ \ A, (1 - w i))) *
          ((∏ i ∈ B, w i) * (∏ i ∈ U₂ \ B, (1 - w i))) * (if E₁ A then (1 : ℝ) else 0) =
          (((∏ i ∈ A, w i) * (∏ i ∈ U₁ \ A, (1 - w i))) * (if E₁ A then (1 : ℝ) else 0)) *
          ((∏ i ∈ B, w i) * (∏ i ∈ U₂ \ B, (1 - w i))) := fun B => by ring
      simp_rw [hr, ← Finset.mul_sum, hsum1 U₂, mul_one]
  have hR2 : (∑ A ∈ U₁.powerset, ∑ B ∈ U₂.powerset, ∑ C ∈ R.powerset,
      ((∏ i ∈ A, w i) * (∏ i ∈ U₁ \ A, (1 - w i))) *
      ((∏ i ∈ B, w i) * (∏ i ∈ U₂ \ B, (1 - w i))) *
      ((∏ i ∈ C, w i) * (∏ i ∈ R \ C, (1 - w i))) * (if E₂ (A ∪ B ∪ C) then (1 : ℝ) else 0)) =
      ∑ B ∈ U₂.powerset, ((∏ i ∈ B, w i) * (∏ i ∈ U₂ \ B, (1 - w i))) * (if E₂ B then (1 : ℝ) else 0) := by
    trans ∑ A ∈ U₁.powerset, ∑ B ∈ U₂.powerset, ∑ C ∈ R.powerset,
        ((∏ i ∈ A, w i) * (∏ i ∈ U₁ \ A, (1 - w i))) *
        ((∏ i ∈ B, w i) * (∏ i ∈ U₂ \ B, (1 - w i))) *
        ((∏ i ∈ C, w i) * (∏ i ∈ R \ C, (1 - w i))) * (if E₂ B then (1 : ℝ) else 0)
    · refine Finset.sum_congr rfl fun A hA => Finset.sum_congr rfl fun B hB => Finset.sum_congr rfl fun C hC => ?_
      congr 1
      have he2 := hE2_abc A hA B hB C hC
      by_cases h2b : E₂ B
      · rw [if_pos (he2.mpr h2b), if_pos h2b]
      · rw [if_neg (fun h => h2b (he2.mp h)), if_neg h2b]
    · rw [collapse]
      have hr : ∀ A : Finset ι,
          (∑ B ∈ U₂.powerset,
            ((∏ i ∈ A, w i) * (∏ i ∈ U₁ \ A, (1 - w i))) *
            ((∏ i ∈ B, w i) * (∏ i ∈ U₂ \ B, (1 - w i))) * (if E₂ B then (1 : ℝ) else 0)) =
          ((∏ i ∈ A, w i) * (∏ i ∈ U₁ \ A, (1 - w i))) *
          (∑ B ∈ U₂.powerset, ((∏ i ∈ B, w i) * (∏ i ∈ U₂ \ B, (1 - w i))) * (if E₂ B then (1 : ℝ) else 0)) := by
        intro A; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun B _ => by ring
      simp_rw [hr, ← Finset.sum_mul, hsum1 U₁, one_mul]
  rw [hL, hR1, hR2]

/-! ## Janson's Inequality (`Pr[∀ F ∈ ℱ, ¬ (F ⊆ W)] ≤ exp(- μ + Δ'/2)` and `exp(- μ^2 / (2 Δ))`) -/

/-- Conditioning on `A ⊆ W` is equivalent to setting weights on `A` to `1` and multiplying by `∏_{i ∈ A} w i`. -/
theorem bernProb_and_subset (w : ι → ℝ) (A : Finset ι)
    (E : Finset ι → Prop) [DecidablePred E] :
    bernProb w (fun S => A ⊆ S ∧ E S) =
    (∏ i ∈ A, w i) * bernProb (fun i => if i ∈ A then 1 else w i) E := by
  let w' : ι → ℝ := fun i => if i ∈ A then 1 else w i
  -- Notice bernWeight w' S = 0 whenever ¬ (A ⊆ S)!
  have hw'_zero : ∀ S : Finset ι, ¬ (A ⊆ S) → bernWeight w' S = 0 := by
    intro S hnot
    rw [Finset.not_subset] at hnot
    rcases hnot with ⟨a, haA, haS⟩
    unfold bernWeight
    have ha_mem : a ∈ Finset.univ \ S := by simp [haS]
    have hprod0 : ∏ i ∈ Finset.univ \ S, (1 - w' i) = 0 :=
      Finset.prod_eq_zero ha_mem (by simp [w', haA])
    rw [hprod0, mul_zero]
  have hw'_sub : ∀ S : Finset ι, A ⊆ S → (∏ i ∈ A, w i) * bernWeight w' S = bernWeight w S := by
    intro S hAS
    unfold bernWeight
    have h1 : ∏ i ∈ S, w' i = ∏ i ∈ S \ A, w i := by
      conv_lhs => rw [← Finset.union_sdiff_of_subset hAS]
      rw [Finset.prod_union disjoint_sdiff_self_right]
      have hA1 : ∏ i ∈ A, w' i = 1 := Finset.prod_eq_one fun i hi => by simp [w', hi]
      rw [hA1, one_mul]
      refine Finset.prod_congr rfl fun i hi => by
        simp only [Finset.mem_sdiff] at hi; simp [w', hi.2]
    have h2 : ∏ i ∈ Finset.univ \ S, (1 - w' i) = ∏ i ∈ Finset.univ \ S, (1 - w i) := by
      refine Finset.prod_congr rfl fun i hi => by
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hi
        have hiA : i ∉ A := fun h => hi (hAS h)
        simp [w', hiA]
    have hS : ∏ i ∈ S, w i = (∏ i ∈ A, w i) * (∏ i ∈ S \ A, w i) := by
      conv_lhs => rw [← Finset.union_sdiff_of_subset hAS]
      rw [Finset.prod_union disjoint_sdiff_self_right]
    rw [h1, h2, hS]; ring
  unfold bernProb
  rw [Finset.mul_sum]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter E) (fun S => A ⊆ S)]
  have hzero : ∑ S ∈ (Finset.univ.filter E).filter (fun S => ¬ A ⊆ S), (∏ i ∈ A, w i) * bernWeight w' S = 0 :=
    Finset.sum_eq_zero fun S hS => by
      simp only [Finset.mem_filter] at hS; rw [hw'_zero S hS.2, mul_zero]
  rw [hzero, add_zero]
  have hfilt : (Finset.univ.filter E).filter (fun S => A ⊆ S) = Finset.univ.filter (fun S => A ⊆ S ∧ E S) := by
    ext S; simp [and_comm]
  rw [hfilt]
  refine Finset.sum_congr rfl fun S hS => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
  exact (hw'_sub S hS.1).symm

/-- First form of Janson's inequality (`exp(-μ + Δ'/2)`): for any finite set `ℱ` of subsets of `ι`,
`Pr[∀ F ∈ ℱ, ¬ (F ⊆ W)] ≤ exp(- μ + Δ' / 2)` where `Δ' = ∑_{F ≠ G ∈ ℱ, F ∩ G ≠ ∅} Pr[F ∪ G ⊆ W]`. -/
theorem janson_linear {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1) (ℱ : Finset (Finset ι)) :
    bernProb w (fun S => ∀ F ∈ ℱ, ¬ F ⊆ S) ≤
    Real.exp (- (∑ F ∈ ℱ, ∏ x ∈ F, w x) +
      (∑ F ∈ ℱ, ∑ G ∈ ℱ.filter (fun G => G ≠ F ∧ ¬ Disjoint G F), ∏ x ∈ F ∪ G, w x) / 2) := by
  -- Induction on ℱ using Finset.induction_on: each inserted F adds Pr[F] to μ and
  -- ∑_{G ∈ ℱ, ¬ Disjoint G F} Pr[F ∪ G] to Δ'/2 (since each unordered pair {F, G} appears twice in Δ'!).
  induction ℱ using Finset.induction_on with
  | empty => simp [bernProb, sum_bernWeight_eq_one]
  | @insert F ℱ hF ih =>
      let Eprev : Finset ι → Prop := fun S => ∀ G ∈ ℱ, ¬ G ⊆ S
      let Eall : Finset ι → Prop := fun S => ∀ G ∈ insert F ℱ, ¬ G ⊆ S
      have hEall : ∀ S, Eall S ↔ Eprev S ∧ ¬ F ⊆ S := by
        intro S; simp [Eall, Eprev, and_comm]
      have hprob_split : bernProb w Eall = bernProb w Eprev - bernProb w (fun S => Eprev S ∧ F ⊆ S) := by
        have hsum := Finset.sum_filter_add_sum_filter_not (Finset.univ.filter Eprev) (fun S => F ⊆ S) (bernWeight w)
        have h1 : (Finset.univ.filter Eprev).filter (fun S => F ⊆ S) = Finset.univ.filter (fun S => Eprev S ∧ F ⊆ S) := by
          ext S; simp
        have h2 : (Finset.univ.filter Eprev).filter (fun S => ¬ F ⊆ S) = Finset.univ.filter Eall := by
          ext S; simp [hEall]
        rw [h1, h2] at hsum
        unfold bernProb; linarith
      -- Split ℱ into D (intersecting F) and I (disjoint from F)
      let D := ℱ.filter (fun G => ¬ Disjoint G F)
      let I := ℱ.filter (fun G => Disjoint G F)
      let ED : Finset ι → Prop := fun S => ∀ G ∈ D, ¬ G ⊆ S
      let EI : Finset ι → Prop := fun S => ∀ G ∈ I, ¬ G ⊆ S
      have hprev_eq : ∀ S, Eprev S ↔ ED S ∧ EI S := by
        intro S; simp only [Eprev, ED, EI, D, I, Finset.mem_filter]
        constructor
        · intro h; exact ⟨fun G hG => h G hG.1, fun G hG => h G hG.1⟩
        · rintro ⟨hD, hI⟩ G hG
          by_cases hd : Disjoint G F
          · exact hI G ⟨hG, hd⟩
          · exact hD G ⟨hG, hd⟩
      -- Key FKG + independence step:
      -- bernProb w (Eprev ∧ F ⊆ S) = (∏ x ∈ F, w x) * bernProb w' (ED ∧ EI)
      --   ≥ (∏ x ∈ F, w x) * bernProb w' ED * bernProb w' EI        (Harris on w')
      --   = (∏ x ∈ F, w x) * bernProb w' ED * bernProb w EI         (EI disjoint from F!)
      --   ≥ (∏ x ∈ F, w x) * bernProb w' ED * bernProb w Eprev      (Eprev → EI)
      --   = bernProb w Eprev * (∏ x ∈ F, w x - bernProb w (F ⊆ S ∧ ¬ ED S))
      --   ≥ bernProb w Eprev * (∏ x ∈ F, w x - ∑_{G ∈ D} ∏ x ∈ F ∪ G, w x)
      let w' : ι → ℝ := fun i => if i ∈ F then 1 else w i
      have hw' : ∀ i, 0 ≤ w' i ∧ w' i ≤ 1 := by
        intro i; dsimp [w']; split_ifs
        · exact ⟨by norm_num, le_refl 1⟩
        · exact hw i
      have hstep1 : bernProb w (fun S => Eprev S ∧ F ⊆ S) = (∏ x ∈ F, w x) * bernProb w' (fun S => ED S ∧ EI S) := by
        have heq : bernProb w (fun S => Eprev S ∧ F ⊆ S) = bernProb w (fun S => F ⊆ S ∧ (ED S ∧ EI S)) := by
          unfold bernProb; congr 1; ext S; simp [hprev_eq, and_comm]
        rw [heq, bernProb_and_subset]
      have hantiD : ∀ S T, S ⊆ T → ED T → ED S := fun S T hST hT G hG hGS => hT G hG (hGS.trans hST)
      have hantiI : ∀ S T, S ⊆ T → EI T → EI S := fun S T hST hT G hG hGS => hT G hG (hGS.trans hST)
      have hfkg : bernProb w' (fun S => ED S ∧ EI S) ≥ bernProb w' ED * bernProb w' EI :=
        harris_antitone hw' hantiD hantiI
      -- EI depends only on Finset.univ \ F, so bernProb w' EI = bernProb w EI!
      have hEI_indep : bernProb w' EI = bernProb w EI := by
        have hdep : ∀ S : Finset ι, EI S ↔ EI (S ∩ (Finset.univ \ F)) := by
          intro S; simp only [EI, I, Finset.mem_filter]
          constructor
          · intro h G hG hsub; exact h G hG (hsub.trans Finset.inter_subset_left)
          · intro h G hG hsub; apply h G hG
            intro x hx
            exact Finset.mem_inter.mpr ⟨hsub hx, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_left.mp hG.2 hx⟩⟩
        have hdisj : Disjoint F (Finset.univ \ F) := disjoint_sdiff_self_right
        -- bernProb w (F ⊆ S ∧ EI S) = (∏ x ∈ F, w x) * bernProb w' EI AND = (∏ x ∈ F, w x) * bernProb w EI?
        -- Careful: ∏ x ∈ F, w x could be 0! So prove directly by partitioning univ = F ∪ (univ \ F)!
        have hdirect : ∀ (u : ι → ℝ), (∀ i ∉ F, u i = w i) → bernProb u EI = bernProb w EI := by
          intro u hu
          let R := Finset.univ \ F
          have hpart : ∀ (v : ι → ℝ),
              bernProb v EI =
              ∑ B ∈ R.powerset, ((∏ i ∈ B, v i) * (∏ i ∈ R \ B, (1 - v i))) * (if EI B then (1 : ℝ) else 0) := by
            intro v
            have hpeq : bernProb v EI = ∑ S : Finset ι, bernWeight v S * (if EI S then (1 : ℝ) else 0) := by
              rw [← Finset.sum_filter_add_sum_filter_not Finset.univ EI]
              have h0 : ∑ S ∈ Finset.univ.filter (fun S => ¬ EI S), bernWeight v S * (if EI S then (1 : ℝ) else 0) = 0 :=
                Finset.sum_eq_zero fun S hS => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS; simp [hS]
              rw [h0, add_zero, bernProb]
              refine Finset.sum_congr rfl fun S hS => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS; simp [hS]
            rw [hpeq]
            -- Bijection S ↦ (S ∩ F, S ∩ R)
            have hbij : ∑ S : Finset ι, bernWeight v S * (if EI S then (1 : ℝ) else 0) =
                ∑ B ∈ R.powerset, ∑ A ∈ F.powerset,
                  ((∏ i ∈ A, v i) * (∏ i ∈ F \ A, (1 - v i))) *
                  ((∏ i ∈ B, v i) * (∏ i ∈ R \ B, (1 - v i))) * (if EI B then (1 : ℝ) else 0) := by
              rw [← Finset.sum_product']
              refine Finset.sum_bij (fun S _ => (S ∩ R, S ∩ F)) ?_ ?_ ?_ ?_
              · intro S _; simp [Finset.inter_subset_right]
              · intro S₁ _ S₂ _ hEq
                simp only [Prod.mk.injEq] at hEq
                ext x; by_cases hx : x ∈ F
                · have := Finset.ext_iff.mp hEq.2 x; simpa [hx] using this
                · have hxR : x ∈ R := by simp [R, hx]
                  have := Finset.ext_iff.mp hEq.1 x; simpa [hxR] using this
              · rintro ⟨B, A⟩ hBA
                simp only [Finset.mem_product, Finset.mem_powerset] at hBA
                refine ⟨A ∪ B, Finset.mem_univ _, ?_⟩
                simp only [Prod.mk.injEq]
                constructor
                · ext x; simp only [Finset.mem_inter, Finset.mem_union]
                  constructor
                  · rintro ⟨hxA | hxB, hxR⟩
                    · exact (Finset.disjoint_left.mp hdisj (hBA.2 hxA) hxR).elim
                    · exact hxB
                  · intro hxB; exact ⟨Or.inr hxB, hBA.1 hxB⟩
                · ext x; simp only [Finset.mem_inter, Finset.mem_union]
                  constructor
                  · rintro ⟨hxA | hxB, hxF⟩
                    · exact hxA
                    · exact (Finset.disjoint_left.mp hdisj hxF (hBA.1 hxB)).elim
                  · intro hxA; exact ⟨Or.inl hxA, hBA.2 hxA⟩
              · intro S _
                have hSeq : S = (S ∩ F) ∪ (S ∩ R) := by
                  ext x; simp only [Finset.mem_union, Finset.mem_inter, R, Finset.mem_sdiff, Finset.mem_univ, true_and]; tauto
                have hcomp : Finset.univ \ S = (F \ (S ∩ F)) ∪ (R \ (S ∩ R)) := by
                  ext x; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_inter, R]; tauto
                have hd1 : Disjoint (S ∩ F) (S ∩ R) := hdisj.mono Finset.inter_subset_right Finset.inter_subset_right
                have hd2 : Disjoint (F \ (S ∩ F)) (R \ (S ∩ R)) := hdisj.mono Finset.sdiff_subset Finset.sdiff_subset
                have hp1 : ∏ i ∈ S, v i = (∏ i ∈ S ∩ F, v i) * (∏ i ∈ S ∩ R, v i) := by
                  conv_lhs => rw [hSeq]; rw [Finset.prod_union hd1]
                have hp2 : ∏ i ∈ Finset.univ \ S, (1 - v i) = (∏ i ∈ F \ (S ∩ F), (1 - v i)) * (∏ i ∈ R \ (S ∩ R), (1 - v i)) := by
                  rw [hcomp, Finset.prod_union hd2]
                have hif : (if EI S then (1 : ℝ) else 0) = (if EI (S ∩ R) then (1 : ℝ) else 0) := by
                  by_cases h : EI (S ∩ R)
                  · rw [if_pos ((hdep S).mpr h), if_pos h]
                  · rw [if_neg (fun hs => h ((hdep S).mp hs)), if_neg h]
                unfold bernWeight; rw [hp1, hp2, hif]; ring
            rw [hbij]
            have hsumF : ∑ A ∈ F.powerset, (∏ i ∈ A, v i) * (∏ i ∈ F \ A, (1 - v i)) = 1 := sum_bernWeight_powerset v F
            refine Finset.sum_congr rfl fun B _ => ?_
            have hrew : ∀ A : Finset ι,
                ((∏ i ∈ A, v i) * (∏ i ∈ F \ A, (1 - v i))) *
                ((∏ i ∈ B, v i) * (∏ i ∈ R \ B, (1 - v i))) * (if EI B then (1 : ℝ) else 0) =
                ((∏ i ∈ A, v i) * (∏ i ∈ F \ A, (1 - v i))) *
                (((∏ i ∈ B, v i) * (∏ i ∈ R \ B, (1 - v i))) * (if EI B then (1 : ℝ) else 0)) := fun _ => by ring
            simp_rw [hrew, ← Finset.sum_mul, hsumF, one_mul]
          rw [hpart u, hpart w]
          refine Finset.sum_congr rfl fun B hB => ?_
          have hBR : B ⊆ R := Finset.mem_powerset.mp hB
          have hp1 : ∏ i ∈ B, u i = ∏ i ∈ B, w i :=
            Finset.prod_congr rfl fun i hi => hu i (Finset.mem_sdiff.mp (hBR hi)).2
          have hp2 : ∏ i ∈ R \ B, (1 - u i) = ∏ i ∈ R \ B, (1 - w i) :=
            Finset.prod_congr rfl fun i hi => by rw [hu i (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hi).1).2]
          rw [hp1, hp2]
        exact hdirect w' (fun i hi => by simp [w', hi])
      have hEI_ge : bernProb w EI ≥ bernProb w Eprev :=
        bernProb_mono hw fun S hS => (hprev_eq S).mp hS |>.2
      -- Bound (∏ x ∈ F, w x) * bernProb w' ED ≥ (∏ x ∈ F, w x) - ∑ G ∈ D, ∏ x ∈ F ∪ G, w x
      have hED_lb : (∏ x ∈ F, w x) * bernProb w' ED ≥ (∏ x ∈ F, w x) - ∑ G ∈ D, ∏ x ∈ F ∪ G, w x := by
        have hc : bernProb w' ED = 1 - bernProb w' (fun S => ¬ ED S) := by
          have := bernProb_compl w' ED; linarith
        rw [hc, mul_sub, mul_one]
        have hunion : (∏ x ∈ F, w x) * bernProb w' (fun S => ¬ ED S) ≤ ∑ G ∈ D, ∏ x ∈ F ∪ G, w x := by
          rw [← bernProb_and_subset w F (fun S => ¬ ED S)]
          have hsub : bernProb w (fun S => F ⊆ S ∧ ¬ ED S) ≤ ∑ G ∈ D, bernProb w (fun S => F ∪ G ⊆ S) := by
            -- Indicator union bound!
            unfold bernProb
            have h1 : ∑ S ∈ Finset.univ.filter (fun S => F ⊆ S ∧ ¬ ED S), bernWeight w S ≤
                ∑ S ∈ Finset.univ.filter (fun S => F ⊆ S ∧ ¬ ED S), ∑ G ∈ D, (if F ∪ G ⊆ S then bernWeight w S else 0) := by
              refine Finset.sum_le_sum fun S hS => ?_
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, ED, not_forall, not_not] at hS
              rcases hS.2 with ⟨G₀, hG₀, hG₀S⟩
              have hFG : F ∪ G₀ ⊆ S := Finset.union_subset hS.1 hG₀S
              calc bernWeight w S
                  = (if F ∪ G₀ ⊆ S then bernWeight w S else 0) := by simp [hFG]
                _ ≤ ∑ G ∈ D, (if F ∪ G ⊆ S then bernWeight w S else 0) :=
                    Finset.single_le_sum (f := fun G => if F ∪ G ⊆ S then bernWeight w S else 0)
                      (fun G _ => by split_ifs; exact bernWeight_nonneg hw S; rfl) hG₀
            calc ∑ S ∈ Finset.univ.filter (fun S => F ⊆ S ∧ ¬ ED S), bernWeight w S
                ≤ ∑ S ∈ Finset.univ.filter (fun S => F ⊆ S ∧ ¬ ED S), ∑ G ∈ D, (if F ∪ G ⊆ S then bernWeight w S else 0) := h1
              _ ≤ ∑ S : Finset ι, ∑ G ∈ D, (if F ∪ G ⊆ S then bernWeight w S else 0) :=
                  Finset.sum_le_univ_sum_of_nonneg fun S => Finset.sum_nonneg fun G _ => by
                    split_ifs; exact bernWeight_nonneg hw S; rfl
              _ = ∑ G ∈ D, ∑ S : Finset ι, (if F ∪ G ⊆ S then bernWeight w S else 0) := Finset.sum_comm
              _ = ∑ G ∈ D, ∑ S ∈ Finset.univ.filter (fun S => F ∪ G ⊆ S), bernWeight w S := by
                  refine Finset.sum_congr rfl fun G _ => by rw [Finset.sum_filter]
          calc bernProb w (fun S => F ⊆ S ∧ ¬ ED S)
              ≤ ∑ G ∈ D, bernProb w (fun S => F ∪ G ⊆ S) := hsub
            _ = ∑ G ∈ D, ∏ x ∈ F ∪ G, w x := Finset.sum_congr rfl fun G _ => bernProb_subset w (F ∪ G)
        linarith
      -- Combine: bernProb w Eall ≤ bernProb w Eprev * (1 - (∏ F - ∑_D ∏ F∪G)) ≤ bernProb w Eprev * exp(-(∏ F - ∑_D ∏ F∪G))
      have hprod_nn : 0 ≤ ∏ x ∈ F, w x := Finset.prod_nonneg fun i _ => (hw i).1
      have hED_nn : 0 ≤ bernProb w' ED := bernProb_nonneg hw' ED
      have hkey : bernProb w (fun S => Eprev S ∧ F ⊆ S) ≥
          bernProb w Eprev * ((∏ x ∈ F, w x) - ∑ G ∈ D, ∏ x ∈ F ∪ G, w x) := by
        calc bernProb w (fun S => Eprev S ∧ F ⊆ S)
            = (∏ x ∈ F, w x) * bernProb w' (fun S => ED S ∧ EI S) := hstep1
          _ ≥ (∏ x ∈ F, w x) * (bernProb w' ED * bernProb w' EI) := mul_le_mul_of_nonneg_left hfkg hprod_nn
          _ = ((∏ x ∈ F, w x) * bernProb w' ED) * bernProb w EI := by rw [hEI_indep]; ring
          _ ≥ ((∏ x ∈ F, w x) * bernProb w' ED) * bernProb w Eprev :=
              mul_le_mul_of_nonneg_left hEI_ge (mul_nonneg hprod_nn hED_nn)
          _ = bernProb w Eprev * ((∏ x ∈ F, w x) * bernProb w' ED) := by ring
          _ ≥ bernProb w Eprev * ((∏ x ∈ F, w x) - ∑ G ∈ D, ∏ x ∈ F ∪ G, w x) :=
              mul_le_mul_of_nonneg_left hED_lb (bernProb_nonneg hw Eprev)
      have hEall_le : bernProb w Eall ≤
          bernProb w Eprev * Real.exp (- (∏ x ∈ F, w x) + ∑ G ∈ D, ∏ x ∈ F ∪ G, w x) := by
        have h1 : bernProb w Eall ≤ bernProb w Eprev * (1 + (- (∏ x ∈ F, w x) + ∑ G ∈ D, ∏ x ∈ F ∪ G, w x)) := by
          rw [hprob_split]; linarith
        have hexp : 1 + (- (∏ x ∈ F, w x) + ∑ G ∈ D, ∏ x ∈ F ∪ G, w x) ≤
            Real.exp (- (∏ x ∈ F, w x) + ∑ G ∈ D, ∏ x ∈ F ∪ G, w x) := by
          have := Real.add_one_le_exp (- (∏ x ∈ F, w x) + ∑ G ∈ D, ∏ x ∈ F ∪ G, w x)
          linarith
        exact h1.trans (mul_le_mul_of_nonneg_left hexp (bernProb_nonneg hw Eprev))
      -- Match exponent sum on insert F ℱ!
      have hmu_ins : ∑ A ∈ insert F ℱ, ∏ x ∈ A, w x = (∏ x ∈ F, w x) + ∑ A ∈ ℱ, ∏ x ∈ A, w x :=
        Finset.sum_insert hF
      have hdel_ins : (∑ A ∈ insert F ℱ, ∑ B ∈ (insert F ℱ).filter (fun G => G ≠ A ∧ ¬ Disjoint G A), ∏ x ∈ A ∪ B, w x) =
          (∑ A ∈ ℱ, ∑ B ∈ ℱ.filter (fun G => G ≠ A ∧ ¬ Disjoint G A), ∏ x ∈ A ∪ B, w x) +
          2 * ∑ G ∈ D, ∏ x ∈ F ∪ G, w x := by
        rw [Finset.sum_insert hF]
        have hfiltF : (insert F ℱ).filter (fun G => G ≠ F ∧ ¬ Disjoint G F) = D := by
          ext G; simp only [D, Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hG, hne, hnd⟩
            · exact (hne rfl).elim
            · exact ⟨hG, hnd⟩
          · rintro ⟨hG, hnd⟩
            exact ⟨Or.inr hG, fun h => hF (h ▸ hG), hnd⟩
        rw [hfiltF]
        have hinner : ∀ A ∈ ℱ,
            ∑ B ∈ (insert F ℱ).filter (fun G => G ≠ A ∧ ¬ Disjoint G A), ∏ x ∈ A ∪ B, w x =
            (∑ B ∈ ℱ.filter (fun G => G ≠ A ∧ ¬ Disjoint G A), ∏ x ∈ A ∪ B, w x) +
            (if ¬ Disjoint A F then ∏ x ∈ F ∪ A, w x else 0) := by
          intro A hA
          have hneFA : F ≠ A := fun h => hF (h ▸ hA)
          by_cases hnd : ¬ Disjoint A F
          · have hnd' : ¬ Disjoint F A := fun hd => hnd hd.symm
            have hfeq : (insert F ℱ).filter (fun G => G ≠ A ∧ ¬ Disjoint G A) =
                insert F (ℱ.filter (fun G => G ≠ A ∧ ¬ Disjoint G A)) := by
              ext G; simp only [Finset.mem_filter, Finset.mem_insert]
              constructor
              · rintro ⟨rfl | hG, hne, hndG⟩
                · exact Or.inl rfl
                · exact Or.inr ⟨hG, hne, hndG⟩
              · rintro (rfl | ⟨hG, hne, hndG⟩)
                · exact ⟨Or.inl rfl, hneFA, hnd'⟩
                · exact ⟨Or.inr hG, hne, hndG⟩
            rw [hfeq, Finset.sum_insert (by simp [hF]), if_pos hnd, Finset.union_comm A F]; ring
          · have hnd' : Disjoint F A := (not_not.mp hnd).symm
            have hfeq : (insert F ℱ).filter (fun G => G ≠ A ∧ ¬ Disjoint G A) =
                ℱ.filter (fun G => G ≠ A ∧ ¬ Disjoint G A) := by
              ext G; simp only [Finset.mem_filter, Finset.mem_insert]
              constructor
              · rintro ⟨rfl | hG, _, hndG⟩
                · exact (hndG hnd').elim
                · exact ⟨hG, by assumption, hndG⟩
              · rintro ⟨hG, hne, hndG⟩; exact ⟨Or.inr hG, hne, hndG⟩
            rw [hfeq, if_neg hnd, add_zero]
        rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib]
        have hDsum : ∑ A ∈ ℱ, (if ¬ Disjoint A F then ∏ x ∈ F ∪ A, w x else 0) = ∑ G ∈ D, ∏ x ∈ F ∪ G, w x := by
          rw [← Finset.sum_filter]
        rw [hDsum]; ring
      calc bernProb w Eall
          ≤ bernProb w Eprev * Real.exp (- (∏ x ∈ F, w x) + ∑ G ∈ D, ∏ x ∈ F ∪ G, w x) := hEall_le
        _ ≤ Real.exp (- (∑ A ∈ ℱ, ∏ x ∈ A, w x) +
              (∑ A ∈ ℱ, ∑ B ∈ ℱ.filter (fun G => G ≠ A ∧ ¬ Disjoint G A), ∏ x ∈ A ∪ B, w x) / 2) *
            Real.exp (- (∏ x ∈ F, w x) + ∑ G ∈ D, ∏ x ∈ F ∪ G, w x) :=
            mul_le_mul_of_nonneg_right ih (Real.exp_pos _).le
        _ = Real.exp (- (∑ A ∈ insert F ℱ, ∏ x ∈ A, w x) +
              (∑ A ∈ insert F ℱ, ∑ B ∈ (insert F ℱ).filter (fun G => G ≠ A ∧ ¬ Disjoint G A), ∏ x ∈ A ∪ B, w x) / 2) := by
            rw [← Real.exp_add, hmu_ins, hdel_ins]; congr 1; ring

/-- Quadratic Janson's inequality (`exp(- μ^2 / (2 Δ))`) via random subsampling of `ℱ` with probability `c = μ / Δ`. -/
theorem janson_inequality {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1) (ℱ : Finset (Finset ι))
    (hnonempty : ∀ F ∈ ℱ, F.Nonempty)
    (hΔ_pos : 0 < ∑ F ∈ ℱ, ∑ G ∈ ℱ.filter (fun G => ¬ Disjoint G F), ∏ x ∈ F ∪ G, w x) :
    bernProb w (fun S => ∀ F ∈ ℱ, ¬ F ⊆ S) ≤
    Real.exp (- (∑ F ∈ ℱ, ∏ x ∈ F, w x) ^ 2 /
      (2 * ∑ F ∈ ℱ, ∑ G ∈ ℱ.filter (fun G => ¬ Disjoint G F), ∏ x ∈ F ∪ G, w x)) := by
  set μ := ∑ F ∈ ℱ, ∏ x ∈ F, w x
  set Δ := ∑ F ∈ ℱ, ∑ G ∈ ℱ.filter (fun G => ¬ Disjoint G F), ∏ x ∈ F ∪ G, w x
  set Δ' := ∑ F ∈ ℱ, ∑ G ∈ ℱ.filter (fun G => G ≠ F ∧ ¬ Disjoint G F), ∏ x ∈ F ∪ G, w x
  have hμ_nn : 0 ≤ μ := Finset.sum_nonneg fun F _ => Finset.prod_nonneg fun i _ => (hw i).1
  have hΔ'_le : Δ' ≤ Δ := by
    refine Finset.sum_le_sum fun F _ => Finset.sum_le_sum_of_subset_of_nonneg ?_ fun G _ _ =>
      Finset.prod_nonneg fun i _ => (hw i).1
    intro G hG; simp only [Finset.mem_filter] at hG ⊢; exact ⟨hG.1, hG.2.2⟩
  have hμ_le_Δ : μ ≤ Δ := by
    refine Finset.sum_le_sum fun F hF => ?_
    have hemp : F ≠ ∅ := (hnonempty F hF).ne_empty
    have hnd : ¬ Disjoint F F := fun hd => hemp (disjoint_self.mp hd)
    have hmem : F ∈ ℱ.filter (fun G => ¬ Disjoint G F) := Finset.mem_filter.mpr ⟨hF, hnd⟩
    calc ∏ x ∈ F, w x = ∏ x ∈ F ∪ F, w x := by simp
      _ ≤ ∑ G ∈ ℱ.filter (fun G => ¬ Disjoint G F), ∏ x ∈ F ∪ G, w x :=
          Finset.single_le_sum (fun G _ => Finset.prod_nonneg fun i _ => (hw i).1) hmem
  -- Subsampling expectation over ℱ' ⊆ ℱ with constant weight c = μ / Δ ∈ [0, 1]!
  let c : ℝ := μ / Δ
  have hc0 : 0 ≤ c := div_nonneg hμ_nn hΔ_pos.le
  have hc1 : c ≤ 1 := (div_le_one hΔ_pos).mpr hμ_le_Δ
  let score : Finset (Finset ι) → ℝ := fun ℱ' =>
    (∑ F ∈ ℱ', ∏ x ∈ F, w x) -
    (∑ F ∈ ℱ', ∑ G ∈ ℱ'.filter (fun G => G ≠ F ∧ ¬ Disjoint G F), ∏ x ∈ F ∪ G, w x) / 2
  -- Show E_{ℱ' ⊆_c ℱ}[score ℱ'] = c * μ - c^2 * Δ' / 2 ≥ μ^2 / (2 Δ)!
  let subW : Finset ℱ → ℝ := fun T => bernWeight (fun _ : ℱ => c) T
  have hsubW_nn : ∀ T : Finset ℱ, 0 ≤ subW T := fun T => bernWeight_nonneg (fun _ => ⟨hc0, hc1⟩) T
  have hsubW_sum : ∑ T : Finset ℱ, subW T = 1 := sum_bernWeight_eq_one _
  let lift : Finset ℱ → Finset (Finset ι) := fun T => T.image Subtype.val
  have hexp_score : ∑ T : Finset ℱ, subW T * score (lift T) = c * μ - c ^ 2 * Δ' / 2 := by
    have h1 : ∑ T : Finset ℱ, subW T * (∑ F ∈ lift T, ∏ x ∈ F, w x) = c * μ := by
      have hrew : ∀ T : Finset ℱ,
          subW T * (∑ F ∈ lift T, ∏ x ∈ F, w x) =
          ∑ a : ℱ, (if a ∈ T then subW T * (∏ x ∈ a.1, w x) else 0) := by
        intro T
        have hlift : ∑ F ∈ lift T, ∏ x ∈ F, w x = ∑ a ∈ T, ∏ x ∈ a.1, w x :=
          Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)
        rw [hlift, Finset.mul_sum, ← Finset.sum_filter]
        refine Finset.sum_congr (by ext a; simp) fun _ _ => rfl
      simp_rw [hrew]
      rw [Finset.sum_comm]
      have hterm : ∀ a : ℱ, ∑ T : Finset ℱ, (if a ∈ T then subW T * (∏ x ∈ a.1, w x) else 0) =
          c * (∏ x ∈ a.1, w x) := by
        intro a
        have hfilt : ∑ T : Finset ℱ, (if a ∈ T then subW T * (∏ x ∈ a.1, w x) else 0) =
            (∑ T ∈ Finset.univ.filter (fun T : Finset ℱ => ({a} : Finset ℱ) ⊆ T), subW T) * (∏ x ∈ a.1, w x) := by
          rw [Finset.sum_mul, ← Finset.sum_filter]
          refine Finset.sum_congr (by ext T; simp) fun _ _ => rfl
        rw [hfilt]
        have hsub : bernProb (fun _ : ℱ => c) (fun T => ({a} : Finset ℱ) ⊆ T) = c := by
          rw [bernProb_subset]; simp
        exact congrArg (· * (∏ x ∈ a.1, w x)) hsub
      simp_rw [hterm, ← Finset.mul_sum]
      congr 1
      exact Finset.sum_coe_sort ℱ (fun F => ∏ x ∈ F, w x)
    have h2 : ∑ T : Finset ℱ, subW T * (∑ F ∈ lift T, ∑ G ∈ (lift T).filter (fun G => G ≠ F ∧ ¬ Disjoint G F), ∏ x ∈ F ∪ G, w x) =
        c ^ 2 * Δ' := by
      have hrew : ∀ T : Finset ℱ,
          subW T * (∑ F ∈ lift T, ∑ G ∈ (lift T).filter (fun G => G ≠ F ∧ ¬ Disjoint G F), ∏ x ∈ F ∪ G, w x) =
          ∑ a : ℱ, ∑ b ∈ Finset.univ.filter (fun b : ℱ => b.1 ≠ a.1 ∧ ¬ Disjoint b.1 a.1),
            (if ({a, b} : Finset ℱ) ⊆ T then subW T * (∏ x ∈ a.1 ∪ b.1, w x) else 0) := by
        intro T
        have hlift : ∑ F ∈ lift T, ∑ G ∈ (lift T).filter (fun G => G ≠ F ∧ ¬ Disjoint G F), ∏ x ∈ F ∪ G, w x =
            ∑ a ∈ T, ∑ b ∈ T.filter (fun b : ℱ => b.1 ≠ a.1 ∧ ¬ Disjoint b.1 a.1), ∏ x ∈ a.1 ∪ b.1, w x := by
          rw [Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)]
          refine Finset.sum_congr rfl fun a _ => ?_
          have hf : (lift T).filter (fun G => G ≠ a.1 ∧ ¬ Disjoint G a.1) =
              (T.filter (fun b : ℱ => b.1 ≠ a.1 ∧ ¬ Disjoint b.1 a.1)).image Subtype.val := by
            ext G; simp only [lift, Finset.mem_filter, Finset.mem_image]
            constructor
            · rintro ⟨⟨b, hbT, rfl⟩, hne, hnd⟩; exact ⟨b, ⟨hbT, hne, hnd⟩, rfl⟩
            · rintro ⟨b, ⟨hbT, hne, hnd⟩, rfl⟩; exact ⟨⟨b, hbT, rfl⟩, hne, hnd⟩
          rw [hf, Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)]
        rw [hlift, Finset.mul_sum]
        have hstep : ∀ a ∈ T,
            subW T * (∑ b ∈ T.filter (fun b : ℱ => b.1 ≠ a.1 ∧ ¬ Disjoint b.1 a.1), ∏ x ∈ a.1 ∪ b.1, w x) =
            ∑ b ∈ Finset.univ.filter (fun b : ℱ => b.1 ≠ a.1 ∧ ¬ Disjoint b.1 a.1),
              (if ({a, b} : Finset ℱ) ⊆ T then subW T * (∏ x ∈ a.1 ∪ b.1, w x) else 0) := by
          intro a haT
          rw [Finset.mul_sum, ← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.insert_subset_iff, Finset.singleton_subset_iff, haT, true_and]
          tauto
        rw [Finset.sum_congr rfl hstep]
        symm
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : ℱ => a ∈ T)]
        have hnotT : ∑ a ∈ Finset.univ.filter (fun a : ℱ => a ∉ T),
            ∑ b ∈ Finset.univ.filter (fun b : ℱ => b.1 ≠ a.1 ∧ ¬ Disjoint b.1 a.1),
              (if ({a, b} : Finset ℱ) ⊆ T then subW T * (∏ x ∈ a.1 ∪ b.1, w x) else 0) = 0 :=
          Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b _ => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
            have : ¬ ({a, b} : Finset ℱ) ⊆ T := fun h => ha (h (Finset.mem_insert_self a {b}))
            simp [this]
        rw [hnotT, add_zero]
        refine Finset.sum_congr (by ext a; simp) fun _ _ => rfl
      simp_rw [hrew]
      rw [Finset.sum_comm]
      have hterm : ∀ a : ℱ,
          ∑ T : Finset ℱ, ∑ b ∈ Finset.univ.filter (fun b : ℱ => b.1 ≠ a.1 ∧ ¬ Disjoint b.1 a.1),
            (if ({a, b} : Finset ℱ) ⊆ T then subW T * (∏ x ∈ a.1 ∪ b.1, w x) else 0) =
          c ^ 2 * ∑ b ∈ Finset.univ.filter (fun b : ℱ => b.1 ≠ a.1 ∧ ¬ Disjoint b.1 a.1), ∏ x ∈ a.1 ∪ b.1, w x := by
        intro a
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b hb => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
        have hne : a ≠ b := fun h => hb.1 (congrArg Subtype.val h.symm)
        have hfilt : ∑ T : Finset ℱ, (if ({a, b} : Finset ℱ) ⊆ T then subW T * (∏ x ∈ a.1 ∪ b.1, w x) else 0) =
            bernProb (fun _ : ℱ => c) (fun T => ({a, b} : Finset ℱ) ⊆ T) * (∏ x ∈ a.1 ∪ b.1, w x) := by
          unfold bernProb; rw [Finset.sum_mul, ← Finset.sum_filter]
        rw [hfilt, bernProb_subset, Finset.prod_pair hne, pow_two]
      simp_rw [hterm, ← Finset.mul_sum]
      congr 1
      -- Convert subtype sum back to ℱ sum
      dsimp only [Δ']
      rw [← Finset.sum_coe_sort ℱ]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_attach (ℱ.filter (fun G => G ≠ a.1 ∧ ¬ Disjoint G a.1))]
      refine Finset.sum_bij (fun b hb => ⟨b.1, Finset.mem_filter.mpr ⟨b.2, (Finset.mem_filter.mp hb).2⟩⟩) ?_ ?_ ?_ ?_
      · intro b _; exact Finset.mem_attach _ _
      · intro b₁ _ b₂ _ h; exact Subtype.ext (Subtype.mk.inj h)
      · rintro ⟨G, hG⟩ _
        have hGf := Finset.mem_filter.mp hG
        exact ⟨⟨G, hGf.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hGf.2⟩, rfl⟩
      · intro _ _; rfl
    have hsplit : ∀ T : Finset ℱ,
        subW T * score (lift T) =
        subW T * (∑ F ∈ lift T, ∏ x ∈ F, w x) -
        (subW T * (∑ F ∈ lift T, ∑ G ∈ (lift T).filter (fun G => G ≠ F ∧ ¬ Disjoint G F), ∏ x ∈ F ∪ G, w x)) / 2 :=
      fun T => by dsimp [score]; ring
    simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.sum_div, h1, h2]
  -- Existence of some T₀ achieving score (lift T₀) ≥ c * μ - c^2 * Δ' / 2
  have hexists : ∃ T₀ : Finset ℱ, c * μ - c ^ 2 * Δ' / 2 ≤ score (lift T₀) := by
    by_contra hall
    push_neg at hall
    have hlt : ∑ T : Finset ℱ, subW T * score (lift T) < ∑ T : Finset ℱ, subW T * (c * μ - c ^ 2 * Δ' / 2) := by
      refine Finset.sum_lt_sum (fun T _ => mul_le_mul_of_nonneg_left (hall T).le (hsubW_nn T)) ?_
      -- Since ∑ subW T = 1 > 0, there is at least one T with subW T > 0!
      have hposT : ∃ T : Finset ℱ, 0 < subW T := by
        by_contra hno; push_neg at hno
        have hle0 : ∑ T : Finset ℱ, subW T ≤ 0 := Finset.sum_nonpos fun T _ => hno T
        linarith
      rcases hposT with ⟨T, hT⟩
      exact ⟨T, Finset.mem_univ _, mul_lt_mul_of_pos_left (hall T) hT⟩
    rw [← Finset.sum_mul, hsubW_sum, one_mul, hexp_score] at hlt
    exact lt_irrefl _ hlt
  rcases hexists with ⟨T₀, hT₀⟩
  have hsub_F : lift T₀ ⊆ ℱ := by
    intro F hF; rcases Finset.mem_image.mp hF with ⟨a, _, rfl⟩; exact a.2
  have hmono : bernProb w (fun S => ∀ F ∈ ℱ, ¬ F ⊆ S) ≤ bernProb w (fun S => ∀ F ∈ lift T₀, ¬ F ⊆ S) :=
    bernProb_mono hw fun S hS F hF => hS F (hsub_F hF)
  have hj := janson_linear hw (lift T₀)
  have hscore_lb : μ ^ 2 / (2 * Δ) ≤ score (lift T₀) := by
    have h1 : μ ^ 2 / (2 * Δ) = c * μ - c ^ 2 * Δ / 2 := by
      dsimp [c]; field_simp [hΔ_pos.ne']; ring
    have h2 : c ^ 2 * Δ' / 2 ≤ c ^ 2 * Δ / 2 := by
      have : 0 ≤ c ^ 2 := sq_nonneg c
      nlinarith
    linarith
  have hexp_le : Real.exp (- score (lift T₀)) ≤ Real.exp (- μ ^ 2 / (2 * Δ)) := by
    apply Real.exp_le_exp.mpr
    have : - μ ^ 2 / (2 * Δ) = -(μ ^ 2 / (2 * Δ)) := by ring
    linarith
  have hj' : bernProb w (fun S => ∀ F ∈ lift T₀, ¬ F ⊆ S) ≤ Real.exp (- score (lift T₀)) := by
    have : - (∑ F ∈ lift T₀, ∏ x ∈ F, w x) +
        (∑ F ∈ lift T₀, ∑ G ∈ (lift T₀).filter (fun G => G ≠ F ∧ ¬ Disjoint G F), ∏ x ∈ F ∪ G, w x) / 2 =
        - score (lift T₀) := by dsimp [score]; ring
    rwa [this] at hj
  exact hmono.trans (hj'.trans hexp_le)

/-- **Block-marginalization theorem**: Given pairwise-disjoint coordinate blocks `Φ : α → Finset ι`,
the indicator subset `T(W) = {a : α | Φ a ⊆ W}` follows an EXACT independent product Bernoulli
distribution on `α` with coordinate weights `w' a = ∏ i ∈ Φ a, w i`! -/
theorem bernProb_block_marginal {α : Type*} [Fintype α] [DecidableEq α]
    (w : ι → ℝ) (Φ : α → Finset ι)
    (hdisj : ∀ a b : α, a ≠ b → Disjoint (Φ a) (Φ b))
    (E : Finset α → Prop) [DecidablePred E] :
    bernProb w (fun S => E (Finset.univ.filter fun a => Φ a ⊆ S)) =
    bernProb (fun a => ∏ i ∈ Φ a, w i) E := by
  -- Prove the exact fiber-weight identity for every T : Finset α:
  -- bernProb w (fun S => univ.filter (fun a => Φ a ⊆ S) = T) = bernWeight (fun a => ∏ i ∈ Φ a, w i) T!
  have hfiber : ∀ T : Finset α,
      bernProb w (fun S => Finset.univ.filter (fun a => Φ a ⊆ S) = T) =
      bernWeight (fun a => ∏ i ∈ Φ a, w i) T := by
    intro T
    -- Generalize over any finite set U : Finset α of blocks!
    have hgen : ∀ (U : Finset α) (T : Finset α), T ⊆ U →
        bernProb w (fun S => U.filter (fun a => Φ a ⊆ S) = T) =
        (∏ a ∈ T, ∏ i ∈ Φ a, w i) * (∏ a ∈ U \ T, (1 - ∏ i ∈ Φ a, w i)) := by
      intro U
      induction U using Finset.induction_on with
      | empty =>
          intro T hT
          have hTe : T = ∅ := Finset.subset_empty.mp hT
          subst hTe
          simp [bernProb, sum_bernWeight_eq_one]
      | @insert a U ha ih =>
          intro T hTU
          -- Split on whether a ∈ T, using bernProb_disjoint_indep between Φ a and ⋃_{b ∈ U} Φ b!
          let Ucoords : Finset ι := U.biUnion Φ
          have hd_aU : Disjoint (Φ a) Ucoords := by
            rw [Finset.disjoint_biUnion_right]
            intro b hb
            exact hdisj a b (fun h => ha (h ▸ hb))
          have hdep_U : ∀ (T' : Finset α) (S : Finset ι),
              (U.filter (fun b => Φ b ⊆ S) = T') ↔ (U.filter (fun b => Φ b ⊆ S ∩ Ucoords) = T') := by
            intro T' S
            suffices U.filter (fun b => Φ b ⊆ S) = U.filter (fun b => Φ b ⊆ S ∩ Ucoords) by rw [this]
            ext b; simp only [Finset.mem_filter]
            refine and_congr_right fun hb => ?_
            constructor
            · intro hsub; exact Finset.subset_inter hsub (Finset.subset_biUnion_of_mem Φ hb)
            · intro hsub; exact hsub.trans Finset.inter_subset_left
          have hdep_a : ∀ S : Finset ι, (Φ a ⊆ S) ↔ (Φ a ⊆ S ∩ Φ a) := fun S =>
            ⟨fun h => Finset.subset_inter h (le_refl _), fun h => h.trans Finset.inter_subset_left⟩
          by_cases haT : a ∈ T
          · let T' := T.erase a
            have hT'U : T' ⊆ U := by
              intro b hb; rcases Finset.mem_insert.mp (hTU (Finset.mem_of_mem_erase hb)) with rfl | hbU
              · exact (Finset.ne_of_mem_erase hb rfl).elim
              · exact hbU
            have hev : ∀ S : Finset ι,
                ((insert a U).filter (fun b => Φ b ⊆ S) = T) ↔
                (Φ a ⊆ S ∧ U.filter (fun b => Φ b ⊆ S) = T') := by
              intro S; constructor
              · intro h
                have ha_in : Φ a ⊆ S := by
                  have : a ∈ (insert a U).filter (fun b => Φ b ⊆ S) := h.symm ▸ haT
                  exact (Finset.mem_filter.mp this).2
                refine ⟨ha_in, ?_⟩
                ext b; simp only [T', Finset.mem_erase, Finset.mem_filter]
                rw [← h]; simp only [Finset.mem_filter, Finset.mem_insert]
                constructor
                · rintro ⟨hbU, hbS⟩; exact ⟨fun hba => ha (hba ▸ hbU), Or.inr hbU, hbS⟩
                · rintro ⟨hba, rfl | hbU, hbS⟩
                  · exact (hba rfl).elim
                  · exact ⟨hbU, hbS⟩
              · rintro ⟨haS, hU⟩
                ext b; simp only [Finset.mem_filter, Finset.mem_insert]
                by_cases hba : b = a
                · subst hba; simp [haS, haT]
                · have h1 : (b ∈ T) ↔ (b ∈ T') := by simp [T', hba]
                  rw [h1, ← hU]; simp [hba]
            have hpeq : bernProb w (fun S => (insert a U).filter (fun b => Φ b ⊆ S) = T) =
                bernProb w (fun S => Φ a ⊆ S ∧ U.filter (fun b => Φ b ⊆ S) = T') := by
              unfold bernProb; congr 1; ext S; simp [hev]
            rw [hpeq, bernProb_disjoint_indep w hd_aU hdep_a (hdep_U T'), bernProb_subset, ih T' hT'U]
            have hT_eq : T = insert a T' := (Finset.insert_erase haT).symm
            have hdiff : insert a U \ T = U \ T' := by
              ext b; simp only [Finset.mem_sdiff, Finset.mem_insert, T', Finset.mem_erase]
              by_cases hba : b = a
              · subst hba; simp [haT, ha]
              · simp [hba]
            rw [hdiff]; conv_rhs => rw [hT_eq, Finset.prod_insert (Finset.notMem_erase a T)]
            ring
          · have hTU' : T ⊆ U := by
              intro b hb; rcases Finset.mem_insert.mp (hTU hb) with rfl | hbU
              · exact (haT hb).elim
              · exact hbU
            have hev : ∀ S : Finset ι,
                ((insert a U).filter (fun b => Φ b ⊆ S) = T) ↔
                ((¬ Φ a ⊆ S) ∧ U.filter (fun b => Φ b ⊆ S) = T) := by
              intro S; constructor
              · intro h
                have ha_out : ¬ Φ a ⊆ S := by
                  intro hsub; apply haT; rw [← h]
                  exact Finset.mem_filter.mpr ⟨Finset.mem_insert_self a U, hsub⟩
                refine ⟨ha_out, ?_⟩
                ext b; simp only [Finset.mem_filter]
                rw [← h]; simp only [Finset.mem_filter, Finset.mem_insert]
                constructor
                · rintro ⟨hbU, hbS⟩; exact ⟨Or.inr hbU, hbS⟩
                · rintro ⟨rfl | hbU, hbS⟩
                  · exact (ha_out hbS).elim
                  · exact ⟨hbU, hbS⟩
              · rintro ⟨ha_out, hU⟩
                ext b; simp only [Finset.mem_filter, Finset.mem_insert]
                by_cases hba : b = a
                · subst hba; simp [ha_out, haT]
                · rw [← hU]; simp [hba]
            have hdep_na : ∀ S : Finset ι, (¬ Φ a ⊆ S) ↔ (¬ Φ a ⊆ S ∩ Φ a) := fun S => not_congr (hdep_a S)
            have hpeq : bernProb w (fun S => (insert a U).filter (fun b => Φ b ⊆ S) = T) =
                bernProb w (fun S => (¬ Φ a ⊆ S) ∧ U.filter (fun b => Φ b ⊆ S) = T) := by
              unfold bernProb; congr 1; ext S; simp [hev]
            rw [hpeq, bernProb_disjoint_indep w hd_aU hdep_na (hdep_U T), bernProb_compl, bernProb_subset, ih T hTU']
            have hdiff : insert a U \ T = insert a (U \ T) := by
              ext b; simp only [Finset.mem_sdiff, Finset.mem_insert]
              constructor
              · rintro ⟨rfl | hbU, hbT⟩; exact Or.inl rfl; exact Or.inr ⟨hbU, hbT⟩
              · rintro (rfl | ⟨hbU, hbT⟩); exact ⟨Or.inl rfl, haT⟩; exact ⟨Or.inr hbU, hbT⟩
            rw [hdiff, Finset.prod_insert (by simp [ha])]; ring
    exact hgen Finset.univ T (Finset.subset_univ T)
  -- Sum hfiber over all T ∈ univ.filter E!
  unfold bernProb
  have hpart : ∑ S ∈ Finset.univ.filter (fun S => E (Finset.univ.filter fun a => Φ a ⊆ S)), bernWeight w S =
      ∑ T ∈ Finset.univ.filter E, ∑ S ∈ Finset.univ.filter (fun S => Finset.univ.filter (fun a => Φ a ⊆ S) = T), bernWeight w S := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun S => Finset.univ.filter fun a => Φ a ⊆ S)]
    · refine Finset.sum_congr rfl fun T hT => ?_
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢
      constructor
      · rintro ⟨_, rfl⟩; rfl
      · intro h; exact ⟨h.symm ▸ hT, h⟩
    · intro S hS; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢; exact hS
  rw [hpart]
  exact Finset.sum_congr rfl fun T _ => hfiber T

end Bernoulli

end CKRCliqueLB
end Part1_BernoulliJanson


/-! ### Part2_CliqueSunflower -/
section Part2_CliqueSunflower


namespace CKRCliqueLB

open Finset BigOperators

/-! ## Rossman's `sPoly` recursion and factorial bound -/

/-- Auxiliary polynomial sequence `s_0(t) = 1`, `s_ℓ(t) = t * ∑_{j < ℓ} C(ℓ, j) * s_j(t)`. -/
def sPoly : ℕ → ℝ → ℝ
  | 0, _ => 1
  | ℓ + 1, t => t * ∑ j : Fin (ℓ + 1), ((ℓ + 1).choose j.val : ℝ) * sPoly j.val t

theorem sPoly_pos (ℓ : ℕ) {t : ℝ} (ht : 0 < t) : 0 < sPoly ℓ t := by
  induction ℓ using Nat.strong_induction_on with
  | h ℓ ih =>
      cases ℓ with
      | zero => simp [sPoly]
      | succ m =>
          unfold sPoly
          apply mul_pos ht
          apply Finset.sum_pos
          · intro j _
            apply mul_pos
            · exact_mod_cast Nat.choose_pos (by omega)
            · exact ih j.val j.isLt
          · exact ⟨⟨0, Nat.succ_pos m⟩, Finset.mem_univ _⟩

/-- Upper bound `sPoly ℓ t ≤ ℓ! * (t + 1) ^ ℓ` (clean elementary proof via `1 + x ≤ exp x` — no `log(1/t + 1)` needed!).
Wait: we actually prove the sharper `sPoly ℓ t ≤ ℓ! * (Real.log (1 / t + 1))⁻¹ ^ ℓ ≤ ℓ! * (t + 1) ^ ℓ`!
Even simpler: prove `sPoly ℓ t ≤ ℓ! * (2 * t + 1) ^ ℓ` directly by `e^(1/(2t+1)) - 1 ≤ 1/t`?
Let's prove `sPoly ℓ t ≤ ℓ! * (1 / Real.log (1 + 1 / t)) ^ ℓ` AND `(1 / Real.log (1 + 1 / t)) ≤ t + 1`! -/
theorem sPoly_le_log (ℓ : ℕ) {t : ℝ} (ht : 0 < t) :
    sPoly ℓ t ≤ (ℓ.factorial : ℝ) * (Real.log (1 + 1 / t))⁻¹ ^ ℓ := by
  have hlog_pos : 0 < Real.log (1 + 1 / t) := Real.log_pos (by have : 0 < 1 / t := one_div_pos.mpr ht; linarith)
  set L := Real.log (1 + 1 / t)
  induction ℓ using Nat.strong_induction_on with
  | h ℓ ih =>
      cases ℓ with
      | zero => simp [sPoly]
      | succ m =>
          unfold sPoly
          have hstep : ∑ j : Fin (m + 1), ((m + 1).choose j.val : ℝ) * sPoly j.val t ≤
              ∑ j : Fin (m + 1), ((m + 1).choose j.val : ℝ) * ((j.val.factorial : ℝ) * L⁻¹ ^ j.val) :=
            Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_left (ih j.val j.isLt) (Nat.cast_nonneg _)
          have hrew : ∀ j : Fin (m + 1),
              ((m + 1).choose j.val : ℝ) * ((j.val.factorial : ℝ) * L⁻¹ ^ j.val) =
              ((m + 1).factorial : ℝ) * L⁻¹ ^ (m + 1) * (L ^ (m + 1 - j.val) / ((m + 1 - j.val).factorial : ℝ)) := by
            intro j
            have hch := Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt j.isLt)
            have hchR : ((m + 1).choose j.val : ℝ) * (j.val.factorial : ℝ) * ((m + 1 - j.val).factorial : ℝ) =
                ((m + 1).factorial : ℝ) := by exact_mod_cast hch
            have hfac_pos : (0 : ℝ) < ((m + 1 - j.val).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
            have hpow : L⁻¹ ^ j.val = L⁻¹ ^ (m + 1) * L ^ (m + 1 - j.val) := by
              have haux : ∀ a b : ℕ, a ≤ b → L⁻¹ ^ a = L⁻¹ ^ b * L ^ (b - a) := by
                intro a b hab
                rw [inv_pow, inv_pow, ← div_eq_inv_mul, eq_div_iff (pow_ne_zero _ hlog_pos.ne')]
                rw [inv_mul_eq_iff_eq_mul₀ (pow_ne_zero _ hlog_pos.ne'), ← pow_add, Nat.add_sub_of_le hab]
              exact haux j.val (m + 1) (Nat.le_of_lt j.isLt)
            rw [hpow]
            field_simp [hfac_pos.ne']
            nlinarith [hchR]
          have hsum_exp : ∑ j : Fin (m + 1), L ^ (m + 1 - j.val) / ((m + 1 - j.val).factorial : ℝ) ≤
              Real.exp L - 1 := by
            -- Reindex k = m + 1 - j ∈ {1, ..., m + 1} and compare with partial sum of exp L!
            have hreidx : ∑ j : Fin (m + 1), L ^ (m + 1 - j.val) / ((m + 1 - j.val).factorial : ℝ) =
                ∑ k ∈ Finset.Ico 1 (m + 2), L ^ k / (k.factorial : ℝ) := by
              refine Finset.sum_bij (fun j _ => m + 1 - j.val) ?_ ?_ ?_ ?_
              · intro j _; simp only [Finset.mem_Ico]; omega
              · intro j₁ _ j₂ _ h; ext; omega
              · intro k hk
                simp only [Finset.mem_Ico] at hk
                refine ⟨⟨m + 1 - k, by omega⟩, Finset.mem_univ _, ?_⟩
                dsimp only; omega
              · intro _ _; rfl
            rw [hreidx]
            have hsum0 : 1 + ∑ k ∈ Finset.Ico 1 (m + 2), L ^ k / (k.factorial : ℝ) =
                ∑ k ∈ Finset.range (m + 2), L ^ k / (k.factorial : ℝ) := by
              have hr : Finset.range (m + 2) = insert 0 (Finset.Ico 1 (m + 2)) := by
                ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
              rw [hr, Finset.sum_insert (by simp)]; simp
            have hexp_ge : ∑ k ∈ Finset.range (m + 2), L ^ k / (k.factorial : ℝ) ≤ Real.exp L :=
              Real.sum_le_exp_of_nonneg hlog_pos.le (m + 2)
            linarith
          have hexpL : Real.exp L - 1 = 1 / t := by
            dsimp [L]; rw [Real.exp_log (by have : 0 < 1 / t := one_div_pos.mpr ht; linarith)]; ring
          calc t * ∑ j : Fin (m + 1), ((m + 1).choose j.val : ℝ) * sPoly j.val t
              ≤ t * ∑ j : Fin (m + 1), ((m + 1).choose j.val : ℝ) * ((j.val.factorial : ℝ) * L⁻¹ ^ j.val) :=
                mul_le_mul_of_nonneg_left hstep ht.le
            _ = t * (((m + 1).factorial : ℝ) * L⁻¹ ^ (m + 1) *
                  ∑ j : Fin (m + 1), L ^ (m + 1 - j.val) / ((m + 1 - j.val).factorial : ℝ)) := by
                simp_rw [hrew, ← Finset.mul_sum]
            _ ≤ t * (((m + 1).factorial : ℝ) * L⁻¹ ^ (m + 1) * (Real.exp L - 1)) := by
                apply mul_le_mul_of_nonneg_left _ ht.le
                apply mul_le_mul_of_nonneg_left hsum_exp
                exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (inv_nonneg.mpr hlog_pos.le) _)
            _ = ((m + 1).factorial : ℝ) * L⁻¹ ^ (m + 1) := by
                rw [hexpL]; field_simp [ht.ne']

theorem sPoly_le (ℓ : ℕ) {t : ℝ} (ht : 0 < t) :
    sPoly ℓ t ≤ (ℓ.factorial : ℝ) * (t + 1) ^ ℓ := by
  have h1 : (Real.log (1 + 1 / t))⁻¹ ≤ t + 1 := by
    have hlog_pos : 0 < Real.log (1 + 1 / t) := Real.log_pos (by have : 0 < 1 / t := one_div_pos.mpr ht; linarith)
    rw [inv_le_comm₀ hlog_pos (by linarith)]
    -- Need: 1 / (t + 1) ≤ log (1 + 1 / t) = - log (t / (t + 1))
    -- From log x ≤ x - 1 at x = t / (t + 1): log (t / (t + 1)) ≤ -1 / (t + 1)!
    have hpos : 0 < t / (t + 1) := div_pos ht (by linarith)
    have hle := Real.log_le_sub_one_of_pos hpos
    have hinv : (t / (t + 1))⁻¹ = 1 + 1 / t := by field_simp [ht.ne', (show (0 : ℝ) < t + 1 by linarith).ne']
    have hlog_inv : Real.log (1 + 1 / t) = - Real.log (t / (t + 1)) := by
      rw [← hinv, Real.log_inv]
    have hsub : t / (t + 1) - 1 = -(1 / (t + 1)) := by field_simp [(show (0 : ℝ) < t + 1 by linarith).ne']; ring
    rw [one_div] at hsub
    linarith
  have hlog_pos : 0 < Real.log (1 + 1 / t) := Real.log_pos (by have : 0 < 1 / t := one_div_pos.mpr ht; linarith)
  calc sPoly ℓ t ≤ (ℓ.factorial : ℝ) * (Real.log (1 + 1 / t))⁻¹ ^ ℓ := sPoly_le_log ℓ ht
    _ ≤ (ℓ.factorial : ℝ) * (t + 1) ^ ℓ := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        exact pow_le_pow_left₀ (inv_nonneg.mpr hlog_pos.le) h1 ℓ

/-! ## `(p, q, ε)`-Clique-Sunflower Lemma (Cavalar–Kumar–Rossman 2022, Lemma 3.2) -/

/-- Undirected edges on `Fin n` represented as ordered pairs `i < j`. -/
abbrev UEdge (n : ℕ) := { e : Fin n × Fin n // e.1 < e.2 }

/-- Combined coordinate space `GU n = UEdge n ⊕ Fin n` for `(G_{n,p}, U_{n,q})`. -/
abbrev GU (n : ℕ) := UEdge n ⊕ Fin n

def guWeight {n : ℕ} (p q : ℝ) : GU n → ℝ
  | .inl _ => p
  | .inr _ => q

def cliqueEdges {n : ℕ} (A : Finset (Fin n)) : Finset (UEdge n) :=
  Finset.univ.filter fun e => e.1.1 ∈ A ∧ e.1.2 ∈ A

def cliqueCoords {n : ℕ} (A : Finset (Fin n)) : Finset (GU n) :=
  (cliqueEdges A).image Sum.inl ∪ A.image Sum.inr

theorem card_cliqueEdges {n : ℕ} (A : Finset (Fin n)) :
    (cliqueEdges A).card = A.card.choose 2 := by
  -- Standard bijection with A.powersetCard 2 via e ↦ {e.1.1, e.1.2}
  rw [← Finset.card_powersetCard 2 A]
  refine Finset.card_bij (fun e _ => ({e.1.1, e.1.2} : Finset (Fin n))) ?_ ?_ ?_
  · intro e he
    simp only [cliqueEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
    rw [Finset.mem_powersetCard]
    refine ⟨by intro x hx; simp at hx; rcases hx with rfl | rfl <;> tauto, ?_⟩
    exact Finset.card_pair (ne_of_lt e.2)
  · intro e₁ _ e₂ _ hEq
    have h12 : e₁.1.1 = e₂.1.1 ∧ e₁.1.2 = e₂.1.2 := by
      have hmem1 : e₁.1.1 ∈ ({e₂.1.1, e₂.1.2} : Finset (Fin n)) := hEq ▸ Finset.mem_insert_self ..
      have hmem2 : e₁.1.2 ∈ ({e₂.1.1, e₂.1.2} : Finset (Fin n)) := hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1 hmem2
      have hlt1 := e₁.2; have hlt2 := e₂.2
      rcases hmem1 with h1 | h1 <;> rcases hmem2 with h2 | h2
      · exfalso; rw [h1, h2] at hlt1; exact lt_irrefl _ hlt1
      · exact ⟨h1, h2⟩
      · exfalso; rw [h1, h2] at hlt1; exact lt_asymm hlt1 hlt2
      · exfalso; rw [h1, h2] at hlt1; exact lt_irrefl _ hlt1
    exact Subtype.ext (Prod.ext h12.1 h12.2)
  · intro P hP
    rw [Finset.mem_powersetCard] at hP
    rcases Finset.card_eq_two.mp hP.2 with ⟨u, v, huv, rfl⟩
    have hu : u ∈ A := hP.1 (Finset.mem_insert_self u {v})
    have hv : v ∈ A := hP.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
    rcases lt_or_gt_of_ne huv with hlt | hgt
    · refine ⟨⟨(u, v), hlt⟩, ?_, rfl⟩
      simp [cliqueEdges, hu, hv]
    · refine ⟨⟨(v, u), hgt⟩, ?_, by rw [Finset.pair_comm]⟩
      simp [cliqueEdges, hu, hv]

theorem prod_guWeight_cliqueCoords {n : ℕ} (p q : ℝ) (A : Finset (Fin n)) :
    ∏ x ∈ cliqueCoords A, guWeight p q x = q ^ A.card * p ^ (A.card.choose 2) := by
  unfold cliqueCoords
  have hdisj : Disjoint ((cliqueEdges A).image Sum.inl) (A.image Sum.inr) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨e, _, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨v, _, hv⟩
    cases hv
  rw [Finset.prod_union hdisj,
      Finset.prod_image (fun _ _ _ _ h => Sum.inl.inj h),
      Finset.prod_image (fun _ _ _ _ h => Sum.inr.inj h)]
  simp only [guWeight, Finset.prod_const, card_cliqueEdges]
  ring

theorem cliqueCoords_inter {n : ℕ} (A B : Finset (Fin n)) :
    cliqueCoords A ∩ cliqueCoords B = cliqueCoords (A ∩ B) := by
  ext x; cases x with
  | inl e => simp [cliqueCoords, cliqueEdges]; tauto
  | inr v => simp [cliqueCoords]

theorem prod_guWeight_union_cliqueCoords {n : ℕ} {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (A B : Finset (Fin n)) :
    ∏ x ∈ cliqueCoords A ∪ cliqueCoords B, guWeight p q x =
    q ^ (A.card + B.card - (A ∩ B).card) *
    p ^ (A.card.choose 2 + B.card.choose 2 - (A ∩ B).card.choose 2) := by
  have hmul := Finset.prod_union_inter (s₁ := cliqueCoords A) (s₂ := cliqueCoords B) (f := guWeight p q)
  rw [cliqueCoords_inter, prod_guWeight_cliqueCoords, prod_guWeight_cliqueCoords, prod_guWeight_cliqueCoords] at hmul
  have hle1 : (A ∩ B).card ≤ A.card + B.card :=
    le_trans (Finset.card_le_card Finset.inter_subset_left) (Nat.le_add_right _ _)
  have hle2 : (A ∩ B).card.choose 2 ≤ A.card.choose 2 + B.card.choose 2 :=
    le_trans (Nat.choose_le_choose 2 (Finset.card_le_card Finset.inter_subset_left)) (Nat.le_add_right _ _)
  have hpos_q : 0 < q ^ (A ∩ B).card := pow_pos hq _
  have hpos_p : 0 < p ^ (A ∩ B).card.choose 2 := pow_pos hp _
  have hpos : 0 < q ^ (A ∩ B).card * p ^ (A ∩ B).card.choose 2 := mul_pos hpos_q hpos_p
  apply mul_right_cancel₀ hpos.ne'
  rw [hmul]
  have h1 : q ^ (A.card + B.card - (A ∩ B).card) * q ^ (A ∩ B).card = q ^ A.card * q ^ B.card := by
    rw [← pow_add, Nat.sub_add_cancel hle1, pow_add]
  have h2 : p ^ (A.card.choose 2 + B.card.choose 2 - (A ∩ B).card.choose 2) * p ^ (A ∩ B).card.choose 2 =
      p ^ A.card.choose 2 * p ^ B.card.choose 2 := by
    rw [← pow_add, Nat.sub_add_cancel hle2, pow_add]
  symm
  calc q ^ (A.card + B.card - (A ∩ B).card) * p ^ (A.card.choose 2 + B.card.choose 2 - (A ∩ B).card.choose 2) *
        (q ^ (A ∩ B).card * p ^ (A ∩ B).card.choose 2)
      = (q ^ (A.card + B.card - (A ∩ B).card) * q ^ (A ∩ B).card) *
        (p ^ (A.card.choose 2 + B.card.choose 2 - (A ∩ B).card.choose 2) * p ^ (A ∩ B).card.choose 2) := by ring
    _ = (q ^ A.card * q ^ B.card) * (p ^ A.card.choose 2 * p ^ B.card.choose 2) := by rw [h1, h2]
    _ = q ^ A.card * p ^ A.card.choose 2 * (q ^ B.card * p ^ B.card.choose 2) := by ring

set_option maxHeartbeats 400000 in

/-- **Main Robust Clique-Sunflower Lemma** (`(p, q, ε)`-version using `t = 2 * (-Real.log ε)`):
For `ℓ ≥ 1`, `0 < p, q ≤ 1`, `0 < ε < 1`, if `𝒮 ⊆ ([n] choose ℓ)` satisfies
`|𝒮| > sPoly ℓ (2 * (-Real.log ε)) * (1/q)^ℓ * (1/p)^(ℓ.choose 2)`,
then there exist a nonempty subfamily `𝒮' ⊆ 𝒮` and a core `Y` contained in every `A ∈ 𝒮'`
(with `Y.card < ℓ`) such that `Pr[∃ A ∈ 𝒮', cliqueCoords A \ cliqueCoords Y ⊆ W] > 1 - ε`! -/
theorem exists_pq_clique_sunflower {n : ℕ} :
    ∀ (ℓ : ℕ), 1 ≤ ℓ →
    ∀ {p q ε : ℝ}, 0 < p → p ≤ 1 → 0 < q → q ≤ 1 → 0 < ε → ε < 1 →
    ∀ (𝒮 : Finset (Finset (Fin n))),
      (∀ A ∈ 𝒮, A.card = ℓ) →
      (𝒮.card : ℝ) > sPoly ℓ (2 * (-Real.log ε)) * q⁻¹ ^ ℓ * p⁻¹ ^ (ℓ.choose 2) →
      ∃ (𝒮' : Finset (Finset (Fin n))) (Y : Finset (Fin n)),
        𝒮' ⊆ 𝒮 ∧ 𝒮'.Nonempty ∧ Y.card < ℓ ∧ (∀ A ∈ 𝒮', Y ⊆ A) ∧
        bernProb (guWeight p q) (fun W => ∀ A ∈ 𝒮', ¬ (cliqueCoords A \ cliqueCoords Y ⊆ W)) < ε := by
  intro ℓ
  induction ℓ using Nat.strong_induction_on with
  | h ℓ ih =>
      intro hℓ_pos p q ε hp0 hp1 hq0 hq1 hε0 hε1 𝒮 hcard hbig
      set t := 2 * (-Real.log ε)
      have hlog_neg : Real.log ε < 0 := Real.log_neg hε0 hε1
      have ht_pos : 0 < t := by dsimp [t]; linarith
      have hw : ∀ x : GU n, 0 ≤ guWeight p q x ∧ guWeight p q x ≤ 1 := by
        intro x; cases x <;> [exact ⟨hp0.le, hp1⟩; exact ⟨hq0.le, hq1⟩]
      -- Check Case 1 vs Case 2!
      by_cases hcase1 : ∃ (j : ℕ), 1 ≤ j ∧ j < ℓ ∧ ∃ B : Finset (Fin n), B.card = j ∧
          ((𝒮.filter (fun A => B ⊆ A)).card : ℝ) >
            sPoly (ℓ - j) t * (q * p ^ j)⁻¹ ^ (ℓ - j) * p⁻¹ ^ ((ℓ - j).choose 2)
      · -- CASE 1: Dense link at B! Apply IH to 𝒯 = {A \ B : A ∈ 𝒮, B ⊆ A} with q' = q * p^j!
        rcases hcase1 with ⟨j, hj1, hjlt, B, hBcard, hBbig⟩
        let 𝒯 := (𝒮.filter (fun A => B ⊆ A)).image (fun A => A \ B)
        have hTcard : ∀ C ∈ 𝒯, C.card = ℓ - j := by
          intro C hC
          rcases Finset.mem_image.mp hC with ⟨A, hA, rfl⟩
          simp only [Finset.mem_filter] at hA
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hA.2, hcard A hA.1, hBcard]
        have hTsize : 𝒯.card = (𝒮.filter (fun A => B ⊆ A)).card := by
          refine Finset.card_image_of_injOn ?_
          intro A₁ hA₁ A₂ hA₂ hEq
          simp only [Finset.mem_coe, Finset.mem_filter] at hA₁ hA₂
          dsimp only at hEq
          rw [← Finset.union_sdiff_of_subset hA₁.2, ← Finset.union_sdiff_of_subset hA₂.2, hEq]
        have hq'0 : 0 < q * p ^ j := mul_pos hq0 (pow_pos hp0 j)
        have hq'1 : q * p ^ j ≤ 1 := mul_le_one₀ hq1 (pow_nonneg hp0.le j) (pow_le_one₀ hp0.le hp1)
        obtain ⟨𝒯', D, hT'sub, hT'ne, hDlt, hDsub, hT'prob⟩ :=
          ih (ℓ - j) (by omega) (by omega) hp0 hp1 hq'0 hq'1 hε0 hε1 𝒯 hTcard (by rw [hTsize]; exact hBbig)
        -- Lift 𝒯' back to 𝒮' = {B ∪ C : C ∈ 𝒯'} with core Y = B ∪ D!
        have hDdisj : Disjoint B D := by
          rcases hT'ne with ⟨C₀, hC₀⟩
          rcases Finset.mem_image.mp (hT'sub hC₀) with ⟨A₀, hA₀, hA₀eq⟩
          rw [← hA₀eq] at hC₀
          exact disjoint_sdiff_self_right.mono_right (hDsub _ hC₀)
        let 𝒮' := 𝒯'.image (fun C => B ∪ C)
        refine ⟨𝒮', B ∪ D, ?_, hT'ne.image _, ?_, ?_, ?_⟩
        · intro A hA
          rcases Finset.mem_image.mp hA with ⟨C, hC, rfl⟩
          rcases Finset.mem_image.mp (hT'sub hC) with ⟨A₀, hA₀, rfl⟩
          simp only [Finset.mem_filter] at hA₀
          rw [Finset.union_sdiff_of_subset hA₀.2]; exact hA₀.1
        · rw [Finset.card_union_of_disjoint hDdisj, hBcard]; omega
        · intro A hA
          rcases Finset.mem_image.mp hA with ⟨C, hC, rfl⟩
          exact Finset.union_subset_union (le_refl B) (hDsub C hC)
        · -- EXACT BLOCK MARGINALIZATION!
          -- Define Φ : GU n → Finset (GU n):
          --   for edge e = (u, v): if u ∉ B ∧ v ∉ B then {inl e} else ∅ (never used inside C \ D!)
          --   for vertex v: if v ∉ B then {inr v} ∪ {inl {v, w} | w ∈ B} else ∅!
          -- Wait: for every C ∈ 𝒯', C ⊆ univ \ B (disjoint from B)!
          -- On Φ: every block for v ∉ B has weight q * p^j, every block for e ⊆ univ \ B has weight p!
          -- Let us define Φ on the active subtype `α := {e : UEdge n // e.1.1 ∉ B ∧ e.1.2 ∉ B} ⊕ {v : Fin n // v ∉ B}`!
          -- Even simpler: map Φ : GU n → Finset (GU n) directly by:
          --   Φ (.inl e) = if e.1.1 ∉ B ∧ e.1.2 ∉ B then {.inl e} else ∅
          --   Φ (.inr v) = if v ∉ B then insert (.inr v) ((Finset.univ.filter fun e : UEdge n => (e.1.1 = v ∧ e.1.2 ∈ B) ∨ (e.1.2 = v ∧ e.1.1 ∈ B)).image Sum.inl) else ∅
          let starEdge (v : Fin n) : Finset (UEdge n) :=
            Finset.univ.filter fun e : UEdge n => (e.1.1 = v ∧ e.1.2 ∈ B) ∨ (e.1.2 = v ∧ e.1.1 ∈ B)
          let Φ : GU n → Finset (GU n) := fun x =>
            match x with
            | .inl e => if e.1.1 ∉ B ∧ e.1.2 ∉ B then {.inl e} else ∅
            | .inr v => if v ∉ B then insert (.inr v) ((starEdge v).image Sum.inl) else ∅
          have hΦ_disj : ∀ x y : GU n, x ≠ y → Disjoint (Φ x) (Φ y) := by
            intro x y hxy
            cases x with
            | inl e₁ =>
                cases y with
                | inl e₂ =>
                    dsimp [Φ]
                    by_cases h1 : e₁.1.1 ∉ B ∧ e₁.1.2 ∉ B <;> by_cases h2 : e₂.1.1 ∉ B ∧ e₂.1.2 ∉ B
                    · rw [if_pos h1, if_pos h2]
                      exact Finset.disjoint_singleton.mpr (fun h => hxy (congrArg Sum.inl (Sum.inl.inj h)))
                    · rw [if_pos h1, if_neg h2]; exact Finset.disjoint_empty_right _
                    · rw [if_neg h1, if_pos h2]; exact Finset.disjoint_empty_left _
                    · rw [if_neg h1, if_neg h2]; exact Finset.disjoint_empty_left _
                | inr v₂ =>
                    dsimp [Φ]
                    by_cases h1 : e₁.1.1 ∉ B ∧ e₁.1.2 ∉ B <;> by_cases h2 : v₂ ∉ B
                    · rw [if_pos h1, if_pos h2, Finset.disjoint_singleton_left]
                      simp only [Finset.mem_insert, Finset.mem_image, not_or]
                      refine ⟨(by intro h; cases h), ?_⟩
                      rintro ⟨e, he, heq⟩
                      obtain rfl : e = e₁ := Sum.inl.inj heq
                      simp only [starEdge, Finset.mem_filter, Finset.mem_univ, true_and] at he
                      rcases he with ⟨_, h⟩ | ⟨_, h⟩ <;> [exact h1.2 h; exact h1.1 h]
                    · rw [if_pos h1, if_neg h2]; exact Finset.disjoint_empty_right _
                    · rw [if_neg h1, if_pos h2]; exact Finset.disjoint_empty_left _
                    · rw [if_neg h1, if_neg h2]; exact Finset.disjoint_empty_left _
            | inr v₁ =>
                cases y with
                | inl e₂ =>
                    dsimp [Φ]
                    by_cases h1 : v₁ ∉ B <;> by_cases h2 : e₂.1.1 ∉ B ∧ e₂.1.2 ∉ B
                    · rw [if_pos h1, if_pos h2, Finset.disjoint_singleton_right]
                      simp only [Finset.mem_insert, Finset.mem_image, not_or]
                      refine ⟨(by intro h; cases h), ?_⟩
                      rintro ⟨e, he, heq⟩
                      obtain rfl : e = e₂ := Sum.inl.inj heq
                      simp only [starEdge, Finset.mem_filter, Finset.mem_univ, true_and] at he
                      rcases he with ⟨_, h⟩ | ⟨_, h⟩ <;> [exact h2.2 h; exact h2.1 h]
                    · rw [if_pos h1, if_neg h2]; exact Finset.disjoint_empty_right _
                    · rw [if_neg h1, if_pos h2]; exact Finset.disjoint_empty_left _
                    · rw [if_neg h1, if_neg h2]; exact Finset.disjoint_empty_left _
                | inr v₂ =>
                    dsimp [Φ]
                    by_cases h1 : v₁ ∉ B <;> by_cases h2 : v₂ ∉ B
                    · rw [if_pos h1, if_pos h2, Finset.disjoint_left]; intro z hz1 hz2
                      simp only [Finset.mem_insert, Finset.mem_image] at hz1 hz2
                      rcases hz1 with rfl | ⟨e₁, he₁, rfl⟩
                      · rcases hz2 with heq | ⟨e₂, _, heq⟩
                        · exact hxy (congrArg Sum.inr (Sum.inr.inj heq))
                        · cases heq
                      · rcases hz2 with heq | ⟨e₂, he₂, heq⟩
                        · cases heq
                        · obtain rfl : e₂ = e₁ := Sum.inl.inj heq
                          simp only [starEdge, Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
                          rcases he₁ with ⟨rfl, hB2⟩ | ⟨rfl, hB1⟩
                          · rcases he₂ with ⟨hv, _⟩ | ⟨hv, hB1⟩
                            · exact hxy (congrArg Sum.inr hv)
                            · exact h1 hB1
                          · rcases he₂ with ⟨hv, hB2⟩ | ⟨hv, _⟩
                            · exact h1 hB2
                            · exact hxy (congrArg Sum.inr hv)
                    · rw [if_pos h1, if_neg h2]; exact Finset.disjoint_empty_right _
                    · rw [if_neg h1, if_pos h2]; exact Finset.disjoint_empty_left _
                    · rw [if_neg h1, if_neg h2]; exact Finset.disjoint_empty_left _
          -- Weight of Φ x: for x inside univ \ B, matches guWeight p (q * p^j)!
          have hcard_star : ∀ v : Fin n, v ∉ B → (starEdge v).card = j := by
            intro v hvB
            rw [← hBcard]
            refine Finset.card_bij (fun e _ => if e.1.1 = v then e.1.2 else e.1.1) ?_ ?_ ?_
            · intro e he
              simp only [starEdge, Finset.mem_filter, Finset.mem_univ, true_and] at he
              rcases he with ⟨rfl, hB2⟩ | ⟨rfl, hB1⟩
              · simp [hB2]
              · have hne : e.1.1 ≠ e.1.2 := ne_of_lt e.2
                simp [hne, hB1]
            · intro e₁ he₁ e₂ he₂ hEq
              simp only [starEdge, Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
              have hne1 : e₁.1.1 ≠ e₁.1.2 := ne_of_lt e₁.2
              have hne2 : e₂.1.1 ≠ e₂.1.2 := ne_of_lt e₂.2
              rcases he₁ with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;> rcases he₂ with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
              · simp only [h1a, h2a, ↓reduceIte] at hEq
                exact Subtype.ext (Prod.ext (h1a.trans h2a.symm) hEq)
              · simp only [h1a, ↓reduceIte, show e₂.1.1 ≠ v from fun h => hvB (h ▸ h2b)] at hEq
                exfalso; have := e₁.2; have := e₂.2; rw [h1a] at *; rw [h2a] at *; rw [hEq] at *; exact lt_asymm ‹_› ‹_›
              · simp only [h2a, ↓reduceIte, show e₁.1.1 ≠ v from fun h => hvB (h ▸ h1b)] at hEq
                exfalso; have := e₁.2; have := e₂.2; rw [h1a] at *; rw [h2a] at *; rw [← hEq] at *; exact lt_asymm ‹_› ‹_›
              · simp only [show e₁.1.1 ≠ v from fun h => hvB (h ▸ h1b), show e₂.1.1 ≠ v from fun h => hvB (h ▸ h2b), ↓reduceIte] at hEq
                exact Subtype.ext (Prod.ext hEq (h1a.trans h2a.symm))
            · intro w hwB
              have hne : v ≠ w := fun h => hvB (h ▸ hwB)
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · refine ⟨⟨(v, w), hlt⟩, ?_, by simp⟩
                simp [starEdge, hwB]
              · refine ⟨⟨(w, v), hgt⟩, ?_, by simp [hne.symm]⟩
                simp [starEdge, hwB]
          -- Show our target event on W is EQUAL to the pulled-back event on T(W) = univ.filter (fun x => Φ x ⊆ W)!
          have hev_eq : ∀ W : Finset (GU n),
              (∀ A ∈ 𝒮', ¬ (cliqueCoords A \ cliqueCoords (B ∪ D) ⊆ W)) ↔
              (∀ C ∈ 𝒯', ¬ (cliqueCoords C \ cliqueCoords D ⊆ Finset.univ.filter fun x => Φ x ⊆ W)) := by
            intro W
            have hC_disj : ∀ C ∈ 𝒯', Disjoint B C := by
              intro C hC
              rcases Finset.mem_image.mp (hT'sub hC) with ⟨A₀, _, rfl⟩
              exact disjoint_sdiff_self_right
            have hsub_iff : ∀ C ∈ 𝒯',
                (cliqueCoords (B ∪ C) \ cliqueCoords (B ∪ D) ⊆ W) ↔
                (cliqueCoords C \ cliqueCoords D ⊆ Finset.univ.filter fun x => Φ x ⊆ W) := by
              intro C hC
              have hBC := hC_disj C hC
              constructor
              · intro hW x hx
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                simp only [Finset.mem_sdiff, cliqueCoords, Finset.mem_union, Finset.mem_image, cliqueEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hx
                cases x with
                | inl e =>
                    rcases hx.1 with ⟨e', ⟨h1, h2⟩, heq⟩ | ⟨v, _, hv⟩
                    · obtain rfl : e = e' := (Sum.inl.inj heq).symm
                      have he1B : e.1.1 ∉ B := Finset.disjoint_right.mp hBC h1
                      have he2B : e.1.2 ∉ B := Finset.disjoint_right.mp hBC h2
                      dsimp [Φ]; rw [if_pos ⟨he1B, he2B⟩, Finset.singleton_subset_iff]
                      apply hW
                      simp only [Finset.mem_sdiff, cliqueCoords, cliqueEdges, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
                      refine ⟨Or.inl ⟨e, ⟨Or.inr h1, Or.inr h2⟩, rfl⟩, ?_⟩
                      rintro (⟨e'', ⟨hb1, hb2⟩, heq''⟩ | ⟨v, _, hv⟩)
                      · obtain rfl : e = e'' := (Sum.inl.inj heq'').symm
                        have hd1 : e.1.1 ∈ D := by rcases hb1 with h | h; exact (he1B h).elim; exact h
                        have hd2 : e.1.2 ∈ D := by rcases hb2 with h | h; exact (he2B h).elim; exact h
                        exact hx.2 (Or.inl ⟨e, ⟨hd1, hd2⟩, rfl⟩)
                      · cases hv
                    · cases hv
                | inr v =>
                    rcases hx.1 with ⟨e, _, he⟩ | ⟨v', hv'C, hv'eq⟩
                    · cases he
                    · obtain rfl : v = v' := (Sum.inr.inj hv'eq).symm
                      have hvB : v ∉ B := Finset.disjoint_right.mp hBC hv'C
                      have hvD : v ∉ D := fun hvD => hx.2 (Or.inr ⟨v, hvD, rfl⟩)
                      dsimp [Φ]; rw [if_pos hvB, Finset.insert_subset_iff]
                      constructor
                      · apply hW
                        simp only [Finset.mem_sdiff, cliqueCoords, Finset.mem_union, Finset.mem_image]
                        refine ⟨Or.inr ⟨v, Or.inr hv'C, rfl⟩, ?_⟩
                        rintro (⟨e, _, he⟩ | ⟨v'', hv''BD, hveq⟩)
                        · cases he
                        · obtain rfl : v = v'' := (Sum.inr.inj hveq).symm
                          rcases hv''BD with h | h <;> [exact hvB h; exact hvD h]
                      · intro z hz
                        rcases Finset.mem_image.mp hz with ⟨e, he, rfl⟩
                        simp only [starEdge, Finset.mem_filter, Finset.mem_univ, true_and] at he
                        apply hW
                        simp only [Finset.mem_sdiff, cliqueCoords, cliqueEdges, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
                        refine ⟨Or.inl ⟨e, ?_, rfl⟩, ?_⟩
                        · rcases he with ⟨rfl, hwB⟩ | ⟨rfl, hwB⟩
                          · exact ⟨Or.inr hv'C, Or.inl hwB⟩
                          · exact ⟨Or.inl hwB, Or.inr hv'C⟩
                        · rintro (⟨e'', ⟨h1, h2⟩, heq''⟩ | ⟨v'', _, hveq⟩)
                          · obtain rfl : e = e'' := (Sum.inl.inj heq'').symm
                            rcases he with ⟨rfl, _⟩ | ⟨rfl, _⟩
                            · rcases h1 with h | h <;> [exact hvB h; exact hvD h]
                            · rcases h2 with h | h <;> [exact hvB h; exact hvD h]
                          · cases hveq
              · intro hT x hx
                simp only [Finset.mem_sdiff, cliqueCoords, cliqueEdges, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hx
                cases x with
                | inl e =>
                    rcases hx.1 with ⟨e', ⟨h1, h2⟩, heq⟩ | ⟨v, _, hv⟩
                    · obtain rfl : e = e' := (Sum.inl.inj heq).symm
                      rcases h1 with h1B | h1C <;> rcases h2 with h2B | h2C
                      · exact (hx.2 (Or.inl ⟨e, ⟨Or.inl h1B, Or.inl h2B⟩, rfl⟩)).elim
                      · -- e connects B and C \ D! Use hT at inr e.1.2!
                        have h2D : e.1.2 ∉ D := fun h2D => hx.2 (Or.inl ⟨e, ⟨Or.inl h1B, Or.inr h2D⟩, rfl⟩)
                        have hmem : (.inr e.1.2 : GU n) ∈ cliqueCoords C \ cliqueCoords D := by
                          simp only [Finset.mem_sdiff, cliqueCoords, Finset.mem_union, Finset.mem_image]
                          refine ⟨Or.inr ⟨e.1.2, h2C, rfl⟩, ?_⟩
                          rintro (⟨_, _, he⟩ | ⟨v, hvD, hveq⟩); cases he
                          exact h2D (Sum.inr.inj hveq ▸ hvD)
                        have hΦsub := (Finset.mem_filter.mp (hT hmem)).2
                        have h2nB : e.1.2 ∉ B := Finset.disjoint_right.mp hBC h2C
                        dsimp [Φ] at hΦsub; rw [if_pos h2nB] at hΦsub
                        exact hΦsub (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨e, by simp [starEdge, h1B], rfl⟩))
                      · -- e connects C \ D and B! Use hT at inr e.1.1!
                        have h1D : e.1.1 ∉ D := fun h1D => hx.2 (Or.inl ⟨e, ⟨Or.inr h1D, Or.inl h2B⟩, rfl⟩)
                        have hmem : (.inr e.1.1 : GU n) ∈ cliqueCoords C \ cliqueCoords D := by
                          simp only [Finset.mem_sdiff, cliqueCoords, Finset.mem_union, Finset.mem_image]
                          refine ⟨Or.inr ⟨e.1.1, h1C, rfl⟩, ?_⟩
                          rintro (⟨_, _, he⟩ | ⟨v, hvD, hveq⟩); cases he
                          exact h1D (Sum.inr.inj hveq ▸ hvD)
                        have hΦsub := (Finset.mem_filter.mp (hT hmem)).2
                        have h1nB : e.1.1 ∉ B := Finset.disjoint_right.mp hBC h1C
                        dsimp [Φ] at hΦsub; rw [if_pos h1nB] at hΦsub
                        exact hΦsub (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨e, by simp [starEdge, h2B], rfl⟩))
                      · -- e inside C, not inside D! Use hT at inl e!
                        have hmem : (.inl e : GU n) ∈ cliqueCoords C \ cliqueCoords D := by
                          simp only [Finset.mem_sdiff, cliqueCoords, cliqueEdges, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
                          refine ⟨Or.inl ⟨e, ⟨h1C, h2C⟩, rfl⟩, ?_⟩
                          rintro (⟨e'', ⟨hd1, hd2⟩, heq''⟩ | ⟨_, _, hv⟩)
                          · obtain rfl : e = e'' := (Sum.inl.inj heq'').symm
                            exact hx.2 (Or.inl ⟨e, ⟨Or.inr hd1, Or.inr hd2⟩, rfl⟩)
                          · cases hv
                        have hΦsub := (Finset.mem_filter.mp (hT hmem)).2
                        have h1nB : e.1.1 ∉ B := Finset.disjoint_right.mp hBC h1C
                        have h2nB : e.1.2 ∉ B := Finset.disjoint_right.mp hBC h2C
                        dsimp [Φ] at hΦsub; rw [if_pos ⟨h1nB, h2nB⟩] at hΦsub
                        exact hΦsub (Finset.mem_singleton_self _)
                    · cases hv
                | inr v =>
                    rcases hx.1 with ⟨e, _, he⟩ | ⟨v', hv'BC, hveq⟩
                    · cases he
                    · obtain rfl : v = v' := (Sum.inr.inj hveq).symm
                      rcases hv'BC with hvB | hvC
                      · exact (hx.2 (Or.inr ⟨v, Or.inl hvB, rfl⟩)).elim
                      · have hvD : v ∉ D := fun hvD => hx.2 (Or.inr ⟨v, Or.inr hvD, rfl⟩)
                        have hmem : (.inr v : GU n) ∈ cliqueCoords C \ cliqueCoords D := by
                          simp only [Finset.mem_sdiff, cliqueCoords, Finset.mem_union, Finset.mem_image]
                          refine ⟨Or.inr ⟨v, hvC, rfl⟩, ?_⟩
                          rintro (⟨_, _, he⟩ | ⟨v'', hv''D, hveq''⟩); cases he
                          exact hvD (Sum.inr.inj hveq'' ▸ hv''D)
                        have hΦsub := (Finset.mem_filter.mp (hT hmem)).2
                        have hvnB : v ∉ B := Finset.disjoint_right.mp hBC hvC
                        dsimp [Φ] at hΦsub; rw [if_pos hvnB] at hΦsub
                        exact hΦsub (Finset.mem_insert_self _ _)
            simp only [𝒮', Finset.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
            exact forall₂_congr fun C hC => not_congr (hsub_iff C hC)
          -- Apply bernProb_block_marginal, then note the active coordinates of 𝒯' all lie outside B where weights match guWeight p (q * p^j)!
          have hprob_eq : bernProb (guWeight p q) (fun W => ∀ A ∈ 𝒮', ¬ (cliqueCoords A \ cliqueCoords (B ∪ D) ⊆ W)) =
              bernProb (fun x => ∏ i ∈ Φ x, guWeight p q i)
                (fun T => ∀ C ∈ 𝒯', ¬ (cliqueCoords C \ cliqueCoords D ⊆ T)) := by
            have h1 : bernProb (guWeight p q) (fun W => ∀ A ∈ 𝒮', ¬ (cliqueCoords A \ cliqueCoords (B ∪ D) ⊆ W)) =
                bernProb (guWeight p q) (fun W => ∀ C ∈ 𝒯', ¬ (cliqueCoords C \ cliqueCoords D ⊆ Finset.univ.filter fun x => Φ x ⊆ W)) := by
              unfold bernProb
              refine Finset.sum_congr ?_ fun _ _ => rfl
              ext W; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hev_eq W
            rw [h1]
            exact bernProb_block_marginal (guWeight p q) Φ hΦ_disj (fun T => ∀ C ∈ 𝒯', ¬ (cliqueCoords C \ cliqueCoords D ⊆ T))
          rw [hprob_eq]
          -- Compare weights on the active coordinates (disjoint from B): they are IDENTICAL!
          -- On inactive coordinates (touching B), the event does not depend on them, so weights don't affect bernProb!
          have hactive_eq : bernProb (fun x => ∏ i ∈ Φ x, guWeight p q i)
                (fun T => ∀ C ∈ 𝒯', ¬ (cliqueCoords C \ cliqueCoords D ⊆ T)) =
              bernProb (guWeight p (q * p ^ j))
                (fun T => ∀ C ∈ 𝒯', ¬ (cliqueCoords C \ cliqueCoords D ⊆ T)) := by
            classical
            -- Partition univ into U = active coords (not touching B) and R = univ \ U
            let U : Finset (GU n) := Finset.univ.filter fun x =>
              match x with
              | .inl e => e.1.1 ∉ B ∧ e.1.2 ∉ B
              | .inr v => v ∉ B
            have hdep : ∀ T : Finset (GU n),
                (∀ C ∈ 𝒯', ¬ (cliqueCoords C \ cliqueCoords D ⊆ T)) ↔
                (∀ C ∈ 𝒯', ¬ (cliqueCoords C \ cliqueCoords D ⊆ T ∩ U)) := by
              intro T
              refine forall₂_congr fun C hC => not_congr ?_
              have hCdisj : Disjoint B C := by
                rcases Finset.mem_image.mp (hT'sub hC) with ⟨A₀, _, rfl⟩; exact disjoint_sdiff_self_right
              have hCU : cliqueCoords C \ cliqueCoords D ⊆ U := by
                intro x hx
                have hxC := (Finset.mem_sdiff.mp hx).1
                simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
                cases x with
                | inl e =>
                    simp only [cliqueCoords, cliqueEdges, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hxC
                    rcases hxC with ⟨e', ⟨h1, h2⟩, heq⟩ | ⟨_, _, hv⟩
                    · obtain rfl : e' = e := Sum.inl.inj heq
                      exact ⟨Finset.disjoint_right.mp hCdisj h1, Finset.disjoint_right.mp hCdisj h2⟩
                    · cases hv
                | inr v =>
                    simp only [cliqueCoords, Finset.mem_union, Finset.mem_image] at hxC
                    rcases hxC with ⟨_, _, he⟩ | ⟨v', hv', hveq⟩
                    · cases he
                    · obtain rfl : v' = v := Sum.inr.inj hveq
                      exact Finset.disjoint_right.mp hCdisj hv'
              exact ⟨fun h => Finset.subset_inter h hCU, fun h => h.trans Finset.inter_subset_left⟩
            have hw_eq : ∀ x ∈ U, (∏ i ∈ Φ x, guWeight p q i) = guWeight p (q * p ^ j) x := by
              intro x hx
              simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hx
              cases x with
              | inl e => dsimp at hx; dsimp [Φ, guWeight]; rw [if_pos hx, Finset.prod_singleton]
              | inr v =>
                  dsimp at hx; dsimp [Φ, guWeight]; rw [if_pos hx]
                  rw [Finset.prod_insert (by simp), Finset.prod_image (fun _ _ _ _ h => Sum.inl.inj h)]
                  simp only [guWeight, Finset.prod_const, hcard_star v hx]
            -- Two weight functions agreeing on U assign the same probability to any U-determined event!
            have hsame : ∀ (w₁ w₂ : GU n → ℝ), (∀ x ∈ U, w₁ x = w₂ x) →
                ∀ (P : Finset (GU n) → Prop) [DecidablePred P], (∀ T, P T ↔ P (T ∩ U)) →
                bernProb w₁ P = bernProb w₂ P := by
              intro w₁ w₂ hw12 P _ hP
              let R := Finset.univ \ U
              have hdisjUR : Disjoint U R := disjoint_sdiff_self_right
              have hcol : ∀ (v : GU n → ℝ),
                  bernProb v P = ∑ A ∈ U.powerset, ((∏ i ∈ A, v i) * (∏ i ∈ U \ A, (1 - v i))) * (if P A then (1 : ℝ) else 0) := by
                intro v
                have hpeq : bernProb v P = ∑ S : Finset (GU n), bernWeight v S * (if P S then (1 : ℝ) else 0) := by
                  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ P]
                  have h0 : ∑ S ∈ Finset.univ.filter (fun S => ¬ P S), bernWeight v S * (if P S then (1 : ℝ) else 0) = 0 :=
                    Finset.sum_eq_zero fun S hS => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS; simp [hS]
                  rw [h0, add_zero, bernProb]
                  refine Finset.sum_congr rfl fun S hS => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS; simp [hS]
                rw [hpeq]
                have hbij : ∑ S : Finset (GU n), bernWeight v S * (if P S then (1 : ℝ) else 0) =
                    ∑ A ∈ U.powerset, ∑ C ∈ R.powerset,
                      ((∏ i ∈ A, v i) * (∏ i ∈ U \ A, (1 - v i))) *
                      ((∏ i ∈ C, v i) * (∏ i ∈ R \ C, (1 - v i))) * (if P A then (1 : ℝ) else 0) := by
                  rw [← Finset.sum_product']
                  refine Finset.sum_bij (fun S _ => (S ∩ U, S ∩ R)) ?_ ?_ ?_ ?_
                  · intro S _; simp [Finset.inter_subset_right]
                  · intro S₁ _ S₂ _ hEq
                    simp only [Prod.mk.injEq] at hEq
                    ext x; by_cases hx : x ∈ U
                    · have := Finset.ext_iff.mp hEq.1 x; simpa [hx] using this
                    · have hxR : x ∈ R := by simp [R, hx]
                      have := Finset.ext_iff.mp hEq.2 x; simpa [hxR] using this
                  · rintro ⟨A, C⟩ hAC
                    simp only [Finset.mem_product, Finset.mem_powerset] at hAC
                    refine ⟨A ∪ C, Finset.mem_univ _, ?_⟩
                    simp only [Prod.mk.injEq]
                    constructor
                    · ext x; simp only [Finset.mem_inter, Finset.mem_union]
                      constructor
                      · rintro ⟨hxA | hxC, hxU⟩; exact hxA; exact (Finset.disjoint_left.mp hdisjUR hxU (hAC.2 hxC)).elim
                      · intro hxA; exact ⟨Or.inl hxA, hAC.1 hxA⟩
                    · ext x; simp only [Finset.mem_inter, Finset.mem_union]
                      constructor
                      · rintro ⟨hxA | hxC, hxR⟩; exact (Finset.disjoint_left.mp hdisjUR (hAC.1 hxA) hxR).elim; exact hxC
                      · intro hxC; exact ⟨Or.inr hxC, hAC.2 hxC⟩
                  · intro S _
                    have hSeq : S = (S ∩ U) ∪ (S ∩ R) := by
                      ext x; simp only [Finset.mem_union, Finset.mem_inter, R, Finset.mem_sdiff, Finset.mem_univ, true_and]; tauto
                    have hcomp : Finset.univ \ S = (U \ (S ∩ U)) ∪ (R \ (S ∩ R)) := by
                      ext x; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_inter, R]; tauto
                    have hd1 : Disjoint (S ∩ U) (S ∩ R) := hdisjUR.mono Finset.inter_subset_right Finset.inter_subset_right
                    have hd2 : Disjoint (U \ (S ∩ U)) (R \ (S ∩ R)) := hdisjUR.mono Finset.sdiff_subset Finset.sdiff_subset
                    have hp1 : ∏ i ∈ S, v i = (∏ i ∈ S ∩ U, v i) * (∏ i ∈ S ∩ R, v i) := by
                      conv_lhs => rw [hSeq]; rw [Finset.prod_union hd1]
                    have hp2 : ∏ i ∈ Finset.univ \ S, (1 - v i) = (∏ i ∈ U \ (S ∩ U), (1 - v i)) * (∏ i ∈ R \ (S ∩ R), (1 - v i)) := by
                      rw [hcomp, Finset.prod_union hd2]
                    have hif : (if P S then (1 : ℝ) else 0) = (if P (S ∩ U) then (1 : ℝ) else 0) := by
                      by_cases h : P (S ∩ U)
                      · rw [if_pos ((hP S).mpr h), if_pos h]
                      · rw [if_neg (fun hs => h ((hP S).mp hs)), if_neg h]
                    unfold bernWeight; rw [hp1, hp2, hif]; ring
                rw [hbij]
                refine Finset.sum_congr rfl fun A _ => ?_
                have hr : ∀ C : Finset (GU n),
                    ((∏ i ∈ A, v i) * (∏ i ∈ U \ A, (1 - v i))) *
                    ((∏ i ∈ C, v i) * (∏ i ∈ R \ C, (1 - v i))) * (if P A then (1 : ℝ) else 0) =
                    (((∏ i ∈ A, v i) * (∏ i ∈ U \ A, (1 - v i))) * (if P A then (1 : ℝ) else 0)) *
                    ((∏ i ∈ C, v i) * (∏ i ∈ R \ C, (1 - v i))) := fun _ => by ring
                simp_rw [hr, ← Finset.mul_sum, sum_bernWeight_powerset v R, mul_one]
              rw [hcol w₁, hcol w₂]
              refine Finset.sum_congr rfl fun A hA => ?_
              have hAU : A ⊆ U := Finset.mem_powerset.mp hA
              have hp1 : ∏ i ∈ A, w₁ i = ∏ i ∈ A, w₂ i := Finset.prod_congr rfl fun i hi => hw12 i (hAU hi)
              have hp2 : ∏ i ∈ U \ A, (1 - w₁ i) = ∏ i ∈ U \ A, (1 - w₂ i) :=
                Finset.prod_congr rfl fun i hi => by rw [hw12 i (Finset.mem_sdiff.mp hi).1]
              rw [hp1, hp2]
            exact hsame _ _ hw_eq _ hdep
          rw [hactive_eq]
          exact hT'prob
      · -- CASE 2: No dense link! Take 𝒮' = 𝒮 and Y = ∅, and apply Janson's inequality directly!
        push_neg at hcase1
        have hS_ne : 𝒮.Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          rw [hemp] at hbig; simp only [Finset.card_empty, Nat.cast_zero, gt_iff_lt] at hbig
          have hpos : 0 < sPoly ℓ t * q⁻¹ ^ ℓ * p⁻¹ ^ (ℓ.choose 2) :=
            mul_pos (mul_pos (sPoly_pos ℓ ht_pos) (pow_pos (inv_pos.mpr hq0) ℓ)) (pow_pos (inv_pos.mpr hp0) _)
          linarith
        refine ⟨𝒮, ∅, le_refl _, hS_ne, by simp; omega, fun _ _ => Finset.empty_subset _, ?_⟩
        -- Map 𝒮 into ℱ = 𝒮.image cliqueCoords and apply janson_inequality!
        have hinj : Function.Injective (cliqueCoords (n := n)) := by
          intro A B hEq
          ext v
          have hv : (.inr v : GU n) ∈ cliqueCoords A ↔ (.inr v : GU n) ∈ cliqueCoords B := by rw [hEq]
          simpa [cliqueCoords] using hv
        let ℱ := 𝒮.image cliqueCoords
        have hprob_eq : bernProb (guWeight p q) (fun W => ∀ A ∈ 𝒮, ¬ (cliqueCoords A \ cliqueCoords ∅ ⊆ W)) =
            bernProb (guWeight p q) (fun W => ∀ F ∈ ℱ, ¬ F ⊆ W) := by
          have hemp0 : cliqueCoords (∅ : Finset (Fin n)) = ∅ := by simp [cliqueCoords, cliqueEdges]
          unfold bernProb
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext W
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, ℱ, Finset.mem_image, hemp0, Finset.sdiff_empty]
          constructor
          · intro h F hF; rcases hF with ⟨A, hA, rfl⟩; exact h A hA
          · intro h A hA; exact h (cliqueCoords A) ⟨A, hA, rfl⟩
        rw [hprob_eq]
        have hF_ne : ∀ F ∈ ℱ, F.Nonempty := by
          intro F hF; rcases Finset.mem_image.mp hF with ⟨A, hA, rfl⟩
          have hAne : A.Nonempty := Finset.card_pos.mp (by rw [hcard A hA]; omega)
          rcases hAne with ⟨v, hv⟩
          exact ⟨.inr v, Finset.mem_union_right _ (Finset.mem_image_of_mem Sum.inr hv)⟩
        -- Compute μ = |𝒮| * q^ℓ * p^(ℓ.choose 2) > sPoly ℓ t
        set μ := ∑ F ∈ ℱ, ∏ x ∈ F, guWeight p q x
        set Δ := ∑ F ∈ ℱ, ∑ G ∈ ℱ.filter (fun G => ¬ Disjoint G F), ∏ x ∈ F ∪ G, guWeight p q x
        have hμ_val : μ = (𝒮.card : ℝ) * q ^ ℓ * p ^ (ℓ.choose 2) := by
          dsimp [μ, ℱ]
          rw [Finset.sum_image (fun _ _ _ _ h => hinj h)]
          have hterm : ∀ A ∈ 𝒮, ∏ x ∈ cliqueCoords A, guWeight p q x = q ^ ℓ * p ^ (ℓ.choose 2) := by
            intro A hA; rw [prod_guWeight_cliqueCoords, hcard A hA]
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]; ring
        have hμ_gt : sPoly ℓ t < μ := by
          rw [hμ_val]
          have hpos_qp : 0 < q ^ ℓ * p ^ (ℓ.choose 2) := mul_pos (pow_pos hq0 ℓ) (pow_pos hp0 _)
          have hmul := mul_lt_mul_of_pos_right hbig hpos_qp
          have hrhs : sPoly ℓ t * q⁻¹ ^ ℓ * p⁻¹ ^ (ℓ.choose 2) * (q ^ ℓ * p ^ (ℓ.choose 2)) = sPoly ℓ t := by
            rw [inv_pow, inv_pow]; field_simp [(pow_pos hq0 ℓ).ne', (pow_pos hp0 _).ne']
          linarith
        -- Upper bound Δ ≤ μ * (sPoly ℓ t / t)!
        have hΔ_le : Δ ≤ μ * (sPoly ℓ t / t) := by
          -- Notice: ¬ Disjoint (cliqueCoords A') (cliqueCoords A) ↔ (A ∩ A').Nonempty (so |A ∩ A'| ∈ {1..ℓ})!
          have hnd_iff : ∀ A A' : Finset (Fin n),
              (¬ Disjoint (cliqueCoords A') (cliqueCoords A)) ↔ 1 ≤ (A ∩ A').card := by
            intro A A'
            rw [Finset.not_disjoint_iff, Finset.one_le_card]
            constructor
            · rintro ⟨x, hx1, hx2⟩
              cases x with
              | inl e =>
                  simp only [cliqueCoords, cliqueEdges, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
                  rcases hx1 with ⟨e1, ⟨h1, _⟩, heq1⟩ | ⟨_, _, h⟩
                  · rcases hx2 with ⟨e2, ⟨h2, _⟩, heq2⟩ | ⟨_, _, h⟩
                    · obtain rfl : e = e1 := (Sum.inl.inj heq1).symm
                      obtain rfl : e = e2 := (Sum.inl.inj heq2).symm
                      exact ⟨e.1.1, Finset.mem_inter.mpr ⟨h2, h1⟩⟩
                    · cases h
                  · cases h
              | inr v =>
                  simp only [cliqueCoords, Finset.mem_union, Finset.mem_image] at hx1 hx2
                  rcases hx1 with ⟨_, _, h⟩ | ⟨v1, hv1, heq1⟩
                  · cases h
                  · rcases hx2 with ⟨_, _, h⟩ | ⟨v2, hv2, heq2⟩
                    · cases h
                    · obtain rfl : v = v1 := (Sum.inr.inj heq1).symm
                      obtain rfl : v = v2 := (Sum.inr.inj heq2).symm
                      exact ⟨v, Finset.mem_inter.mpr ⟨hv2, hv1⟩⟩
            · rintro ⟨v, hv⟩
              rw [Finset.mem_inter] at hv
              exact ⟨.inr v, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hv.2),
                Finset.mem_union_right _ (Finset.mem_image_of_mem _ hv.1)⟩
          -- Rewrite Δ as sum over A ∈ 𝒮, A' ∈ 𝒮 with 1 ≤ |A ∩ A'|
          have hΔ_rew : Δ = ∑ A ∈ 𝒮, ∑ A' ∈ 𝒮.filter (fun A' => 1 ≤ (A ∩ A').card),
              q ^ (2 * ℓ - (A ∩ A').card) * p ^ (2 * ℓ.choose 2 - (A ∩ A').card.choose 2) := by
            dsimp [Δ, ℱ]
            rw [Finset.sum_image (fun _ _ _ _ h => hinj h)]
            refine Finset.sum_congr rfl fun A hA => ?_
            have hfeq : (𝒮.image cliqueCoords).filter (fun G => ¬ Disjoint G (cliqueCoords A)) =
                (𝒮.filter (fun A' => 1 ≤ (A ∩ A').card)).image cliqueCoords := by
              ext G; simp only [Finset.mem_filter, Finset.mem_image]
              constructor
              · rintro ⟨⟨A', hA', rfl⟩, hnd⟩; exact ⟨A', ⟨hA', (hnd_iff A A').mp hnd⟩, rfl⟩
              · rintro ⟨A', ⟨hA', h1⟩, rfl⟩; exact ⟨⟨A', hA', rfl⟩, (hnd_iff A A').mpr h1⟩
            rw [hfeq, Finset.sum_image (fun _ _ _ _ h => hinj h)]
            refine Finset.sum_congr rfl fun A' hA' => ?_
            simp only [Finset.mem_filter] at hA'
            rw [prod_guWeight_union_cliqueCoords hp0 hq0, hcard A hA, hcard A' hA'.1, two_mul, two_mul]
          -- Split into j = ℓ (A' = A, gives μ) and 1 ≤ j < ℓ (bound via hcase1!)
          rw [hΔ_rew]
          have hsplit : ∀ A ∈ 𝒮,
              ∑ A' ∈ 𝒮.filter (fun A' => 1 ≤ (A ∩ A').card),
                q ^ (2 * ℓ - (A ∩ A').card) * p ^ (2 * ℓ.choose 2 - (A ∩ A').card.choose 2) ≤
              q ^ ℓ * p ^ (ℓ.choose 2) +
              ∑ j ∈ Finset.Ico 1 ℓ, ∑ B ∈ A.powersetCard j,
                ((𝒮.filter (fun A' => B ⊆ A')).card : ℝ) * (q ^ (2 * ℓ - j) * p ^ (2 * ℓ.choose 2 - j.choose 2)) := by
            intro A hA
            -- Partition A' into A' = A (card = ℓ) and A' ≠ A (1 ≤ |A ∩ A'| < ℓ)
            have hpart := Finset.sum_filter_add_sum_filter_not (𝒮.filter (fun A' => 1 ≤ (A ∩ A').card)) (fun A' => A' = A)
              (fun A' => q ^ (2 * ℓ - (A ∩ A').card) * p ^ (2 * ℓ.choose 2 - (A ∩ A').card.choose 2))
            rw [← hpart]
            have hdiag : ∑ A' ∈ (𝒮.filter (fun A' => 1 ≤ (A ∩ A').card)).filter (fun A' => A' = A),
                q ^ (2 * ℓ - (A ∩ A').card) * p ^ (2 * ℓ.choose 2 - (A ∩ A').card.choose 2) =
                q ^ ℓ * p ^ (ℓ.choose 2) := by
              have hsing : (𝒮.filter (fun A' => 1 ≤ (A ∩ A').card)).filter (fun A' => A' = A) = {A} := by
                ext A'; simp only [Finset.mem_filter, Finset.mem_singleton]
                constructor
                · rintro ⟨_, rfl⟩; rfl
                · intro hEq; rw [hEq]; refine ⟨⟨hA, ?_⟩, rfl⟩; rw [Finset.inter_self, hcard A hA]; omega
              rw [hsing, Finset.sum_singleton, Finset.inter_self, hcard A hA]
              have h1 : 2 * ℓ - ℓ = ℓ := by omega
              have h2 : 2 * ℓ.choose 2 - ℓ.choose 2 = ℓ.choose 2 := by omega
              rw [h1, h2]
            rw [hdiag]; refine add_le_add le_rfl ?_
            -- Every A' ≠ A with 1 ≤ |A ∩ A'| has B = A ∩ A' ∈ A.powersetCard j with 1 ≤ j < ℓ!
            have hoff : ∑ A' ∈ (𝒮.filter (fun A' => 1 ≤ (A ∩ A').card)).filter (fun A' => A' ≠ A),
                q ^ (2 * ℓ - (A ∩ A').card) * p ^ (2 * ℓ.choose 2 - (A ∩ A').card.choose 2) ≤
                ∑ j ∈ Finset.Ico 1 ℓ, ∑ B ∈ A.powersetCard j,
                  ∑ A' ∈ 𝒮.filter (fun A' => B ⊆ A'), q ^ (2 * ℓ - j) * p ^ (2 * ℓ.choose 2 - j.choose 2) := by
              -- Rewrite RHS as sum over A' ∈ 𝒮 of sum over (j, B) with B ⊆ A ∩ A', and compare termwise!
              calc ∑ A' ∈ (𝒮.filter (fun A' => 1 ≤ (A ∩ A').card)).filter (fun A' => A' ≠ A),
                    q ^ (2 * ℓ - (A ∩ A').card) * p ^ (2 * ℓ.choose 2 - (A ∩ A').card.choose 2)
                  ≤ ∑ A' ∈ (𝒮.filter (fun A' => 1 ≤ (A ∩ A').card)).filter (fun A' => A' ≠ A),
                      ∑ j ∈ Finset.Ico 1 ℓ, ∑ B ∈ A.powersetCard j,
                        if B ⊆ A' then q ^ (2 * ℓ - j) * p ^ (2 * ℓ.choose 2 - j.choose 2) else 0 := by
                    refine Finset.sum_le_sum fun A' hA' => ?_
                    simp only [Finset.mem_filter] at hA'
                    set j0 := (A ∩ A').card
                    have hj0_lt : j0 < ℓ := by
                      have hle : j0 ≤ ℓ := by rw [← hcard A hA]; exact Finset.card_le_card Finset.inter_subset_left
                      by_contra hge
                      have heq : (A ∩ A').card = A.card := by rw [hcard A hA]; omega
                      have hsubA : A ⊆ A' := by
                        have := Finset.eq_of_subset_of_card_le Finset.inter_subset_left heq.ge
                        rw [← this]; exact Finset.inter_subset_right
                      have hEqAA' : A = A' := Finset.eq_of_subset_of_card_le hsubA (by rw [hcard A hA, hcard A' hA'.1.1])
                      exact hA'.2 hEqAA'.symm
                    have hmem_j0 : j0 ∈ Finset.Ico 1 ℓ := Finset.mem_Ico.mpr ⟨hA'.1.2, hj0_lt⟩
                    have hmem_B0 : A ∩ A' ∈ A.powersetCard j0 := Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_left, rfl⟩
                    have hnn : ∀ j ∈ Finset.Ico 1 ℓ, ∀ B ∈ A.powersetCard j,
                        0 ≤ (if B ⊆ A' then q ^ (2 * ℓ - j) * p ^ (2 * ℓ.choose 2 - j.choose 2) else 0) :=
                      fun _ _ _ _ => by split_ifs; exact mul_nonneg (pow_nonneg hq0.le _) (pow_nonneg hp0.le _); rfl
                    calc q ^ (2 * ℓ - j0) * p ^ (2 * ℓ.choose 2 - j0.choose 2)
                        = (if A ∩ A' ⊆ A' then q ^ (2 * ℓ - j0) * p ^ (2 * ℓ.choose 2 - j0.choose 2) else 0) := by
                          simp [Finset.inter_subset_right]
                      _ ≤ ∑ B ∈ A.powersetCard j0, if B ⊆ A' then q ^ (2 * ℓ - j0) * p ^ (2 * ℓ.choose 2 - j0.choose 2) else 0 :=
                          Finset.single_le_sum (f := fun B => if B ⊆ A' then q ^ (2 * ℓ - j0) * p ^ (2 * ℓ.choose 2 - j0.choose 2) else 0)
                            (hnn j0 hmem_j0) hmem_B0
                      _ ≤ ∑ j ∈ Finset.Ico 1 ℓ, ∑ B ∈ A.powersetCard j,
                            if B ⊆ A' then q ^ (2 * ℓ - j) * p ^ (2 * ℓ.choose 2 - j.choose 2) else 0 :=
                          Finset.single_le_sum (f := fun j => ∑ B ∈ A.powersetCard j, if B ⊆ A' then q ^ (2 * ℓ - j) * p ^ (2 * ℓ.choose 2 - j.choose 2) else 0)
                            (fun j hj => Finset.sum_nonneg (hnn j hj)) hmem_j0
                _ ≤ ∑ A' ∈ 𝒮, ∑ j ∈ Finset.Ico 1 ℓ, ∑ B ∈ A.powersetCard j,
                      if B ⊆ A' then q ^ (2 * ℓ - j) * p ^ (2 * ℓ.choose 2 - j.choose 2) else 0 := by
                    refine Finset.sum_le_sum_of_subset_of_nonneg (fun A' hA' => (Finset.mem_filter.mp (Finset.mem_filter.mp hA').1).1) ?_
                    intro A' _ _
                    exact Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun B _ => by
                      split_ifs; exact mul_nonneg (pow_nonneg hq0.le _) (pow_nonneg hp0.le _); rfl
                _ = ∑ j ∈ Finset.Ico 1 ℓ, ∑ B ∈ A.powersetCard j, ∑ A' ∈ 𝒮,
                      if B ⊆ A' then q ^ (2 * ℓ - j) * p ^ (2 * ℓ.choose 2 - j.choose 2) else 0 := by
                    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
                _ = ∑ j ∈ Finset.Ico 1 ℓ, ∑ B ∈ A.powersetCard j,
                      ∑ A' ∈ 𝒮.filter (fun A' => B ⊆ A'), q ^ (2 * ℓ - j) * p ^ (2 * ℓ.choose 2 - j.choose 2) := by
                    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun B _ => by rw [Finset.sum_filter]
            calc ∑ A' ∈ (𝒮.filter (fun A' => 1 ≤ (A ∩ A').card)).filter (fun A' => A' ≠ A),
                  q ^ (2 * ℓ - (A ∩ A').card) * p ^ (2 * ℓ.choose 2 - (A ∩ A').card.choose 2)
                ≤ ∑ j ∈ Finset.Ico 1 ℓ, ∑ B ∈ A.powersetCard j,
                    ∑ A' ∈ 𝒮.filter (fun A' => B ⊆ A'), q ^ (2 * ℓ - j) * p ^ (2 * ℓ.choose 2 - j.choose 2) := hoff
              _ = ∑ j ∈ Finset.Ico 1 ℓ, ∑ B ∈ A.powersetCard j,
                    ((𝒮.filter (fun A' => B ⊆ A')).card : ℝ) * (q ^ (2 * ℓ - j) * p ^ (2 * ℓ.choose 2 - j.choose 2)) := by
                  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun B _ => by simp [Finset.sum_const]
          -- Apply hcase1 to every term in the (j, B) sum!
          have hterm_le : ∀ A ∈ 𝒮,
              q ^ ℓ * p ^ (ℓ.choose 2) +
              ∑ j ∈ Finset.Ico 1 ℓ, ∑ B ∈ A.powersetCard j,
                ((𝒮.filter (fun A' => B ⊆ A')).card : ℝ) * (q ^ (2 * ℓ - j) * p ^ (2 * ℓ.choose 2 - j.choose 2)) ≤
              (q ^ ℓ * p ^ (ℓ.choose 2)) * (sPoly ℓ t / t) := by
            intro A hA
            have hsum_le : ∑ j ∈ Finset.Ico 1 ℓ, ∑ B ∈ A.powersetCard j,
                ((𝒮.filter (fun A' => B ⊆ A')).card : ℝ) * (q ^ (2 * ℓ - j) * p ^ (2 * ℓ.choose 2 - j.choose 2)) ≤
                (q ^ ℓ * p ^ (ℓ.choose 2)) * ∑ j ∈ Finset.Ico 1 ℓ, (ℓ.choose j : ℝ) * sPoly (ℓ - j) t := by
              rw [Finset.mul_sum]
              refine Finset.sum_le_sum fun j hj => ?_
              simp only [Finset.mem_Ico] at hj
              have hB_each : ∀ B ∈ A.powersetCard j,
                  ((𝒮.filter (fun A' => B ⊆ A')).card : ℝ) * (q ^ (2 * ℓ - j) * p ^ (2 * ℓ.choose 2 - j.choose 2)) ≤
                  (q ^ ℓ * p ^ (ℓ.choose 2)) * sPoly (ℓ - j) t := by
                intro B hB
                have hBcard : B.card = j := (Finset.mem_powersetCard.mp hB).2
                have hdeg := hcase1 j hj.1 hj.2 B hBcard
                -- Notice: (q * p^j)^-(ℓ-j) * p^-((ℓ-j).choose 2) * (q^(2ℓ-j) * p^(2*ℓ.choose 2 - j.choose 2)) = q^ℓ * p^(ℓ.choose 2)!
                -- Identity: j * (ℓ - j) + (ℓ - j).choose 2 + j.choose 2 = ℓ.choose 2!
                have hcomb : j * (ℓ - j) + (ℓ - j).choose 2 + j.choose 2 = ℓ.choose 2 := by
                  have h1 : ∀ a b : ℕ, (a + b).choose 2 = a.choose 2 + b.choose 2 + a * b := by
                    intro a b; simp only [Nat.choose_two_right]
                    have h2 : (a + b) * (a + b - 1) = a * (a - 1) + b * (b - 1) + 2 * (a * b) := by
                      cases a with
                      | zero => simp
                      | succ a =>
                          cases b with
                          | zero => simp
                          | succ b =>
                              have : a + 1 + (b + 1) - 1 = a + b + 1 := by omega
                              rw [this]; simp only [Nat.add_sub_cancel]; ring
                    have hdiv := congrArg (· / 2) h2
                    have he1 : 2 ∣ a * (a - 1) := Nat.even_mul_pred_self a |>.two_dvd
                    have he2 : 2 ∣ b * (b - 1) := Nat.even_mul_pred_self b |>.two_dvd
                    have h3 : (a * (a - 1) + b * (b - 1) + 2 * (a * b)) / 2 = a * (a - 1) / 2 + b * (b - 1) / 2 + a * b := by
                      omega
                    omega
                  have := h1 j (ℓ - j)
                  rw [Nat.add_sub_cancel' hj.2.le] at this
                  omega
                have hid : (q * p ^ j)⁻¹ ^ (ℓ - j) * p⁻¹ ^ ((ℓ - j).choose 2) *
                    (q ^ (2 * ℓ - j) * p ^ (2 * ℓ.choose 2 - j.choose 2)) =
                    q ^ ℓ * p ^ (ℓ.choose 2) := by
                  rw [mul_inv, mul_pow, inv_pow, inv_pow, ← pow_mul, inv_pow]
                  have hq_exp : q ^ (2 * ℓ - j) = q ^ (ℓ - j) * q ^ ℓ := by rw [← pow_add]; congr 1; omega
                  have hp_exp : p ^ (2 * ℓ.choose 2 - j.choose 2) = p ^ (j * (ℓ - j)) * p ^ ((ℓ - j).choose 2) * p ^ (ℓ.choose 2) := by
                    rw [← pow_add, ← pow_add]; congr 1; omega
                  rw [hq_exp, hp_exp]
                  field_simp [(pow_pos hq0 (ℓ - j)).ne', (pow_pos hp0 (j * (ℓ - j))).ne', (pow_pos hp0 ((ℓ - j).choose 2)).ne']
                calc ((𝒮.filter (fun A' => B ⊆ A')).card : ℝ) * (q ^ (2 * ℓ - j) * p ^ (2 * ℓ.choose 2 - j.choose 2))
                    ≤ (sPoly (ℓ - j) t * (q * p ^ j)⁻¹ ^ (ℓ - j) * p⁻¹ ^ ((ℓ - j).choose 2)) *
                        (q ^ (2 * ℓ - j) * p ^ (2 * ℓ.choose 2 - j.choose 2)) :=
                      mul_le_mul_of_nonneg_right hdeg (mul_nonneg (pow_nonneg hq0.le _) (pow_nonneg hp0.le _))
                  _ = sPoly (ℓ - j) t * ((q * p ^ j)⁻¹ ^ (ℓ - j) * p⁻¹ ^ ((ℓ - j).choose 2) *
                        (q ^ (2 * ℓ - j) * p ^ (2 * ℓ.choose 2 - j.choose 2))) := by ring
                  _ = (q ^ ℓ * p ^ (ℓ.choose 2)) * sPoly (ℓ - j) t := by rw [hid]; ring
              calc ∑ B ∈ A.powersetCard j, ((𝒮.filter (fun A' => B ⊆ A')).card : ℝ) * (q ^ (2 * ℓ - j) * p ^ (2 * ℓ.choose 2 - j.choose 2))
                  ≤ ∑ _B ∈ A.powersetCard j, (q ^ ℓ * p ^ (ℓ.choose 2)) * sPoly (ℓ - j) t := Finset.sum_le_sum hB_each
                _ = (q ^ ℓ * p ^ (ℓ.choose 2)) * ((ℓ.choose j : ℝ) * sPoly (ℓ - j) t) := by
                    rw [Finset.sum_const, Finset.card_powersetCard, hcard A hA, nsmul_eq_mul]; ring
            -- Now relate 1 + ∑_{j=1}^{ℓ-1} C(ℓ, j) sPoly(ℓ-j, t) = sPoly ℓ t / t!
            have hs_id : 1 + ∑ j ∈ Finset.Ico 1 ℓ, (ℓ.choose j : ℝ) * sPoly (ℓ - j) t = sPoly ℓ t / t := by
              cases ℓ with
              | zero => omega
              | succ m =>
                  conv_rhs => unfold sPoly
                  rw [mul_div_cancel_left₀ _ ht_pos.ne']
                  -- Reindex k = m + 1 - j for j ∈ {1..m}, plus k = 0 gives C(m+1, 0) * sPoly 0 t = 1!
                  have hbi : ∑ j ∈ Finset.Ico 1 (m + 1), ((m + 1).choose j : ℝ) * sPoly (m + 1 - j) t =
                      ∑ k ∈ (Finset.univ : Finset (Fin (m + 1))).filter (fun k => 1 ≤ k.val),
                        ((m + 1).choose k.val : ℝ) * sPoly k.val t := by
                    refine Finset.sum_bij (fun j hj => ⟨m + 1 - j, by simp only [Finset.mem_Ico] at hj; omega⟩) ?_ ?_ ?_ ?_
                    · intro j hj; simp only [Finset.mem_Ico] at hj; simp; omega
                    · intro j₁ hj₁ j₂ hj₂ h; simp only [Finset.mem_Ico] at hj₁ hj₂; have := congrArg Fin.val h; dsimp at this; omega
                    · intro k hk
                      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
                      exact ⟨m + 1 - k.val, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by ext; dsimp; omega⟩
                    · intro j hj
                      simp only [Finset.mem_Ico] at hj
                      dsimp; rw [Nat.choose_symm hj.2.le]
                  rw [hbi]
                  have hsplit0 := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (m + 1))) (fun k => 1 ≤ k.val)
                    (fun k => ((m + 1).choose k.val : ℝ) * sPoly k.val t)
                  have h0 : ∑ k ∈ (Finset.univ : Finset (Fin (m + 1))).filter (fun k => ¬ 1 ≤ k.val),
                      ((m + 1).choose k.val : ℝ) * sPoly k.val t = 1 := by
                    have hsing : (Finset.univ : Finset (Fin (m + 1))).filter (fun k => ¬ 1 ≤ k.val) = {⟨0, Nat.succ_pos m⟩} := by
                      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]; omega
                    rw [hsing, Finset.sum_singleton]; simp [sPoly]
                  linarith
            calc q ^ ℓ * p ^ (ℓ.choose 2) + ∑ j ∈ Finset.Ico 1 ℓ, ∑ B ∈ A.powersetCard j,
                    ((𝒮.filter (fun A' => B ⊆ A')).card : ℝ) * (q ^ (2 * ℓ - j) * p ^ (2 * ℓ.choose 2 - j.choose 2))
                ≤ q ^ ℓ * p ^ (ℓ.choose 2) + (q ^ ℓ * p ^ (ℓ.choose 2)) * ∑ j ∈ Finset.Ico 1 ℓ, (ℓ.choose j : ℝ) * sPoly (ℓ - j) t :=
                  add_le_add le_rfl hsum_le
              _ = (q ^ ℓ * p ^ (ℓ.choose 2)) * (1 + ∑ j ∈ Finset.Ico 1 ℓ, (ℓ.choose j : ℝ) * sPoly (ℓ - j) t) := by ring
              _ = (q ^ ℓ * p ^ (ℓ.choose 2)) * (sPoly ℓ t / t) := by rw [hs_id]
          calc ∑ A ∈ 𝒮, ∑ A' ∈ 𝒮.filter (fun A' => 1 ≤ (A ∩ A').card),
                q ^ (2 * ℓ - (A ∩ A').card) * p ^ (2 * ℓ.choose 2 - (A ∩ A').card.choose 2)
              ≤ ∑ A ∈ 𝒮, (q ^ ℓ * p ^ (ℓ.choose 2)) * (sPoly ℓ t / t) :=
                Finset.sum_le_sum fun A hA => (hsplit A hA).trans (hterm_le A hA)
            _ = μ * (sPoly ℓ t / t) := by rw [Finset.sum_const, nsmul_eq_mul, hμ_val]; ring
        -- Now Janson gives exp(- μ^2 / (2 Δ)) ≤ exp(- μ * t / (2 * sPoly ℓ t)) < exp(- t / 2) = ε!
        have hμ_pos : 0 < μ := lt_trans (sPoly_pos ℓ ht_pos) hμ_gt
        have hΔ_pos : 0 < Δ := by
          rcases hS_ne with ⟨A₀, hA₀⟩
          have hF0 : cliqueCoords A₀ ∈ ℱ := Finset.mem_image_of_mem _ hA₀
          have hnd : ¬ Disjoint (cliqueCoords A₀) (cliqueCoords A₀) := fun hd =>
            (hF_ne _ hF0).ne_empty (disjoint_self.mp hd)
          have hmem : cliqueCoords A₀ ∈ ℱ.filter (fun G => ¬ Disjoint G (cliqueCoords A₀)) :=
            Finset.mem_filter.mpr ⟨hF0, hnd⟩
          have hpos0 : 0 < ∏ x ∈ cliqueCoords A₀ ∪ cliqueCoords A₀, guWeight p q x := by
            rw [Finset.union_self, prod_guWeight_cliqueCoords]; exact mul_pos (pow_pos hq0 _) (pow_pos hp0 _)
          calc 0 < ∏ x ∈ cliqueCoords A₀ ∪ cliqueCoords A₀, guWeight p q x := hpos0
            _ ≤ ∑ G ∈ ℱ.filter (fun G => ¬ Disjoint G (cliqueCoords A₀)), ∏ x ∈ cliqueCoords A₀ ∪ G, guWeight p q x :=
                Finset.single_le_sum (f := fun G => ∏ x ∈ cliqueCoords A₀ ∪ G, guWeight p q x)
                  (fun G _ => Finset.prod_nonneg fun x _ => (hw x).1) hmem
            _ ≤ ∑ F ∈ ℱ, ∑ G ∈ ℱ.filter (fun G => ¬ Disjoint G F), ∏ x ∈ F ∪ G, guWeight p q x :=
                Finset.single_le_sum (f := fun F => ∑ G ∈ ℱ.filter (fun G => ¬ Disjoint G F), ∏ x ∈ F ∪ G, guWeight p q x)
                  (fun F _ => Finset.sum_nonneg fun G _ => Finset.prod_nonneg fun x _ => (hw x).1) hF0
        have hj : bernProb (guWeight p q) (fun W => ∀ F ∈ ℱ, ¬ F ⊆ W) ≤ Real.exp (- μ ^ 2 / (2 * Δ)) :=
          janson_inequality hw ℱ hF_ne hΔ_pos
        have hexp_lt : - μ ^ 2 / (2 * Δ) < Real.log ε := by
          have h1 : t / 2 < μ ^ 2 / (2 * Δ) := by
            have h2Δ : 2 * Δ ≤ 2 * μ * (sPoly ℓ t / t) := by linarith
            rw [lt_div_iff₀ (by linarith)]
            have h3 : (t / 2) * (2 * Δ) ≤ μ * sPoly ℓ t := by
              calc (t / 2) * (2 * Δ) = t * Δ := by ring
                _ ≤ t * (μ * (sPoly ℓ t / t)) := mul_le_mul_of_nonneg_left hΔ_le ht_pos.le
                _ = μ * sPoly ℓ t := by field_simp [ht_pos.ne']
            have h4 : μ * sPoly ℓ t < μ ^ 2 := by rw [pow_two]; exact mul_lt_mul_of_pos_left hμ_gt hμ_pos
            linarith
          have h5 : -(t / 2) = Real.log ε := by dsimp [t]; ring
          have h6 : - μ ^ 2 / (2 * Δ) = -(μ ^ 2 / (2 * Δ)) := by ring
          linarith
        calc bernProb (guWeight p q) (fun W => ∀ F ∈ ℱ, ¬ F ⊆ W)
            ≤ Real.exp (- μ ^ 2 / (2 * Δ)) := hj
          _ < Real.exp (Real.log ε) := Real.exp_lt_exp.mpr hexp_lt
          _ = ε := Real.exp_log hε0

end CKRCliqueLB
end Part2_CliqueSunflower


/-! ### Part3_CKRClosure -/
section Part3_CKRClosure


namespace CKRCliqueLB

open Finset BigOperators

/-! ## 1. Pure `G_{n,p}` Clique-Sunflower Lemma (`q = 1` specialization) -/

/-- Lift an undirected edge set `G : Finset (UEdge n)` to `GU n` with all vertices present. -/
def liftG {n : ℕ} (G : Finset (UEdge n)) : Finset (GU n) :=
  G.image Sum.inl ∪ Finset.univ.image Sum.inr

theorem liftG_injective {n : ℕ} : Function.Injective (liftG (n := n)) := by
  intro G₁ G₂ hEq
  ext e
  have he : (.inl e : GU n) ∈ liftG G₁ ↔ (.inl e : GU n) ∈ liftG G₂ := by rw [hEq]
  simpa [liftG] using he

theorem bernWeight_guWeight_one_of_missing_vertex {n : ℕ} (p : ℝ) (W : Finset (GU n))
    (v : Fin n) (hv : (.inr v : GU n) ∉ W) :
    bernWeight (guWeight p 1) W = 0 := by
  unfold bernWeight
  have hmem : (.inr v : GU n) ∈ Finset.univ \ W := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩
  have h0 : ∏ i ∈ Finset.univ \ W, (1 - guWeight p 1 i) = 0 :=
    Finset.prod_eq_zero hmem (by simp [guWeight])
  rw [h0, mul_zero]

theorem bernWeight_guWeight_one_liftG {n : ℕ} (p : ℝ) (G : Finset (UEdge n)) :
    bernWeight (guWeight p 1) (liftG G) = bernWeight (fun _ : UEdge n => p) G := by
  unfold bernWeight liftG
  have hdisj : Disjoint (G.image Sum.inl) (Finset.univ.image Sum.inr : Finset (GU n)) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨_, _, h⟩; cases h
  have hp1 : ∏ i ∈ G.image Sum.inl ∪ (Finset.univ.image Sum.inr : Finset (GU n)), guWeight p 1 i =
      ∏ _e ∈ G, p := by
    rw [Finset.prod_union hdisj,
        Finset.prod_image (fun _ _ _ _ h => Sum.inl.inj h),
        Finset.prod_image (fun _ _ _ _ h => Sum.inr.inj h)]
    simp [guWeight]
  have hsdiff : Finset.univ \ (G.image Sum.inl ∪ (Finset.univ.image Sum.inr : Finset (GU n))) =
      (Finset.univ \ G).image Sum.inl := by
    ext x; cases x with
    | inl e => simp
    | inr v => simp
  have hp2 : ∏ i ∈ Finset.univ \ (G.image Sum.inl ∪ (Finset.univ.image Sum.inr : Finset (GU n))),
      (1 - guWeight p 1 i) = ∏ _e ∈ Finset.univ \ G, (1 - p) := by
    rw [hsdiff, Finset.prod_image (fun _ _ _ _ h => Sum.inl.inj h)]
    simp [guWeight]
  rw [hp1, hp2]

theorem cliqueCoords_sdiff_subset_liftG_iff {n : ℕ} (A Y : Finset (Fin n)) (G : Finset (UEdge n)) :
    (cliqueCoords A \ cliqueCoords Y ⊆ liftG G) ↔ (cliqueEdges A \ cliqueEdges Y ⊆ G) := by
  constructor
  · intro h e he
    simp only [Finset.mem_sdiff] at he
    have hmem : (.inl e : GU n) ∈ cliqueCoords A \ cliqueCoords Y := by
      simp only [Finset.mem_sdiff, cliqueCoords, Finset.mem_union, Finset.mem_image]
      refine ⟨Or.inl ⟨e, he.1, rfl⟩, ?_⟩
      rintro (⟨e', he', heq⟩ | ⟨_, _, h⟩)
      · exact he.2 (Sum.inl.inj heq ▸ he')
      · cases h
    have hin := h hmem
    simpa [liftG] using hin
  · intro h x hx
    simp only [Finset.mem_sdiff, cliqueCoords, Finset.mem_union, Finset.mem_image] at hx
    cases x with
    | inl e =>
        rcases hx.1 with ⟨e', he', heq⟩ | ⟨_, _, h'⟩
        · obtain rfl : e = e' := (Sum.inl.inj heq).symm
          have heY : e ∉ cliqueEdges Y := fun hY => hx.2 (Or.inl ⟨e, hY, rfl⟩)
          have heG : e ∈ G := h (Finset.mem_sdiff.mpr ⟨he', heY⟩)
          exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ heG)
        · cases h'
    | inr v =>
        exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ v))

/-- Pure `G_{n,p}` robust clique-sunflower lemma (`q = 1` specialization of `exists_pq_clique_sunflower`). -/
theorem exists_p_clique_sunflower {n : ℕ} {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {p ε : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hε0 : 0 < ε) (hε1 : ε < 1)
    (𝒮 : Finset (Finset (Fin n))) (hcard : ∀ A ∈ 𝒮, A.card = ℓ)
    (hbig : (𝒮.card : ℝ) > sPoly ℓ (2 * (-Real.log ε)) * p⁻¹ ^ (ℓ.choose 2)) :
    ∃ (𝒮' : Finset (Finset (Fin n))) (Y : Finset (Fin n)),
      𝒮' ⊆ 𝒮 ∧ 𝒮'.Nonempty ∧ Y.card < ℓ ∧ (∀ A ∈ 𝒮', Y ⊆ A) ∧
      bernProb (fun _ : UEdge n => p)
        (fun G => ∀ A ∈ 𝒮', ¬ (cliqueEdges A \ cliqueEdges Y ⊆ G)) < ε := by
  have hbig' : (𝒮.card : ℝ) > sPoly ℓ (2 * (-Real.log ε)) * (1 : ℝ)⁻¹ ^ ℓ * p⁻¹ ^ (ℓ.choose 2) := by
    simpa using hbig
  obtain ⟨𝒮', Y, hsub, hne, hYlt, hYsub, hprob⟩ :=
    exists_pq_clique_sunflower ℓ hℓ hp0 hp1 zero_lt_one le_rfl hε0 hε1 𝒮 hcard hbig'
  refine ⟨𝒮', Y, hsub, hne, hYlt, hYsub, ?_⟩
  have heq : bernProb (fun _ : UEdge n => p)
        (fun G => ∀ A ∈ 𝒮', ¬ (cliqueEdges A \ cliqueEdges Y ⊆ G)) =
      bernProb (guWeight p 1)
        (fun W => ∀ A ∈ 𝒮', ¬ (cliqueCoords A \ cliqueCoords Y ⊆ W)) := by
    unfold bernProb
    have hsplit : ∑ W ∈ Finset.univ.filter (fun W : Finset (GU n) => ∀ A ∈ 𝒮', ¬ (cliqueCoords A \ cliqueCoords Y ⊆ W)),
          bernWeight (guWeight p 1) W =
        ∑ W ∈ (Finset.univ.filter (fun W : Finset (GU n) => ∀ A ∈ 𝒮', ¬ (cliqueCoords A \ cliqueCoords Y ⊆ W))).filter
          (fun W => ∀ v : Fin n, (.inr v : GU n) ∈ W),
          bernWeight (guWeight p 1) W := by
      rw [← Finset.sum_filter_add_sum_filter_not _ (fun W : Finset (GU n) => ∀ v : Fin n, (.inr v : GU n) ∈ W)]
      have h0 : ∑ W ∈ (Finset.univ.filter (fun W : Finset (GU n) => ∀ A ∈ 𝒮', ¬ (cliqueCoords A \ cliqueCoords Y ⊆ W))).filter
            (fun W => ¬ ∀ v : Fin n, (.inr v : GU n) ∈ W), bernWeight (guWeight p 1) W = 0 := by
        refine Finset.sum_eq_zero fun W hW => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hW
        have hex : ∃ v : Fin n, (.inr v : GU n) ∉ W := by
          by_contra hall; apply hW.2; intro v; by_contra hv; exact hall ⟨v, hv⟩
        rcases hex with ⟨v, hv⟩
        exact bernWeight_guWeight_one_of_missing_vertex p W v hv
      rw [h0, add_zero]
    rw [hsplit]
    refine Finset.sum_bij (fun G _ => liftG G) ?_ ?_ ?_ ?_
    · intro G hG
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hG ⊢
      refine ⟨fun A hA hsub' => hG A hA ((cliqueCoords_sdiff_subset_liftG_iff A Y G).mp hsub'), ?_⟩
      intro v; exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ v))
    · intro G₁ _ G₂ _ h; exact liftG_injective h
    · intro W hW
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hW
      let G : Finset (UEdge n) := Finset.univ.filter fun e => (.inl e : GU n) ∈ W
      have hWeq : liftG G = W := by
        ext x; cases x with
        | inl e => simp [liftG, G]
        | inr v => simp [liftG, hW.2 v]
      refine ⟨G, ?_, hWeq⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro A hA hsub'
      exact hW.1 A hA (hWeq ▸ (cliqueCoords_sdiff_subset_liftG_iff A Y G).mpr hsub')
    · intro G _; exact (bernWeight_guWeight_one_liftG p G).symm
  rw [heq]; exact hprob

/-! ## 2. Basic Bernoulli helpers (`bernProb_or_le`, `bernProb_exists_le`) -/

theorem bernProb_or_le {ι : Type*} [Fintype ι] [DecidableEq ι] {w : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1)
    (P Q : Finset ι → Prop) [DecidablePred P] [DecidablePred Q] :
    bernProb w (fun S => P S ∨ Q S) ≤ bernProb w P + bernProb w Q := by
  unfold bernProb
  have hsub : Finset.univ.filter (fun S => P S ∨ Q S) ⊆
      Finset.univ.filter P ∪ Finset.univ.filter Q := by
    intro S hS; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and] at hS ⊢; exact hS
  have hunion : ∑ S ∈ Finset.univ.filter P ∪ Finset.univ.filter Q, bernWeight w S ≤
      ∑ S ∈ Finset.univ.filter P, bernWeight w S + ∑ S ∈ Finset.univ.filter Q, bernWeight w S := by
    have h := Finset.sum_union_inter (s₁ := Finset.univ.filter P) (s₂ := Finset.univ.filter Q) (f := bernWeight w)
    have hnn : 0 ≤ ∑ S ∈ Finset.univ.filter P ∩ Finset.univ.filter Q, bernWeight w S :=
      Finset.sum_nonneg fun S _ => bernWeight_nonneg hw S
    linarith
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun S _ _ => bernWeight_nonneg hw S)).trans hunion

theorem bernProb_exists_le {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α] {w : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1)
    (I : Finset α) (P : α → Finset ι → Prop) [∀ a, DecidablePred (P a)] :
    bernProb w (fun S => ∃ a ∈ I, P a S) ≤ ∑ a ∈ I, bernProb w (P a) := by
  induction I using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty, bernProb]
      have hemp : Finset.univ.filter (fun S : Finset ι => ∃ a ∈ (∅ : Finset α), P a S) = ∅ := by
        ext S; simp
      rw [hemp, Finset.sum_empty]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      have hle : bernProb w (fun S => ∃ b ∈ insert a s, P b S) ≤
          bernProb w (fun S => P a S ∨ ∃ b ∈ s, P b S) :=
        bernProb_mono hw fun S ⟨b, hb, hP⟩ => by
          rcases Finset.mem_insert.mp hb with rfl | hbs
          · exact Or.inl hP
          · exact Or.inr ⟨b, hbs, hP⟩
      exact hle.trans ((bernProb_or_le hw _ _).trans (add_le_add le_rfl ih))

/-! ## 3. Clique-indicator families, Closure operator, Minterm bound, and Trimming -/

/-- Clique edges monotonicity and injectivity for sets of size `0` or `≥ 2`. -/
theorem cliqueEdges_mono {n : ℕ} {A B : Finset (Fin n)} (hAB : A ⊆ B) :
    cliqueEdges A ⊆ cliqueEdges B := by
  intro e he
  simp only [cliqueEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
  exact ⟨hAB he.1, hAB he.2⟩

theorem cliqueEdges_subset_cliqueEdges_iff {n : ℕ} {A B : Finset (Fin n)}
    (hA : A = ∅ ∨ 2 ≤ A.card) :
    cliqueEdges A ⊆ cliqueEdges B ↔ A ⊆ B := by
  constructor
  · intro hsub
    rcases hA with rfl | h2
    · exact Finset.empty_subset B
    · intro u hu
      have hne : (A.erase u).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hu]; omega)
      rcases hne with ⟨v, hv⟩
      have hvu : v ≠ u := (Finset.mem_erase.mp hv).1
      have hvA : v ∈ A := (Finset.mem_erase.mp hv).2
      rcases lt_or_gt_of_ne hvu with hlt | hgt
      · have he : (⟨(v, u), hlt⟩ : UEdge n) ∈ cliqueEdges A := by simp [cliqueEdges, hvA, hu]
        exact (Finset.mem_filter.mp (hsub he)).2.2
      · have he : (⟨(u, v), hgt⟩ : UEdge n) ∈ cliqueEdges A := by simp [cliqueEdges, hu, hvA]
        exact (Finset.mem_filter.mp (hsub he)).2.1
  · exact cliqueEdges_mono

/-- Evaluation of a clique-indicator family `ℱ` on an undirected graph `G`. -/
def evalFam {n : ℕ} (ℱ : Finset (Finset (Fin n))) (G : Finset (UEdge n)) : Prop :=
  ∃ A ∈ ℱ, cliqueEdges A ⊆ G

instance {n : ℕ} (ℱ : Finset (Finset (Fin n))) : DecidablePred (evalFam ℱ) :=
  fun _ => inferInstanceAs (Decidable (∃ A ∈ ℱ, _))

theorem evalFam_mono_graph {n : ℕ} (ℱ : Finset (Finset (Fin n))) {G₁ G₂ : Finset (UEdge n)}
    (hG : G₁ ⊆ G₂) (h : evalFam ℱ G₁) : evalFam ℱ G₂ := by
  rcases h with ⟨A, hA, hsub⟩; exact ⟨A, hA, hsub.trans hG⟩

theorem evalFam_mono_fam {n : ℕ} {ℱ₁ ℱ₂ : Finset (Finset (Fin n))} (hF : ℱ₁ ⊆ ℱ₂)
    {G : Finset (UEdge n)} (h : evalFam ℱ₁ G) : evalFam ℱ₂ G := by
  rcases h with ⟨A, hA, hsub⟩; exact ⟨A, hF hA, hsub⟩

/-- All subsets of `Fin n` of cardinality at most `L`. -/
def smallSets (n L : ℕ) : Finset (Finset (Fin n)) :=
  Finset.univ.filter fun A => A.card ≤ L

theorem card_smallSets_le (n L : ℕ) : (smallSets n L).card ≤ (n + 1) ^ L := by
  -- Injection `A ↦ Fin L → Option (Fin n)` via listing elements of `A` padded with `none`!
  -- Even simpler: `smallSets n L = (Icc 0 L).biUnion (univ.powersetCard ·)` and `∑_{j ≤ L} C(n, j) ≤ (n + 1)^L`!
  have heq : smallSets n L = (Finset.range (L + 1)).biUnion (fun j => (Finset.univ : Finset (Fin n)).powersetCard j) := by
    ext A; simp only [smallSets, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    exact ⟨fun h => ⟨A.card, by omega, rfl⟩, fun ⟨j, hj, hEq⟩ => by omega⟩
  rw [heq]
  calc ((Finset.range (L + 1)).biUnion (fun j => (Finset.univ : Finset (Fin n)).powersetCard j)).card
      ≤ ∑ j ∈ Finset.range (L + 1), ((Finset.univ : Finset (Fin n)).powersetCard j).card := Finset.card_biUnion_le
    _ = ∑ j ∈ Finset.range (L + 1), n.choose j := by
        refine Finset.sum_congr rfl fun j _ => by simp
    _ ≤ ∑ j ∈ Finset.range (L + 1), n ^ j :=
        Finset.sum_le_sum fun j _ => by
          calc n.choose j ≤ j.factorial * n.choose j := Nat.le_mul_of_pos_left _ (Nat.factorial_pos j)
            _ = n.descFactorial j := (Nat.descFactorial_eq_factorial_mul_choose n j).symm
            _ ≤ n ^ j := Nat.descFactorial_le_pow n j
    _ ≤ (n + 1) ^ L := by
        clear heq
        induction L with
        | zero => simp
        | succ m ih =>
            rw [Finset.sum_range_succ]
            have h1 : n ^ (m + 1) ≤ (n + 1) ^ m * n := by
              rw [pow_succ]; exact Nat.mul_le_mul_right n (Nat.pow_le_pow_left (Nat.le_succ n) m)
            have h2 : (n + 1) ^ (m + 1) = (n + 1) ^ m * n + (n + 1) ^ m := by ring
            linarith

/-- A family `ℱ` is `(L, p, ε)`-closed if every `|A| ≤ L` with `Pr[¬ evalFam ℱ (G ∪ K_A)] < ε`
already satisfies `evalFam ℱ (K_A)`. -/
def IsClosed {n : ℕ} (L : ℕ) (p ε : ℝ) (ℱ : Finset (Finset (Fin n))) : Prop :=
  ∀ A : Finset (Fin n), A.card ≤ L →
    bernProb (fun _ : UEdge n => p) (fun G => ¬ evalFam ℱ (G ∪ cliqueEdges A)) < ε →
    evalFam ℱ (cliqueEdges A)

/-- Existence of a `(L, p, ε)`-closure of `ℱ` with negative error bounded by `|smallSets n L| * ε`. -/
theorem exists_closure {n : ℕ} (L : ℕ) {p ε : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hε0 : 0 ≤ ε)
    (ℱ : Finset (Finset (Fin n))) (hF : ∀ A ∈ ℱ, A.card ≤ L) :
    ∃ ℱ' : Finset (Finset (Fin n)),
      ℱ ⊆ ℱ' ∧ (∀ A ∈ ℱ', A.card ≤ L) ∧ IsClosed L p ε ℱ' ∧
      bernProb (fun _ : UEdge n => p) (fun G => ¬ evalFam ℱ G ∧ evalFam ℱ' G) ≤
        ((smallSets n L).card : ℝ) * ε := by
  -- Strong induction on the number of uncovered small sets `m = |{A ∈ smallSets n L | ¬ evalFam ℱ (cliqueEdges A)}|`!
  have hw : ∀ _ : UEdge n, 0 ≤ p ∧ p ≤ 1 := fun _ => ⟨hp0, hp1⟩
  have hgen : ∀ (m : ℕ) (𝒢 : Finset (Finset (Fin n))),
      (∀ A ∈ 𝒢, A.card ≤ L) →
      ((smallSets n L).filter (fun A => ¬ evalFam 𝒢 (cliqueEdges A))).card ≤ m →
      ∃ 𝒢' : Finset (Finset (Fin n)),
        𝒢 ⊆ 𝒢' ∧ (∀ A ∈ 𝒢', A.card ≤ L) ∧ IsClosed L p ε 𝒢' ∧
        bernProb (fun _ : UEdge n => p) (fun G => ¬ evalFam 𝒢 G ∧ evalFam 𝒢' G) ≤ (m : ℝ) * ε := by
    intro m
    induction m with
    | zero =>
        intro 𝒢 hG hcard0
        have hall : ∀ A ∈ smallSets n L, evalFam 𝒢 (cliqueEdges A) := by
          intro A hA
          by_contra hno
          have hmem : A ∈ (smallSets n L).filter (fun A => ¬ evalFam 𝒢 (cliqueEdges A)) :=
            Finset.mem_filter.mpr ⟨hA, hno⟩
          have hpos := Finset.card_pos.mpr ⟨A, hmem⟩
          omega
        refine ⟨𝒢, le_refl _, hG, ?_, ?_⟩
        · intro A hAL _; exact hall A (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAL⟩)
        · have h0 : bernProb (fun _ : UEdge n => p) (fun G => ¬ evalFam 𝒢 G ∧ evalFam 𝒢 G) = 0 := by
            unfold bernProb
            have hemp : Finset.univ.filter (fun G : Finset (UEdge n) => ¬ evalFam 𝒢 G ∧ evalFam 𝒢 G) = ∅ := by
              ext G; simp
            rw [hemp, Finset.sum_empty]
          rw [h0]; simp
    | succ m ih =>
        intro 𝒢 hG hcard
        by_cases hcl : IsClosed L p ε 𝒢
        · refine ⟨𝒢, le_refl _, hG, hcl, ?_⟩
          have h0 : bernProb (fun _ : UEdge n => p) (fun G => ¬ evalFam 𝒢 G ∧ evalFam 𝒢 G) = 0 := by
            unfold bernProb
            have hemp : Finset.univ.filter (fun G : Finset (UEdge n) => ¬ evalFam 𝒢 G ∧ evalFam 𝒢 G) = ∅ := by
              ext G; simp
            rw [hemp, Finset.sum_empty]
          rw [h0]; exact mul_nonneg (Nat.cast_nonneg _) hε0
        · unfold IsClosed at hcl
          push Not at hcl
          rcases hcl with ⟨A, hAL, hprobA, hnoA⟩
          let 𝒢₁ := insert A 𝒢
          have hG1 : ∀ B ∈ 𝒢₁, B.card ≤ L := by
            intro B hB; rcases Finset.mem_insert.mp hB with rfl | hB'; exact hAL; exact hG B hB'
          have hsub_uncov : (smallSets n L).filter (fun B => ¬ evalFam 𝒢₁ (cliqueEdges B)) ⊂
              (smallSets n L).filter (fun B => ¬ evalFam 𝒢 (cliqueEdges B)) := by
            rw [Finset.ssubset_iff_of_subset]
            · refine ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAL⟩, hnoA⟩, ?_⟩
              simp only [Finset.mem_filter, not_and, not_not]
              intro _; exact ⟨A, Finset.mem_insert_self A 𝒢, le_refl _⟩
            · intro B hB
              simp only [Finset.mem_filter] at hB ⊢
              exact ⟨hB.1, fun h => hB.2 (evalFam_mono_fam (Finset.subset_insert A 𝒢) h)⟩
          have hcard1 : ((smallSets n L).filter (fun B => ¬ evalFam 𝒢₁ (cliqueEdges B))).card ≤ m := by
            have := Finset.card_lt_card hsub_uncov; omega
          obtain ⟨𝒢', hsub', hG', hcl', herr'⟩ := ih 𝒢₁ hG1 hcard1
          refine ⟨𝒢', (Finset.subset_insert A 𝒢).trans hsub', hG', hcl', ?_⟩
          have hstep : bernProb (fun _ : UEdge n => p) (fun G => ¬ evalFam 𝒢 G ∧ evalFam 𝒢₁ G) ≤ ε := by
            have hmono : bernProb (fun _ : UEdge n => p) (fun G => ¬ evalFam 𝒢 G ∧ evalFam 𝒢₁ G) ≤
                bernProb (fun _ : UEdge n => p) (fun G => ¬ evalFam 𝒢 (G ∪ cliqueEdges A)) := by
              refine bernProb_mono hw fun G ⟨hno, hyes⟩ => ?_
              rcases hyes with ⟨B, hB, hBsub⟩
              rcases Finset.mem_insert.mp hB with rfl | hB'
              · rw [Finset.union_eq_left.mpr hBsub]; exact hno
              · exact (hno ⟨B, hB', hBsub⟩).elim
            exact hmono.trans hprobA.le
          have hsplit : bernProb (fun _ : UEdge n => p) (fun G => ¬ evalFam 𝒢 G ∧ evalFam 𝒢' G) ≤
              bernProb (fun _ : UEdge n => p) (fun G => ¬ evalFam 𝒢 G ∧ evalFam 𝒢₁ G) +
              bernProb (fun _ : UEdge n => p) (fun G => ¬ evalFam 𝒢₁ G ∧ evalFam 𝒢' G) := by
            refine (bernProb_mono hw fun G ⟨hno, hyes⟩ => ?_).trans (bernProb_or_le hw _ _)
            by_cases h1 : evalFam 𝒢₁ G
            · exact Or.inl ⟨hno, h1⟩
            · exact Or.inr ⟨h1, hyes⟩
          calc bernProb (fun _ : UEdge n => p) (fun G => ¬ evalFam 𝒢 G ∧ evalFam 𝒢' G)
              ≤ ε + (m : ℝ) * ε := hsplit.trans (add_le_add hstep herr')
            _ = ((m + 1 : ℕ) : ℝ) * ε := by push_cast; ring
  exact hgen (smallSets n L).card ℱ hF (Finset.card_filter_le _ _)

/-- `ℓ`-clique-minterms of a family `ℱ`. -/
def mintms {n : ℕ} (ℓ : ℕ) (ℱ : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  Finset.univ.filter fun A =>
    A.card = ℓ ∧ evalFam ℱ (cliqueEdges A) ∧ ∀ a ∈ A, ¬ evalFam ℱ (cliqueEdges (A.erase a))

/-- No 1-element set is ever a clique-minterm (since `cliqueEdges {v} = ∅ = cliqueEdges ∅`). -/
theorem mintms_one_eq_empty {n : ℕ} (ℱ : Finset (Finset (Fin n))) : mintms 1 ℱ = ∅ := by
  ext A; simp only [mintms, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
  rintro ⟨h1, heval, hmin⟩
  rcases Finset.card_eq_one.mp h1 with ⟨v, rfl⟩
  have heq : cliqueEdges ({v} : Finset (Fin n)) = cliqueEdges (({v} : Finset (Fin n)).erase v) := by
    ext e; simp only [cliqueEdges, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Finset.erase_singleton, Finset.notMem_empty, and_false, iff_false, not_and]
    intro h1' h2'; exact (ne_of_lt e.2) (h1'.trans h2'.symm)
  exact hmin v (Finset.mem_singleton_self v) (heq ▸ heval)

/-- **Closed families have few `ℓ`-clique-minterms** (Cavalar–Kumar–Rossman Lemma 3.5). -/
theorem closed_mintms_card_le {n : ℕ} {L ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓL : ℓ ≤ L)
    {p ε : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hε0 : 0 < ε) (hε1 : ε < 1)
    {ℱ : Finset (Finset (Fin n))} (hcl : IsClosed L p ε ℱ) :
    ((mintms ℓ ℱ).card : ℝ) ≤ sPoly ℓ (2 * (-Real.log ε)) * p⁻¹ ^ (ℓ.choose 2) := by
  by_contra hgt
  push Not at hgt
  have hcard : ∀ A ∈ mintms ℓ ℱ, A.card = ℓ := fun A hA => (Finset.mem_filter.mp hA).2.1
  obtain ⟨𝒮', Y, hsub, hne, hYlt, hYsub, hprob⟩ :=
    exists_p_clique_sunflower hℓ1 hp0 hp1 hε0 hε1 (mintms ℓ ℱ) hcard hgt
  have hw : ∀ _ : UEdge n, 0 ≤ p ∧ p ≤ 1 := fun _ => ⟨hp0.le, hp1⟩
  have hprobY : bernProb (fun _ : UEdge n => p) (fun G => ¬ evalFam ℱ (G ∪ cliqueEdges Y)) < ε := by
    refine (bernProb_mono hw fun G hno => ?_).trans_lt hprob
    intro A hA hsubA
    have hA_eval : evalFam ℱ (cliqueEdges A) := (Finset.mem_filter.mp (hsub hA)).2.2.1
    have hKA : cliqueEdges A ⊆ G ∪ cliqueEdges Y := by
      intro e he
      by_cases heY : e ∈ cliqueEdges Y
      · exact Finset.mem_union_right G heY
      · exact Finset.mem_union_left _ (hsubA (Finset.mem_sdiff.mpr ⟨he, heY⟩))
    exact hno (evalFam_mono_graph ℱ hKA hA_eval)
  have hY_eval : evalFam ℱ (cliqueEdges Y) := hcl Y (by omega) hprobY
  rcases hne with ⟨A, hA⟩
  have hAmem := Finset.mem_filter.mp (hsub hA)
  have hYA : Y ⊆ A := hYsub A hA
  have hdiff_ne : (A \ Y).Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hYA, hAmem.2.1]; omega)
  rcases hdiff_ne with ⟨a, ha⟩
  rw [Finset.mem_sdiff] at ha
  have hYsub_er : Y ⊆ A.erase a := fun x hx =>
    Finset.mem_erase.mpr ⟨fun hxa => ha.2 (hxa ▸ hx), hYA hx⟩
  exact hAmem.2.2.2 a ha.1 (evalFam_mono_graph ℱ (cliqueEdges_mono hYsub_er) hY_eval)

/-- Trimming operator: keep all clique-minterms of size `≤ L_half`. -/
def trimFam {n : ℕ} (L_half : ℕ) (ℱ : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  (Finset.Icc 0 L_half).biUnion (fun ℓ => mintms ℓ ℱ)

theorem trimFam_card_le {n : ℕ} (L_half : ℕ) (ℱ : Finset (Finset (Fin n))) :
    ∀ A ∈ trimFam L_half ℱ, A.card ≤ L_half := by
  intro A hA
  rcases Finset.mem_biUnion.mp hA with ⟨ℓ, hℓ, hAm⟩
  rw [(Finset.mem_filter.mp hAm).2.1]
  exact (Finset.mem_Icc.mp hℓ).2

theorem trimFam_empty_or_two {n : ℕ} (L_half : ℕ) (ℱ : Finset (Finset (Fin n))) :
    ∀ A ∈ trimFam L_half ℱ, A = ∅ ∨ 2 ≤ A.card := by
  intro A hA
  rcases Finset.mem_biUnion.mp hA with ⟨ℓ, _, hAm⟩
  have hcard := (Finset.mem_filter.mp hAm).2.1
  by_cases h0 : ℓ = 0
  · left; exact Finset.card_eq_zero.mp (hcard.trans h0)
  · by_cases h1 : ℓ = 1
    · subst h1; rw [mintms_one_eq_empty] at hAm; simp at hAm
    · right; omega

theorem evalFam_trimFam_imp {n : ℕ} (L_half : ℕ) (ℱ : Finset (Finset (Fin n)))
    {G : Finset (UEdge n)} (h : evalFam (trimFam L_half ℱ) G) : evalFam ℱ G := by
  rcases h with ⟨A, hA, hAG⟩
  rcases Finset.mem_biUnion.mp hA with ⟨ℓ, _, hAm⟩
  exact evalFam_mono_graph ℱ hAG (Finset.mem_filter.mp hAm).2.2.1

/-- Every `A₀` with `evalFam ℱ (cliqueEdges A₀)` contains a clique-minterm `A ⊆ A₀` of `ℱ`. -/
theorem exists_mintm_subset {n : ℕ} (ℱ : Finset (Finset (Fin n))) :
    ∀ (A₀ : Finset (Fin n)), evalFam ℱ (cliqueEdges A₀) →
      ∃ A ⊆ A₀, A ∈ mintms A.card ℱ := by
  intro A₀
  induction hN : A₀.card using Nat.strong_induction_on generalizing A₀ with
  | h m ih =>
      intro heval
      by_cases hmin : ∀ a ∈ A₀, ¬ evalFam ℱ (cliqueEdges (A₀.erase a))
      · exact ⟨A₀, le_refl _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, heval, hmin⟩⟩
      · push Not at hmin
        rcases hmin with ⟨a, ha, heval'⟩
        have hlt : (A₀.erase a).card < m := by
          have hpos := Finset.card_pos.mpr ⟨a, ha⟩
          rw [Finset.card_erase_of_mem ha]; omega
        obtain ⟨A, hAsub, hAm⟩ := ih (A₀.erase a).card hlt (A₀.erase a) rfl heval'
        exact ⟨A, hAsub.trans (Finset.erase_subset a A₀), hAm⟩

/-- Join of two trimmed families for approximating an AND gate. -/
def joinFam {n : ℕ} (ℱ₁ ℱ₂ : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  (ℱ₁ ×ˢ ℱ₂).image (fun p => p.1 ∪ p.2)

theorem joinFam_card_le {n : ℕ} {L₁ L₂ : ℕ} {ℱ₁ ℱ₂ : Finset (Finset (Fin n))}
    (h1 : ∀ A ∈ ℱ₁, A.card ≤ L₁) (h2 : ∀ A ∈ ℱ₂, A.card ≤ L₂) :
    ∀ A ∈ joinFam ℱ₁ ℱ₂, A.card ≤ L₁ + L₂ := by
  intro A hA
  rcases Finset.mem_image.mp hA with ⟨⟨A₁, A₂⟩, hp, rfl⟩
  rw [Finset.mem_product] at hp
  exact (Finset.card_union_le A₁ A₂).trans (add_le_add (h1 A₁ hp.1) (h2 A₂ hp.2))

theorem evalFam_joinFam_imp {n : ℕ} (ℱ₁ ℱ₂ : Finset (Finset (Fin n))) {G : Finset (UEdge n)}
    (h : evalFam (joinFam ℱ₁ ℱ₂) G) : evalFam ℱ₁ G ∧ evalFam ℱ₂ G := by
  rcases h with ⟨A, hA, hAG⟩
  rcases Finset.mem_image.mp hA with ⟨⟨A₁, A₂⟩, hp, rfl⟩
  rw [Finset.mem_product] at hp
  exact ⟨⟨A₁, hp.1, (cliqueEdges_mono Finset.subset_union_left).trans hAG⟩,
         ⟨A₂, hp.2, (cliqueEdges_mono Finset.subset_union_right).trans hAG⟩⟩

theorem evalFam_joinFam_of_clique {n : ℕ} {ℱ₁ ℱ₂ : Finset (Finset (Fin n))}
    (h1 : ∀ A ∈ ℱ₁, A = ∅ ∨ 2 ≤ A.card) (h2 : ∀ A ∈ ℱ₂, A = ∅ ∨ 2 ≤ A.card)
    {B : Finset (Fin n)}
    (he1 : evalFam ℱ₁ (cliqueEdges B)) (he2 : evalFam ℱ₂ (cliqueEdges B)) :
    evalFam (joinFam ℱ₁ ℱ₂) (cliqueEdges B) := by
  rcases he1 with ⟨A₁, hA₁, hsub1⟩
  rcases he2 with ⟨A₂, hA₂, hsub2⟩
  have h1B : A₁ ⊆ B := (cliqueEdges_subset_cliqueEdges_iff (h1 A₁ hA₁)).mp hsub1
  have h2B : A₂ ⊆ B := (cliqueEdges_subset_cliqueEdges_iff (h2 A₂ hA₂)).mp hsub2
  exact ⟨A₁ ∪ A₂, Finset.mem_image.mpr ⟨(A₁, A₂), Finset.mem_product.mpr ⟨hA₁, hA₂⟩, rfl⟩,
    cliqueEdges_mono (Finset.union_subset h1B h2B)⟩

/-! ## 4. Positive test distribution `posProb` (uniform random `k`-clique `K_B`) -/

open Classical in
noncomputable def posProb (n k : ℕ) (P : Finset (Fin n) → Prop) : ℝ :=
  ((((Finset.univ : Finset (Fin n)).powersetCard k).filter P).card : ℝ) / (n.choose k : ℝ)

theorem posProb_nonneg (n k : ℕ) (P : Finset (Fin n) → Prop) :
    0 ≤ posProb n k P :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem posProb_mono {n k : ℕ} {P Q : Finset (Fin n) → Prop}
    (hPQ : ∀ B, B.card = k → P B → Q B) : posProb n k P ≤ posProb n k Q := by
  classical
  unfold posProb
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_le_card fun B hB => by
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hB ⊢
    exact ⟨hB.1, hPQ B hB.1 hB.2⟩

theorem posProb_or_le {n k : ℕ} (P Q : Finset (Fin n) → Prop) :
    posProb n k (fun B => P B ∨ Q B) ≤ posProb n k P + posProb n k Q := by
  classical
  unfold posProb
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have hsub : ((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun B => P B ∨ Q B) ⊆
      ((Finset.univ : Finset (Fin n)).powersetCard k).filter P ∪
      ((Finset.univ : Finset (Fin n)).powersetCard k).filter Q := by
    intro B hB; simp only [Finset.mem_filter, Finset.mem_union] at hB ⊢
    rcases hB.2 with h | h; exact Or.inl ⟨hB.1, h⟩; exact Or.inr ⟨hB.1, h⟩
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  convert (Nat.cast_le (α := ℝ)).mpr hcard using 1
  · congr 2; ext B; simp
  · push_cast; congr 1 <;> (congr 2; ext B; simp)

theorem posProb_exists_le {n k : ℕ} {α : Type*} [DecidableEq α] (I : Finset α) (P : α → Finset (Fin n) → Prop) :
    posProb n k (fun B => ∃ a ∈ I, P a B) ≤ ∑ a ∈ I, posProb n k (P a) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty, posProb]
      have hemp : ((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun B => ∃ a ∈ (∅ : Finset α), P a B) = ∅ := by
        ext B; simp
      rw [Finset.filter_congr_decidable, hemp]; simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      have hle : posProb n k (fun B => ∃ b ∈ insert a s, P b B) ≤
          posProb n k (fun B => P a B ∨ ∃ b ∈ s, P b B) :=
        posProb_mono fun B _ ⟨b, hb, hP⟩ => by
          rcases Finset.mem_insert.mp hb with rfl | hbs
          · exact Or.inl hP
          · exact Or.inr ⟨b, hbs, hP⟩
      exact hle.trans ((posProb_or_le _ _).trans (add_le_add le_rfl ih))

theorem posProb_true {n k : ℕ} (hkn : k ≤ n) :
    posProb n k (fun _ => True) = 1 := by
  classical
  unfold posProb
  have hpos : (0 : ℝ) < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hkn
  simp [Finset.card_powersetCard, hpos.ne']

theorem posProb_subset_le {n k : ℕ} (hkn : k ≤ n) (hn : 0 < n) (A : Finset (Fin n)) (hAk : A.card ≤ k) :
    posProb n k (fun B => A ⊆ B) ≤ ((k : ℝ) / (n : ℝ)) ^ A.card := by
  classical
  -- Bijection with `(univ \ A).powersetCard (k - A.card)` gives exact numerator `(n - A.card).choose (k - A.card)`.
  have hnum : (((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun B => A ⊆ B)).card =
      (n - A.card).choose (k - A.card) := by
    have hcard_sdiff : (Finset.univ \ A).card = n - A.card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    rw [← hcard_sdiff, ← Finset.card_powersetCard]
    refine Finset.card_bij (fun B _ => B \ A) ?_ ?_ ?_
    · intro B hB
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hB
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ B) (le_refl A), ?_⟩
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hB.2, hB.1]
    · intro B₁ hB₁ B₂ hB₂ hEq
      simp only [Finset.mem_filter] at hB₁ hB₂
      rw [← Finset.union_sdiff_of_subset hB₁.2, ← Finset.union_sdiff_of_subset hB₂.2, hEq]
    · intro C hC
      rw [Finset.mem_powersetCard] at hC
      have hdisj : Disjoint A C := by
        rw [Finset.disjoint_left]; intro x hxA hxC
        exact (Finset.mem_sdiff.mp (hC.1 hxC)).2 hxA
      refine ⟨A ∪ C, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
        refine ⟨?_, Finset.subset_union_left⟩
        rw [Finset.card_union_of_disjoint hdisj, hC.2]; omega
      · ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨hxA | hxC, hxnA⟩; exact (hxnA hxA).elim; exact hxC
        · intro hxC; exact ⟨Or.inr hxC, fun hxA => Finset.disjoint_left.mp hdisj hxA hxC⟩
  unfold posProb
  rw [Finset.filter_congr_decidable, hnum]
  -- Prove `((n - ℓ).choose (k - ℓ) : ℝ) / (n.choose k : ℝ) ≤ (k / n) ^ ℓ` by induction on `ℓ ≤ k`!
  have hgen : ∀ ℓ ≤ k, ((n - ℓ).choose (k - ℓ) : ℝ) / (n.choose k : ℝ) ≤ ((k : ℝ) / (n : ℝ)) ^ ℓ := by
    intro ℓ
    induction ℓ with
    | zero =>
        intro _
        have hpos : (0 : ℝ) < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hkn
        simp [hpos.ne']
    | succ ℓ ih =>
        intro hℓk
        have hstep : (n - ℓ) * (n - (ℓ + 1)).choose (k - (ℓ + 1)) =
            (k - ℓ) * (n - ℓ).choose (k - ℓ) := by
          have h1 : n - ℓ = (n - (ℓ + 1)) + 1 := by omega
          have h2 : k - ℓ = (k - (ℓ + 1)) + 1 := by omega
          set a := n - (ℓ + 1)
          set b := k - (ℓ + 1)
          rw [h1, h2]
          have hba : b ≤ a := by omega
          have hf1 := Nat.choose_mul_factorial_mul_factorial hba
          have hf2 := Nat.choose_mul_factorial_mul_factorial (Nat.succ_le_succ hba)
          have hsub_eq : a + 1 - (b + 1) = a - b := by omega
          rw [hsub_eq, Nat.factorial_succ a, Nat.factorial_succ b] at hf2
          have hpos_f : 0 < b.factorial * (a - b).factorial := Nat.mul_pos (Nat.factorial_pos b) (Nat.factorial_pos _)
          apply Nat.eq_of_mul_eq_mul_right hpos_f
          calc (a + 1) * a.choose b * (b.factorial * (a - b).factorial)
              = (a + 1) * (a.choose b * b.factorial * (a - b).factorial) := by ring
            _ = (a + 1) * a.factorial := by rw [hf1]
            _ = (a + 1).choose (b + 1) * ((b + 1) * b.factorial) * (a - b).factorial := hf2.symm
            _ = (b + 1) * (a + 1).choose (b + 1) * (b.factorial * (a - b).factorial) := by ring
        have hstepR : ((n - ℓ : ℕ) : ℝ) * ((n - (ℓ + 1)).choose (k - (ℓ + 1)) : ℝ) =
            ((k - ℓ : ℕ) : ℝ) * ((n - ℓ).choose (k - ℓ) : ℝ) := by exact_mod_cast hstep
        have hnl_pos : (0 : ℝ) < ((n - ℓ : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - ℓ by omega)
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
        have hfrac_le : ((k - ℓ : ℕ) : ℝ) / ((n - ℓ : ℕ) : ℝ) ≤ (k : ℝ) / (n : ℝ) := by
          rw [div_le_div_iff₀ hnl_pos hn_pos]
          have hcast1 : ((k - ℓ : ℕ) : ℝ) = (k : ℝ) - (ℓ : ℝ) := Nat.cast_sub (by omega)
          have hcast2 : ((n - ℓ : ℕ) : ℝ) = (n : ℝ) - (ℓ : ℝ) := Nat.cast_sub (by omega)
          rw [hcast1, hcast2]
          have hknR : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
          nlinarith
        have hch_eq : ((n - (ℓ + 1)).choose (k - (ℓ + 1)) : ℝ) / (n.choose k : ℝ) =
            (((k - ℓ : ℕ) : ℝ) / ((n - ℓ : ℕ) : ℝ)) * (((n - ℓ).choose (k - ℓ) : ℝ) / (n.choose k : ℝ)) := by
          have hch_pos : (0 : ℝ) < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hkn
          field_simp [hnl_pos.ne', hch_pos.ne']
          linarith [hstepR]
        rw [hch_eq, pow_succ']
        exact mul_le_mul hfrac_le (ih (by omega))
          (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
          (div_nonneg (Nat.cast_nonneg _) hn_pos.le)
  exact hgen A.card hAk

/-- Trimming positive error bound (Cavalar–Kumar–Rossman Lemma 3.8). -/
theorem trimFam_pos_err_le {n k L L_half : ℕ} (hkn : k ≤ n) (hn : 0 < n) (hLk : L ≤ k)
    {ℱ : Finset (Finset (Fin n))} (hF : ∀ A ∈ ℱ, A.card ≤ L) :
    posProb n k (fun B => evalFam ℱ (cliqueEdges B) ∧ ¬ evalFam (trimFam L_half ℱ) (cliqueEdges B)) ≤
      ∑ ℓ ∈ Finset.Icc (L_half + 1) L, ((mintms ℓ ℱ).card : ℝ) * ((k : ℝ) / (n : ℝ)) ^ ℓ := by
  let P1 : ℕ → Finset (Fin n) → Prop := fun ℓ B => ∃ A ∈ mintms ℓ ℱ, A ⊆ B
  have hle : posProb n k (fun B => evalFam ℱ (cliqueEdges B) ∧ ¬ evalFam (trimFam L_half ℱ) (cliqueEdges B)) ≤
      posProb n k (fun B => ∃ ℓ ∈ Finset.Icc (L_half + 1) L, P1 ℓ B) := by
    refine posProb_mono fun B _ ⟨heval, hnotrim⟩ => ?_
    rcases heval with ⟨A₀, hA₀, hsub0⟩
    -- If `|A₀| ≤ 1`, then `cliqueEdges A₀ = ∅ = cliqueEdges ∅`, so `∅ ∈ mintms 0 ℱ ⊆ trimFam`, contradiction!
    by_cases hA0_small : A₀.card ≤ 1
    · have hemp0 : cliqueEdges A₀ = ∅ := by
        ext e; simp only [cliqueEdges, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_and]
        intro h1 h2
        have h2card : 2 ≤ A₀.card := by
          have hpair : ({e.1.1, e.1.2} : Finset (Fin n)) ⊆ A₀ := by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
          calc 2 = ({e.1.1, e.1.2} : Finset (Fin n)).card := (Finset.card_pair (ne_of_lt e.2)).symm
            _ ≤ A₀.card := Finset.card_le_card hpair
        omega
      have heval_empty : evalFam ℱ (cliqueEdges (∅ : Finset (Fin n))) :=
        ⟨A₀, hA₀, by rw [hemp0]; exact Finset.empty_subset _⟩
      have hmem0 : (∅ : Finset (Fin n)) ∈ trimFam L_half ℱ := by
        refine Finset.mem_biUnion.mpr ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩, ?_⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, heval_empty, by simp⟩
      exact (hnotrim ⟨∅, hmem0, by simp [cliqueEdges]⟩).elim
    · have hA0B : A₀ ⊆ B := (cliqueEdges_subset_cliqueEdges_iff (Or.inr (by omega))).mp hsub0
      obtain ⟨A, hAA0, hAm⟩ := exists_mintm_subset ℱ A₀ ⟨A₀, hA₀, le_refl _⟩
      have hAL : A.card ≤ L := (Finset.card_le_card hAA0).trans (hF A₀ hA₀)
      have hAgt : L_half + 1 ≤ A.card := by
        by_contra hle'
        have hmemT : A ∈ trimFam L_half ℱ :=
          Finset.mem_biUnion.mpr ⟨A.card, Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩, hAm⟩
        exact hnotrim ⟨A, hmemT, cliqueEdges_mono (hAA0.trans hA0B)⟩
      exact ⟨A.card, Finset.mem_Icc.mpr ⟨hAgt, hAL⟩, A, hAm, hAA0.trans hA0B⟩
  calc posProb n k (fun B => evalFam ℱ (cliqueEdges B) ∧ ¬ evalFam (trimFam L_half ℱ) (cliqueEdges B))
      ≤ ∑ ℓ ∈ Finset.Icc (L_half + 1) L, posProb n k (P1 ℓ) :=
        hle.trans (posProb_exists_le (Finset.Icc (L_half + 1) L) P1)
    _ ≤ ∑ ℓ ∈ Finset.Icc (L_half + 1) L, ∑ A ∈ mintms ℓ ℱ, posProb n k (fun B => A ⊆ B) :=
        Finset.sum_le_sum fun ℓ _ => posProb_exists_le (mintms ℓ ℱ) (fun A B => A ⊆ B)
    _ ≤ ∑ ℓ ∈ Finset.Icc (L_half + 1) L, ∑ _A ∈ mintms ℓ ℱ, ((k : ℝ) / (n : ℝ)) ^ ℓ := by
        refine Finset.sum_le_sum fun ℓ hℓ => Finset.sum_le_sum fun A hA => ?_
        have hAc : A.card = ℓ := (Finset.mem_filter.mp hA).2.1
        rw [← hAc]
        exact posProb_subset_le hkn hn A (by rw [hAc]; exact (Finset.mem_Icc.mp hℓ).2.trans hLk)
    _ = ∑ ℓ ∈ Finset.Icc (L_half + 1) L, ((mintms ℓ ℱ).card : ℝ) * ((k : ℝ) / (n : ℝ)) ^ ℓ := by
        refine Finset.sum_congr rfl fun ℓ _ => by simp [Finset.sum_const]

/-- Positive acceptance probability of a non-constant trimmed family `trimFam L_half 𝒢` (`∅ ∉ trimFam L_half 𝒢`). -/
theorem trimFam_pos_prob_le {n k L_half : ℕ} (hkn : k ≤ n) (hn : 0 < n) (hLk : L_half ≤ k)
    {𝒢 : Finset (Finset (Fin n))} (hno0 : (∅ : Finset (Fin n)) ∉ trimFam L_half 𝒢) :
    posProb n k (fun B => evalFam (trimFam L_half 𝒢) (cliqueEdges B)) ≤
      ∑ ℓ ∈ Finset.Icc 2 L_half, ((mintms ℓ 𝒢).card : ℝ) * ((k : ℝ) / (n : ℝ)) ^ ℓ := by
  let P2 : ℕ → Finset (Fin n) → Prop := fun ℓ B => ∃ A ∈ mintms ℓ 𝒢, A ⊆ B
  have hle : posProb n k (fun B => evalFam (trimFam L_half 𝒢) (cliqueEdges B)) ≤
      posProb n k (fun B => ∃ ℓ ∈ Finset.Icc 2 L_half, P2 ℓ B) := by
    refine posProb_mono fun B _ ⟨A, hA, hsub⟩ => ?_
    have h2 : 2 ≤ A.card := by
      rcases trimFam_empty_or_two L_half 𝒢 A hA with rfl | h2
      · exact (hno0 hA).elim
      · exact h2
    have hAB : A ⊆ B := (cliqueEdges_subset_cliqueEdges_iff (Or.inr h2)).mp hsub
    rcases Finset.mem_biUnion.mp hA with ⟨ℓ, hℓ, hAm⟩
    have hcard : A.card = ℓ := (Finset.mem_filter.mp hAm).2.1
    exact ⟨ℓ, Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp hℓ).2⟩, A, hAm, hAB⟩
  calc posProb n k (fun B => evalFam (trimFam L_half 𝒢) (cliqueEdges B))
      ≤ ∑ ℓ ∈ Finset.Icc 2 L_half, posProb n k (P2 ℓ) :=
        hle.trans (posProb_exists_le (Finset.Icc 2 L_half) P2)
    _ ≤ ∑ ℓ ∈ Finset.Icc 2 L_half, ∑ A ∈ mintms ℓ 𝒢, posProb n k (fun B => A ⊆ B) :=
        Finset.sum_le_sum fun ℓ _ => posProb_exists_le (mintms ℓ 𝒢) (fun A B => A ⊆ B)
    _ ≤ ∑ ℓ ∈ Finset.Icc 2 L_half, ∑ _A ∈ mintms ℓ 𝒢, ((k : ℝ) / (n : ℝ)) ^ ℓ := by
        refine Finset.sum_le_sum fun ℓ hℓ => Finset.sum_le_sum fun A hA => ?_
        have hAc : A.card = ℓ := (Finset.mem_filter.mp hA).2.1
        rw [← hAc]
        exact posProb_subset_le hkn hn A (by rw [hAc]; exact (Finset.mem_Icc.mp hℓ).2.trans hLk)
    _ = ∑ ℓ ∈ Finset.Icc 2 L_half, ((mintms ℓ 𝒢).card : ℝ) * ((k : ℝ) / (n : ℝ)) ^ ℓ := by
        refine Finset.sum_congr rfl fun ℓ _ => by simp [Finset.sum_const]

/-- Elementary geometric series upper bound: for `0 ≤ r ≤ 1/2`, `∑_{ℓ=a}^{b} r^ℓ ≤ 2 * r^a`. -/
theorem geom_sum_Icc_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 2) (a b : ℕ) :
    ∑ ℓ ∈ Finset.Icc a b, r ^ ℓ ≤ 2 * r ^ a := by
  have h1 : (1 - r) * ∑ ℓ ∈ Finset.Icc a b, r ^ ℓ ≤ r ^ a := by
    by_cases hab : a ≤ b
    · have htel : ∀ d : ℕ, (1 - r) * ∑ j ∈ Finset.range (d + 1), r ^ (a + j) = r ^ a - r ^ (a + d + 1) := by
        intro d
        induction d with
        | zero => simp; ring
        | succ d ihd =>
            rw [Finset.sum_range_succ, mul_add, ihd]
            have : a + (d + 1) + 1 = a + d + 2 := by omega
            rw [this]; ring
      have hrew : ∑ ℓ ∈ Finset.Icc a b, r ^ ℓ = ∑ j ∈ Finset.range (b - a + 1), r ^ (a + j) := by
        refine Finset.sum_bij (fun ℓ _ => ℓ - a) ?_ ?_ ?_ ?_
        · intro ℓ hℓ; simp only [Finset.mem_Icc] at hℓ; simp only [Finset.mem_range]; omega
        · intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ h; simp only [Finset.mem_Icc] at hℓ₁ hℓ₂; omega
        · intro j hj; simp only [Finset.mem_range] at hj
          exact ⟨a + j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro ℓ hℓ; simp only [Finset.mem_Icc] at hℓ; congr 1; omega
      rw [hrew, htel (b - a)]
      linarith [pow_nonneg hr0 (a + (b - a) + 1)]
    · have hemp : Finset.Icc a b = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hemp]; simp; exact pow_nonneg hr0 a
  have hnn : 0 ≤ ∑ ℓ ∈ Finset.Icc a b, r ^ ℓ := Finset.sum_nonneg fun _ _ => pow_nonneg hr0 _
  nlinarith

end CKRCliqueLB
end Part3_CKRClosure


/-! ### Part4_CKRCliqueLB -/
section Part4_CKRCliqueLB


namespace CKRCliqueLB

open Finset BigOperators NaturalProofs RamseyLB

/-! ## 1. Symmetric undirected graph embedding into `RamseyLB.Graph n` -/

def symGraph {n : ℕ} (G : Finset (UEdge n)) : Graph n :=
  fun p =>
    if h1 : p.1 < p.2 then decide (⟨(p.1, p.2), h1⟩ ∈ G)
    else if h2 : p.2 < p.1 then decide (⟨(p.2, p.1), h2⟩ ∈ G)
    else false

theorem symGraph_diag {n : ℕ} (G : Finset (UEdge n)) (v : Fin n) :
    symGraph G (v, v) = false := by
  simp [symGraph]

theorem symGraph_ne_iff {n : ℕ} (G : Finset (UEdge n)) {u v : Fin n} (huv : u ≠ v) :
    symGraph G (u, v) = true ↔ cliqueEdges ({u, v} : Finset (Fin n)) ⊆ G := by
  rcases lt_or_gt_of_ne huv with hlt | hgt
  · simp only [symGraph, hlt, ↓reduceDIte, decide_eq_true_eq]
    constructor
    · intro he e he'
      simp only [cliqueEdges, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton] at he'
      rcases he'.1 with h1 | h1 <;> rcases he'.2 with h2 | h2
      · exfalso; have := e.2; rw [h1, h2] at this; exact lt_irrefl _ this
      · have : e = ⟨(u, v), hlt⟩ := Subtype.ext (Prod.ext h1 h2); rwa [this]
      · exfalso; have := e.2; rw [h1, h2] at this; exact lt_asymm this hlt
      · exfalso; have := e.2; rw [h1, h2] at this; exact lt_irrefl _ this
    · intro hsub
      exact hsub (by simp [cliqueEdges])
  · have hnlt : ¬ u < v := not_lt_of_gt hgt
    simp only [symGraph, hnlt, hgt, ↓reduceDIte, decide_eq_true_eq]
    constructor
    · intro he e he'
      simp only [cliqueEdges, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton] at he'
      rcases he'.1 with h1 | h1 <;> rcases he'.2 with h2 | h2
      · exfalso; have := e.2; rw [h1, h2] at this; exact lt_irrefl _ this
      · exfalso; have := e.2; rw [h1, h2] at this; exact lt_asymm this hgt
      · have : e = ⟨(v, u), hgt⟩ := Subtype.ext (Prod.ext h1 h2); rwa [this]
      · exfalso; have := e.2; rw [h1, h2] at this; exact lt_irrefl _ this
    · intro hsub
      exact hsub (by simp [cliqueEdges])

theorem cliqueFun_symGraph_iff {n k : ℕ} (G : Finset (UEdge n)) :
    CliqueFun k n (symGraph G) = true ↔
      ∃ S : Finset (Fin n), S.card = k ∧ cliqueEdges S ⊆ G := by
  unfold CliqueFun
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨S, hSc, hS⟩
    refine ⟨S, hSc, fun e he => ?_⟩
    simp only [cliqueEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
    have htrue := hS e.1.1 he.1 e.1.2 he.2 (ne_of_lt e.2)
    simpa [symGraph, e.2] using htrue
  · rintro ⟨S, hSc, hsub⟩
    refine ⟨S, hSc, fun i hi j hj hij => ?_⟩
    rw [symGraph_ne_iff G hij]
    refine (cliqueEdges_mono ?_).trans hsub
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption

/-! ## 2. Small `k` lower bound (`3 ≤ k < 10000`) via input-wire sensitivity -/

def wireInputs {α : Type} [DecidableEq α] : Wire α → Finset α
  | .input a => {a}
  | .const _ => ∅
  | .gate _ => ∅

def gateInputs {α : Type} [DecidableEq α] : Gate α → Finset α
  | .not w => wireInputs w
  | .and w₁ w₂ => wireInputs w₁ ∪ wireInputs w₂
  | .or w₁ w₂ => wireInputs w₁ ∪ wireInputs w₂

def gatesInputs {α : Type} [DecidableEq α] : List (Gate α) → Finset α
  | [] => ∅
  | g :: gs => gateInputs g ∪ gatesInputs gs

def usedPairs {α : Type} [DecidableEq α] (C : Circuit α) : Finset α :=
  wireInputs C.output ∪ gatesInputs C.gates

theorem card_wireInputs_le {α : Type} [DecidableEq α] (w : Wire α) :
    (wireInputs w).card ≤ 1 := by
  cases w <;> simp [wireInputs]

theorem card_gateInputs_le {α : Type} [DecidableEq α] (g : Gate α) :
    (gateInputs g).card ≤ 2 := by
  cases g with
  | not w => exact (card_wireInputs_le w).trans (by omega)
  | and w₁ w₂ => exact (Finset.card_union_le _ _).trans (by have := card_wireInputs_le w₁; have := card_wireInputs_le w₂; omega)
  | or w₁ w₂ => exact (Finset.card_union_le _ _).trans (by have := card_wireInputs_le w₁; have := card_wireInputs_le w₂; omega)

theorem card_usedPairs_le {α : Type} [DecidableEq α] (C : Circuit α) :
    (usedPairs C).card ≤ 2 * C.size + 1 := by
  have hgs : ∀ gs : List (Gate α), (gatesInputs gs).card ≤ 2 * gs.length := by
    intro gs; induction gs with
    | nil => simp [gatesInputs]
    | cons g gs ih =>
        simp only [gatesInputs, List.length_cons]
        exact (Finset.card_union_le _ _).trans (by have := card_gateInputs_le g; omega)
  unfold usedPairs Circuit.size
  exact (Finset.card_union_le _ _).trans (by have := card_wireInputs_le C.output; have := hgs C.gates; omega)

theorem wire_eval_eq_of_eq_on {α : Type} [DecidableEq α] {x y : α → Bool} {vals : List Bool}
    {S : Finset α} (hxy : ∀ a ∈ S, x a = y a) {w : Wire α} (hw : wireInputs w ⊆ S) :
    w.eval x vals = w.eval y vals := by
  cases w with
  | input a => exact hxy a (hw (by simp [wireInputs]))
  | const _ => rfl
  | gate _ => rfl

theorem evalGates_append_singleton {α : Type} (x : α → Bool) (gs : List (Gate α)) (g : Gate α) :
    evalGates x (gs ++ [g]) = evalGates x gs ++ [g.eval x (evalGates x gs)] := by
  simp [evalGates]

theorem evalGates_length {α : Type} (x : α → Bool) (gs : List (Gate α)) :
    (evalGates x gs).length = gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [evalGates]
  | append_singleton gs g ih => rw [evalGates_append_singleton, List.length_append, List.length_append, ih]; simp

theorem gatesInputs_append_singleton {α : Type} [DecidableEq α] (gs : List (Gate α)) (g : Gate α) :
    gatesInputs (gs ++ [g]) = gatesInputs gs ∪ gateInputs g := by
  induction gs with
  | nil => simp [gatesInputs]
  | cons g₀ gs ih => simp [gatesInputs, ih, Finset.union_assoc]

theorem circuit_eval_eq_of_eq_on {α : Type} [DecidableEq α] (C : Circuit α) {x y : α → Bool}
    (hxy : ∀ a ∈ usedPairs C, x a = y a) : C.eval x = C.eval y := by
  have hgs : ∀ gs : List (Gate α), gatesInputs gs ⊆ usedPairs C → evalGates x gs = evalGates y gs := by
    intro gs
    induction gs using List.reverseRecOn with
    | nil => intro _; rfl
    | append_singleton gs g ih =>
        intro hsub
        rw [gatesInputs_append_singleton] at hsub
        have hprev := ih (Finset.subset_union_left.trans hsub)
        rw [evalGates_append_singleton, evalGates_append_singleton, hprev]
        congr 1; congr 1
        have hgsub : gateInputs g ⊆ usedPairs C := Finset.subset_union_right.trans hsub
        cases g with
        | not w => simp only [Gate.eval]; rw [wire_eval_eq_of_eq_on hxy hgsub]
        | and w₁ w₂ =>
            simp only [Gate.eval]
            rw [wire_eval_eq_of_eq_on hxy (Finset.subset_union_left.trans hgsub),
                wire_eval_eq_of_eq_on hxy (Finset.subset_union_right.trans hgsub)]
        | or w₁ w₂ =>
            simp only [Gate.eval]
            rw [wire_eval_eq_of_eq_on hxy (Finset.subset_union_left.trans hgsub),
                wire_eval_eq_of_eq_on hxy (Finset.subset_union_right.trans hgsub)]
  unfold Circuit.eval
  rw [hgs C.gates Finset.subset_union_right]
  exact wire_eval_eq_of_eq_on hxy Finset.subset_union_left

theorem edge_sensitive_used {n k : ℕ} (hk3 : 3 ≤ k) (hkn : k ≤ n)
    (C : Circuit (Fin n × Fin n)) (hC : ∀ x : Graph n, C.eval x = CliqueFun k n x)
    (e : UEdge n) :
    (e.1.1, e.1.2) ∈ usedPairs C ∨ (e.1.2, e.1.1) ∈ usedPairs C := by
  by_contra hno
  push Not at hno
  -- Pick a k-subset S containing {e.1.1, e.1.2}
  let pair : Finset (Fin n) := {e.1.1, e.1.2}
  have hpair_card : pair.card = 2 := Finset.card_pair (ne_of_lt e.2)
  have hrest_card : (Finset.univ \ pair).card = n - 2 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hpair_card]
  obtain ⟨R, hRsub, hRcard⟩ := Finset.exists_subset_card_eq (show k - 2 ≤ (Finset.univ \ pair).card by omega)
  let S := pair ∪ R
  have hdisj : Disjoint pair R := disjoint_sdiff_self_right.mono_right hRsub
  have hScard : S.card = k := by rw [Finset.card_union_of_disjoint hdisj, hpair_card, hRcard]; omega
  let x₁ := symGraph (cliqueEdges S)
  let x₀ := symGraph ((cliqueEdges S).erase e)
  have heq_on : ∀ p ∈ usedPairs C, x₁ p = x₀ p := by
    intro p hp
    have hne1 : p ≠ (e.1.1, e.1.2) := fun h => hno.1 (h ▸ hp)
    have hne2 : p ≠ (e.1.2, e.1.1) := fun h => hno.2 (h ▸ hp)
    simp only [x₁, x₀, symGraph]
    split_ifs with h1 h2
    · congr 1
      have hne_e : (⟨(p.1, p.2), h1⟩ : UEdge n) ≠ e := fun h =>
        hne1 (Prod.ext (congrArg (fun z : UEdge n => z.1.1) h) (congrArg (fun z : UEdge n => z.1.2) h))
      simp [hne_e]
    · congr 1
      have hne_e : (⟨(p.2, p.1), h2⟩ : UEdge n) ≠ e := fun h =>
        hne2 (Prod.ext (congrArg (fun z : UEdge n => z.1.2) h) (congrArg (fun z : UEdge n => z.1.1) h))
      simp [hne_e]
    · rfl
  have heval_eq : C.eval x₁ = C.eval x₀ := circuit_eval_eq_of_eq_on C heq_on
  rw [hC x₁, hC x₀] at heval_eq
  have h1 : CliqueFun k n x₁ = true := (cliqueFun_symGraph_iff _).mpr ⟨S, hScard, le_refl _⟩
  have h0 : CliqueFun k n x₀ = false := by
    rw [Bool.eq_false_iff]; intro ht
    obtain ⟨T, hTcard, hTsub⟩ := (cliqueFun_symGraph_iff _).mp ht
    have hTS : T ⊆ S := (cliqueEdges_subset_cliqueEdges_iff (Or.inr (by omega))).mp
      (hTsub.trans (Finset.erase_subset _ _))
    have hTeq : T = S := Finset.eq_of_subset_of_card_le hTS (by omega)
    rw [hTeq] at hTsub
    have heS : e ∈ cliqueEdges S := by
      simp [cliqueEdges, S, pair]
    exact (Finset.mem_erase.mp (hTsub heS)).1 rfl
  rw [h1, h0] at heval_eq
  cases heval_eq

theorem small_k_lower_bound {k n : ℕ} (hk3 : 3 ≤ k) (hk_small : k < 10000)
    (hkn_rpow : (k : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 4))
    (C : Circuit (Fin n × Fin n)) (hC : ∀ x : Graph n, C.eval x = CliqueFun k n x) :
    (n : ℝ) ^ (((1 : ℝ) / 10000) * (k : ℝ)) ≤ (C.size : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    by_contra hle; push Not at hle
    have hn0 : n = 0 := by
      have : (n : ℝ) ≤ 0 := hle; exact Nat.eq_zero_of_le_zero (by exact_mod_cast this)
    subst hn0; simp at hkn_rpow; linarith
  have hk4_le_n : (k : ℝ) ^ 4 ≤ (n : ℝ) := by
    have h := pow_le_pow_left₀ hk_pos.le hkn_rpow 4
    have hr : ((n : ℝ) ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) = (n : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
    linarith
  have hn81 : 81 ≤ n := by
    have h3 : (3 : ℝ) ^ 4 ≤ (k : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hk3) 4
    have h81 : (81 : ℝ) ≤ (n : ℝ) := by linarith [show (3 : ℝ) ^ 4 = 81 by norm_num]
    exact_mod_cast h81
  have hkn : k ≤ n := by
    have hk1 : (k : ℝ) ≤ (k : ℝ) ^ 4 := by
      have hk1' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
      calc (k : ℝ) = (k : ℝ) * 1 ^ 3 := by ring
        _ ≤ (k : ℝ) * (k : ℝ) ^ 3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le_one hk1' 3) (by linarith)
        _ = (k : ℝ) ^ 4 := by ring
    exact_mod_cast (hk1.trans hk4_le_n)
  -- Injection from `UEdge n` into `usedPairs C`
  have hinj_card : Fintype.card (UEdge n) ≤ (usedPairs C).card := by
    let f : UEdge n → Fin n × Fin n := fun e =>
      if (e.1.1, e.1.2) ∈ usedPairs C then (e.1.1, e.1.2) else (e.1.2, e.1.1)
    have hmaps : ∀ e ∈ (Finset.univ : Finset (UEdge n)), f e ∈ usedPairs C := by
      intro e _; dsimp [f]; split_ifs with h
      · exact h
      · exact (edge_sensitive_used hk3 hkn C hC e).resolve_left h
    have hinj : Set.InjOn f (Finset.univ : Finset (UEdge n)) := by
      intro e₁ _ e₂ _ hEq
      have hpair : ({e₁.1.1, e₁.1.2} : Finset (Fin n)) = {e₂.1.1, e₂.1.2} := by
        have hp1 : ({(f e₁).1, (f e₁).2} : Finset (Fin n)) = {e₁.1.1, e₁.1.2} := by
          dsimp [f]; split_ifs; rfl; exact Finset.pair_comm _ _
        have hp2 : ({(f e₂).1, (f e₂).2} : Finset (Fin n)) = {e₂.1.1, e₂.1.2} := by
          dsimp [f]; split_ifs; rfl; exact Finset.pair_comm _ _
        rw [← hp1, hEq, hp2]
      have hm1 : e₁.1.1 ∈ ({e₂.1.1, e₂.1.2} : Finset (Fin n)) := hpair ▸ Finset.mem_insert_self ..
      have hm2 : e₁.1.2 ∈ ({e₂.1.1, e₂.1.2} : Finset (Fin n)) := hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
      have hlt1 := e₁.2; have hlt2 := e₂.2
      rcases hm1 with h1 | h1 <;> rcases hm2 with h2 | h2
      · exfalso; rw [h1, h2] at hlt1; exact lt_irrefl _ hlt1
      · exact Subtype.ext (Prod.ext h1 h2)
      · exfalso; rw [h1, h2] at hlt1; exact lt_asymm hlt1 hlt2
      · exfalso; rw [h1, h2] at hlt1; exact lt_irrefl _ hlt1
    calc Fintype.card (UEdge n) = (Finset.univ : Finset (UEdge n)).card := (Finset.card_univ).symm
      _ = ((Finset.univ : Finset (UEdge n)).image f).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (usedPairs C).card := Finset.card_le_card (Finset.image_subset_iff.mpr hmaps)
  have hedge_card : Fintype.card (UEdge n) = n.choose 2 := by
    have heq : (Finset.univ : Finset (UEdge n)) = cliqueEdges (Finset.univ : Finset (Fin n)) := by
      ext e; simp [cliqueEdges]
    rw [← Finset.card_univ, heq, card_cliqueEdges, Finset.card_univ, Fintype.card_fin]
  have hbound : n.choose 2 ≤ 2 * C.size + 1 := (hedge_card ▸ hinj_card).trans (card_usedPairs_le C)
  have hch_ge : 40 * n ≤ n.choose 2 := by
    rw [Nat.choose_two_right]
    have : 80 * n ≤ n * (n - 1) := by
      have h80 : 80 ≤ n - 1 := by omega
      rw [mul_comm 80 n]
      exact Nat.mul_le_mul_left n h80
    omega
  have hC_ge_n : n ≤ C.size := by omega
  have hexp_le : ((1 : ℝ) / 10000) * (k : ℝ) ≤ 1 := by
    have hkR : (k : ℝ) ≤ 10000 := by exact_mod_cast (show k ≤ 10000 by omega)
    linarith
  calc (n : ℝ) ^ (((1 : ℝ) / 10000) * (k : ℝ))
      ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega)) hexp_le
    _ = (n : ℝ) := Real.rpow_one _
    _ ≤ (C.size : ℝ) := by exact_mod_cast hC_ge_n

/-! ## 3. Large `k` parameter bounds (`k ≥ 10000`, `k ≤ n^(1/4)`) -/

theorem log_le_rpow_sixth {n : ℕ} (hn : (10000 : ℝ) ^ 4 ≤ (n : ℝ)) :
    Real.log (n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 6) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith [show (0 : ℝ) < (10000 : ℝ) ^ 4 by positivity]
  set y := (n : ℝ) ^ ((1 : ℝ) / 12)
  have hy_pos : 0 < y := Real.rpow_pos_of_pos hn_pos _
  have hy12 : 12 ≤ y := by
    have h12 : (12 : ℝ) ^ (12 : ℕ) ≤ (10000 : ℝ) ^ 4 := by norm_num
    have hpow : (12 : ℝ) ^ (12 : ℕ) ≤ y ^ (12 : ℕ) := by
      have hy12_eq : y ^ (12 : ℕ) = (n : ℝ) := by
        dsimp [y]; rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
      linarith
    by_contra hlt; push Not at hlt
    have := pow_lt_pow_left₀ hlt hy_pos.le (by norm_num : 12 ≠ 0)
    linarith
  have hlogy : Real.log (n : ℝ) = 12 * Real.log y := by
    dsimp [y]; rw [Real.log_rpow hn_pos]; ring
  have hle_y : Real.log y ≤ y := (Real.log_le_sub_one_of_pos hy_pos).trans (by linarith)
  have hy2 : y * y = (n : ℝ) ^ ((1 : ℝ) / 6) := by
    dsimp [y]; rw [← Real.rpow_add hn_pos]; norm_num
  nlinarith

theorem clique_gnp_prob_le {n k : ℕ} (hk3 : 3 ≤ k) (_hkn : k ≤ n) (hn2 : 2 ≤ n)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hp_eq : p = (n : ℝ) ^ (-(2 : ℝ) / ((k : ℝ) - 1))) :
    bernProb (fun _ : UEdge n => p)
      (fun G => ∃ S : Finset (Fin n), S.card = k ∧ cliqueEdges S ⊆ G) ≤ 1 / 6 := by
  have hw : ∀ _ : UEdge n, 0 ≤ p ∧ p ≤ 1 := fun _ => ⟨hp0.le, hp1⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hrew : bernProb (fun _ : UEdge n => p)
        (fun G => ∃ S : Finset (Fin n), S.card = k ∧ cliqueEdges S ⊆ G) ≤
      bernProb (fun _ : UEdge n => p)
        (fun G => ∃ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, cliqueEdges S ⊆ G) :=
    bernProb_mono hw fun G ⟨S, hSc, hsub⟩ =>
      ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hSc⟩, hsub⟩
  have hppow : p ^ (k.choose 2) = (n : ℝ) ^ (-(k : ℝ)) := by
    rw [hp_eq, ← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
    congr 1
    have hch : (k.choose 2 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
      have h2 : 2 * k.choose 2 = k * (k - 1) := by
        rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd
      have h2R : 2 * (k.choose 2 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
        have hsub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_one]
        rw [← hsub]; exact_mod_cast h2
      linarith
    have hk1_ne : ((k : ℝ) - 1) ≠ 0 := by
      have hk3R : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
      linarith
    rw [hch]; field_simp [hk1_ne]
  have hch_le : (n.choose k : ℝ) * (k.factorial : ℝ) ≤ (n : ℝ) ^ k := by
    have hnat : n.choose k * k.factorial ≤ n ^ k := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]; exact Nat.descFactorial_le_pow n k
    exact_mod_cast hnat
  have hfac6 : (6 : ℝ) ≤ (k.factorial : ℝ) := by
    have hnat : 6 ≤ k.factorial :=
      le_trans (by decide : 6 ≤ Nat.factorial 3) (Nat.factorial_le hk3)
    exact_mod_cast hnat
  calc bernProb (fun _ : UEdge n => p)
        (fun G => ∃ S : Finset (Fin n), S.card = k ∧ cliqueEdges S ⊆ G)
      ≤ ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          bernProb (fun _ : UEdge n => p) (fun G => cliqueEdges S ⊆ G) :=
        hrew.trans (bernProb_exists_le hw _ _)
    _ = ∑ _S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, p ^ (k.choose 2) := by
        refine Finset.sum_congr rfl fun S hS => ?_
        rw [bernProb_subset, Finset.prod_const, card_cliqueEdges, (Finset.mem_powersetCard.mp hS).2]
    _ = (n.choose k : ℝ) * (n : ℝ) ^ (-(k : ℝ)) := by
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hppow]
    _ ≤ 1 / (k.factorial : ℝ) := by
        have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by linarith
        rw [le_div_iff₀ hfac_pos]
        have hnk : (n : ℝ) ^ (-(k : ℝ)) * (n : ℝ) ^ k = 1 := by
          rw [← Real.rpow_natCast, ← Real.rpow_add hn_pos]; simp
        calc (n.choose k : ℝ) * (n : ℝ) ^ (-(k : ℝ)) * (k.factorial : ℝ)
            = ((n.choose k : ℝ) * (k.factorial : ℝ)) * (n : ℝ) ^ (-(k : ℝ)) := by ring
          _ ≤ (n : ℝ) ^ k * (n : ℝ) ^ (-(k : ℝ)) :=
              mul_le_mul_of_nonneg_right hch_le (Real.rpow_nonneg hn_pos.le _)
          _ = 1 := by linarith
    _ ≤ 1 / 6 := one_div_le_one_div_of_le (by norm_num) hfac6

theorem term_bound_large_k {k n ℓ : ℕ} (hk : 10000 ≤ k) (hkn_rpow : (k : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 4))
    (hℓ2 : 2 ≤ ℓ) (hℓL : ℓ ≤ k / 24)
    {p ε : ℝ} (hp_eq : p = (n : ℝ) ^ (-(2 : ℝ) / ((k : ℝ) - 1)))
    (hε_eq : ε = (n : ℝ) ^ (-(k : ℝ))) :
    sPoly ℓ (2 * (-Real.log ε)) * p⁻¹ ^ (ℓ.choose 2) * ((k : ℝ) / (n : ℝ)) ^ ℓ ≤
      ((n : ℝ) ^ (-(1 : ℝ) / 24)) ^ ℓ := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    by_contra hle; push Not at hle
    have hn0 : n = 0 := Nat.eq_zero_of_le_zero (by exact_mod_cast (show (n : ℝ) ≤ 0 by linarith))
    subst hn0; simp at hkn_rpow; linarith
  have hk4_le_n : (k : ℝ) ^ 4 ≤ (n : ℝ) := by
    have h := pow_le_pow_left₀ hk_pos.le hkn_rpow 4
    have hr : ((n : ℝ) ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) = (n : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
    linarith
  have hn10k4 : (10000 : ℝ) ^ 4 ≤ (n : ℝ) := by
    have : (10000 : ℝ) ^ 4 ≤ (k : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hk) 4
    linarith
  have hlogn_ge1 : 1 ≤ Real.log (n : ℝ) := by
    have he : Real.exp 1 ≤ (n : ℝ) := by linarith [Real.exp_one_lt_d9]
    have := Real.log_le_log (Real.exp_pos 1) he
    simpa using this
  have hlogε : -Real.log ε = (k : ℝ) * Real.log (n : ℝ) := by
    rw [hε_eq, Real.log_rpow hn_pos]; ring
  set t := 2 * (-Real.log ε)
  have ht_pos : 0 < t := by dsimp [t]; rw [hlogε]; positivity
  have ht1_le : t + 1 ≤ 3 * (k : ℝ) * Real.log (n : ℝ) := by
    dsimp [t]; rw [hlogε]
    have : (1 : ℝ) ≤ (k : ℝ) * Real.log (n : ℝ) := by nlinarith [show (1 : ℝ) ≤ (k : ℝ) by exact_mod_cast (show 1 ≤ k by omega)]
    linarith
  have hfac_le : (ℓ.factorial : ℝ) ≤ (ℓ : ℝ) ^ ℓ := by exact_mod_cast Nat.factorial_le_pow ℓ
  have hsPoly : sPoly ℓ t ≤ ((ℓ : ℝ) * (3 * (k : ℝ) * Real.log (n : ℝ))) ^ ℓ := by
    calc sPoly ℓ t ≤ (ℓ.factorial : ℝ) * (t + 1) ^ ℓ := sPoly_le ℓ ht_pos
      _ ≤ (ℓ : ℝ) ^ ℓ * (3 * (k : ℝ) * Real.log (n : ℝ)) ^ ℓ :=
          mul_le_mul hfac_le (pow_le_pow_left₀ (by linarith) ht1_le ℓ) (pow_nonneg (by linarith) ℓ) (pow_nonneg (Nat.cast_nonneg _) ℓ)
      _ = ((ℓ : ℝ) * (3 * (k : ℝ) * Real.log (n : ℝ))) ^ ℓ := (mul_pow _ _ ℓ).symm
  -- Bound `ℓ * (3 * k * log n) * k ≤ k^3 * log n ≤ n^(3/4) * n^(1/6) = n^(11/12)`!
  have hbase_le : (ℓ : ℝ) * (3 * (k : ℝ) * Real.log (n : ℝ)) * (k : ℝ) ≤ (n : ℝ) ^ ((11 : ℝ) / 12) := by
    have h3ℓ : (ℓ : ℝ) * 3 ≤ (k : ℝ) := by
      have : 3 * ℓ ≤ k := by omega
      have hR : (3 : ℝ) * (ℓ : ℝ) ≤ (k : ℝ) := by exact_mod_cast this
      linarith
    have hk3_le : (k : ℝ) ^ 3 ≤ (n : ℝ) ^ ((3 : ℝ) / 4) := by
      have h := pow_le_pow_left₀ hk_pos.le hkn_rpow 3
      have hr : ((n : ℝ) ^ ((1 : ℝ) / 4)) ^ (3 : ℕ) = (n : ℝ) ^ ((3 : ℝ) / 4) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
      linarith
    have hlog_le : Real.log (n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 6) := log_le_rpow_sixth hn10k4
    have hrpow_mul : (n : ℝ) ^ ((3 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 6) = (n : ℝ) ^ ((11 : ℝ) / 12) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    have hstep1 : (ℓ : ℝ) * (3 * (k : ℝ) * Real.log (n : ℝ)) * (k : ℝ) ≤ (k : ℝ) ^ 3 * Real.log (n : ℝ) := by
      have hkl : 0 ≤ (k : ℝ) * Real.log (n : ℝ) * (k : ℝ) := by positivity
      have := mul_le_mul_of_nonneg_right h3ℓ hkl
      linarith [show (k : ℝ) * ((k : ℝ) * Real.log (n : ℝ) * (k : ℝ)) = (k : ℝ) ^ 3 * Real.log (n : ℝ) by ring,
                show ((ℓ : ℝ) * 3) * ((k : ℝ) * Real.log (n : ℝ) * (k : ℝ)) = (ℓ : ℝ) * (3 * (k : ℝ) * Real.log (n : ℝ)) * (k : ℝ) by ring]
    have hstep2 : (k : ℝ) ^ 3 * Real.log (n : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 6) :=
      mul_le_mul hk3_le hlog_le (by linarith) (Real.rpow_nonneg hn_pos.le _)
    linarith
  -- Bound `p⁻¹ ^ (ℓ.choose 2) ≤ (n ^ (1/24)) ^ ℓ`!
  have hp_inv_le : p⁻¹ ^ (ℓ.choose 2) ≤ ((n : ℝ) ^ ((1 : ℝ) / 24)) ^ ℓ := by
    rw [hp_eq, ← Real.rpow_neg hn_pos.le, ← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le,
        ← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
    apply Real.rpow_le_rpow_of_exponent_le (by linarith)
    have hch : (ℓ.choose 2 : ℝ) = (ℓ : ℝ) * ((ℓ : ℝ) - 1) / 2 := by
      have h2 : 2 * ℓ.choose 2 = ℓ * (ℓ - 1) := by
        rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self ℓ).two_dvd
      have h2R : 2 * (ℓ.choose 2 : ℝ) = (ℓ : ℝ) * ((ℓ : ℝ) - 1) := by
        have hsub : ((ℓ - 1 : ℕ) : ℝ) = (ℓ : ℝ) - 1 := by rw [Nat.cast_sub (show 1 ≤ ℓ by omega), Nat.cast_one]
        rw [← hsub]; exact_mod_cast h2
      linarith
    have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
      have hkR : (10000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have h24 : 24 * ((ℓ : ℝ) - 1) ≤ (k : ℝ) - 1 := by
      have hnat : 24 * ℓ ≤ k := by omega
      have hR : 24 * (ℓ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hnat
      linarith
    rw [hch]
    have hsimp : -(-(2 : ℝ) / ((k : ℝ) - 1)) * ((ℓ : ℝ) * ((ℓ : ℝ) - 1) / 2) =
        (ℓ : ℝ) * (((ℓ : ℝ) - 1) / ((k : ℝ) - 1)) := by
      field_simp [hk1_pos.ne']
    rw [hsimp]
    have hfrac : ((ℓ : ℝ) - 1) / ((k : ℝ) - 1) ≤ (1 : ℝ) / 24 := by
      rw [div_le_div_iff₀ hk1_pos (by norm_num)]; linarith
    have hmul := mul_le_mul_of_nonneg_left hfrac (Nat.cast_nonneg ℓ)
    linarith
  -- Combine all 3 factors: `((11/12) + (1/24) - 1) = -1/24`!
  have hcombine : ((n : ℝ) ^ ((11 : ℝ) / 12) / (n : ℝ)) * (n : ℝ) ^ ((1 : ℝ) / 24) = (n : ℝ) ^ (-(1 : ℝ) / 24) := by
    have h1 : (n : ℝ) ^ ((11 : ℝ) / 12) / (n : ℝ) = (n : ℝ) ^ (-(1 : ℝ) / 12) := by
      conv_lhs => arg 2; rw [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_sub hn_pos]; norm_num
    rw [h1, ← Real.rpow_add hn_pos]; norm_num
  have hp_pos : 0 < p := by rw [hp_eq]; exact Real.rpow_pos_of_pos hn_pos _
  calc sPoly ℓ t * p⁻¹ ^ (ℓ.choose 2) * ((k : ℝ) / (n : ℝ)) ^ ℓ
      ≤ ((ℓ : ℝ) * (3 * (k : ℝ) * Real.log (n : ℝ))) ^ ℓ * ((n : ℝ) ^ ((1 : ℝ) / 24)) ^ ℓ * ((k : ℝ) / (n : ℝ)) ^ ℓ := by
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg (div_nonneg hk_pos.le hn_pos.le) ℓ)
        exact mul_le_mul hsPoly hp_inv_le (pow_nonneg (inv_nonneg.mpr hp_pos.le) _) (pow_nonneg (by positivity) ℓ)
    _ = (((ℓ : ℝ) * (3 * (k : ℝ) * Real.log (n : ℝ)) * (k : ℝ) / (n : ℝ)) * (n : ℝ) ^ ((1 : ℝ) / 24)) ^ ℓ := by
        rw [← mul_pow, ← mul_pow]; congr 1; ring
    _ ≤ (((n : ℝ) ^ ((11 : ℝ) / 12) / (n : ℝ)) * (n : ℝ) ^ ((1 : ℝ) / 24)) ^ ℓ := by
        apply pow_le_pow_left₀ (by positivity) _ ℓ
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hn_pos.le _)
        exact div_le_div_of_nonneg_right hbase_le hn_pos.le
    _ = ((n : ℝ) ^ (-(1 : ℝ) / 24)) ^ ℓ := by rw [hcombine]

/-! ## 4. Monotone circuit approximation and main theorem -/

structure TrimmedApprox (n L L_half : ℕ) (p ε : ℝ) where
  base : Finset (Finset (Fin n))
  hclosed : IsClosed L p ε base

def TrimmedApprox.fam {n L L_half : ℕ} {p ε : ℝ} (a : TrimmedApprox n L L_half p ε) :
    Finset (Finset (Fin n)) :=
  trimFam L_half a.base

def wireApprox {n L L_half : ℕ} {p ε : ℝ} (approx : List (TrimmedApprox n L L_half p ε)) :
    Wire (Fin n × Fin n) → Finset (Finset (Fin n))
  | .const false => ∅
  | .const true => {∅}
  | .input a => if a.1 = a.2 then ∅ else {{a.1, a.2}}
  | .gate i => match approx[i]? with | some e => e.fam | none => ∅

theorem wireApprox_card_le {n L L_half : ℕ} {p ε : ℝ} (hLh2 : 2 ≤ L_half)
    (approx : List (TrimmedApprox n L L_half p ε)) (w : Wire (Fin n × Fin n)) :
    ∀ A ∈ wireApprox approx w, A.card ≤ L_half := by
  cases w with
  | const b =>
      cases b <;> intro A hA <;> simp [wireApprox] at hA
      subst hA; simp
  | input a =>
      intro A hA; dsimp [wireApprox] at hA; split_ifs at hA
      · simp at hA
      · simp only [Finset.mem_singleton] at hA; subst hA
        exact (Finset.card_le_two).trans hLh2
  | gate i =>
      dsimp [wireApprox]; cases h : approx[i]? with
      | none => intro A hA; simp at hA
      | some e => exact trimFam_card_le L_half e.base

theorem wireApprox_empty_or_two {n L L_half : ℕ} {p ε : ℝ}
    (approx : List (TrimmedApprox n L L_half p ε)) (w : Wire (Fin n × Fin n)) :
    ∀ A ∈ wireApprox approx w, A = ∅ ∨ 2 ≤ A.card := by
  cases w with
  | const b =>
      cases b <;> intro A hA <;> simp [wireApprox] at hA
      left; exact hA
  | input a =>
      intro A hA; dsimp [wireApprox] at hA; split_ifs at hA with heq
      · simp at hA
      · simp only [Finset.mem_singleton] at hA; subst hA
        right; rw [Finset.card_pair heq]
  | gate i =>
      dsimp [wireApprox]; cases h : approx[i]? with
      | none => intro A hA; simp at hA
      | some e => exact trimFam_empty_or_two L_half e.base

/-- Inductive approximation of a monotone gate list `gs` on both `G_{n,p}` (negative) and `K_B` (positive). -/
theorem approx_mono_gates {n k : ℕ} (hk : 10000 ≤ k) (hkn_rpow : (k : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 4))
    (hkn : k ≤ n) (hn : 0 < n)
    {p ε : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hp_eq : p = (n : ℝ) ^ (-(2 : ℝ) / ((k : ℝ) - 1)))
    (hε_eq : ε = (n : ℝ) ^ (-(k : ℝ)))
    (hr_le : (n : ℝ) ^ (-(1 : ℝ) / 24) ≤ 1 / 2)
    (gs : List (Gate (Fin n × Fin n))) (hmono : ∀ g ∈ gs, IsMonoGate g) :
    let L := k / 24
    let L_half := L / 2
    ∃ (approx : List (TrimmedApprox n L L_half p ε))
      (negBad : Finset (UEdge n) → Prop) (_ : DecidablePred negBad)
      (posBad : Finset (Fin n) → Prop),
      approx.length = gs.length ∧
      bernProb (fun _ : UEdge n => p) negBad ≤ (gs.length : ℝ) * (((smallSets n L).card : ℝ) * ε) ∧
      posProb n k posBad ≤ (gs.length : ℝ) * (2 * ((n : ℝ) ^ (-(1 : ℝ) / 24)) ^ (L_half + 1)) ∧
      (∀ G : Finset (UEdge n), ¬ negBad G → ∀ i, (hi : i < gs.length) → (hi' : i < approx.length) →
        evalFam (approx[i]'hi').fam G → (evalGates (symGraph G) gs).getD i false = true) ∧
      (∀ B : Finset (Fin n), B.card = k → ¬ posBad B → ∀ i, (hi : i < gs.length) → (hi' : i < approx.length) →
        (evalGates (symGraph (cliqueEdges B)) gs).getD i false = true →
        evalFam (approx[i]'hi').fam (cliqueEdges B)) := by
  intro L L_half
  have hLh2 : 2 ≤ L_half := by dsimp [L_half, L]; omega
  have h2Lh : L_half + L_half ≤ L := by dsimp [L_half, L]; omega
  have hLk : L ≤ k := by dsimp [L]; omega
  have hw : ∀ _ : UEdge n, 0 ≤ p ∧ p ≤ 1 := fun _ => ⟨hp0.le, hp1⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  induction gs using List.reverseRecOn with
  | nil =>
      refine ⟨[], fun _ => False, inferInstance, fun _ => False, rfl, ?_, ?_, ?_, ?_⟩
      · simp [bernProb]
      · simp [posProb]
      · intro G _ i hi _; simp at hi
      · intro B _ _ i hi _; simp at hi
  | append_singleton gs g ih =>
      have hmono_gs : ∀ g' ∈ gs, IsMonoGate g' := fun g' hg' => hmono g' (List.mem_append_left _ hg')
      have hmono_g : IsMonoGate g := hmono g (List.mem_append_right _ (List.mem_singleton_self g))
      obtain ⟨approx, negBad, instN, posBad, hlen, hnegB, hposB, hnegSound, hposSound⟩ := ih hmono_gs
      -- Wire soundness helpers on `approx`
      have hwireNeg : ∀ G, ¬ negBad G → ∀ w : Wire (Fin n × Fin n),
          evalFam (wireApprox approx w) G → w.eval (symGraph G) (evalGates (symGraph G) gs) = true := by
        intro G hok w hw_eval
        cases w with
        | const b =>
            cases b
            · rcases hw_eval with ⟨A, hA, _⟩; simp [wireApprox] at hA
            · rfl
        | input a =>
            dsimp [wireApprox] at hw_eval; split_ifs at hw_eval with heq
            · rcases hw_eval with ⟨A, hA, _⟩; simp at hA
            · rcases hw_eval with ⟨A, hA, hsub⟩
              simp only [Finset.mem_singleton] at hA; subst hA
              exact (symGraph_ne_iff G heq).mpr hsub
        | gate i =>
            dsimp [wireApprox] at hw_eval
            by_cases hi : i < gs.length
            · have hi' : i < approx.length := hlen.symm ▸ hi
              rw [List.getElem?_eq_getElem hi'] at hw_eval
              exact hnegSound G hok i hi hi' hw_eval
            · have hi' : approx.length ≤ i := by omega
              rw [List.getElem?_eq_none hi'] at hw_eval
              rcases hw_eval with ⟨A, hA, _⟩; simp at hA
      have hwirePos : ∀ B, B.card = k → ¬ posBad B → ∀ w : Wire (Fin n × Fin n),
          w.eval (symGraph (cliqueEdges B)) (evalGates (symGraph (cliqueEdges B)) gs) = true →
          evalFam (wireApprox approx w) (cliqueEdges B) := by
        intro B hBk hok w hw_true
        cases w with
        | const b =>
            cases b
            · simp [Wire.eval] at hw_true
            · exact ⟨∅, Finset.mem_singleton_self _, by simp [cliqueEdges]⟩
        | input a =>
            dsimp [Wire.eval] at hw_true
            by_cases heq : a.1 = a.2
            · rcases a with ⟨u, v⟩; dsimp at heq; subst heq; rw [symGraph_diag] at hw_true; cases hw_true
            · dsimp [wireApprox]; rw [if_neg heq]
              exact ⟨{a.1, a.2}, Finset.mem_singleton_self _, (symGraph_ne_iff _ heq).mp hw_true⟩
        | gate i =>
            dsimp [Wire.eval] at hw_true
            by_cases hi : i < gs.length
            · have hi' : i < approx.length := hlen.symm ▸ hi
              dsimp [wireApprox]; rw [List.getElem?_eq_getElem hi']
              exact hposSound B hBk hok i hi hi' hw_true
            · have hlenE : (evalGates (symGraph (cliqueEdges B)) gs).length = gs.length := evalGates_length _ _
              have hge : (evalGates (symGraph (cliqueEdges B)) gs).length ≤ i := by omega
              have hget : (evalGates (symGraph (cliqueEdges B)) gs).getD i false = false := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]; rfl
              rw [hget] at hw_true; cases hw_true
      -- Build raw family for gate `g` (which is either `.and w₁ w₂` or `.or w₁ w₂`)
      have hraw_exists : ∃ raw : Finset (Finset (Fin n)),
          (∀ A ∈ raw, A.card ≤ L) ∧
          (∀ G, ¬ negBad G → evalFam raw G → g.eval (symGraph G) (evalGates (symGraph G) gs) = true) ∧
          (∀ B, B.card = k → ¬ posBad B → g.eval (symGraph (cliqueEdges B)) (evalGates (symGraph (cliqueEdges B)) gs) = true →
            evalFam raw (cliqueEdges B)) := by
        cases g with
        | not _ => exact hmono_g.elim
        | and w₁ w₂ =>
            refine ⟨joinFam (wireApprox approx w₁) (wireApprox approx w₂), ?_, ?_, ?_⟩
            · exact fun A hA => (joinFam_card_le (wireApprox_card_le hLh2 approx w₁) (wireApprox_card_le hLh2 approx w₂) A hA).trans h2Lh
            · intro G hok hraw
              have ⟨h1, h2⟩ := evalFam_joinFam_imp _ _ hraw
              simp [Gate.eval, hwireNeg G hok w₁ h1, hwireNeg G hok w₂ h2]
            · intro B hBk hok htrue
              simp only [Gate.eval, Bool.and_eq_true] at htrue
              exact evalFam_joinFam_of_clique (wireApprox_empty_or_two approx w₁) (wireApprox_empty_or_two approx w₂)
                (hwirePos B hBk hok w₁ htrue.1) (hwirePos B hBk hok w₂ htrue.2)
        | or w₁ w₂ =>
            refine ⟨wireApprox approx w₁ ∪ wireApprox approx w₂, ?_, ?_, ?_⟩
            · intro A hA; rcases Finset.mem_union.mp hA with h | h
              · exact (wireApprox_card_le hLh2 approx w₁ A h).trans (by omega)
              · exact (wireApprox_card_le hLh2 approx w₂ A h).trans (by omega)
            · intro G hok ⟨A, hA, hsub⟩
              simp only [Gate.eval, Bool.or_eq_true]
              rcases Finset.mem_union.mp hA with h | h
              · exact Or.inl (hwireNeg G hok w₁ ⟨A, h, hsub⟩)
              · exact Or.inr (hwireNeg G hok w₂ ⟨A, h, hsub⟩)
            · intro B hBk hok htrue
              simp only [Gate.eval, Bool.or_eq_true] at htrue
              rcases htrue with h1 | h2
              · exact evalFam_mono_fam Finset.subset_union_left (hwirePos B hBk hok w₁ h1)
              · exact evalFam_mono_fam Finset.subset_union_right (hwirePos B hBk hok w₂ h2)
      obtain ⟨raw, hrawL, hrawNeg, hrawPos⟩ := hraw_exists
      obtain ⟨clG, hrawSub, hclL, hclClosed, hclNegErr⟩ := exists_closure L hp0.le hp1 hε0.le raw hrawL
      let entry : TrimmedApprox n L L_half p ε := ⟨clG, hclClosed⟩
      let negStep : Finset (UEdge n) → Prop := fun G => ¬ evalFam raw G ∧ evalFam clG G
      let posStep : Finset (Fin n) → Prop := fun B => evalFam clG (cliqueEdges B) ∧ ¬ evalFam entry.fam (cliqueEdges B)
      have hposStepErr : posProb n k posStep ≤ 2 * ((n : ℝ) ^ (-(1 : ℝ) / 24)) ^ (L_half + 1) := by
        calc posProb n k posStep
            ≤ ∑ ℓ ∈ Finset.Icc (L_half + 1) L, ((mintms ℓ clG).card : ℝ) * ((k : ℝ) / (n : ℝ)) ^ ℓ :=
              trimFam_pos_err_le hkn hn hLk hclL
          _ ≤ ∑ ℓ ∈ Finset.Icc (L_half + 1) L, ((n : ℝ) ^ (-(1 : ℝ) / 24)) ^ ℓ := by
              refine Finset.sum_le_sum fun ℓ hℓ => ?_
              simp only [Finset.mem_Icc] at hℓ
              have hmint := closed_mintms_card_le (by omega) hℓ.2 hp0 hp1 hε0 hε1 hclClosed
              have hterm := term_bound_large_k hk hkn_rpow (by omega) hℓ.2 hp_eq hε_eq
              exact (mul_le_mul_of_nonneg_right hmint (pow_nonneg (div_nonneg (Nat.cast_nonneg _) hn_pos.le) ℓ)).trans hterm
          _ ≤ 2 * ((n : ℝ) ^ (-(1 : ℝ) / 24)) ^ (L_half + 1) :=
              geom_sum_Icc_le (Real.rpow_nonneg hn_pos.le _) hr_le (L_half + 1) L
      refine ⟨approx ++ [entry], fun G => negBad G ∨ negStep G, inferInstance,
              fun B => posBad B ∨ posStep B, ?_, ?_, ?_, ?_, ?_⟩
      · simp [hlen]
      · calc bernProb (fun _ : UEdge n => p) (fun G => negBad G ∨ negStep G)
            ≤ bernProb (fun _ : UEdge n => p) negBad + bernProb (fun _ : UEdge n => p) negStep :=
              bernProb_or_le hw _ _
          _ ≤ (gs.length : ℝ) * (((smallSets n L).card : ℝ) * ε) + ((smallSets n L).card : ℝ) * ε :=
              add_le_add hnegB hclNegErr
          _ = ((gs ++ [g]).length : ℝ) * (((smallSets n L).card : ℝ) * ε) := by
              simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]; ring
      · calc posProb n k (fun B => posBad B ∨ posStep B)
            ≤ posProb n k posBad + posProb n k posStep := posProb_or_le _ _
          _ ≤ (gs.length : ℝ) * (2 * ((n : ℝ) ^ (-(1 : ℝ) / 24)) ^ (L_half + 1)) +
              2 * ((n : ℝ) ^ (-(1 : ℝ) / 24)) ^ (L_half + 1) := add_le_add hposB hposStepErr
          _ = ((gs ++ [g]).length : ℝ) * (2 * ((n : ℝ) ^ (-(1 : ℝ) / 24)) ^ (L_half + 1)) := by
              simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]; ring
      · intro G hok i hi hi' heval
        have hok1 : ¬ negBad G := fun h => hok (Or.inl h)
        have hok2 : ¬ negStep G := fun h => hok (Or.inr h)
        rw [evalGates_append_singleton]
        by_cases hilt : i < gs.length
        · have hi_app : i < approx.length := hlen.symm ▸ hilt
          have hget_app : (approx ++ [entry])[i]'hi' = approx[i]'hi_app :=
            List.getElem_append_left hi_app
          rw [hget_app] at heval
          have hlenE : (evalGates (symGraph G) gs).length = gs.length := evalGates_length _ _
          have hltE : i < (evalGates (symGraph G) gs).length := hlenE.symm ▸ hilt
          have hget_ev : (evalGates (symGraph G) gs ++ [g.eval (symGraph G) (evalGates (symGraph G) gs)]).getD i false =
              (evalGates (symGraph G) gs).getD i false := by
            rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hltE]
          rw [hget_ev]
          exact hnegSound G hok1 i hilt hi_app heval
        · have hieq : i = gs.length := by simp at hi; omega
          subst hieq
          have hget_app : (approx ++ [entry])[gs.length]'hi' = entry := by
            simp [List.getElem_append_right, hlen]
          rw [hget_app] at heval
          have hlenE : (evalGates (symGraph G) gs).length = gs.length := evalGates_length _ _
          have hget_ev : (evalGates (symGraph G) gs ++ [g.eval (symGraph G) (evalGates (symGraph G) gs)]).getD gs.length false =
              g.eval (symGraph G) (evalGates (symGraph G) gs) := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hlenE.le, hlenE, Nat.sub_self]; rfl
          rw [hget_ev]
          have hclG_ev : evalFam clG G := evalFam_trimFam_imp L_half clG heval
          have hraw_ev : evalFam raw G := by by_contra hno; exact hok2 ⟨hno, hclG_ev⟩
          exact hrawNeg G hok1 hraw_ev
      · intro B hBk hok i hi hi' htrue
        have hok1 : ¬ posBad B := fun h => hok (Or.inl h)
        have hok2 : ¬ posStep B := fun h => hok (Or.inr h)
        rw [evalGates_append_singleton] at htrue
        by_cases hilt : i < gs.length
        · have hi_app : i < approx.length := hlen.symm ▸ hilt
          have hget_app : (approx ++ [entry])[i]'hi' = approx[i]'hi_app :=
            List.getElem_append_left hi_app
          rw [hget_app]
          have hlenE : (evalGates (symGraph (cliqueEdges B)) gs).length = gs.length := evalGates_length _ _
          have hltE : i < (evalGates (symGraph (cliqueEdges B)) gs).length := hlenE.symm ▸ hilt
          have hget_ev : (evalGates (symGraph (cliqueEdges B)) gs ++ [g.eval (symGraph (cliqueEdges B)) (evalGates (symGraph (cliqueEdges B)) gs)]).getD i false =
              (evalGates (symGraph (cliqueEdges B)) gs).getD i false := by
            rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hltE]
          rw [hget_ev] at htrue
          exact hposSound B hBk hok1 i hilt hi_app htrue
        · have hieq : i = gs.length := by simp at hi; omega
          subst hieq
          have hget_app : (approx ++ [entry])[gs.length]'hi' = entry := by
            simp [List.getElem_append_right, hlen]
          rw [hget_app]
          have hlenE : (evalGates (symGraph (cliqueEdges B)) gs).length = gs.length := evalGates_length _ _
          have hget_ev : (evalGates (symGraph (cliqueEdges B)) gs ++ [g.eval (symGraph (cliqueEdges B)) (evalGates (symGraph (cliqueEdges B)) gs)]).getD gs.length false =
              g.eval (symGraph (cliqueEdges B)) (evalGates (symGraph (cliqueEdges B)) gs) := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hlenE.le, hlenE, Nat.sub_self]; rfl
          rw [hget_ev] at htrue
          have hraw_ev : evalFam raw (cliqueEdges B) := hrawPos B hBk hok1 htrue
          have hclG_ev : evalFam clG (cliqueEdges B) := evalFam_mono_fam hrawSub hraw_ev
          by_contra hno; exact hok2 ⟨hclG_ev, hno⟩

/-- Large `k` lower bound (`10000 ≤ k ≤ n^(1/4)`). -/
theorem large_k_lower_bound {k n : ℕ} (hk : 10000 ≤ k)
    (hkn_rpow : (k : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 4))
    (C : Circuit (Fin n × Fin n)) (hmono : IsMonoCircuit C)
    (hC : ∀ x : Graph n, C.eval x = CliqueFun k n x) :
    (n : ℝ) ^ (((1 : ℝ) / 10000) * (k : ℝ)) ≤ (C.size : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    by_contra hle; push Not at hle
    have hn0 : n = 0 := Nat.eq_zero_of_le_zero (by exact_mod_cast (show (n : ℝ) ≤ 0 by linarith))
    subst hn0; simp at hkn_rpow; linarith
  have hk4_le_n : (k : ℝ) ^ 4 ≤ (n : ℝ) := by
    have h := pow_le_pow_left₀ hk_pos.le hkn_rpow 4
    have hr : ((n : ℝ) ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) = (n : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
    linarith
  have hn10k4 : (10000 : ℝ) ^ 4 ≤ (n : ℝ) := by
    have : (10000 : ℝ) ^ 4 ≤ (k : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hk) 4
    linarith
  have hn2 : 2 ≤ n := by
    have : (2 : ℝ) ≤ (n : ℝ) := by linarith [show (2 : ℝ) ≤ (10000 : ℝ) ^ 4 by norm_num]
    exact_mod_cast this
  have hkn : k ≤ n := by
    have hk1 : (k : ℝ) ≤ (k : ℝ) ^ 4 := by
      have hk1' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
      calc (k : ℝ) = (k : ℝ) * 1 ^ 3 := by ring
        _ ≤ (k : ℝ) * (k : ℝ) ^ 3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le_one hk1' 3) (by linarith)
        _ = (k : ℝ) ^ 4 := by ring
    exact_mod_cast (hk1.trans hk4_le_n)
  set p := (n : ℝ) ^ (-(2 : ℝ) / ((k : ℝ) - 1))
  set ε := (n : ℝ) ^ (-(k : ℝ))
  have hp0 : 0 < p := Real.rpow_pos_of_pos hn_pos _
  have hp1 : p ≤ 1 := by
    have hneg : -(2 : ℝ) / ((k : ℝ) - 1) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) (by linarith [show (10000 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk])
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) hneg
  have hε0 : 0 < ε := Real.rpow_pos_of_pos hn_pos _
  have hε1 : ε < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith)
  have hr_le : (n : ℝ) ^ (-(1 : ℝ) / 24) ≤ 1 / 2 := by
    have h24 : (2 : ℝ) ^ (24 : ℕ) ≤ (n : ℝ) := by linarith [show (2 : ℝ) ^ (24 : ℕ) ≤ (10000 : ℝ) ^ 4 by norm_num]
    have hpos24 : (2 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 24) := by
      by_contra hlt; push Not at hlt
      have h1 := pow_lt_pow_left₀ hlt (Real.rpow_nonneg hn_pos.le _) (by norm_num : 24 ≠ 0)
      have h2 : ((n : ℝ) ^ ((1 : ℝ) / 24)) ^ (24 : ℕ) = (n : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
      linarith
    have hinv : (n : ℝ) ^ (-(1 : ℝ) / 24) = ((n : ℝ) ^ ((1 : ℝ) / 24))⁻¹ := by
      rw [← Real.rpow_neg hn_pos.le]; congr 1; ring
    calc (n : ℝ) ^ (-(1 : ℝ) / 24) = ((n : ℝ) ^ ((1 : ℝ) / 24))⁻¹ := hinv
      _ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hpos24
      _ = 1 / 2 := by norm_num
  have hr2_le : ((n : ℝ) ^ (-(1 : ℝ) / 24)) ^ 2 ≤ 1 / 20 := by
    have h12 : (20 : ℝ) ^ (12 : ℕ) ≤ (n : ℝ) := by linarith [show (20 : ℝ) ^ (12 : ℕ) ≤ (10000 : ℝ) ^ 4 by norm_num]
    have hpos12 : (20 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 12) := by
      by_contra hlt; push Not at hlt
      have h1 := pow_lt_pow_left₀ hlt (Real.rpow_nonneg hn_pos.le _) (by norm_num : 12 ≠ 0)
      have h2 : ((n : ℝ) ^ ((1 : ℝ) / 12)) ^ (12 : ℕ) = (n : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
      linarith
    have heq : ((n : ℝ) ^ (-(1 : ℝ) / 24)) ^ (2 : ℕ) = ((n : ℝ) ^ ((1 : ℝ) / 12))⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le, ← Real.rpow_neg hn_pos.le]; congr 1; norm_num
    calc ((n : ℝ) ^ (-(1 : ℝ) / 24)) ^ (2 : ℕ) = ((n : ℝ) ^ ((1 : ℝ) / 12))⁻¹ := heq
      _ ≤ (20 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hpos12
      _ = 1 / 20 := by norm_num
  let L := k / 24
  let L_half := L / 2
  obtain ⟨approx, negBad, instN, posBad, hlen, hnegB, hposB, hnegSound, hposSound⟩ :=
    approx_mono_gates hk hkn_rpow hkn (by omega) hp0 hp1 hε0 hε1 rfl rfl hr_le C.gates hmono
  let ℱ_out := wireApprox approx C.output
  have hw : ∀ _ : UEdge n, 0 ≤ p ∧ p ≤ 1 := fun _ => ⟨hp0.le, hp1⟩
  -- Output wire soundness:
  have houtNeg : ∀ G, ¬ negBad G → evalFam ℱ_out G → C.eval (symGraph G) = true := by
    intro G hok heval
    unfold Circuit.eval
    cases hco : C.output with
    | const b =>
        dsimp [ℱ_out] at heval; rw [hco] at heval; cases b
        · rcases heval with ⟨A, hA, _⟩; simp [wireApprox] at hA
        · rfl
    | input a =>
        dsimp [ℱ_out] at heval; rw [hco] at heval; dsimp [wireApprox] at heval; split_ifs at heval with heq
        · rcases heval with ⟨A, hA, _⟩; simp at hA
        · rcases heval with ⟨A, hA, hsub⟩
          simp only [Finset.mem_singleton] at hA; subst hA
          exact (symGraph_ne_iff G heq).mpr hsub
    | gate i =>
        dsimp [ℱ_out] at heval; rw [hco] at heval; dsimp [wireApprox] at heval
        by_cases hi : i < C.gates.length
        · have hi' : i < approx.length := hlen.symm ▸ hi
          rw [List.getElem?_eq_getElem hi'] at heval
          exact hnegSound G hok i hi hi' heval
        · have hi' : approx.length ≤ i := by omega
          rw [List.getElem?_eq_none hi'] at heval
          rcases heval with ⟨A, hA, _⟩; simp at hA
  have houtPos : ∀ B, B.card = k → ¬ posBad B → evalFam ℱ_out (cliqueEdges B) := by
    intro B hBk hok
    have htrue : C.eval (symGraph (cliqueEdges B)) = true := by
      rw [hC, cliqueFun_symGraph_iff]; exact ⟨B, hBk, le_refl _⟩
    unfold Circuit.eval at htrue
    cases hco : C.output with
    | const b =>
        rw [hco] at htrue; cases b
        · simp [Wire.eval] at htrue
        · dsimp [ℱ_out]; rw [hco]; exact ⟨∅, Finset.mem_singleton_self _, by simp [cliqueEdges]⟩
    | input a =>
        rw [hco] at htrue; dsimp [Wire.eval] at htrue
        by_cases heq : a.1 = a.2
        · rcases a with ⟨u, v⟩; dsimp at heq; subst heq; rw [symGraph_diag] at htrue; cases htrue
        · dsimp [ℱ_out]; rw [hco]; dsimp [wireApprox]; rw [if_neg heq]
          exact ⟨{a.1, a.2}, Finset.mem_singleton_self _, (symGraph_ne_iff _ heq).mp htrue⟩
    | gate i =>
        rw [hco] at htrue; dsimp [Wire.eval] at htrue
        by_cases hi : i < C.gates.length
        · have hi' : i < approx.length := hlen.symm ▸ hi
          dsimp [ℱ_out]; rw [hco]; dsimp [wireApprox]; rw [List.getElem?_eq_getElem hi']
          exact hposSound B hBk hok i hi hi' htrue
        · have hlenE : (evalGates (symGraph (cliqueEdges B)) C.gates).length = C.gates.length := evalGates_length _ _
          have hge : (evalGates (symGraph (cliqueEdges B)) C.gates).length ≤ i := by omega
          have hget : (evalGates (symGraph (cliqueEdges B)) C.gates).getD i false = false := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]; rfl
          rw [hget] at htrue; cases htrue
  -- Split on whether `∅ ∈ ℱ_out` (constant-1 approximator) or `∅ ∉ ℱ_out` (small positive acceptance)!
  by_cases h0 : (∅ : Finset (Fin n)) ∈ ℱ_out
  · -- Case 1: `evalFam ℱ_out G` holds for ALL `G`, so negative error ≥ 5/6!
    have hneg_ge : 5 / 6 ≤ bernProb (fun _ : UEdge n => p) negBad := by
      have htot : bernProb (fun _ : UEdge n => p) (fun G => CliqueFun k n (symGraph G) = true ∨ negBad G) = 1 := by
        have hall : ∀ G : Finset (UEdge n), CliqueFun k n (symGraph G) = true ∨ negBad G := by
          intro G
          by_cases hnb : negBad G
          · exact Or.inr hnb
          · left; rw [← hC]; exact houtNeg G hnb ⟨∅, h0, by simp [cliqueEdges]⟩
        unfold bernProb
        have hu : Finset.univ.filter (fun G : Finset (UEdge n) => CliqueFun k n (symGraph G) = true ∨ negBad G) = Finset.univ := by
          ext G; simp [hall G]
        rw [hu]; exact sum_bernWeight_eq_one _
      have hor := bernProb_or_le hw (fun G => CliqueFun k n (symGraph G) = true) negBad
      have hclq : bernProb (fun _ : UEdge n => p) (fun G => CliqueFun k n (symGraph G) = true) ≤ 1 / 6 := by
        have heq : bernProb (fun _ : UEdge n => p) (fun G => CliqueFun k n (symGraph G) = true) =
            bernProb (fun _ : UEdge n => p) (fun G => ∃ S : Finset (Fin n), S.card = k ∧ cliqueEdges S ⊆ G) := by
          unfold bernProb; refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext G; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact cliqueFun_symGraph_iff G
        rw [heq]; exact clique_gnp_prob_le (by omega) hkn hn2 hp0 hp1 rfl
      linarith
    -- Compare `((smallSets n L).card : ℝ) * ε ≤ n ^ (-(11/12) * k)`!
    have hsm_le : ((smallSets n L).card : ℝ) * ε ≤ (n : ℝ) ^ (-(11 : ℝ) / 12 * (k : ℝ)) := by
      have h1 : ((smallSets n L).card : ℝ) ≤ (n : ℝ) ^ (2 * L) := by
        have hnat : (smallSets n L).card ≤ (n + 1) ^ L := card_smallSets_le n L
        have hn1 : n + 1 ≤ n ^ 2 := by nlinarith
        have h2 : (n + 1) ^ L ≤ (n ^ 2) ^ L := Nat.pow_le_pow_left hn1 L
        rw [← pow_mul] at h2
        exact_mod_cast (hnat.trans h2)
      have h2L : (2 * L : ℝ) ≤ (1 : ℝ) / 12 * (k : ℝ) := by
        have hnat : 24 * L ≤ k := Nat.mul_div_le k 24
        have hR : 24 * (L : ℝ) ≤ (k : ℝ) := by exact_mod_cast hnat
        linarith
      have hpow_le : (n : ℝ) ^ (2 * L) ≤ (n : ℝ) ^ ((1 : ℝ) / 12 * (k : ℝ)) := by
        rw [← Real.rpow_natCast]
        apply Real.rpow_le_rpow_of_exponent_le (by linarith)
        push_cast; exact h2L
      calc ((smallSets n L).card : ℝ) * ε
          ≤ (n : ℝ) ^ ((1 : ℝ) / 12 * (k : ℝ)) * (n : ℝ) ^ (-(k : ℝ)) :=
            mul_le_mul_of_nonneg_right (h1.trans hpow_le) hε0.le
        _ = (n : ℝ) ^ (-(11 : ℝ) / 12 * (k : ℝ)) := by
            rw [← Real.rpow_add hn_pos]; congr 1; ring
    have hCmul : (5 / 6 : ℝ) ≤ (C.size : ℝ) * (n : ℝ) ^ (-(11 : ℝ) / 12 * (k : ℝ)) := by
      calc (5 / 6 : ℝ) ≤ bernProb (fun _ : UEdge n => p) negBad := hneg_ge
        _ ≤ (C.size : ℝ) * (((smallSets n L).card : ℝ) * ε) := hnegB
        _ ≤ (C.size : ℝ) * (n : ℝ) ^ (-(11 : ℝ) / 12 * (k : ℝ)) :=
            mul_le_mul_of_nonneg_left hsm_le (Nat.cast_nonneg _)
    have hC_ge : (5 / 6 : ℝ) * (n : ℝ) ^ ((11 : ℝ) / 12 * (k : ℝ)) ≤ (C.size : ℝ) := by
      have hpos_r : 0 < (n : ℝ) ^ ((11 : ℝ) / 12 * (k : ℝ)) := Real.rpow_pos_of_pos hn_pos _
      have hmul := mul_le_mul_of_nonneg_right hCmul hpos_r.le
      have hcan : (n : ℝ) ^ (-(11 : ℝ) / 12 * (k : ℝ)) * (n : ℝ) ^ ((11 : ℝ) / 12 * (k : ℝ)) = 1 := by
        rw [← Real.rpow_add hn_pos]
        have hzero : -(11 : ℝ) / 12 * (k : ℝ) + (11 : ℝ) / 12 * (k : ℝ) = 0 := by ring
        rw [hzero, Real.rpow_zero]
      linarith [show (C.size : ℝ) * (n : ℝ) ^ (-(11 : ℝ) / 12 * (k : ℝ)) * (n : ℝ) ^ ((11 : ℝ) / 12 * (k : ℝ)) = (C.size : ℝ) by
        rw [mul_assoc, hcan, mul_one]]
    have hbig : (n : ℝ) ^ (((1 : ℝ) / 10000) * (k : ℝ)) ≤ (5 / 6 : ℝ) * (n : ℝ) ^ ((11 : ℝ) / 12 * (k : ℝ)) := by
      have hexp : ((1 : ℝ) / 10000) * (k : ℝ) + 1 ≤ (11 : ℝ) / 12 * (k : ℝ) := by
        have hkR : (10000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        linarith
      have hr1 := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ (n : ℝ) by linarith) hexp
      rw [Real.rpow_add hn_pos, Real.rpow_one] at hr1
      have h56 : (1 : ℝ) ≤ (5 / 6 : ℝ) * (n : ℝ) := by linarith
      calc (n : ℝ) ^ (((1 : ℝ) / 10000) * (k : ℝ))
          = (n : ℝ) ^ (((1 : ℝ) / 10000) * (k : ℝ)) * 1 := (mul_one _).symm
        _ ≤ (n : ℝ) ^ (((1 : ℝ) / 10000) * (k : ℝ)) * ((5 / 6 : ℝ) * (n : ℝ)) :=
            mul_le_mul_of_nonneg_left h56 (Real.rpow_nonneg hn_pos.le _)
        _ = (5 / 6 : ℝ) * ((n : ℝ) ^ (((1 : ℝ) / 10000) * (k : ℝ)) * (n : ℝ)) := by ring
        _ ≤ (5 / 6 : ℝ) * (n : ℝ) ^ ((11 : ℝ) / 12 * (k : ℝ)) :=
            mul_le_mul_of_nonneg_left hr1 (by norm_num)
    exact hbig.trans hC_ge
  · -- Case 2: `∅ ∉ ℱ_out`, so `posProb n k (evalFam ℱ_out ∘ cliqueEdges) ≤ 1/10`, hence `posProb posBad ≥ 9/10`!
    have hpos_out : posProb n k (fun B => evalFam ℱ_out (cliqueEdges B)) ≤ 1 / 10 := by
      have hpos_empty : posProb n k (fun B => evalFam (∅ : Finset (Finset (Fin n))) (cliqueEdges B)) = 0 := by
        unfold posProb; simp [evalFam]
      cases hco : C.output with
      | const b =>
          cases b
          · dsimp [ℱ_out]; rw [hco]; dsimp [wireApprox]; rw [hpos_empty]; norm_num
          · exfalso; apply h0; dsimp [ℱ_out]; rw [hco]; simp [wireApprox]
      | input a =>
          dsimp [ℱ_out]; rw [hco]; dsimp [wireApprox]
          split_ifs with heq
          · rw [hpos_empty]; norm_num
          · have hle : posProb n k (fun B => evalFam ({{a.1, a.2}} : Finset (Finset (Fin n))) (cliqueEdges B)) ≤
                posProb n k (fun B => ({a.1, a.2} : Finset (Fin n)) ⊆ B) := by
              refine posProb_mono fun B _ ⟨A, hA, hsub⟩ => ?_
              simp only [Finset.mem_singleton] at hA; subst hA
              exact (cliqueEdges_subset_cliqueEdges_iff (Or.inr (by rw [Finset.card_pair heq]))).mp hsub
            have hsub2 := posProb_subset_le hkn (by omega) ({a.1, a.2} : Finset (Fin n)) (by rw [Finset.card_pair heq]; omega)
            rw [Finset.card_pair heq] at hsub2
            have hkn2 : ((k : ℝ) / (n : ℝ)) ^ 2 ≤ 1 / 10 := by
              have h1 : (k : ℝ) / (n : ℝ) ≤ 1 / 10 := by
                rw [div_le_div_iff₀ hn_pos (by norm_num)]
                have hk10 : 10 * (k : ℝ) ≤ (k : ℝ) ^ 4 := by
                  have hk10k : (10000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
                  calc 10 * (k : ℝ) ≤ (k : ℝ) * (k : ℝ) := by nlinarith
                    _ = (k : ℝ) ^ 2 * 1 ^ 2 := by ring
                    _ ≤ (k : ℝ) ^ 2 * (k : ℝ) ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le_one (by linarith) 2) (sq_nonneg _)
                    _ = (k : ℝ) ^ 4 := by ring
                linarith
              nlinarith [div_nonneg hk_pos.le hn_pos.le]
            exact hle.trans (hsub2.trans hkn2)
      | gate i =>
          dsimp [ℱ_out] at h0 ⊢; rw [hco] at h0 ⊢; dsimp [wireApprox] at h0 ⊢
          cases hget : approx[i]? with
          | none =>
              rw [hpos_empty]; norm_num
          | some e =>
              rw [hget] at h0
              calc posProb n k (fun B => evalFam e.fam (cliqueEdges B))
                  ≤ ∑ ℓ ∈ Finset.Icc 2 L_half, ((mintms ℓ e.base).card : ℝ) * ((k : ℝ) / (n : ℝ)) ^ ℓ :=
                    trimFam_pos_prob_le hkn (by omega) (by omega) h0
                _ ≤ ∑ ℓ ∈ Finset.Icc 2 L_half, ((n : ℝ) ^ (-(1 : ℝ) / 24)) ^ ℓ := by
                    refine Finset.sum_le_sum fun ℓ hℓ => ?_
                    simp only [Finset.mem_Icc] at hℓ
                    have hmint := closed_mintms_card_le (by omega) (by omega : ℓ ≤ L) hp0 hp1 hε0 hε1 e.hclosed
                    have hterm := term_bound_large_k hk hkn_rpow hℓ.1 (by omega) rfl rfl
                    exact (mul_le_mul_of_nonneg_right hmint (pow_nonneg (div_nonneg hk_pos.le hn_pos.le) ℓ)).trans hterm
                _ ≤ 2 * ((n : ℝ) ^ (-(1 : ℝ) / 24)) ^ 2 := geom_sum_Icc_le (Real.rpow_nonneg hn_pos.le _) hr_le 2 L_half
                _ ≤ 1 / 10 := by linarith
    have hpos_ge : 9 / 10 ≤ posProb n k posBad := by
      have hall : posProb n k (fun _ => True) ≤ posProb n k (fun B => evalFam ℱ_out (cliqueEdges B) ∨ posBad B) :=
        posProb_mono fun B hBk _ => by
          by_cases hpb : posBad B; exact Or.inr hpb; exact Or.inl (houtPos B hBk hpb)
      have hor := posProb_or_le (k := k) (fun B => evalFam ℱ_out (cliqueEdges B)) posBad
      rw [posProb_true hkn] at hall
      linarith
    have hCmul : (9 / 10 : ℝ) ≤ (C.size : ℝ) * (2 * ((n : ℝ) ^ (-(1 : ℝ) / 24)) ^ (L_half + 1)) :=
      hpos_ge.trans hposB
    have hrpow_eq : ((n : ℝ) ^ (-(1 : ℝ) / 24)) ^ (L_half + 1) = (n : ℝ) ^ (-((L_half + 1 : ℕ) : ℝ) / 24) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; congr 1; ring
    rw [hrpow_eq] at hCmul
    have hC_ge : (9 / 20 : ℝ) * (n : ℝ) ^ (((L_half + 1 : ℕ) : ℝ) / 24) ≤ (C.size : ℝ) := by
      have hpos_r : 0 < (n : ℝ) ^ (((L_half + 1 : ℕ) : ℝ) / 24) := Real.rpow_pos_of_pos hn_pos _
      have hmul := mul_le_mul_of_nonneg_right hCmul hpos_r.le
      have hcan : (n : ℝ) ^ (-((L_half + 1 : ℕ) : ℝ) / 24) * (n : ℝ) ^ (((L_half + 1 : ℕ) : ℝ) / 24) = 1 := by
        rw [← Real.rpow_add hn_pos]
        have hzero : -((L_half + 1 : ℕ) : ℝ) / 24 + ((L_half + 1 : ℕ) : ℝ) / 24 = 0 := by ring
        rw [hzero, Real.rpow_zero]
      have hrhs : (C.size : ℝ) * (2 * (n : ℝ) ^ (-((L_half + 1 : ℕ) : ℝ) / 24)) * (n : ℝ) ^ (((L_half + 1 : ℕ) : ℝ) / 24) =
          2 * (C.size : ℝ) := by
        calc (C.size : ℝ) * (2 * (n : ℝ) ^ (-((L_half + 1 : ℕ) : ℝ) / 24)) * (n : ℝ) ^ (((L_half + 1 : ℕ) : ℝ) / 24)
            = 2 * (C.size : ℝ) * ((n : ℝ) ^ (-((L_half + 1 : ℕ) : ℝ) / 24) * (n : ℝ) ^ (((L_half + 1 : ℕ) : ℝ) / 24)) := by ring
          _ = 2 * (C.size : ℝ) := by rw [hcan, mul_one]
      linarith
    have hbig : (n : ℝ) ^ (((1 : ℝ) / 10000) * (k : ℝ)) ≤ (9 / 20 : ℝ) * (n : ℝ) ^ (((L_half + 1 : ℕ) : ℝ) / 24) := by
      have hLh_ge : (k : ℝ) / 50 ≤ ((L_half + 1 : ℕ) : ℝ) := by
        have hnat : k ≤ 50 * (L_half + 1) := by omega
        have hR : (k : ℝ) ≤ 50 * ((L_half + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
        linarith
      have hexp : ((1 : ℝ) / 10000) * (k : ℝ) + 1 ≤ ((L_half + 1 : ℕ) : ℝ) / 24 := by
        have hk10k : (10000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        linarith
      have hr1 := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ (n : ℝ) by linarith) hexp
      rw [Real.rpow_add hn_pos, Real.rpow_one] at hr1
      have h920 : (1 : ℝ) ≤ (9 / 20 : ℝ) * (n : ℝ) := by linarith
      calc (n : ℝ) ^ (((1 : ℝ) / 10000) * (k : ℝ))
          = (n : ℝ) ^ (((1 : ℝ) / 10000) * (k : ℝ)) * 1 := (mul_one _).symm
        _ ≤ (n : ℝ) ^ (((1 : ℝ) / 10000) * (k : ℝ)) * ((9 / 20 : ℝ) * (n : ℝ)) :=
            mul_le_mul_of_nonneg_left h920 (Real.rpow_nonneg hn_pos.le _)
        _ = (9 / 20 : ℝ) * ((n : ℝ) ^ (((1 : ℝ) / 10000) * (k : ℝ)) * (n : ℝ)) := by ring
        _ ≤ (9 / 20 : ℝ) * (n : ℝ) ^ (((L_half + 1 : ℕ) : ℝ) / 24) :=
            mul_le_mul_of_nonneg_left hr1 (by norm_num)
    exact hbig.trans hC_ge

end CKRCliqueLB

namespace RamseyLB

open NaturalProofs

/-- **Razborov (1985); Alon–Boppana (1987); Cavalar–Kumar–Rossman (2022).**
Every monotone circuit computing the `k`-clique function on `n`-vertex graphs for
`3 ≤ k ≤ n^(1/4)` has size at least `n ^ (c * k)` (proved with `c = 1 / 10000`). -/
theorem clique_mono_lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ (k n : ℕ), 3 ≤ k → (k : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 4) →
      ∀ (C : Circuit (Fin n × Fin n)), IsMonoCircuit C →
        (∀ x : Graph n, C.eval x = CliqueFun k n x) →
          (n : ℝ) ^ (c * k) ≤ (C.size : ℝ) := by
  refine ⟨(1 : ℝ) / 10000, by norm_num, ?_⟩
  intro k n hk3 hkn C hmono hC
  by_cases hsmall : k < 10000
  · exact CKRCliqueLB.small_k_lower_bound hk3 hsmall hkn C hC
  · exact CKRCliqueLB.large_k_lower_bound (by omega) hkn C hmono hC

end RamseyLB

end Part4_CKRCliqueLB


theorem solution :
    ∃ c : ℝ, 0 < c ∧ ∀ (k n : ℕ), 3 ≤ k → (k : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 4) →
      ∀ (C : NaturalProofs.Circuit (Fin n × Fin n)), RamseyLB.IsMonoCircuit C →
        (∀ x : RamseyLB.Graph n, C.eval x = RamseyLB.CliqueFun k n x) →
          (n : ℝ) ^ (c * k) ≤ (C.size : ℝ) :=
  RamseyLB.clique_mono_lower_bound
