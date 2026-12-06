-- Prove2me | solution 1 for FocusSetRB.lemma_4
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-05T17:07:52.097762+00:00
-- url     : https://prove2.me/submissions/87a6defd-fc8c-430d-ab75-f9301b07be2a

import Mathlib
import Definitions.hex_1c.hex_cb.Def_FocusSetRB_LPFeasible
import Definitions.hex_7e.hex_d7.Def_FocusSetRB_IsAperiodicUnichain
import Definitions.hex_06.hex_58.Def_FocusSetRB_IsSetExpansionSelector
import Theorems.hex_43.hex_c6.Thm_FocusSetRB_lemma_3
import Theorems.hex_a6.hex_09.Thm_FocusSetRB_lemma_13

open FocusSetRB Finset

section Helpers

variable {S : Type*} [Fintype S] [DecidableEq S]

private lemma piBar_nonneg {y : S → Bool → ℝ} (hy0 : ∀ s a, 0 ≤ y s a) (s : S) (a : Bool) :
    0 ≤ piBar y s a := by
  unfold piBar
  split_ifs with h
  · exact div_nonneg (hy0 s a) h.le
  · norm_num

private lemma piBar_sum_one {y : S → Bool → ℝ} (s : S) :
    ∑ a : Bool, piBar y s a = 1 := by
  rw [Fintype.sum_bool]
  unfold piBar
  split_ifs with h
  · rw [← add_div, add_comm (y s true), div_self h.ne']
  · norm_num

private lemma muStar_nonneg {y : S → Bool → ℝ} (hy0 : ∀ s a, 0 ≤ y s a) (s : S) :
    0 ≤ muStar y s :=
  add_nonneg (hy0 s false) (hy0 s true)

private lemma muStar_sum_one {M : SingleArmMDP S} {α : ℝ} {y : S → Bool → ℝ}
    (hF : LPFeasible M α y) : ∑ s : S, muStar y s = 1 := by
  simpa [muStar, Fintype.sum_bool, add_comm] using hF.2.2.1

private lemma idealLaw_nonneg {N : ℕ} {y : S → Bool → ℝ} (hy0 : ∀ s a, 0 ≤ y s a)
    (x : Fin N → S) (Ahat : Fin N → Bool) : 0 ≤ idealLaw y x Ahat :=
  Finset.prod_nonneg fun i _ => piBar_nonneg hy0 (x i) (Ahat i)

private lemma stepProb_nonneg {N : ℕ} (M : SingleArmMDP S) (x : Fin N → S) (A : Fin N → Bool)
    (x' : Fin N → S) : 0 ≤ stepProb M x A x' :=
  Finset.prod_nonneg fun i _ => M.P_nonneg (x i) (A i) (x' i)

private lemma stepProb_sum_one {N : ℕ} (M : SingleArmMDP S) (x : Fin N → S) (A : Fin N → Bool) :
    ∑ x', stepProb M x A x' = 1 := by
  unfold stepProb
  rw [← Fintype.prod_sum]
  exact Finset.prod_eq_one fun i _ => M.P_sum_one (x i) (A i)

private lemma sum_scaledCount {N : ℕ} (x : Fin N → S) (D : Finset (Fin N)) :
    ∑ s : S, scaledCount x D s = frac D := by
  simp only [scaledCount, frac, ← Finset.sum_div]
  congr 1
  have hcard : ∑ s : S, (D.filter fun i => x i = s).card = D.card := by
    have := Finset.card_eq_sum_card_fiberwise (f := x) (s := D) (t := Finset.univ)
      (fun i _ => Finset.mem_univ (x i))
    exact this.symm
  exact_mod_cast hcard

private lemma scaledCount_nonneg {N : ℕ} (x : Fin N → S) (D : Finset (Fin N)) (s : S) :
    0 ≤ scaledCount x D s := by
  unfold scaledCount
  positivity

private lemma scaledCount_sub_agree {N : ℕ} {D D' : Finset (Fin N)} (hD' : D' ⊆ D)
    {x₁ x₂ : Fin N → S} (hagree : ∀ i ∈ D', x₁ i = x₂ i) (s : S) :
    scaledCount x₁ D s - scaledCount x₂ D s =
      scaledCount x₁ (D \ D') s - scaledCount x₂ (D \ D') s := by
  have hsplit : ∀ z : Fin N → S, scaledCount z D s = scaledCount z D' s + scaledCount z (D \ D') s := by
    intro z
    simp only [scaledCount, ← add_div]
    congr 1
    have hdisj : Disjoint (D'.filter fun i => z i = s) ((D \ D').filter fun i => z i = s) :=
      Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) Finset.disjoint_sdiff
    have hunion : (D'.filter fun i => z i = s) ∪ ((D \ D').filter fun i => z i = s) =
        D.filter fun i => z i = s := by
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
      constructor
      · rintro (⟨hi, hzi⟩ | ⟨⟨hi, _⟩, hzi⟩)
        · exact ⟨hD' hi, hzi⟩
        · exact ⟨hi, hzi⟩
      · rintro ⟨hi, hzi⟩
        by_cases hmem : i ∈ D'
        · exact Or.inl ⟨hmem, hzi⟩
        · exact Or.inr ⟨⟨hi, hmem⟩, hzi⟩
    have hcard : (D.filter fun i => z i = s).card =
        (D'.filter fun i => z i = s).card + ((D \ D').filter fun i => z i = s).card := by
      rw [← hunion, Finset.card_union_of_disjoint hdisj]
    exact_mod_cast hcard
  have heqD' : scaledCount x₁ D' s = scaledCount x₂ D' s := by
    have hfilt : (D'.filter fun i => x₁ i = s) = (D'.filter fun i => x₂ i = s) :=
      Finset.filter_congr fun i hi => by rw [hagree i hi]
    simp [scaledCount, hfilt]
  rw [hsplit x₁, hsplit x₂, heqD']
  ring

private def swapOn {N : ℕ} (E : Finset (Fin N)) :
    ((Fin N → S) × (Fin N → S)) ≃ ((Fin N → S) × (Fin N → S)) where
  toFun p := (fun i => if i ∈ E then p.2 i else p.1 i, fun i => if i ∈ E then p.1 i else p.2 i)
  invFun p := (fun i => if i ∈ E then p.2 i else p.1 i, fun i => if i ∈ E then p.1 i else p.2 i)
  left_inv p := by
    ext i <;> simp only [] <;> split_ifs <;> rfl
  right_inv p := by
    ext i <;> simp only [] <;> split_ifs <;> rfl

private lemma stepProb_mul_swapOn {N : ℕ} (M : SingleArmMDP S) (x : Fin N → S)
    {E : Finset (Fin N)} {A₁ A₂ : Fin N → Bool} (hA : ∀ i ∈ E, A₁ i = A₂ i)
    (p : (Fin N → S) × (Fin N → S)) :
    stepProb M x A₁ (swapOn E p).1 * stepProb M x A₂ (swapOn E p).2 =
      stepProb M x A₁ p.1 * stepProb M x A₂ p.2 := by
  simp only [stepProb, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [swapOn, Equiv.coe_fn_mk]
  by_cases hi : i ∈ E
  · simp only [hi, ↓reduceIte, hA i hi, mul_comm]
  · simp only [hi, ↓reduceIte]

private lemma stepProb_expect_eq_of_agree {N : ℕ} (M : SingleArmMDP S) (x : Fin N → S)
    {D : Finset (Fin N)} {A₁ A₂ : Fin N → Bool} (hA : ∀ i ∈ D, A₁ i = A₂ i)
    {f : (Fin N → S) → ℝ} (hf : ∀ x₁ x₂, (∀ i ∈ D, x₁ i = x₂ i) → f x₁ = f x₂) :
    ∑ x', stepProb M x A₁ x' * f x' = ∑ x', stepProb M x A₂ x' * f x' := by
  calc ∑ x', stepProb M x A₁ x' * f x'
      = ∑ p : (Fin N → S) × (Fin N → S), stepProb M x A₁ p.1 * stepProb M x A₂ p.2 * f p.1 := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun x₁ _ => ?_
          have h : ∑ x₂ : Fin N → S, stepProb M x A₁ x₁ * stepProb M x A₂ x₂ * f x₁ =
              (∑ x₂ : Fin N → S, stepProb M x A₂ x₂) * (stepProb M x A₁ x₁ * f x₁) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun x₂ _ => by ring
          rw [h, stepProb_sum_one, one_mul]
    _ = ∑ p : (Fin N → S) × (Fin N → S),
          stepProb M x A₁ (swapOn D p).1 * stepProb M x A₂ (swapOn D p).2 * f (swapOn D p).2 := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [stepProb_mul_swapOn M x hA p]
          congr 1
          exact hf p.1 (swapOn D p).2 fun i hi => by simp [swapOn, hi]
    _ = ∑ p : (Fin N → S) × (Fin N → S), stepProb M x A₁ p.1 * stepProb M x A₂ p.2 * f p.2 :=
          Equiv.sum_comp (swapOn D) fun p => stepProb M x A₁ p.1 * stepProb M x A₂ p.2 * f p.2
    _ = ∑ x', stepProb M x A₂ x' * f x' := by
          rw [Fintype.sum_prod_type, Finset.sum_comm]
          refine Finset.sum_congr rfl fun x₂ _ => ?_
          have h : ∑ x₁ : Fin N → S, stepProb M x A₁ x₁ * stepProb M x A₂ x₂ * f x₂ =
              (∑ x₁ : Fin N → S, stepProb M x A₁ x₁) * (stepProb M x A₂ x₂ * f x₂) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun x₁ _ => by ring
          rw [h, stepProb_sum_one, one_mul]

private lemma step1_det {M : SingleArmMDP S} {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {y : S → Bool → ℝ} (hF : LPFeasible M α y)
    {N : ℕ} (hN : 1 ≤ N)
    {sel : (Fin N → S) → Finset (Fin N) → Finset (Fin N) → ℝ}
    (hsel : IsSetExpansionSelector α y sel)
    (x' : Fin N → S) (D D' : Finset (Fin N)) (hD' : 0 < sel x' D D') :
    max (frac D - frac D') 0 ≤
      (1 / beta α) * max (-slack α y x' D) 0 + (1 + 1 / beta α) * (Fintype.card S : ℝ) / (N : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hbeta_pos : 0 < beta α := lt_min hα0 (by linarith)
  have hcard_nn : (0 : ℝ) ≤ (Fintype.card S : ℝ) := by positivity
  have hRHS_nn : 0 ≤ (1 / beta α) * max (-slack α y x' D) 0 +
      (1 + 1 / beta α) * (Fintype.card S : ℝ) / (N : ℝ) := by
    refine add_nonneg (mul_nonneg (by positivity) (le_max_right _ _)) (by positivity)
  have hs := hsel.2 x' D D' hD'
  by_cases hslack_pos : 0 < slack α y x' D
  · have hsub : D ⊆ D' := (hs.1 hslack_pos).1
    have hle : frac D ≤ frac D' := by
      unfold frac
      exact div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) hN_pos.le
    rw [max_eq_right (by linarith)]
    exact hRHS_nn
  · have hbr := hs.2 hslack_pos
    by_cases hslack_zero : slack α y x' D = 0
    · have hcard : D.card ≤ D'.card := hbr.2.2 D (Subset.refl D) (by linarith)
      have hle : frac D ≤ frac D' := by
        unfold frac
        exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) hN_pos.le
      rw [max_eq_right (by linarith)]
      exact hRHS_nn
    · have hslack_neg : slack α y x' D < 0 := lt_of_le_of_ne (not_lt.mp hslack_pos) hslack_zero
      rw [max_eq_left (by linarith : 0 ≤ -slack α y x' D)] at hRHS_nn ⊢
      set K : ℝ := (1 + 1 / beta α) * (Fintype.card S : ℝ)
      by_cases hbig : frac D ≤ (1 / beta α) * (-slack α y x' D) + K / (N : ℝ)
      · have hfrD'_nn : 0 ≤ frac D' := by unfold frac; positivity
        exact max_le (by linarith) hRHS_nn
      · push Not at hbig
        have hfrD_pos : 0 < frac D := by
          have h1 : 0 ≤ (1 / beta α) * (-slack α y x' D) + K / (N : ℝ) := by
            have : 0 ≤ K := by positivity
            have : 0 < -slack α y x' D := by linarith
            positivity
          linarith
        set γ : ℝ := 1 - (1 / frac D) *
          ((-slack α y x' D) / beta α + (Fintype.card S : ℝ) / (beta α * (N : ℝ)))
        have hγ_lt1 : γ < 1 := by
          have h1 : 0 < (-slack α y x' D) / beta α + (Fintype.card S : ℝ) / (beta α * (N : ℝ)) := by
            have : 0 < (-slack α y x' D) / beta α := div_pos (by linarith) hbeta_pos
            have : 0 ≤ (Fintype.card S : ℝ) / (beta α * (N : ℝ)) := by positivity
            linarith
          have h2 : 0 < (1 / frac D) *
              ((-slack α y x' D) / beta α + (Fintype.card S : ℝ) / (beta α * (N : ℝ))) :=
            mul_pos (by positivity) h1
          linarith
        have hγ_pos : 0 < γ := by
          have h1 : (-slack α y x' D) / beta α + (Fintype.card S : ℝ) / (beta α * (N : ℝ)) ≤
              (1 / beta α) * (-slack α y x' D) + K / (N : ℝ) := by
            have : K / (N : ℝ) = (Fintype.card S : ℝ) / (N : ℝ) +
                (Fintype.card S : ℝ) / (beta α * (N : ℝ)) := by
              dsimp [K]; field_simp [hbeta_pos.ne', hN_pos.ne']
            have hsn : 0 ≤ (Fintype.card S : ℝ) / (N : ℝ) := by positivity
            rw [this]
            have : (-slack α y x' D) / beta α = (1 / beta α) * (-slack α y x' D) := by ring
            linarith
          have h2 : (-slack α y x' D) / beta α + (Fintype.card S : ℝ) / (beta α * (N : ℝ)) < frac D :=
            lt_of_le_of_lt h1 hbig
          have h3 : (1 / frac D) *
              ((-slack α y x' D) / beta α + (Fintype.card S : ℝ) / (beta α * (N : ℝ))) < 1 := by
            rw [one_div, inv_mul_lt_iff₀ hfrD_pos, mul_one]
            exact h2
          linarith
        have hexE : ∀ s : S, ∃ E : Finset (Fin N),
            E ⊆ D.filter (fun i => x' i = s) ∧
            E.card = ⌊γ * ((D.filter fun i => x' i = s).card : ℝ)⌋₊ := by
          intro s
          refine Finset.exists_subset_card_eq ?_
          have hle_real : γ * ((D.filter fun i => x' i = s).card : ℝ) ≤
              ((D.filter fun i => x' i = s).card : ℝ) :=
            mul_le_of_le_one_left (Nat.cast_nonneg _) hγ_lt1.le
          exact Nat.floor_le_of_le hle_real
        choose E hEsub hEcard using hexE
        let Dbar : Finset (Fin N) := Finset.univ.biUnion E
        have hDbar_sub : Dbar ⊆ D := by
          intro i hi
          rcases Finset.mem_biUnion.mp hi with ⟨s, _, his⟩
          exact (Finset.mem_filter.mp (hEsub s his)).1
        have hDbar_filt : ∀ s : S, Dbar.filter (fun i => x' i = s) = E s := by
          intro s
          ext i
          simp only [Finset.mem_filter, Dbar, Finset.mem_biUnion, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨⟨t, hit⟩, hxi⟩
            have hxt : x' i = t := (Finset.mem_filter.mp (hEsub t hit)).2
            have hts : t = s := by rw [← hxt, hxi]
            rwa [← hts]
          · intro his
            exact ⟨⟨s, his⟩, (Finset.mem_filter.mp (hEsub s his)).2⟩
        have hsc_bounds : ∀ s : S,
            γ * scaledCount x' D s - 1 / (N : ℝ) ≤ scaledCount x' Dbar s ∧
            scaledCount x' Dbar s ≤ γ * scaledCount x' D s := by
          intro s
          have h1 : scaledCount x' Dbar s =
              ((⌊γ * ((D.filter fun i => x' i = s).card : ℝ)⌋₊ : ℕ) : ℝ) / (N : ℝ) := by
            simp only [scaledCount, hDbar_filt s, hEcard s]
          rw [h1]
          have hfloor_le : (⌊γ * ((D.filter fun i => x' i = s).card : ℝ)⌋₊ : ℝ) ≤
              γ * ((D.filter fun i => x' i = s).card : ℝ) :=
            Nat.floor_le (mul_nonneg hγ_pos.le (Nat.cast_nonneg _))
          have hlt_floor : γ * ((D.filter fun i => x' i = s).card : ℝ) <
              (⌊γ * ((D.filter fun i => x' i = s).card : ℝ)⌋₊ : ℝ) + 1 :=
            Nat.lt_floor_add_one _
          constructor
          · unfold scaledCount
            rw [← mul_div_assoc, ← sub_div]
            exact div_le_div_of_nonneg_right (by linarith) hN_pos.le
          · unfold scaledCount
            rw [← mul_div_assoc]
            exact div_le_div_of_nonneg_right hfloor_le hN_pos.le
        have hfr_bounds :
            γ * frac D - (Fintype.card S : ℝ) / (N : ℝ) ≤ frac Dbar ∧
            frac Dbar ≤ γ * frac D := by
          rw [← sum_scaledCount x' D, ← sum_scaledCount x' Dbar]
          constructor
          · calc γ * ∑ s : S, scaledCount x' D s - (Fintype.card S : ℝ) / (N : ℝ)
                = ∑ s : S, (γ * scaledCount x' D s - 1 / (N : ℝ)) := by
                    rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_const, Finset.card_univ,
                      nsmul_eq_mul, mul_one_div]
              _ ≤ ∑ s : S, scaledCount x' Dbar s :=
                    Finset.sum_le_sum fun s _ => (hsc_bounds s).1
          · calc ∑ s : S, scaledCount x' Dbar s
                ≤ ∑ s : S, γ * scaledCount x' D s :=
                    Finset.sum_le_sum fun s _ => (hsc_bounds s).2
              _ = γ * ∑ s : S, scaledCount x' D s := (Finset.mul_sum _ _ _).symm
        have hγ_fr : γ * frac D =
            frac D + slack α y x' D / beta α - (Fintype.card S : ℝ) / (beta α * (N : ℝ)) := by
          dsimp [γ]
          field_simp [hfrD_pos.ne', hbeta_pos.ne', hN_pos.ne']
          ring
        have hslack_Dbar : 0 ≤ slack α y x' Dbar := by
          have hfr_upper : frac Dbar ≤
              1 - (1 / (2 * beta α)) * l1Dev y x' D - (Fintype.card S : ℝ) / (beta α * (N : ℝ)) := by
            have h1 : frac Dbar ≤ frac D + slack α y x' D / beta α -
                (Fintype.card S : ℝ) / (beta α * (N : ℝ)) := by linarith [hfr_bounds.2, hγ_fr]
            have h2 : frac D + slack α y x' D / beta α =
                1 - (1 / (2 * beta α)) * l1Dev y x' D := by
              unfold slack
              field_simp [hbeta_pos.ne']
              ring
            linarith
          have hl1_diff : l1Dev y x' D - l1Dev y x' Dbar ≥ -2 * (Fintype.card S : ℝ) / (N : ℝ) := by
            have h1 : γ * l1Dev y x' D ≤ l1Dev y x' D :=
              mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ => abs_nonneg _) hγ_lt1.le
            have h2 : l1Dev y x' Dbar - γ * l1Dev y x' D ≤
                (∑ s : S, |γ * scaledCount x' D s - scaledCount x' Dbar s|) +
                  |γ * frac D - frac Dbar| * ∑ s : S, muStar y s := by
              have hγ_l1 : γ * l1Dev y x' D =
                  ∑ s : S, |γ * scaledCount x' D s - γ * frac D * muStar y s| := by
                unfold l1Dev
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun s _ => ?_
                calc γ * |scaledCount x' D s - frac D * muStar y s|
                    = |γ| * |scaledCount x' D s - frac D * muStar y s| := by
                        rw [abs_of_nonneg hγ_pos.le]
                  _ = |γ * (scaledCount x' D s - frac D * muStar y s)| := (abs_mul _ _).symm
                  _ = |γ * scaledCount x' D s - γ * frac D * muStar y s| := by congr 1; ring
              rw [hγ_l1]
              unfold l1Dev
              rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_le_sum fun s _ => ?_
              have htri1 : |scaledCount x' Dbar s - frac Dbar * muStar y s| -
                  |γ * scaledCount x' D s - γ * frac D * muStar y s| ≤
                  |(γ * scaledCount x' D s - scaledCount x' Dbar s) -
                    (γ * frac D - frac Dbar) * muStar y s| := by
                have h := abs_sub_abs_le_abs_sub
                  (scaledCount x' Dbar s - frac Dbar * muStar y s)
                  (γ * scaledCount x' D s - γ * frac D * muStar y s)
                have habs_eq :
                    |(scaledCount x' Dbar s - frac Dbar * muStar y s) -
                      (γ * scaledCount x' D s - γ * frac D * muStar y s)| =
                    |(γ * scaledCount x' D s - scaledCount x' Dbar s) -
                      (γ * frac D - frac Dbar) * muStar y s| := by
                  rw [abs_sub_comm]
                  congr 1; ring
                rwa [habs_eq] at h
              have htri2 : |(γ * scaledCount x' D s - scaledCount x' Dbar s) -
                  (γ * frac D - frac Dbar) * muStar y s| ≤
                  |γ * scaledCount x' D s - scaledCount x' Dbar s| +
                    |γ * frac D - frac Dbar| * muStar y s := by
                calc |(γ * scaledCount x' D s - scaledCount x' Dbar s) -
                      (γ * frac D - frac Dbar) * muStar y s|
                    ≤ |γ * scaledCount x' D s - scaledCount x' Dbar s| +
                        |(γ * frac D - frac Dbar) * muStar y s| := abs_sub _ _
                  _ = |γ * scaledCount x' D s - scaledCount x' Dbar s| +
                        |γ * frac D - frac Dbar| * muStar y s := by
                        rw [abs_mul, abs_of_nonneg (muStar_nonneg hF.2.2.2 s)]
              linarith
            have h3 : ∑ s : S, |γ * scaledCount x' D s - scaledCount x' Dbar s| ≤
                (Fintype.card S : ℝ) / (N : ℝ) := by
              calc ∑ s : S, |γ * scaledCount x' D s - scaledCount x' Dbar s|
                  ≤ ∑ _s : S, (1 / (N : ℝ)) := by
                      refine Finset.sum_le_sum fun s _ => ?_
                      rw [abs_of_nonneg (by linarith [(hsc_bounds s).2])]
                      linarith [(hsc_bounds s).1]
                _ = (Fintype.card S : ℝ) / (N : ℝ) := by
                      simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
            have h4 : |γ * frac D - frac Dbar| ≤ (Fintype.card S : ℝ) / (N : ℝ) := by
              rw [abs_of_nonneg (by linarith [hfr_bounds.2])]
              linarith [hfr_bounds.1]
            rw [muStar_sum_one hF, mul_one] at h2
            have h2s : -2 * (Fintype.card S : ℝ) / (N : ℝ) =
                -((Fintype.card S : ℝ) / (N : ℝ) + (Fintype.card S : ℝ) / (N : ℝ)) := by ring
            linarith
          unfold slack
          have hmul : beta α * (1 - frac Dbar) ≥
              1 / 2 * l1Dev y x' D + (Fintype.card S : ℝ) / (N : ℝ) := by
            have h1 : (1 / (2 * beta α)) * l1Dev y x' D +
                (Fintype.card S : ℝ) / (beta α * (N : ℝ)) ≤ 1 - frac Dbar := by linarith
            have h2 := mul_le_mul_of_nonneg_left h1 hbeta_pos.le
            have hcalc : beta α * ((1 / (2 * beta α)) * l1Dev y x' D +
                (Fintype.card S : ℝ) / (beta α * (N : ℝ))) =
                1 / 2 * l1Dev y x' D + (Fintype.card S : ℝ) / (N : ℝ) := by
              field_simp [hbeta_pos.ne', hN_pos.ne']
            linarith
          have hhalf : 1 / 2 * (-2 * (Fintype.card S : ℝ) / (N : ℝ)) =
              -((Fintype.card S : ℝ) / (N : ℝ)) := by ring
          linarith
        have hDbar_le_D' : Dbar.card ≤ D'.card := hbr.2.2 Dbar hDbar_sub hslack_Dbar
        have hfr_Dbar_le : frac Dbar ≤ frac D' := by
          unfold frac
          exact div_le_div_of_nonneg_right (by exact_mod_cast hDbar_le_D') hN_pos.le
        have hdiff_le : frac D - frac D' ≤ (1 / beta α) * (-slack α y x' D) + K / (N : ℝ) := by
          have hneg_div : -slack α y x' D / beta α = -(slack α y x' D / beta α) := by ring
          have h1 : frac D - frac Dbar ≤
              (-slack α y x' D) / beta α + (Fintype.card S : ℝ) / (beta α * (N : ℝ)) +
                (Fintype.card S : ℝ) / (N : ℝ) := by
            linarith [hfr_bounds.1, hγ_fr, hneg_div]
          have h2 : (-slack α y x' D) / beta α + (Fintype.card S : ℝ) / (beta α * (N : ℝ)) +
              (Fintype.card S : ℝ) / (N : ℝ) =
              (1 / beta α) * (-slack α y x' D) + K / (N : ℝ) := by
            dsimp [K]; field_simp [hbeta_pos.ne', hN_pos.ne']; ring
          linarith
        exact max_le hdiff_le hRHS_nn

private lemma step2_coupling {N : ℕ} (M : SingleArmMDP S) {α : ℝ} {y : S → Bool → ℝ}
    (x : Fin N → S) (D : Finset (Fin N)) (Ahat A : Fin N → Bool) :
    ∑ x', stepProb M x A x' * max (-slack α y x' D) 0 ≤
      frac (D \ D.filter fun i => A i = Ahat i) +
      ∑ x', stepProb M x (followOn D Ahat A) x' * max (-slack α y x' D) 0 := by
  let D' : Finset (Fin N) := D.filter fun i => A i = Ahat i
  let A2 : Fin N → Bool := followOn D Ahat A
  have hD'_sub : D' ⊆ D := Finset.filter_subset _ _
  have hA_agree : ∀ i ∈ D', A i = A2 i := by
    intro i hi
    have hmem := Finset.mem_filter.mp hi
    simp [A2, followOn, hmem.1, hmem.2]
  have hpt : ∀ p : (Fin N → S) × (Fin N → S),
      max (-slack α y p.1 D) 0 ≤
        frac (D \ D') + max (-slack α y (swapOn D' p).2 D) 0 := by
    intro p
    set x₂ := (swapOn D' p).2
    have hagree : ∀ i ∈ D', p.1 i = x₂ i := fun i hi => by simp [x₂, swapOn, hi]
    have hslack_diff : -slack α y p.1 D + slack α y x₂ D ≤ frac (D \ D') := by
      have h1 : -slack α y p.1 D + slack α y x₂ D = 1 / 2 * (l1Dev y p.1 D - l1Dev y x₂ D) := by
        unfold slack; ring
      rw [h1]
      have hl1 : l1Dev y p.1 D - l1Dev y x₂ D ≤ 2 * frac (D \ D') := by
        calc l1Dev y p.1 D - l1Dev y x₂ D
            = ∑ s : S, (|scaledCount p.1 D s - frac D * muStar y s| -
                |scaledCount x₂ D s - frac D * muStar y s|) := by
                unfold l1Dev; rw [Finset.sum_sub_distrib]
          _ ≤ ∑ s : S, |scaledCount p.1 D s - scaledCount x₂ D s| := by
                refine Finset.sum_le_sum fun s _ => ?_
                have h := abs_sub_abs_le_abs_sub
                  (scaledCount p.1 D s - frac D * muStar y s)
                  (scaledCount x₂ D s - frac D * muStar y s)
                simpa [sub_sub_sub_cancel_right] using h
          _ = ∑ s : S, |scaledCount p.1 (D \ D') s - scaledCount x₂ (D \ D') s| :=
                Finset.sum_congr rfl fun s _ => by rw [scaledCount_sub_agree hD'_sub hagree s]
          _ ≤ ∑ s : S, (|scaledCount p.1 (D \ D') s| + |scaledCount x₂ (D \ D') s|) :=
                Finset.sum_le_sum fun s _ => abs_sub _ _
          _ = (∑ s : S, scaledCount p.1 (D \ D') s) + ∑ s : S, scaledCount x₂ (D \ D') s := by
                rw [Finset.sum_add_distrib]
                congr 1
                · exact Finset.sum_congr rfl fun s _ => abs_of_nonneg (scaledCount_nonneg _ _ s)
                · exact Finset.sum_congr rfl fun s _ => abs_of_nonneg (scaledCount_nonneg _ _ s)
          _ = 2 * frac (D \ D') := by rw [sum_scaledCount, sum_scaledCount]; ring
      linarith
    have hfr_nn : 0 ≤ frac (D \ D') := by unfold frac; positivity
    exact max_le (by linarith [le_max_left (-slack α y x₂ D) 0])
      (add_nonneg hfr_nn (le_max_right _ _))
  calc ∑ x', stepProb M x A x' * max (-slack α y x' D) 0
      = ∑ p : (Fin N → S) × (Fin N → S),
          stepProb M x A p.1 * stepProb M x A2 p.2 * max (-slack α y p.1 D) 0 := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun x₁ _ => ?_
          have h : ∑ x₂ : Fin N → S,
              stepProb M x A x₁ * stepProb M x A2 x₂ * max (-slack α y x₁ D) 0 =
              (∑ x₂ : Fin N → S, stepProb M x A2 x₂) *
                (stepProb M x A x₁ * max (-slack α y x₁ D) 0) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun x₂ _ => by ring
          rw [h, stepProb_sum_one, one_mul]
    _ ≤ ∑ p : (Fin N → S) × (Fin N → S),
          stepProb M x A p.1 * stepProb M x A2 p.2 *
            (frac (D \ D') + max (-slack α y (swapOn D' p).2 D) 0) :=
          Finset.sum_le_sum fun p _ =>
            mul_le_mul_of_nonneg_left (hpt p)
              (mul_nonneg (stepProb_nonneg M x A p.1) (stepProb_nonneg M x A2 p.2))
    _ = (∑ p : (Fin N → S) × (Fin N → S), stepProb M x A p.1 * stepProb M x A2 p.2) *
          frac (D \ D') +
        ∑ p : (Fin N → S) × (Fin N → S),
          stepProb M x A p.1 * stepProb M x A2 p.2 * max (-slack α y (swapOn D' p).2 D) 0 := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    _ = frac (D \ D') +
        ∑ p : (Fin N → S) × (Fin N → S),
          stepProb M x A (swapOn D' p).1 * stepProb M x A2 (swapOn D' p).2 *
            max (-slack α y (swapOn D' p).2 D) 0 := by
          congr 1
          · have hsum1 : ∑ p : (Fin N → S) × (Fin N → S),
                stepProb M x A p.1 * stepProb M x A2 p.2 = 1 := by
              rw [Fintype.sum_prod_type]
              simp_rw [← Finset.mul_sum, stepProb_sum_one, mul_one]
              exact stepProb_sum_one M x A
            rw [hsum1, one_mul]
          · exact Finset.sum_congr rfl fun p _ => by rw [stepProb_mul_swapOn M x hA_agree p]
    _ = frac (D \ D') +
        ∑ p : (Fin N → S) × (Fin N → S),
          stepProb M x A p.1 * stepProb M x A2 p.2 * max (-slack α y p.2 D) 0 := by
          congr 1
          exact Equiv.sum_comp (swapOn D') fun p =>
            stepProb M x A p.1 * stepProb M x A2 p.2 * max (-slack α y p.2 D) 0
    _ = frac (D \ D') + ∑ x', stepProb M x A2 x' * max (-slack α y x' D) 0 := by
          congr 1
          rw [Fintype.sum_prod_type, Finset.sum_comm]
          refine Finset.sum_congr rfl fun x₂ _ => ?_
          have h : ∑ x₁ : Fin N → S,
              stepProb M x A x₁ * stepProb M x A2 x₂ * max (-slack α y x₂ D) 0 =
              (∑ x₁ : Fin N → S, stepProb M x A x₁) *
                (stepProb M x A2 x₂ * max (-slack α y x₂ D) 0) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun x₁ _ => by ring
          rw [h, stepProb_sum_one, one_mul]

end Helpers

theorem solution {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    (M : SingleArmMDP S) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {y : S → Bool → ℝ} (hy : IsLPOptimal M α y) (hU : IsAperiodicUnichain (Ppi M y))
    {N k : ℕ} (hN : 1 ≤ N) (hk : (k : ℝ) = α * N)
    (sel : (Fin N → S) → Finset (Fin N) → Finset (Fin N) → ℝ)
    (hsel : IsSetExpansionSelector α y sel)
    (rect : (Fin N → S) → Finset (Fin N) → (Fin N → Bool) → (Fin N → Bool) → ℝ)
    (hrect : IsRectifier k rect)
    (x : Fin N → S) (Dprev D : Finset (Fin N)) (hD : 0 < sel x Dprev D) :
    ∑ Ahat, idealLaw y x Ahat * ∑ A, rect x D Ahat A *
        ∑ x', stepProb M x A x' * ∑ D', sel x' D D' * max (frac D - frac D') 0 ≤
      (Real.sqrt (Fintype.card S) + 1) / (beta α * Real.sqrt N) +
        (1 + (beta α + 1) * Fintype.card S) / (beta α * N) := by
  have hF := hy.1
  have hy0 := hF.2.2.2
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hbeta_pos : 0 < beta α := lt_min hα0 (by linarith)
  have hslack_D : 0 ≤ slack α y x D := by
    have hs := hsel.2 x Dprev D hD
    by_cases hpos : 0 < slack α y x Dprev
    · exact (hs.1 hpos).2.1
    · exact (hs.2 hpos).2.1
  set K : ℝ := (1 + 1 / beta α) * (Fintype.card S : ℝ)
  have hD'_sum : ∀ x' : Fin N → S,
      ∑ D', sel x' D D' * max (frac D - frac D') 0 ≤
        (1 / beta α) * max (-slack α y x' D) 0 + K / (N : ℝ) := by
    intro x'
    calc ∑ D', sel x' D D' * max (frac D - frac D') 0
        ≤ ∑ D', sel x' D D' * ((1 / beta α) * max (-slack α y x' D) 0 + K / (N : ℝ)) := by
            refine Finset.sum_le_sum fun D' _ => ?_
            by_cases hpos : 0 < sel x' D D'
            · exact mul_le_mul_of_nonneg_left (step1_det hα0 hα1 hF hN hsel x' D D' hpos) hpos.le
            · have h0 : sel x' D D' = 0 := le_antisymm (not_lt.mp hpos) (hsel.1.1 x' D D')
              simp [h0]
      _ = (1 / beta α) * max (-slack α y x' D) 0 + K / (N : ℝ) := by
            rw [← Finset.sum_mul, hsel.1.2 x' D, one_mul]
  let aOut0 : Fin N → Bool := fun _ => false
  have hindep : ∀ (Ahat A : Fin N → Bool),
      ∑ x', stepProb M x (followOn D Ahat A) x' * max (-slack α y x' D) 0 =
        ∑ x', stepProb M x (followOn D Ahat aOut0) x' * max (-slack α y x' D) 0 := by
    intro Ahat A
    refine stepProb_expect_eq_of_agree M x (D := D)
      (fun i hi => by simp [followOn, hi]) ?_
    intro x₁ x₂ hagree
    have hsc : ∀ s, scaledCount x₁ D s = scaledCount x₂ D s := by
      intro s
      have hfilt : (D.filter fun i => x₁ i = s) = (D.filter fun i => x₂ i = s) :=
        Finset.filter_congr fun i hi => by rw [hagree i hi]
      simp [scaledCount, hfilt]
    have hl1 : l1Dev y x₁ D = l1Dev y x₂ D := by
      unfold l1Dev
      exact Finset.sum_congr rfl fun s _ => by rw [hsc s]
    simp [slack, hl1]
  have hterm1 :
      ∑ Ahat, idealLaw y x Ahat * ∑ A, rect x D Ahat A *
          frac (D \ D.filter fun i => A i = Ahat i) ≤
        1 / Real.sqrt N + 1 / (N : ℝ) :=
    FocusSetRB.lemma_3 M hα0 hα1 hy hU hN hk sel hsel rect hrect x Dprev D hD
  have hterm2 :
      ∑ Ahat, idealLaw y x Ahat *
          ∑ x', stepProb M x (followOn D Ahat aOut0) x' * max (-slack α y x' D) 0 ≤
        Real.sqrt (Fintype.card S) / Real.sqrt N := by
    have hpt : ∀ x' : Fin N → S,
        max (-slack α y x' D) 0 ≤ 1 / 2 * max (l1Dev y x' D - l1Dev y x D) 0 := by
      intro x'
      have h1 : -slack α y x' D ≤ 1 / 2 * (l1Dev y x' D - l1Dev y x D) := by
        unfold slack at hslack_D ⊢
        linarith
      exact max_le (by linarith [le_max_left (l1Dev y x' D - l1Dev y x D) 0])
        (mul_nonneg (by norm_num) (le_max_right _ _))
    have h13 := FocusSetRB.lemma_13 M hα0 hα1 hy hU hN x D aOut0
    calc ∑ Ahat, idealLaw y x Ahat *
            ∑ x', stepProb M x (followOn D Ahat aOut0) x' * max (-slack α y x' D) 0
        ≤ ∑ Ahat, idealLaw y x Ahat *
            ∑ x', stepProb M x (followOn D Ahat aOut0) x' *
              (1 / 2 * max (l1Dev y x' D - l1Dev y x D) 0) :=
          Finset.sum_le_sum fun Ahat _ =>
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun x' _ =>
                mul_le_mul_of_nonneg_left (hpt x') (stepProb_nonneg M x _ x'))
              (idealLaw_nonneg hy0 x Ahat)
      _ = 1 / 2 * (∑ Ahat, idealLaw y x Ahat *
            ∑ x', stepProb M x (followOn D Ahat aOut0) x' *
              max (l1Dev y x' D - l1Dev y x D) 0) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun Ahat _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x' _ => by ring
      _ ≤ 1 / 2 * (2 * Real.sqrt (Fintype.card S) / Real.sqrt N) :=
          mul_le_mul_of_nonneg_left h13 (by norm_num)
      _ = Real.sqrt (Fintype.card S) / Real.sqrt N := by ring
  have hstep_exp :
      ∑ Ahat, idealLaw y x Ahat * ∑ A, rect x D Ahat A *
          ∑ x', stepProb M x A x' * max (-slack α y x' D) 0 ≤
        (1 / Real.sqrt N + 1 / (N : ℝ)) + Real.sqrt (Fintype.card S) / Real.sqrt N := by
    calc ∑ Ahat, idealLaw y x Ahat * ∑ A, rect x D Ahat A *
            ∑ x', stepProb M x A x' * max (-slack α y x' D) 0
        ≤ ∑ Ahat, idealLaw y x Ahat * ∑ A, rect x D Ahat A *
            (frac (D \ D.filter fun i => A i = Ahat i) +
              ∑ x', stepProb M x (followOn D Ahat aOut0) x' * max (-slack α y x' D) 0) := by
            refine Finset.sum_le_sum fun Ahat _ =>
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum fun A _ =>
                  mul_le_mul_of_nonneg_left ?_ (hrect.1 x D Ahat A))
                (idealLaw_nonneg hy0 x Ahat)
            rw [← hindep Ahat A]
            exact step2_coupling M x D Ahat A
      _ = (∑ Ahat, idealLaw y x Ahat * ∑ A, rect x D Ahat A *
              frac (D \ D.filter fun i => A i = Ahat i)) +
          ∑ Ahat, idealLaw y x Ahat *
              ∑ x', stepProb M x (followOn D Ahat aOut0) x' * max (-slack α y x' D) 0 := by
            simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hrect.2.1 x D, one_mul,
              mul_add, Finset.sum_add_distrib]
      _ ≤ (1 / Real.sqrt N + 1 / (N : ℝ)) + Real.sqrt (Fintype.card S) / Real.sqrt N :=
            add_le_add hterm1 hterm2
  have hideal1 : ∑ Ahat, idealLaw y x Ahat = 1 := by
    unfold idealLaw
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one fun i _ => piBar_sum_one (x i)
  calc ∑ Ahat, idealLaw y x Ahat * ∑ A, rect x D Ahat A *
          ∑ x', stepProb M x A x' * ∑ D', sel x' D D' * max (frac D - frac D') 0
      ≤ ∑ Ahat, idealLaw y x Ahat * ∑ A, rect x D Ahat A *
          ∑ x', stepProb M x A x' * ((1 / beta α) * max (-slack α y x' D) 0 + K / (N : ℝ)) :=
        Finset.sum_le_sum fun Ahat _ =>
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun A _ =>
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum fun x' _ =>
                  mul_le_mul_of_nonneg_left (hD'_sum x') (stepProb_nonneg M x A x'))
                (hrect.1 x D Ahat A))
            (idealLaw_nonneg hy0 x Ahat)
    _ = (1 / beta α) * (∑ Ahat, idealLaw y x Ahat * ∑ A, rect x D Ahat A *
          ∑ x', stepProb M x A x' * max (-slack α y x' D) 0) + K / (N : ℝ) := by
        have hinner : ∀ (Ahat A : Fin N → Bool),
            ∑ x', stepProb M x A x' * ((1 / beta α) * max (-slack α y x' D) 0 + K / (N : ℝ)) =
              (1 / beta α) * (∑ x', stepProb M x A x' * max (-slack α y x' D) 0) + K / (N : ℝ) := by
          intro Ahat A
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, stepProb_sum_one, one_mul]
          congr 1
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun x' _ => by ring
        have hmid : ∀ Ahat : Fin N → Bool,
            ∑ A, rect x D Ahat A *
                ∑ x', stepProb M x A x' * ((1 / beta α) * max (-slack α y x' D) 0 + K / (N : ℝ)) =
              (1 / beta α) * (∑ A, rect x D Ahat A *
                ∑ x', stepProb M x A x' * max (-slack α y x' D) 0) + K / (N : ℝ) := by
          intro Ahat
          simp_rw [hinner Ahat, mul_add, Finset.sum_add_distrib]
          rw [← Finset.sum_mul, hrect.2.1 x D Ahat, one_mul]
          congr 1
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun A _ => by ring
        simp_rw [hmid, mul_add, Finset.sum_add_distrib]
        rw [← Finset.sum_mul, hideal1, one_mul]
        congr 1
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun Ahat _ => by ring
    _ ≤ (1 / beta α) * ((1 / Real.sqrt N + 1 / (N : ℝ)) +
          Real.sqrt (Fintype.card S) / Real.sqrt N) + K / (N : ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_left hstep_exp (by positivity)) le_rfl
    _ = (Real.sqrt (Fintype.card S) + 1) / (beta α * Real.sqrt N) +
          (1 + (beta α + 1) * Fintype.card S) / (beta α * N) := by
        dsimp [K]
        have hsqN : Real.sqrt N ≠ 0 := (Real.sqrt_pos.mpr hN_pos).ne'
        field_simp [hbeta_pos.ne', hN_pos.ne', hsqN]
        ring
