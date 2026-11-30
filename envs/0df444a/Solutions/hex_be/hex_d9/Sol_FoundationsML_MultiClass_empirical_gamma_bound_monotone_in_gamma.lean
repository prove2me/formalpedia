-- Prove2me | solution 1 for FoundationsML.MultiClass.empirical_gamma_bound_monotone_in_gamma
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:16:00.223516+00:00
-- url     : https://prove2.me/submissions/f89259bb-74a3-4c89-ad0f-25ca7ccb86b8

import Mathlib

namespace KPGAux

noncomputable def U (n : ℕ) (γ δ : ℝ) : ℝ := (n : ℝ) ^ (1 - γ / 2) * δ ^ γ

lemma U_pos {n : ℕ} (hn : 1 ≤ n) (γ : ℝ) {δ : ℝ} (hδ : 0 < δ) : 0 < U n γ δ := by
  have : (0 : ℝ) < n := by exact_mod_cast hn
  unfold U; positivity

lemma cond_iff {n : ℕ} (hn : 1 ≤ n) (p : ℝ → ℝ) (γ δ : ℝ) :
    δ ^ γ * p δ ≤ (n : ℝ) ^ (-1 + γ / 2) ↔ U n γ δ * p δ ≤ 1 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hc : (0 : ℝ) < (n : ℝ) ^ (1 - γ / 2) := by positivity
  have h1 : (n : ℝ) ^ (1 - γ / 2) * (n : ℝ) ^ (-1 + γ / 2) = 1 := by
    rw [← Real.rpow_add hn0]; norm_num
  unfold U
  rw [mul_assoc]
  constructor
  · intro h
    calc (n : ℝ) ^ (1 - γ / 2) * (δ ^ γ * p δ) ≤ (n : ℝ) ^ (1 - γ / 2) * (n : ℝ) ^ (-1 + γ / 2) :=
          mul_le_mul_of_nonneg_left h hc.le
      _ = 1 := h1
  · intro h
    have : (n : ℝ) ^ (1 - γ / 2) * (δ ^ γ * p δ) ≤ (n : ℝ) ^ (1 - γ / 2) * (n : ℝ) ^ (-1 + γ / 2) := by
      rw [h1]; exact h
    exact le_of_mul_le_mul_left this hc

lemma U_anti {n : ℕ} (hn : 1 ≤ n) {γ₁ γ₂ δ : ℝ} (hγ : γ₁ ≤ γ₂) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    U n γ₂ δ ≤ U n γ₁ δ := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have e : U n γ₂ δ = U n γ₁ δ * ((n : ℝ) ^ (-(γ₂ - γ₁) / 2) * δ ^ (γ₂ - γ₁)) := by
    unfold U
    rw [show 1 - γ₂ / 2 = (1 - γ₁ / 2) + (-(γ₂ - γ₁) / 2) by ring, Real.rpow_add hn0,
      show γ₂ = γ₁ + (γ₂ - γ₁) by ring, Real.rpow_add hδ0]
    ring_nf
  rw [e]
  apply mul_le_of_le_one_right (U_pos hn γ₁ hδ0).le
  apply mul_le_one₀
  · exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn) (by linarith)
  · positivity
  · exact Real.rpow_le_one hδ0.le hδ1 (by linarith)

lemma U_cont (n : ℕ) (γ : ℝ) {δ : ℝ} (hδ : 0 < δ) : ContinuousAt (U n γ) δ := by
  unfold U
  exact continuousAt_const.mul (Real.continuousAt_rpow_const _ _ (Or.inl hδ.ne'))

end KPGAux

open KPGAux

theorem solution (n : ℕ) (hn : 1 ≤ n) (p : ℝ → ℝ) (hp : Monotone p) (hp1 : ∀ δ, p δ ≤ 1) :
    (∀ γ ∈ Set.Ioc (0 : ℝ) 1,
      0 < sSup {δ ∈ Set.Ioo (0 : ℝ) 1 | δ ^ γ * p δ ≤ (n : ℝ) ^ (-1 + γ / 2)} ∧
      sSup {δ ∈ Set.Ioo (0 : ℝ) 1 | δ ^ γ * p δ ≤ (n : ℝ) ^ (-1 + γ / 2)} ≤ 1) ∧
    MonotoneOn (fun γ : ℝ => 1 / ((n : ℝ) ^ (1 - γ / 2) *
      (sSup {δ ∈ Set.Ioo (0 : ℝ) 1 | δ ^ γ * p δ ≤ (n : ℝ) ^ (-1 + γ / 2)}) ^ γ))
      (Set.Ioc 0 1) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set S : ℝ → Set ℝ := fun γ => {δ ∈ Set.Ioo (0 : ℝ) 1 | δ ^ γ * p δ ≤ (n : ℝ) ^ (-1 + γ / 2)}
    with hS
  have hmem : ∀ γ δ, δ ∈ S γ ↔ δ ∈ Set.Ioo (0 : ℝ) 1 ∧ U n γ δ * p δ ≤ 1 := fun γ δ => by
    simp only [hS, Set.mem_setOf_eq]; rw [cond_iff hn p]
  have hbdd : ∀ γ, BddAbove (S γ) := fun γ => ⟨1, fun x hx => hx.1.2.le⟩
  -- nonemptiness: a small point
  have hne : ∀ γ ∈ Set.Ioc (0 : ℝ) 1, ∃ δ₀, 0 < δ₀ ∧ δ₀ ∈ S γ := by
    intro γ hγ
    have hγ0 := hγ.1
    set δ₀ := (1 / 2 : ℝ) * (n : ℝ) ^ (-1 / γ)
    have hr : (n : ℝ) ^ (-1 / γ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hn1 (div_nonpos_of_nonpos_of_nonneg (by norm_num) hγ0.le)
    have hd0 : 0 < δ₀ := by positivity
    have hd1 : δ₀ < 1 := by show (1 / 2 : ℝ) * _ < 1; linarith
    refine ⟨δ₀, hd0, ⟨hd0, hd1⟩, ?_⟩
    have hpow : δ₀ ^ γ = (1 / 2 : ℝ) ^ γ * (n : ℝ) ^ (-1 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hn0.le]
      congr 2; field_simp
    have h12 : (1 / 2 : ℝ) ^ γ ≤ 1 := Real.rpow_le_one (by norm_num) (by norm_num) hγ0.le
    have hnn : (n : ℝ) ^ (-1 : ℝ) ≤ (n : ℝ) ^ (-1 + γ / 2) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    have hpos : 0 ≤ δ₀ ^ γ := by positivity
    calc δ₀ ^ γ * p δ₀ ≤ δ₀ ^ γ * 1 := mul_le_mul_of_nonneg_left (hp1 _) hpos
      _ = (1 / 2 : ℝ) ^ γ * (n : ℝ) ^ (-1 : ℝ) := by rw [mul_one, hpow]
      _ ≤ 1 * (n : ℝ) ^ (-1 : ℝ) := mul_le_mul_of_nonneg_right h12 (by positivity)
      _ ≤ _ := by rw [one_mul]; exact hnn
  have hpos : ∀ γ ∈ Set.Ioc (0 : ℝ) 1, 0 < sSup (S γ) := fun γ hγ => by
    obtain ⟨δ₀, h0, hm⟩ := hne γ hγ
    exact lt_of_lt_of_le h0 (le_csSup (hbdd γ) hm)
  have hle : ∀ γ ∈ Set.Ioc (0 : ℝ) 1, sSup (S γ) ≤ 1 := fun γ hγ => by
    obtain ⟨δ₀, h0, hm⟩ := hne γ hγ
    exact csSup_le ⟨δ₀, hm⟩ (fun x hx => hx.1.2.le)
  refine ⟨fun γ hγ => ⟨hpos γ hγ, hle γ hγ⟩, ?_⟩
  intro γ₁ hγ₁ γ₂ hγ₂ h12
  show 1 / U n γ₁ (sSup (S γ₁)) ≤ 1 / U n γ₂ (sSup (S γ₂))
  set d₁ := sSup (S γ₁)
  set d₂ := sSup (S γ₂)
  have hd1 := hpos γ₁ hγ₁
  have hd2 := hpos γ₂ hγ₂
  -- inclusion S γ₁ ⊆ S γ₂
  have hsub : S γ₁ ⊆ S γ₂ := by
    intro δ hδ
    rw [hmem] at hδ ⊢
    refine ⟨hδ.1, ?_⟩
    by_cases hpd : p δ ≤ 0
    · have := U_pos hn γ₂ hδ.1.1; nlinarith
    · push Not at hpd
      calc U n γ₂ δ * p δ ≤ U n γ₁ δ * p δ :=
            mul_le_mul_of_nonneg_right (U_anti hn h12 hδ.1.1 hδ.1.2.le) hpd.le
        _ ≤ 1 := hδ.2
  obtain ⟨δ₀, _, hδ₀⟩ := hne γ₁ hγ₁
  have hd12 : d₁ ≤ d₂ := csSup_le_csSup (hbdd γ₂) ⟨δ₀, hδ₀⟩ hsub
  have key : U n γ₂ d₂ ≤ U n γ₁ d₁ := by
    rcases hd12.lt_or_eq with hlt | heq
    · by_contra hcon
      push Not at hcon
      set ε := (U n γ₂ d₂ - U n γ₁ d₁) / 2 with hε
      have hε0 : 0 < ε := by rw [hε]; linarith
      obtain ⟨ρ, hρ, hρU⟩ := Metric.continuousAt_iff.1 (U_cont n γ₂ hd2) ε hε0
      obtain ⟨ρ', hρ', hρU'⟩ := Metric.continuousAt_iff.1 (U_cont n γ₁ hd1) ε hε0
      obtain ⟨δ, hδS, hδlt⟩ := exists_lt_of_lt_csSup ⟨δ₀, hsub hδ₀⟩
        (show max (d₂ - ρ) d₁ < d₂ from max_lt (by linarith) hlt)
      have hδd2 : δ ≤ d₂ := le_csSup (hbdd γ₂) hδS
      have hδm := (hmem γ₂ δ).1 hδS
      set δ' := min δ (d₁ + ρ' / 2)
      have hδ'1 : d₁ < δ' := lt_min (lt_of_le_of_lt (le_max_right _ _) hδlt) (by linarith)
      have hδ'2 : δ' ≤ δ := min_le_left _ _
      have hδ'3 : δ' < 1 := lt_of_le_of_lt hδ'2 hδm.1.2
      have hδ'0 : 0 < δ' := lt_trans hd1 hδ'1
      have hnot : δ' ∉ S γ₁ := notMem_of_csSup_lt hδ'1 (hbdd γ₁)
      have hfail : 1 < U n γ₁ δ' * p δ' := by
        by_contra h; push Not at h; exact hnot ((hmem γ₁ δ').2 ⟨⟨hδ'0, hδ'3⟩, h⟩)
      have hU1 := U_pos hn γ₁ hδ'0
      have hU2 := U_pos hn γ₂ hδm.1.1
      have hp' : 0 < p δ' := by
        by_contra h; push Not at h; nlinarith
      have hpδ : p δ' ≤ p δ := hp hδ'2
      -- U γ₂ δ < U γ₁ δ'
      have hcmp : U n γ₂ δ < U n γ₁ δ' := by
        by_contra h; push Not at h
        have : U n γ₁ δ' * p δ' ≤ U n γ₂ δ * p δ :=
          mul_le_mul h hpδ hp'.le hU2.le
        linarith [hδm.2]
      have hA := hρU (show dist δ d₂ < ρ by
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith [le_max_left (d₂ - ρ) d₁])
      have hB := hρU' (show dist δ' d₁ < ρ' by
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith [min_le_right δ (d₁ + ρ' / 2)])
      rw [Real.dist_eq, abs_lt] at hA hB
      linarith [hA.1, hB.2]
    · rw [← heq]; exact U_anti hn h12 hd1 (hle γ₁ hγ₁)
  exact one_div_le_one_div_of_le (U_pos hn γ₂ hd2) key
