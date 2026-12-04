-- Prove2me | solution 1 for CrowdLastMile.feasible_P_iff
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T21:35:18.602045+00:00
-- url     : https://prove2.me/submissions/0455c55e-fa1e-49e5-947a-07fa977b6b16

import Mathlib
import Definitions.hex_cb.hex_3c.Def_CrowdLastMile_ClosedForms

open Finset CrowdLastMile

lemma CrowdLastMile_sqrt_sum_div (s : Finset ℕ) (g : ℕ → ℝ) {P : ℝ} (hP : 0 < P) :
    Real.sqrt (∑ ℓ ∈ s, (g ℓ / P) ^ 2) = Real.sqrt (∑ ℓ ∈ s, g ℓ ^ 2) / P := by
  simp_rw [div_pow]
  rw [← Finset.sum_div, Real.sqrt_div' _ (by positivity), Real.sqrt_sq hP.le]

lemma CrowdLastMile_secondTerm_eq (p : Params) {P : ℝ} (hP : 0 < P) (j : ℕ) :
    p.secondTerm P j = p.G j / P + p.F j 0 := by
  simp only [Params.secondTerm, Params.G, Params.F, CrowdLastMile_sqrt_sum_div _ _ hP,
    ← Finset.sum_div, zero_add, Finset.range_one, Finset.sum_singleton, zero_mul, Nat.sub_zero]
  field_simp
  ring

lemma CrowdLastMile_firstTerm_eq (p : Params) {P : ℝ} (hP : 0 < P) (j i : ℕ) :
    p.firstTerm P j i = -(p.E j i / P) + p.F j i := by
  simp only [Params.firstTerm, Params.E, Params.F, CrowdLastMile_sqrt_sum_div _ _ hP,
    ← Finset.sum_div]
  field_simp
  ring

lemma CrowdLastMile_first_iff (p : Params) (hE : p.HE) {P : ℝ} (hP : 0 < P) :
    p.FirstFamily P ↔ (P : WithTop ℝ) ≤ p.PBar := by
  simp only [Params.PBar, Finset.le_inf_iff, WithTop.coe_le_coe, Params.FirstFamily]
  refine forall₂_congr fun j hj => ?_
  constructor
  · intro h i hi
    obtain ⟨hi1, hi2⟩ := Finset.mem_filter.mp hi
    have h1 := h i hi1
    rw [CrowdLastMile_firstTerm_eq p hP] at h1
    rw [le_div_iff₀ (by linarith)]
    have : p.F j i - p.α ≤ p.E j i / P := by linarith
    rw [le_div_iff₀ hP] at this
    linarith
  · intro h i hi1
    rw [CrowdLastMile_firstTerm_eq p hP]
    by_cases hF : p.α - p.F j i < 0
    · have h1 := h i (Finset.mem_filter.mpr ⟨hi1, hF⟩)
      rw [le_div_iff₀ (by linarith)] at h1
      have : P * (p.F j i - p.α) / P ≤ p.E j i / P := div_le_div_of_nonneg_right h1 hP.le
      rw [mul_div_cancel_left₀ _ hP.ne'] at this
      linarith
    · have hE' := hE j hj i hi1 (by linarith)
      have : 0 ≤ p.E j i / P := div_nonneg hE' hP.le
      linarith

lemma CrowdLastMile_C1_pos (p : Params) (hV : p.Valid) : 0 < p.C1 := by
  have hm : (0 : ℝ) < p.m := by exact_mod_cast p.one_le_m
  have h1 : 0 ≤ ∑ i ∈ Icc 1 (p.m * p.q), p.μs i := Finset.sum_nonneg fun i hi => hV.μs_nonneg i hi
  have h2 : 0 < ∑ i ∈ Icc 1 p.m, p.β * Real.sqrt ((p.q : ℝ) + 1) / p.v i :=
    Finset.sum_pos (fun i hi => by
      have := hV.v_pos i hi; have := hV.β_pos; positivity) p.Icc_one_m_nonempty
  unfold Params.C1
  positivity

lemma CrowdLastMile_C2_pos (p : Params) (hV : p.Valid) : 0 < p.C2 := by
  have hm : (0 : ℝ) < p.m := by exact_mod_cast p.one_le_m
  have hne : (Icc 1 (p.m * p.q)).Nonempty :=
    nonempty_Icc.mpr (Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero
      (Nat.one_le_iff_ne_zero.mp p.one_le_m) (Nat.one_le_iff_ne_zero.mp p.hq)))
  have h := Finset.sum_pos (fun i hi => hV.μa_pos i hi) hne
  unfold Params.C2
  positivity

lemma CrowdLastMile_le_PStar_iff (p : Params) (P : ℝ) :
    P ≤ p.PStar ↔ (P : WithTop ℝ) ≤ p.PBar ∧ P ≤ p.PTilde ∧ P ≤ 1 := by
  have hle : p.PStarTop ≤ ((1 : ℝ) : WithTop ℝ) :=
    le_trans (min_le_right _ _) (min_le_right _ _)
  obtain ⟨x, hx⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top hle)
  have hPS : p.PStar = x := by simp [Params.PStar, ← hx]
  rw [hPS, ← WithTop.coe_le_coe, hx]
  simp only [Params.PStarTop, le_min_iff, WithTop.coe_le_coe]

theorem solution (p : Params) (hV : p.Valid) (hα : p.maxF0 < p.α) (hE : p.HE) (P : ℝ) :
    (∃ w : ℝ, p.Feasible P w) ↔ 0 < P ∧ p.PHat ≤ P ∧ P ≤ p.PStar := by
  have hC1 := CrowdLastMile_C1_pos p hV
  have hC2 := CrowdLastMile_C2_pos p hV
  have hN : (0 : ℝ) < p.N := by exact_mod_cast p.hN
  have hF0 : ∀ j ∈ Icc 1 p.m, 0 < p.α - p.F j 0 := fun j hj => by
    have : p.F j 0 ≤ p.maxF0 := Finset.le_sup' (fun j => p.F j 0) hj
    linarith
  have hsecond : ∀ {P : ℝ}, 0 < P → (p.SecondFamily P ↔ p.PHat ≤ P) := by
    intro P hP
    simp only [Params.SecondFamily, Params.PHat, Finset.sup'_le_iff]
    refine forall₂_congr fun j hj => ?_
    rw [CrowdLastMile_secondTerm_eq p hP, div_le_iff₀ (hF0 j hj)]
    constructor
    · intro h
      have : p.G j / P * P ≤ (p.α - p.F j 0) * P := by nlinarith
      rw [div_mul_cancel₀ _ hP.ne'] at this
      linarith
    · intro h
      have : p.G j / P ≤ p.α - p.F j 0 := by rw [div_le_iff₀ hP]; linarith
      linarith
  have hstab : ∀ {P : ℝ}, (p.Stability P ↔ P ≤ p.PTilde) := by
    intro P
    simp only [Params.Stability, Params.PTilde]
    rw [div_le_iff₀ (by positivity), le_div_iff₀ hC1]
    constructor <;> intro h <;> nlinarith
  rw [CrowdLastMile_le_PStar_iff]
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨hw.P_pos, (hsecond hw.P_pos).mp hw.second,
      (CrowdLastMile_first_iff p hE hw.P_pos).mp hw.first, hstab.mp hw.stability, hw.P_le_one⟩
  · rintro ⟨hP, hPH, hPB, hPT, hP1⟩
    refine ⟨|p.R| * p.C2 / (P * p.C1) + 1, ⟨hP, hP1, by positivity,
      (CrowdLastMile_first_iff p hE hP).mpr hPB, (hsecond hP).mpr hPH, hstab.mpr hPT, ?_⟩⟩
    simp only [Params.Participation, ge_iff_le]
    rw [div_le_div_iff₀ hN (by positivity)]
    have hR : p.R * p.C2 ≤ |p.R| * p.C2 := mul_le_mul_of_nonneg_right (le_abs_self _) hC2.le
    have : (|p.R| * p.C2 / (P * p.C1) + 1) * P * p.C1 = |p.R| * p.C2 + P * p.C1 := by
      field_simp
    rw [this]
    nlinarith [mul_pos hP hC1]
