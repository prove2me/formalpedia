-- Prove2me | solution 1 for FoundationsML.MultiClass.linf_lipschitz_data_dependent_bound_measurable
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T16:08:31.752977+00:00
-- url     : https://prove2.me/submissions/a28d85d4-7843-436f-a2db-ae96822a7c53

import Mathlib
import Theorems.hex_8f.hex_1d.Thm_FoundationsML_MultiClass_rademacher_bound_empirical_measurable_suprema
import Theorems.hex_15.hex_5a.Thm_FoundationsML_MultiClass_worst_case_rademacher_bound_from_covering_numbers

open MeasureTheory Finset

namespace T6Aux

lemma sSup_scale {α : Type} (G : Set α) (Φ Ψ : α → ℝ) (k : ℝ) (hk : 0 ≤ k)
    (h : ∀ g ∈ G, Ψ g = k * Φ g) :
    sSup (Ψ '' G) = k * sSup (Φ '' G) := by
  have e : Ψ '' G = (fun x => k • x) '' (Φ '' G) := by
    rw [Set.image_image]; exact Set.image_congr fun g hg => by rw [h g hg, smul_eq_mul]
  rw [e, Set.image_smul, Real.sSup_smul_of_nonneg hk, smul_eq_mul]

lemma rpow_32_nonneg (x : ℝ) : 0 ≤ x ^ (3 / 2 : ℝ) := by
  rcases le_or_gt 0 x with hx | hx
  · exact Real.rpow_nonneg hx _
  · rw [Real.rpow_def_of_neg hx]
    have : Real.cos (3 / 2 * Real.pi) = 0 := by
      rw [show 3 / 2 * Real.pi = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi, Real.cos_pi_div_two,
        neg_zero]
    rw [this, mul_zero]

end T6Aux

open T6Aux

theorem solution {Z : Type} [MeasurableSpace Z] (D : Measure Z) [IsProbabilityMeasure D]
    (G : Set (Z → ℝ)) (hGne : G.Nonempty) (BΨ : ℝ) (hBΨ : 0 < BΨ)
    (hGb : ∀ g ∈ G, ∀ z, g z ∈ Set.Icc (0 : ℝ) BΨ) (hGm : ∀ g ∈ G, Measurable g)
    {n c : ℕ} (hn : 1 ≤ n) (hc : 1 ≤ c)
    (hΦ : Measurable (fun S : Fin n → Z =>
      sSup ((fun g : Z → ℝ => (∫ z, g z ∂D) - (1 / (n : ℝ)) * ∑ i, g (S i)) '' G)))
    (hghost : Measurable (fun W : (Fin n → Z) × (Fin n → Z) =>
      sSup ((fun g : Z → ℝ => (1 / (n : ℝ)) * ∑ i, (g (W.2 i) - g (W.1 i))) '' G)))
    (hrad : ∀ σ : Fin n → Bool, Measurable (fun S : Fin n → Z =>
      sSup ((fun g : Z → ℝ => (1 / (n : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * g (S i)) '' G)))
    (L : ℝ) (hL : 0 < L) (R Bh : (Fin n → Z) → ℝ) (hR : ∀ S, 0 < R S) (hBh : ∀ S, 0 ≤ Bh S)
    (hBpsi : ∀ S : Fin n → Z, ∀ g ∈ G,
      Real.sqrt ((1 / n) * ∑ i, g (S i) ^ 2) ≤ 2 * Real.exp 1 * Bh S * n * c * L)
    (hcov : ∀ S : Fin n → Z, ∀ ε > 4 * L * R S,
      ∃ C : Finset (Fin n → ℝ), ∀ g ∈ G, ∃ v ∈ C, ∀ i, |g (S i) - v i| ≤ ε)
    (hlog : ∀ S : Fin n → Z,
      let Ncov : ℝ → ℕ := fun δ => sInf {m | ∃ C : Finset (Fin n → ℝ), C.card = m ∧
        ∀ g ∈ G, ∃ v ∈ C, ∀ i, |g (S i) - v i| ≤ δ}
      ∀ ε > 4 * L * R S, Real.log (Ncov ε) ≤
        16 * n * c * L ^ 2 * R S ^ 2 / ε ^ 2 * Real.log (2 * Real.exp 1 * Bh S * n * c * L / ε))
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤ (Measure.pi (fun _ : Fin n => D)
      {S : Fin n → Z | ∀ g ∈ G, (∫ z, g z ∂D) - (1 / (n : ℝ)) * ∑ i, g (S i)
        - 3 * BΨ * Real.sqrt (Real.log (2 / δ) / (2 * n)) ≤
        27 * L * Real.sqrt c * R S * (1 + Real.logb 2 (2 * Bh S * n * Real.sqrt c / R S) ^ (3 / 2 : ℝ))}).toReal := by
  classical
  have hn0 : 0 < n := hn
  set k : ℝ := 1 / BΨ with hk
  have hk0 : 0 < k := by positivity
  let sc : (Z → ℝ) → (Z → ℝ) := fun g z => k * g z
  set G' := sc '' G with hG'
  -- scaling identities
  have hΦ' : Measurable (fun S : Fin n → Z =>
      sSup ((fun g : Z → ℝ => (∫ z, g z ∂D) - (1 / (n : ℝ)) * ∑ i, g (S i)) '' G')) := by
    have : ∀ S : Fin n → Z, sSup ((fun g : Z → ℝ => (∫ z, g z ∂D) - (1 / (n : ℝ)) * ∑ i, g (S i)) '' G')
        = k * sSup ((fun g : Z → ℝ => (∫ z, g z ∂D) - (1 / (n : ℝ)) * ∑ i, g (S i)) '' G) := by
      intro S; rw [hG', Set.image_image]
      exact sSup_scale G _ _ k hk0.le fun g _ => by
        simp only [sc, integral_const_mul, ← mul_sum]; ring
    simp_rw [this]; exact hΦ.const_mul k
  have hghost' : Measurable (fun W : (Fin n → Z) × (Fin n → Z) =>
      sSup ((fun g : Z → ℝ => (1 / (n : ℝ)) * ∑ i, (g (W.2 i) - g (W.1 i))) '' G')) := by
    have : ∀ W : (Fin n → Z) × (Fin n → Z),
        sSup ((fun g : Z → ℝ => (1 / (n : ℝ)) * ∑ i, (g (W.2 i) - g (W.1 i))) '' G')
        = k * sSup ((fun g : Z → ℝ => (1 / (n : ℝ)) * ∑ i, (g (W.2 i) - g (W.1 i))) '' G) := by
      intro W; rw [hG', Set.image_image]
      exact sSup_scale G _ _ k hk0.le fun g _ => by
        simp only [sc, ← mul_sub, ← mul_sum]; ring
    simp_rw [this]; exact hghost.const_mul k
  have hradeq : ∀ (σ : Fin n → Bool) (S : Fin n → Z),
      sSup ((fun g : Z → ℝ => (1 / (n : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * g (S i)) '' G')
      = k * sSup ((fun g : Z → ℝ => (1 / (n : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * g (S i)) '' G) := by
    intro σ S; rw [hG', Set.image_image]
    exact sSup_scale G _ _ k hk0.le fun g _ => by
      simp only [sc]
      rw [show ∑ i, (if σ i then (1 : ℝ) else -1) * (k * g (S i)) =
        k * ∑ i, (if σ i then (1 : ℝ) else -1) * g (S i) by rw [mul_sum]; congr 1; ext i; ring]
      ring
  have hrad' : ∀ σ : Fin n → Bool, Measurable (fun S : Fin n → Z =>
      sSup ((fun g : Z → ℝ => (1 / (n : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * g (S i)) '' G')) := by
    intro σ; simp_rw [hradeq σ]; exact (hrad σ).const_mul k
  have hGb' : ∀ g ∈ G', ∀ z, g z ∈ Set.Icc (0 : ℝ) 1 := by
    rintro _ ⟨g, hg, rfl⟩ z
    obtain ⟨h0, h1⟩ := hGb g hg z
    simp only [sc, hk, Set.mem_Icc]
    constructor
    · positivity
    · rw [one_div, inv_mul_le_iff₀ hBΨ, mul_one]; exact h1
  have hGm' : ∀ g ∈ G', Measurable g := by
    rintro _ ⟨g, hg, rfl⟩; exact (hGm g hg).const_mul k
  have hP := FoundationsML.MultiClass.rademacher_bound_empirical_measurable_suprema D G' hGb' hGm'
    n hn0 hΦ' hghost' hrad' δ hδ hδ1
  refine hP.trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_))
  intro S hS g hg
  simp only [Set.mem_ofPred_eq] at hS
  have h1 := hS (sc g) ⟨g, hg, rfl⟩
  -- ERC scaling
  have hERC : FoundationsML.MultiClass.EmpiricalRademacherComplexity G' S =
      k * FoundationsML.MultiClass.EmpiricalRademacherComplexity G S := by
    unfold FoundationsML.MultiClass.EmpiricalRademacherComplexity
    simp_rw [hradeq _ S]; rw [← mul_sum]; ring
  rw [hERC] at h1
  simp only [sc, integral_const_mul, ← mul_sum] at h1
  -- multiply by BΨ
  have hkB : BΨ * k = 1 := by rw [hk]; field_simp
  have h2 : (∫ z, g z ∂D) - (1 / (n : ℝ)) * ∑ i, g (S i) - 3 * BΨ * Real.sqrt (Real.log (2 / δ) / (2 * n))
      ≤ 2 * FoundationsML.MultiClass.EmpiricalRademacherComplexity G S := by
    have := mul_le_mul_of_nonneg_left h1 hBΨ.le
    have e1 : BΨ * (k * ∫ z, g z ∂D) = ∫ z, g z ∂D := by rw [← mul_assoc, hkB, one_mul]
    have e2 : BΨ * (1 / (n : ℝ) * (k * ∑ i, g (S i)) +
        2 * (k * FoundationsML.MultiClass.EmpiricalRademacherComplexity G S) +
        3 * Real.sqrt (Real.log (2 / δ) / (2 * n))) =
        1 / (n : ℝ) * ∑ i, g (S i) + 2 * FoundationsML.MultiClass.EmpiricalRademacherComplexity G S +
        3 * BΨ * Real.sqrt (Real.log (2 / δ) / (2 * n)) := by
      linear_combination (1 / (n : ℝ) * ∑ i, g (S i) +
        2 * FoundationsML.MultiClass.EmpiricalRademacherComplexity G S) * hkB
    rw [e1, e2] at this; linarith
  -- ERC = T5 lhs
  set F : Set (Fin n → ℝ) := (fun g : Z → ℝ => fun i => g (S i)) '' G with hF
  have hFne : F.Nonempty := hGne.image _
  have hERCF : FoundationsML.MultiClass.EmpiricalRademacherComplexity G S =
      (1 / (2 : ℝ) ^ n) * ∑ σ : Fin n → Bool,
        (⨆ f : F, (1 / (n : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * (f : Fin n → ℝ) i) := by
    unfold FoundationsML.MultiClass.EmpiricalRademacherComplexity
    congr 1; refine sum_congr rfl fun σ _ => ?_
    rw [show (⨆ f : F, (1 / (n : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * (f : Fin n → ℝ) i) =
      sSup ((fun f : Fin n → ℝ => (1 / (n : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * f i) '' F) from
      (sSup_image' (s := F)
        (f := fun f : Fin n → ℝ => (1 / (n : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * f i)).symm]
    rw [hF, Set.image_image]
  have hT5 := FoundationsML.MultiClass.worst_case_rademacher_bound_from_covering_numbers hn hc F hFne
    L (R S) (Bh S) hL (hR S) (hBh S)
    (by rintro _ ⟨g, hg, rfl⟩; exact hBpsi S g hg)
    (by intro ε hε; obtain ⟨C, hC⟩ := hcov S ε hε
        exact ⟨C, by rintro _ ⟨g, hg, rfl⟩; exact hC g hg⟩)
    (by
      dsimp only
      intro ε hε
      have h0 := hlog S
      dsimp only at h0
      simp only [hF, Set.forall_mem_image]
      exact h0 ε hε)
  rw [← hERCF] at hT5
  have hlog2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hlog2' : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hst : Real.sqrt (c * Real.log 2) = Real.sqrt c * Real.sqrt (Real.log 2) :=
    Real.sqrt_mul (Nat.cast_nonneg _) _
  have ht : Real.sqrt (Real.log 2) ≤ 27 / 32 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num; linarith
  have hX := rpow_32_nonneg (Real.logb 2 (2 * Bh S * n * Real.sqrt c / R S))
  have hRS := hR S
  have hsc : 0 ≤ Real.sqrt (c : ℝ) := Real.sqrt_nonneg _
  rw [hst] at hT5
  have hfin : 2 * (16 * L * (Real.sqrt c * Real.sqrt (Real.log 2)) * R S *
      (1 + Real.logb 2 (2 * Bh S * n * Real.sqrt c / R S) ^ (3 / 2 : ℝ))) ≤
      27 * L * Real.sqrt c * R S * (1 + Real.logb 2 (2 * Bh S * n * Real.sqrt c / R S) ^ (3 / 2 : ℝ)) := by
    have hA : 0 ≤ L * Real.sqrt c * R S * (1 + Real.logb 2 (2 * Bh S * n * Real.sqrt c / R S) ^ (3 / 2 : ℝ)) := by
      positivity
    nlinarith
  linarith
