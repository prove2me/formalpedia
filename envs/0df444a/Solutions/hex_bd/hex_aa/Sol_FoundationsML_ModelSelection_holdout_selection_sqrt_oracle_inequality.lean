-- Prove2me | solution 1 for FoundationsML.ModelSelection.holdout_selection_sqrt_oracle_inequality
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:09:38.486154+00:00
-- url     : https://prove2.me/submissions/6ce3d040-3bfc-423b-8487-c7be17ed14bb

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError
import Theorems.hex_ae.hex_dd.Thm_FoundationsML_ModelSelection_holdout_selection_one_plus_eps_oracle_inequality

open MeasureTheory

open FoundationsML.ModelSelection in
theorem solution {X Y : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c : X → Y) (K : ℕ) (g : Fin K → X → Y) (hA : ∀ j, MeasurableSet {x | g j x ≠ c x})
    (m : ℕ) (hm : 0 < m) (sel : (Fin m → X) → Fin K)
    (hsel : ∀ S j, EmpiricalError S c (g (sel S)) ≤ EmpiricalError S c (g j))
    (j : Fin K) (δ : ℝ) (hδ0 : 0 < δ) :
    1 - δ ≤ (Measure.pi (fun _ : Fin m => D)
        {S | GeneralizationError D c (g (sel S)) ≤ GeneralizationError D c (g j) +
          4 * Real.sqrt (3 * GeneralizationError D c (g j) * Real.log (2 * K / δ) / m) +
          8 * Real.log (2 * K / δ) / m}).toReal := by
  set μ := Measure.pi (fun _ : Fin m => D) with hμ
  by_cases hδ1 : 1 ≤ δ
  · have : 1 - δ ≤ 0 := by linarith
    exact this.trans ENNReal.toReal_nonneg
  push_neg at hδ1
  have hK : 0 < K := Fin.pos j
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  set R := GeneralizationError D c (g j) with hR
  have hR0 : 0 ≤ R := ENNReal.toReal_nonneg
  set L := Real.log (2 * K / δ) with hL
  have hL0 : 0 < L := by
    apply Real.log_pos
    rw [lt_div_iff₀ hδ0]; linarith
  set u := Real.sqrt (3 * R * L / m) with hu
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hu2 : u ^ 2 = 3 * R * L / m := Real.sq_sqrt (by positivity)
  -- choose ε
  by_cases hcase : u ≤ 2 * L / m
  · -- ε = 1
    have key := holdout_selection_one_plus_eps_oracle_inequality D c K g hA m hm sel hsel 1
      one_pos le_rfl δ hδ0
    refine key.trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_))
    intro S hS
    simp only [Set.mem_setOf_eq] at hS ⊢
    have h := hS j
    have h3R : 3 * R ≤ 4 * L / m := by
      have : u ^ 2 ≤ (2 * L / m) ^ 2 := pow_le_pow_left₀ hu0 hcase 2
      rw [hu2] at this
      have e : (2 * L / m) ^ 2 = (4 * L / m) * (L / m) := by ring
      rw [e] at this
      have e2 : 3 * R * L / m = (3 * R) * (L / m) := by ring
      rw [e2] at this
      exact le_of_mul_le_mul_right this (by positivity)
    have e : (1 + 1 : ℝ) * (3 + 1) * L / (2 * 1 * m) = 4 * L / m := by ring
    rw [← hL] at h
    rw [e] at h
    have e2 : (8 : ℝ) * L / m = 4 * L / m + 4 * L / m := by ring
    rw [e2]
    nlinarith
  · push_neg at hcase
    have hupos : 0 < u := lt_of_le_of_lt (by positivity) hcase
    set ε := 2 * L / (m * u) with hε
    have hε0 : 0 < ε := by positivity
    have hε1 : ε ≤ 1 := by
      rw [hε, div_le_one (by positivity)]
      have : 2 * L / m < u := hcase
      rw [div_lt_iff₀ hmr] at this
      linarith
    have key := holdout_selection_one_plus_eps_oracle_inequality D c K g hA m hm sel hsel ε
      hε0 hε1 δ hδ0
    refine key.trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_))
    intro S hS
    simp only [Set.mem_setOf_eq] at hS ⊢
    have h := hS j
    rw [← hL] at h
    -- (1+ε)^2 R ≤ R + 3 ε R and 3 ε R = 2 u
    have hA1 : (1 + ε) ^ 2 * R ≤ R + 3 * ε * R := by
      have h1 : ε * (ε * R) ≤ 1 * (ε * R) :=
        mul_le_mul_of_nonneg_right hε1 (mul_nonneg hε0.le hR0)
      nlinarith
    have hεu : ε * u = 2 * L / m := by rw [hε]; field_simp
    have hA2 : 3 * ε * R = 2 * u := by
      have : 3 * R = u ^ 2 * m / L := by rw [hu2]; field_simp
      calc 3 * ε * R = ε * (3 * R) := by ring
        _ = ε * (u ^ 2 * m / L) := by rw [this]
        _ = (ε * u) * u * m / L := by ring
        _ = 2 * u := by rw [hεu]; field_simp
    -- (1+ε)(3+ε) L/(2 ε m) ≤ 4 L/(ε m) = 2 u
    have hB1 : (1 + ε) * (3 + ε) * L / (2 * ε * m) ≤ 4 * L / (ε * m) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : (1 + ε) * (3 + ε) ≤ 8 := by nlinarith
      have hLm : 0 ≤ L * (ε * m) := by positivity
      nlinarith
    have hB2 : 4 * L / (ε * m) = 2 * u := by
      have : L / m = ε * u / 2 := by rw [hεu]; ring
      calc 4 * L / (ε * m) = 4 * (L / m) / ε := by field_simp
        _ = 4 * (ε * u / 2) / ε := by rw [this]
        _ = 2 * u := by field_simp; ring
    have h8 : 0 ≤ 8 * L / m := by positivity
    nlinarith
