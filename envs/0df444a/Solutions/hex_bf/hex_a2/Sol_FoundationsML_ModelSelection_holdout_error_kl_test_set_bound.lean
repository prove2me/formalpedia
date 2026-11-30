-- Prove2me | solution 1 for FoundationsML.ModelSelection.holdout_error_kl_test_set_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T16:54:25.253147+00:00
-- url     : https://prove2.me/submissions/057d6b41-c13c-487a-aeeb-0822f8047424

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError
import Theorems.hex_81.hex_2c.Thm_FoundationsML_ModelSelection_holdout_error_kl_chernoff_lower
import Theorems.hex_6d.hex_0b.Thm_FoundationsML_ModelSelection_zero_empirical_error_probability
import Theorems.hex_1a.hex_93.Thm_FoundationsML_ModelSelection_prob_ge_one_sub_of_compl_le

open MeasureTheory ProbabilityTheory

open FoundationsML.ModelSelection in
theorem solution {X Y : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c h : X → Y) (hA : MeasurableSet {x | h x ≠ c x}) (m : ℕ) (hm : 0 < m)
    (hR1 : GeneralizationError D c h < 1) (δ : ℝ) (hδ0 : 0 < δ) :
    1 - δ ≤ (Measure.pi (fun _ : Fin m => D)
        {S | EmpiricalError S c h ≤ GeneralizationError D c h →
          EmpiricalError S c h * Real.log (EmpiricalError S c h / GeneralizationError D c h) +
            (1 - EmpiricalError S c h) *
              Real.log ((1 - EmpiricalError S c h) / (1 - GeneralizationError D c h)) ≤
            Real.log (1 / δ) / m}).toReal := by
  classical
  set μ := Measure.pi (fun _ : Fin m => D) with hμ
  set R := GeneralizationError D c h with hR
  set L := Real.log (1 / δ) with hL
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hR0 : 0 ≤ R := ENNReal.toReal_nonneg
  set kl : ℝ → ℝ := fun q => q * Real.log (q / R) + (1 - q) * Real.log ((1 - q) / (1 - R))
    with hkl
  have hexpL : Real.exp (-L) = δ := by
    rw [hL, Real.log_div (by norm_num) hδ0.ne', Real.log_one, zero_sub, neg_neg,
      Real.exp_log hδ0]
  apply prob_ge_one_sub_of_compl_le μ _ δ hδ0.le
  -- the bad values of the empirical error
  set V := (Finset.range (m + 1)).filter
    (fun k : ℕ => (k : ℝ) / m ≤ R ∧ L / m < kl ((k : ℝ) / m)) with hV
  have hcard : ∀ S : Fin m → X, ∃ k ∈ Finset.range (m + 1), EmpiricalError S c h = (k : ℝ) / m := by
    intro S
    refine ⟨(Finset.univ.filter (fun i : Fin m => h (S i) ≠ c (S i))).card, ?_, rfl⟩
    rw [Finset.mem_range, Nat.lt_succ_iff]
    exact (Finset.card_filter_le _ _).trans (by simp)
  have hcompl : {S : Fin m → X | EmpiricalError S c h ≤ R →
      kl (EmpiricalError S c h) ≤ L / m}ᶜ =
      {S | ∃ k ∈ V, EmpiricalError S c h = (k : ℝ) / m} := by
    ext S
    simp only [Set.mem_compl_iff, Set.mem_setOf_eq, _root_.not_imp, not_le, hV, Finset.mem_filter]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨k, hk, hkS⟩ := hcard S
      exact ⟨k, ⟨hk, hkS ▸ h1, hkS ▸ h2⟩, hkS⟩
    · rintro ⟨k, ⟨_, h1, h2⟩, hkS⟩
      exact ⟨hkS ▸ h1, hkS ▸ h2⟩
  change μ {S : Fin m → X | EmpiricalError S c h ≤ R → kl (EmpiricalError S c h) ≤ L / m}ᶜ ≤ _
  rw [hcompl]
  rcases V.eq_empty_or_nonempty with hVe | hVne
  · have : {S : Fin m → X | ∃ k ∈ V, EmpiricalError S c h = (k : ℝ) / m} = ∅ := by
      ext S; simp [hVe]
    rw [this, measure_empty]; exact zero_le
  set k₀ := V.max' hVne with hk₀
  have hk₀V : k₀ ∈ V := V.max'_mem hVne
  rw [hV, Finset.mem_filter] at hk₀V
  obtain ⟨_, hq₀R, hq₀kl⟩ := hk₀V
  set q₀ : ℝ := (k₀ : ℝ) / m with hq₀
  have hsub : {S : Fin m → X | ∃ k ∈ V, EmpiricalError S c h = (k : ℝ) / m} ⊆
      {S | EmpiricalError S c h ≤ q₀} := by
    rintro S ⟨k, hk, hkS⟩
    simp only [Set.mem_setOf_eq]
    rw [hkS, hq₀]
    apply div_le_div_of_nonneg_right _ hmr.le
    exact_mod_cast V.le_max' k hk
  have hq₀0 : 0 ≤ q₀ := by positivity
  have hbound : (μ {S : Fin m → X | EmpiricalError S c h ≤ q₀}).toReal ≤ δ := by
    rcases hq₀0.eq_or_lt with h0 | hpos
    · -- `q₀ = 0`: zero empirical error
      have hsub0 : {S : Fin m → X | EmpiricalError S c h ≤ q₀} ⊆
          {S | EmpiricalError S c h = 0} := by
        intro S hS
        simp only [Set.mem_setOf_eq] at hS ⊢
        have : 0 ≤ EmpiricalError S c h := by unfold EmpiricalError; positivity
        linarith
      have hZ := (zero_empirical_error_probability D c h hA m).1
      have h1R : 0 < 1 - R := by linarith
      have hkl0 : kl q₀ = Real.log (1 / (1 - R)) := by
        rw [hkl]; simp only [← h0]; simp
      rw [hkl0] at hq₀kl
      calc (μ {S : Fin m → X | EmpiricalError S c h ≤ q₀}).toReal
          ≤ (μ {S : Fin m → X | EmpiricalError S c h = 0}).toReal :=
            ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub0)
        _ = (1 - R) ^ m := hZ
        _ = Real.exp (-(m * Real.log (1 / (1 - R)))) := by
            rw [one_div, Real.log_inv, mul_neg, neg_neg, ← Real.log_pow,
              Real.exp_log (pow_pos h1R m)]
        _ ≤ Real.exp (-L) := by
            apply Real.exp_le_exp.2
            rw [div_lt_iff₀ hmr] at hq₀kl
            linarith
        _ = δ := hexpL
    · have hT := holdout_error_kl_chernoff_lower D c h hA m hm q₀ hpos hq₀R hR1
      refine hT.trans ?_
      rw [← hexpL]
      apply Real.exp_le_exp.2
      rw [div_lt_iff₀ hmr] at hq₀kl
      have : kl q₀ = q₀ * Real.log (q₀ / R) + (1 - q₀) * Real.log ((1 - q₀) / (1 - R)) := rfl
      linarith
  calc μ {S : Fin m → X | ∃ k ∈ V, EmpiricalError S c h = (k : ℝ) / m}
      ≤ μ {S : Fin m → X | EmpiricalError S c h ≤ q₀} := measure_mono hsub
    _ ≤ ENNReal.ofReal δ := by
        rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hδ0.le]; exact hbound
