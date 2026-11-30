-- Prove2me | solution 1 for FoundationsML.ModelSelection.holdout_consistent_candidates_error_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T16:35:34.726961+00:00
-- url     : https://prove2.me/submissions/9aacab09-df8a-46a4-9ad9-e89a8ccdbb21

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError
import Theorems.hex_6d.hex_0b.Thm_FoundationsML_ModelSelection_zero_empirical_error_probability
import Theorems.hex_1a.hex_93.Thm_FoundationsML_ModelSelection_prob_ge_one_sub_of_compl_le

open MeasureTheory ProbabilityTheory

open FoundationsML.ModelSelection in
theorem solution {X Y : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c : X → Y) (K : ℕ) (g : Fin K → X → Y) (hA : ∀ j, MeasurableSet {x | g j x ≠ c x})
    (m : ℕ) (hm : 0 < m) (δ : ℝ) (hδ0 : 0 < δ) :
    1 - δ ≤ (Measure.pi (fun _ : Fin m => D)
        {S | ∀ j : Fin K, EmpiricalError S c (g j) = 0 →
          GeneralizationError D c (g j) ≤ Real.log (K / δ) / m}).toReal := by
  classical
  set μ := Measure.pi (fun _ : Fin m => D) with hμ
  rcases Nat.eq_zero_or_pos K with hK | hK
  · subst hK
    have : {S : Fin m → X | ∀ j : Fin 0, EmpiricalError S c (g j) = 0 →
        GeneralizationError D c (g j) ≤ Real.log ((0 : ℕ) / δ) / m} = Set.univ := by
      ext S; simp
    rw [this, measure_univ, ENNReal.toReal_one]; linarith
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  set L := Real.log (K / δ) with hL
  set T : Fin K → Set (Fin m → X) := fun j =>
    {S | EmpiricalError S c (g j) = 0 ∧ L / m < GeneralizationError D c (g j)} with hT
  have hTj : ∀ j, μ (T j) ≤ ENNReal.ofReal (δ / K) := by
    intro j
    by_cases hb : L / m < GeneralizationError D c (g j)
    · have hsub : T j ⊆ {S | EmpiricalError S c (g j) = 0} := fun S hS => hS.1
      have hZ := (zero_empirical_error_probability D c (g j) (hA j) m).2
      have hlt : L < m * GeneralizationError D c (g j) := by
        rw [div_lt_iff₀ hmr] at hb; linarith
      have hexp : Real.exp (-(m * GeneralizationError D c (g j))) ≤ δ / K := by
        calc Real.exp (-(m * GeneralizationError D c (g j))) ≤ Real.exp (-L) :=
              Real.exp_le_exp.2 (by linarith)
          _ = δ / K := by
              rw [Real.exp_neg, hL, Real.exp_log (by positivity), inv_div]
      refine (measure_mono hsub).trans ?_
      rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)]
      exact hZ.trans hexp
    · have : T j = ∅ := by
        ext S; simp only [hT, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro _; exact hb
      rw [this, measure_empty]; exact zero_le
  apply prob_ge_one_sub_of_compl_le μ _ δ hδ0.le
  have hsub : {S : Fin m → X | ∀ j : Fin K, EmpiricalError S c (g j) = 0 →
      GeneralizationError D c (g j) ≤ L / m}ᶜ ⊆ ⋃ j ∈ (Finset.univ : Finset (Fin K)), T j := by
    intro S hS
    simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_forall, not_le] at hS
    obtain ⟨j, h0, hlt⟩ := hS
    exact Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_univ j)) ⟨h0, hlt⟩
  calc μ _ ≤ μ (⋃ j ∈ (Finset.univ : Finset (Fin K)), T j) := measure_mono hsub
    _ ≤ ∑ j ∈ (Finset.univ : Finset (Fin K)), μ (T j) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _j ∈ (Finset.univ : Finset (Fin K)), ENNReal.ofReal (δ / K) :=
        Finset.sum_le_sum (fun j _ => hTj j)
    _ = ENNReal.ofReal δ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp
