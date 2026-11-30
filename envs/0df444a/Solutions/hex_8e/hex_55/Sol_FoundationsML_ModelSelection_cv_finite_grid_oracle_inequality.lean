-- Prove2me | solution 1 for FoundationsML.ModelSelection.cv_finite_grid_oracle_inequality
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:42:40.558107+00:00
-- url     : https://prove2.me/submissions/dab80b79-1703-44aa-a19d-588d5e8b1b65

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError
import Theorems.hex_4e.hex_85.Thm_FoundationsML_ModelSelection_holdout_selection_finite_candidates
import Theorems.hex_1a.hex_93.Thm_FoundationsML_ModelSelection_prob_ge_one_sub_of_compl_le
import Theorems.hex_55.hex_3a.Thm_FoundationsML_ModelSelection_prod_measure_ge_of_sections

open MeasureTheory

open FoundationsML.ModelSelection in
theorem solution {X Y : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c : X → Y) (K : ℕ) (hK : 0 < K) (m1 m2 : ℕ) (hm2 : 0 < m2)
    (g : (Fin m1 → X) → Fin K → X → Y)
    (hA : ∀ S1 j, MeasurableSet {x | g S1 j x ≠ c x})
    (sel : (Fin m1 → X) → (Fin m2 → X) → Fin K)
    (hsel : ∀ S1 S2 j, EmpiricalError S2 c (g S1 (sel S1 S2)) ≤ EmpiricalError S2 c (g S1 j))
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤
      (Measure.prod (Measure.pi (fun _ : Fin m1 => D)) (Measure.pi (fun _ : Fin m2 => D))
        {p : (Fin m1 → X) × (Fin m2 → X) | ∀ j : Fin K,
          GeneralizationError D c (g p.1 (sel p.1 p.2)) ≤
            GeneralizationError D c (g p.1 j) + Real.sqrt (2 * Real.log (K / δ) / m2)}).toReal := by
  set ν := Measure.pi (fun _ : Fin m2 => D) with hν
  set μ := Measure.prod (Measure.pi (fun _ : Fin m1 => D)) ν with hμ
  set ε := Real.sqrt (2 * Real.log (K / δ) / m2) with hε
  set E := {p : (Fin m1 → X) × (Fin m2 → X) | ∀ j : Fin K,
          GeneralizationError D c (g p.1 (sel p.1 p.2)) ≤
            GeneralizationError D c (g p.1 j) + ε} with hE
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hm2r : (0 : ℝ) < m2 := by exact_mod_cast hm2
  have hKδ : 1 < (K : ℝ) / δ := by rw [lt_div_iff₀ hδ0]; linarith
  have hlog : 0 < Real.log (K / δ) := Real.log_pos hKδ
  have hε0 : 0 < ε := Real.sqrt_pos.2 (by positivity)
  have hKe : (K : ℝ) * Real.exp (-(m2 * ε ^ 2 / 2)) = δ := by
    rw [hε, Real.sq_sqrt (by positivity),
      show (m2 : ℝ) * (2 * Real.log (K / δ) / m2) / 2 = Real.log (K / δ) by field_simp,
      Real.exp_neg, Real.exp_log (by positivity)]
    field_simp
  have hsec : ∀ S1 : Fin m1 → X, ENNReal.ofReal (1 - δ) ≤ ν (Prod.mk S1 ⁻¹' E) := by
    intro S1
    obtain ⟨j₀, -, hj₀⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin K))
      (fun j => GeneralizationError D c (g S1 j)) ⟨⟨0, hK⟩, Finset.mem_univ _⟩
    have hH := holdout_selection_finite_candidates D c K (g S1) (hA S1) m2 hm2 (sel S1)
      (hsel S1) j₀ ε hε0
    rw [hKe] at hH
    have hcompl : ν (Prod.mk S1 ⁻¹' E)ᶜ ≤ ENNReal.ofReal δ := by
      have hsub : (Prod.mk S1 ⁻¹' E)ᶜ ⊆ {S2 | GeneralizationError D c (g S1 j₀) + ε ≤
          GeneralizationError D c (g S1 (sel S1 S2))} := by
        intro S2 hS2
        simp only [Set.mem_compl_iff, Set.mem_preimage, hE, Set.mem_setOf_eq, not_forall,
          not_le] at hS2 ⊢
        obtain ⟨j, hj⟩ := hS2
        have := hj₀ j (Finset.mem_univ _)
        linarith
      refine (measure_mono hsub).trans ?_
      rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hδ0.le]
      exact hH
    have hp := prob_ge_one_sub_of_compl_le ν (Prod.mk S1 ⁻¹' E) δ hδ0.le hcompl
    rw [ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)]
    exact hp
  have key := prod_measure_ge_of_sections (Measure.pi (fun _ : Fin m1 => D)) ν E _ hsec
  rw [measure_univ, mul_one] at key
  have hfin : μ E ≠ ⊤ := by
    refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
    calc μ E ≤ μ Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
  exact (ENNReal.ofReal_le_iff_le_toReal hfin).1 key
