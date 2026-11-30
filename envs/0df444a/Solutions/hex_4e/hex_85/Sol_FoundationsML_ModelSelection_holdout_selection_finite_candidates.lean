-- Prove2me | solution 1 for FoundationsML.ModelSelection.holdout_selection_finite_candidates
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:23:36.742115+00:00
-- url     : https://prove2.me/submissions/e22233b3-5016-4e0d-a5e2-e2eafb16d896

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError
import Theorems.hex_01.hex_aa.Thm_FoundationsML_ModelSelection_holdout_selection_error_hoeffding

open MeasureTheory

open FoundationsML.ModelSelection in
theorem solution {X Y : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c : X → Y) (K : ℕ) (g : Fin K → X → Y) (hA : ∀ j, MeasurableSet {x | g j x ≠ c x})
    (m : ℕ) (hm : 0 < m) (sel : (Fin m → X) → Fin K)
    (hsel : ∀ S j, EmpiricalError S c (g (sel S)) ≤ EmpiricalError S c (g j))
    (j₀ : Fin K) (ε : ℝ) (hε : 0 < ε) :
    (Measure.pi (fun _ : Fin m => D)
        {S | GeneralizationError D c (g j₀) + ε ≤ GeneralizationError D c (g (sel S))}).toReal ≤
      K * Real.exp (-(m * ε ^ 2 / 2)) := by
  classical
  set μ := Measure.pi (fun _ : Fin m => D) with hμ
  set e := Real.exp (-(m * ε ^ 2 / 2)) with he
  set s := Finset.univ.filter
    (fun j : Fin K => GeneralizationError D c (g j₀) + ε ≤ GeneralizationError D c (g j)) with hs
  set B : Fin K → Set (Fin m → X) :=
    fun j => {S | EmpiricalError S c (g j) ≤ EmpiricalError S c (g j₀)} with hB
  have hincl : {S | GeneralizationError D c (g j₀) + ε ≤ GeneralizationError D c (g (sel S))} ⊆
      ⋃ j ∈ s, B j := by
    intro S hS
    simp only [Set.mem_setOf_eq] at hS
    refine Set.mem_biUnion (x := sel S) ?_ ?_
    · simp [hs, hS]
    · exact hsel S j₀
  have hBj : ∀ j ∈ s, μ (B j) ≤ ENNReal.ofReal e := by
    intro j hj
    simp only [hs, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hlt : GeneralizationError D c (g j₀) < GeneralizationError D c (g j) := by linarith
    have h := holdout_selection_error_hoeffding D c (g j₀) (g j) (hA j₀) (hA j) m hm hlt
    have hmr : (0 : ℝ) ≤ m := by positivity
    have hsq : ε ^ 2 ≤ (GeneralizationError D c (g j) - GeneralizationError D c (g j₀)) ^ 2 := by
      nlinarith
    have hexp : Real.exp (-(m * (GeneralizationError D c (g j) -
        GeneralizationError D c (g j₀)) ^ 2 / 2)) ≤ e := by
      rw [he]; apply Real.exp_le_exp.2
      have := mul_le_mul_of_nonneg_left hsq hmr
      linarith
    rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (Real.exp_pos _).le]
    exact h.trans hexp
  have hsum : μ {S | GeneralizationError D c (g j₀) + ε ≤ GeneralizationError D c (g (sel S))} ≤
      (K : ENNReal) * ENNReal.ofReal e := by
    calc _ ≤ μ (⋃ j ∈ s, B j) := measure_mono hincl
      _ ≤ ∑ j ∈ s, μ (B j) := measure_biUnion_finset_le _ _
      _ ≤ ∑ j ∈ s, ENNReal.ofReal e := Finset.sum_le_sum hBj
      _ = (s.card : ENNReal) * ENNReal.ofReal e := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (K : ENNReal) * ENNReal.ofReal e := by
          gcongr
          calc s.card ≤ (Finset.univ : Finset (Fin K)).card := Finset.card_filter_le _ _
            _ = K := by simp
  have hfin : (K : ENNReal) * ENNReal.ofReal e ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top K) ENNReal.ofReal_ne_top
  have := ENNReal.toReal_mono hfin hsum
  rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (Real.exp_pos _).le]
    at this
