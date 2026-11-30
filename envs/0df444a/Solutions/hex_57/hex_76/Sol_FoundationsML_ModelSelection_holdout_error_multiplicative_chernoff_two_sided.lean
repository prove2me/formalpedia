-- Prove2me | solution 1 for FoundationsML.ModelSelection.holdout_error_multiplicative_chernoff_two_sided
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T16:01:44.002813+00:00
-- url     : https://prove2.me/submissions/7fcf9b3d-31c1-4e32-90cc-11e424522cf8

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError
import Theorems.hex_48.hex_d6.Thm_FoundationsML_ModelSelection_holdout_error_multiplicative_chernoff_lower
import Theorems.hex_ae.hex_f7.Thm_FoundationsML_ModelSelection_holdout_error_multiplicative_chernoff_upper

open MeasureTheory ProbabilityTheory

open FoundationsML.ModelSelection in
theorem solution {X Y : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c h : X → Y) (hA : MeasurableSet {x | h x ≠ c x}) (m : ℕ) (hm : 0 < m)
    (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    (Measure.pi (fun _ : Fin m => D)
        {S | γ * GeneralizationError D c h ≤
          |EmpiricalError S c h - GeneralizationError D c h|}).toReal ≤
      2 * Real.exp (-(m * GeneralizationError D c h * γ ^ 2 / 3)) := by
  set μ := Measure.pi (fun _ : Fin m => D) with hμ
  set R := GeneralizationError D c h with hR
  have hR0 : 0 ≤ R := ENNReal.toReal_nonneg
  set e := Real.exp (-(m * R * γ ^ 2 / 3)) with he
  have hL := holdout_error_multiplicative_chernoff_lower D c h hA m hm γ hγ0
  have hU := holdout_error_multiplicative_chernoff_upper D c h hA m hm γ hγ0
  have hmR : 0 ≤ (m : ℝ) * R * γ ^ 2 := by positivity
  have hL' : (μ {S | EmpiricalError S c h ≤ (1 - γ) * R}).toReal ≤ e := by
    refine hL.trans (Real.exp_le_exp.2 ?_)
    have : m * R * γ ^ 2 / 3 ≤ m * R * γ ^ 2 / 2 := by
      apply div_le_div_of_nonneg_left hmR (by norm_num) (by norm_num)
    linarith
  have hU' : (μ {S | (1 + γ) * R ≤ EmpiricalError S c h}).toReal ≤ e := by
    refine hU.trans (Real.exp_le_exp.2 ?_)
    have : m * R * γ ^ 2 / 3 ≤ m * R * γ ^ 2 / (2 + γ) := by
      apply div_le_div_of_nonneg_left hmR (by positivity) (by linarith)
    linarith
  have hsub : {S : Fin m → X | γ * R ≤ |EmpiricalError S c h - R|} ⊆
      {S | EmpiricalError S c h ≤ (1 - γ) * R} ∪ {S | (1 + γ) * R ≤ EmpiricalError S c h} := by
    intro S hS
    simp only [Set.mem_setOf_eq, Set.mem_union] at hS ⊢
    rcases le_abs'.1 hS with h1 | h1
    · left; linarith
    · right; linarith
  have he0 : 0 ≤ e := (Real.exp_pos _).le
  have hmeas : μ {S : Fin m → X | γ * R ≤ |EmpiricalError S c h - R|} ≤
      ENNReal.ofReal e + ENNReal.ofReal e := by
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add ?_ ?_))
    · rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) he0]; exact hL'
    · rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) he0]; exact hU'
  rw [← ENNReal.ofReal_add he0 he0] at hmeas
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas
  rw [ENNReal.toReal_ofReal (by positivity)] at this
  linarith
