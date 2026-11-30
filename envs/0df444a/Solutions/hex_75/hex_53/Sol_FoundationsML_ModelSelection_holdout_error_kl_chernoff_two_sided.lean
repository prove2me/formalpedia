-- Prove2me | solution 1 for FoundationsML.ModelSelection.holdout_error_kl_chernoff_two_sided
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T16:38:40.473132+00:00
-- url     : https://prove2.me/submissions/ad336c4a-2247-45f3-a850-3d240bf9184e

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError
import Theorems.hex_81.hex_2c.Thm_FoundationsML_ModelSelection_holdout_error_kl_chernoff_lower
import Theorems.hex_45.hex_8f.Thm_FoundationsML_ModelSelection_holdout_error_kl_chernoff_upper

open MeasureTheory ProbabilityTheory

open FoundationsML.ModelSelection in
theorem solution {X Y : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c h : X → Y) (hA : MeasurableSet {x | h x ≠ c x}) (m : ℕ) (hm : 0 < m)
    (ε : ℝ) (hε : 0 ≤ ε) (hlo : 0 < GeneralizationError D c h - ε)
    (hhi : GeneralizationError D c h + ε < 1) :
    (Measure.pi (fun _ : Fin m => D)
        {S | ε ≤ |EmpiricalError S c h - GeneralizationError D c h|}).toReal ≤
      Real.exp (-(m * ((GeneralizationError D c h - ε) *
          Real.log ((GeneralizationError D c h - ε) / GeneralizationError D c h) +
        (1 - (GeneralizationError D c h - ε)) *
          Real.log ((1 - (GeneralizationError D c h - ε)) / (1 - GeneralizationError D c h))))) +
      Real.exp (-(m * ((GeneralizationError D c h + ε) *
          Real.log ((GeneralizationError D c h + ε) / GeneralizationError D c h) +
        (1 - (GeneralizationError D c h + ε)) *
          Real.log ((1 - (GeneralizationError D c h + ε)) / (1 - GeneralizationError D c h))))) := by
  set μ := Measure.pi (fun _ : Fin m => D) with hμ
  set R := GeneralizationError D c h with hR
  have hL := holdout_error_kl_chernoff_lower D c h hA m hm (R - ε) hlo (by linarith) (by linarith)
  have hU := holdout_error_kl_chernoff_upper D c h hA m hm (R + ε) (by linarith) (by linarith) hhi
  set a := Real.exp (-(m * ((R - ε) * Real.log ((R - ε) / R) +
        (1 - (R - ε)) * Real.log ((1 - (R - ε)) / (1 - R))))) with ha
  set b := Real.exp (-(m * ((R + ε) * Real.log ((R + ε) / R) +
        (1 - (R + ε)) * Real.log ((1 - (R + ε)) / (1 - R))))) with hb
  have ha0 : 0 ≤ a := (Real.exp_pos _).le
  have hb0 : 0 ≤ b := (Real.exp_pos _).le
  have hsub : {S : Fin m → X | ε ≤ |EmpiricalError S c h - R|} ⊆
      {S | EmpiricalError S c h ≤ R - ε} ∪ {S | R + ε ≤ EmpiricalError S c h} := by
    intro S hS
    simp only [Set.mem_setOf_eq, Set.mem_union] at hS ⊢
    rcases le_abs'.1 hS with h1 | h1
    · left; linarith
    · right; linarith
  have hmeas : μ {S : Fin m → X | ε ≤ |EmpiricalError S c h - R|} ≤
      ENNReal.ofReal a + ENNReal.ofReal b := by
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add ?_ ?_))
    · rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) ha0]; exact hL
    · rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hb0]; exact hU
  rw [← ENNReal.ofReal_add ha0 hb0] at hmeas
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas
  rwa [ENNReal.toReal_ofReal (by positivity)] at this
