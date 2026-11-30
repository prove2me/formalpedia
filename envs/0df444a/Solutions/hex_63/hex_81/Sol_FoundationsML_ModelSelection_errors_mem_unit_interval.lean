-- Prove2me | solution 1 for FoundationsML.ModelSelection.errors_mem_unit_interval
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:51:19.909498+00:00
-- url     : https://prove2.me/submissions/a96f3f3e-65ea-493a-a392-904989e4e0cc

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError

open MeasureTheory

open FoundationsML.ModelSelection in
theorem solution {X Y : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c h : X → Y) :
    (0 ≤ GeneralizationError D c h ∧ GeneralizationError D c h ≤ 1) ∧
    ∀ (m : ℕ) (S : Fin m → X), 0 ≤ EmpiricalError S c h ∧ EmpiricalError S c h ≤ 1 := by
  classical
  refine ⟨⟨ENNReal.toReal_nonneg, ?_⟩, fun m S => ⟨?_, ?_⟩⟩
  · unfold GeneralizationError
    have := prob_le_one (μ := D) (s := {x | h x ≠ c x})
    calc (D {x | h x ≠ c x}).toReal ≤ (1 : ENNReal).toReal :=
          ENNReal.toReal_mono ENNReal.one_ne_top this
      _ = 1 := ENNReal.toReal_one
  · unfold EmpiricalError; positivity
  · unfold EmpiricalError
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm; simp
    · have hm' : (0 : ℝ) < m := by exact_mod_cast hm
      rw [div_le_one hm']
      have := Finset.card_filter_le (Finset.univ : Finset (Fin m)) (fun i => h (S i) ≠ c (S i))
      simp only [Finset.card_univ, Fintype.card_fin] at this
      exact_mod_cast this
