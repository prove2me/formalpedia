-- Prove2me | solution 1 for MayersUSQC.proposition_1
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-15T05:06:32.628984+00:00
-- url     : https://prove2.me/submissions/1d7c02e9-f936-459f-827d-162fb76f9dc9

import Mathlib
import Definitions.hex_49.hex_d1.Def_MayersUSQC_ProbImp

open MeasureTheory ProbabilityTheory

open MayersUSQC

theorem solution {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A B C : Set Ω) (γ γ' : ℝ) :
    (ProbImp μ γ A B → ProbImp μ γ' B C → ProbImp μ (γ + γ') A C) ∧
    (ProbImp μ γ A B → ProbImp μ γ' A C → ProbImp μ (γ + γ') A (B ∩ C)) ∧
    (ProbImp μ γ A B → ProbImp μ γ (A ∩ C) B) ∧
    (MeasurableSet C → 0 < μ.real C →
      (CondProbImp μ γ C A B ↔ ProbImp μ (γ * μ.real C) (A ∩ C) B)) := by
  have bound {X Y Z : Set Ω} (h : X ⊆ Y ∪ Z)
      (hy : μ.real Y ≤ γ) (hz : μ.real Z ≤ γ') : μ.real X ≤ γ + γ' :=
    (measureReal_mono h).trans ((measureReal_union_le Y Z).trans (add_le_add hy hz))
  unfold ProbImp CondProbImp
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hab hbc
    exact bound (by tauto_set) hab hbc
  · intro hab hac
    exact bound (by tauto_set) hab hac
  · intro hab
    exact (measureReal_mono (by tauto_set : (A ∩ C) ∩ Bᶜ ⊆ A ∩ Bᶜ)).trans hab
  · intro hC hp
    rw [measureReal_def, cond_apply hC, ENNReal.toReal_mul, ENNReal.toReal_inv,
      show C ∩ (A ∩ Bᶜ) = (A ∩ C) ∩ Bᶜ by tauto_set, mul_comm, ← div_eq_mul_inv]
    exact div_le_iff₀ hp
