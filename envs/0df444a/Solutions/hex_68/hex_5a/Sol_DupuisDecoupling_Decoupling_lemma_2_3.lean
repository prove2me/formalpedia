-- Prove2me | solution 1 for DupuisDecoupling.Decoupling.lemma_2_3
-- status  : ACCEPTED   (disprove)
-- author  : @mrfancypants
-- created : 2026-12-15T00:55:39.896653+00:00
-- url     : https://prove2.me/submissions/1d2dfe62-a37f-44db-99d9-d6c7aae87afd

import Mathlib
import Definitions.hex_3f.hex_33.Def_DupuisDecoupling_Decoupling_Entropies
import Definitions.hex_98.hex_ef.Def_QAdvFew_PoQOracle_Supplement_haarU

open Matrix MeasureTheory
open scoped MatrixOrder ComplexOrder Kronecker ENNReal

set_option autoImplicit false

open DupuisDecoupling.Decoupling in
theorem solution : ¬ (∀ {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (ρ : Matrix (A × B) (A × B) ℂ) (hρ : ρ.PosSemidef),
    LeftoverQKD.minEntropy ρ ≤ H2 ρ) := by
  intro h
  have h1 := h (A := Fin 2) (B := Fin 1) 1 PosSemidef.one
  have hmin : (0 : EReal) ≤ LeftoverQKD.minEntropy (1 : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℂ) := by
    unfold LeftoverQKD.minEntropy
    apply le_sSup
    refine ⟨0, 1, by simp, ⟨PosSemidef.one, by simp⟩, ?_⟩
    simp [Matrix.one_kronecker_one]
  have hH2 : H2 (1 : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℂ) ≤ ((-1 : ℝ) : EReal) := by
    unfold H2
    apply sSup_le
    rintro y ⟨σ, hσ, htr, rfl⟩
    have hσ1 : σ = 1 := by
      ext i j
      have hi : i = 0 := Subsingleton.elim _ _
      have hj : j = 0 := Subsingleton.elim _ _
      subst hi hj
      simpa [Matrix.trace] using htr
    subst hσ1
    have hr : rpowM (1 : Matrix (Fin 1) (Fin 1) ℂ) (-1 / 2) = 1 := by
      unfold rpowM
      rw [← map_one (algebraMap ℝ (Matrix (Fin 1) (Fin 1) ℂ)), cfc_algebraMap]
      simp
    rw [hr]
    have ht : ((((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℂ)) * 1) ^ 2).trace.re = 2 := by
      simp [Matrix.one_kronecker_one, Matrix.trace_one]
    rw [ht]
    have hl : LeftoverQKD.log2E (ENNReal.ofReal 2) = ((1 : ℝ) : EReal) := by
      unfold LeftoverQKD.log2E
      simp
    rw [hl]
    simp
  have := (hmin.trans h1).trans hH2
  rw [← EReal.coe_zero] at this
  exact absurd (EReal.coe_le_coe_iff.mp this) (by norm_num)
