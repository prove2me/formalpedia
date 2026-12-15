-- Prove2me | solution 1 for QDriftCompiler.fig_3i
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-15T13:19:16.965028+00:00
-- url     : https://prove2.me/submissions/071aae30-ce4c-482c-b2be-033ed9420957

import Mathlib
import Definitions.hex_d4.hex_8a.Def_QDriftCompiler_Channels
import Theorems.hex_fc.hex_ff.Thm_QDriftCompiler_fig_3ii

open scoped Matrix ComplexOrder Kronecker ENNReal

noncomputable section

open QDriftCompiler

theorem solution (τ : ℝ) :
    cnot * ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
          NormedSpace.exp ((-((τ / 2 : ℝ) : ℂ) * Complex.I) • pauliZ)) *
        cnot * ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
          NormedSpace.exp ((((τ / 2 : ℝ) : ℂ) * Complex.I) • pauliZ)) =
      controlled (NormedSpace.exp (((τ : ℂ) * Complex.I) • pauliZ)) := by
  have hX : pauliXᴴ = pauliX := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX]
  have hZ : (pauliZ : Op 2).IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ]
  have hZX : (pauliZ : Op 2) * pauliX = -(pauliX * pauliZ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ, pauliX]
  have hXX : (pauliX : Op 2) * pauliXᴴ = 1 := by
    rw [hX]; ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX]
  have := fig_3ii (d := 2) pauliZ pauliX hZ hZX hXX τ
  rw [hX] at this
  exact this
