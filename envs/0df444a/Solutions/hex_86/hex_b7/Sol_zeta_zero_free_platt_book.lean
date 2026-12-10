-- Prove2me | solution 1 for zeta_zero_free_platt_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-10T01:40:23.566133+00:00
-- url     : https://prove2.me/submissions/62c0fdf6-ec9d-42a9-a965-5b88c941722b

import Mathlib
import Theorems.hex_ab.hex_0b.Thm_WeakGoldbach_platt_grh_verification

open scoped DirichletCharacter
open WeakGoldbach

theorem solution :
    ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → |ρ.im| ≤ (1e8 : ℝ) → ρ.re = 1 / 2 := by
  intro ρ hz h1 h2 h3
  have hprim : (1 : DirichletCharacter ℂ 1).IsPrimitive := by
    simp [DirichletCharacter.IsPrimitive, DirichletCharacter.conductor_one]
  have hodd : Odd 1 := by decide
  have hq : (1 : ℕ) ≤ 300000 := by norm_num
  have key := (platt_grh_verification 1 (1 : DirichletCharacter ℂ 1) hprim).1 hodd hq
  have h3' : |ρ.im| ≤ 1e8 / ((1 : ℕ) : ℝ) := by simpa using h3
  refine key ρ ?_ h1 h2 h3'
  rw [DirichletCharacter.LFunction_modOne_eq]
  exact hz
