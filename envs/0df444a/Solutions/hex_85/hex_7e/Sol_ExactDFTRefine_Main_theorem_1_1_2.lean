-- Prove2me | solution 2 for ExactDFTRefine.Main.theorem_1_1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-10T15:24:46.885274+00:00
-- url     : https://prove2.me/submissions/219169f7-2b70-42ef-9852-fcf6868e61be
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

/- Copyright (c) 2026 Max Petersen (@mvp593). Released under Apache 2.0 license. -/
import Mathlib
import Definitions.hex_7b.hex_5b.Def_ExactDFTRefine_Main_RAM
import Definitions.hex_da.hex_ad.Def_ExactDFTRefine_Main_Moments
import Theorems.hex_2b.hex_91.Thm_ExactDFTRefine_Main_beta_bound
import Theorems.hex_64.hex_49.Thm_ExactDFTRefine_Main_loglog_absorption

open Asymptotics Filter
open ExactDFTRefine.Main

theorem solution :
    ∃ (P₁ P₂ : Program) (c : ℕ) (K : ℝ) (n₀ : ℕ), 0 < K ∧
      ∀ n : ℕ, 1 ≤ n → ∀ x : Fin n → ℂ, ∃ W : ℕ, DFTRun P₁ P₂ c n x W ∧
        (n₀ ≤ n → (W : ℝ) ≤ K * n * Real.log (n : ℝ) ^ (1 - delta)) := by
  obtain ⟨hδβ, _hβC, P₁, P₂, c, Kβ, n0β, hKβ, hrun⟩ := ExactDFTRefine.Main.beta_bound
  obtain ⟨_hpos, ho⟩ := ExactDFTRefine.Main.loglog_absorption
  have hev := ho.eventuallyLE
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N1, hN1⟩ := hev
  refine ⟨P₁, P₂, c, Kβ, max n0β (max N1 3), hKβ, fun n hn1 x => ?_⟩
  obtain ⟨W, hWrun, hWbound⟩ := hrun n hn1 x
  refine ⟨W, hWrun, fun hn0 => ?_⟩
  have hn0β : n0β ≤ n := le_trans (le_max_left _ _) hn0
  have hnN1 : N1 ≤ n := le_trans (le_max_of_le_right (le_max_left _ _)) hn0
  have hn3 : 3 ≤ n := le_trans (le_max_of_le_right (le_max_right _ _)) hn0
  have hW := hWbound hn0β
  set A : ℝ := (n : ℝ) with hA
  set L : ℝ := Real.log A with hLdef
  have hA3 : (3 : ℝ) ≤ A := by rw [hA]; exact_mod_cast hn3
  have hApos : 0 < A := by linarith
  have hLpos : 0 < L := by
    rw [hLdef]
    apply Real.log_pos
    linarith
  have hnorm := hN1 n hnN1
  have hloglog_sq_nonneg : (0:ℝ) ≤ (Real.log L) ^ 2 := sq_nonneg _
  have hrpow_nonneg : (0:ℝ) ≤ L ^ (beta - delta) := Real.rpow_nonneg hLpos.le _
  have hle : (Real.log L) ^ 2 ≤ L ^ (beta - delta) := by
    have h1 : ‖(Real.log L) ^ 2‖ = (Real.log L) ^ 2 := by
      rw [Real.norm_eq_abs, abs_of_nonneg hloglog_sq_nonneg]
    have h2 : ‖L ^ (beta - delta)‖ = L ^ (beta - delta) := by
      rw [Real.norm_eq_abs, abs_of_nonneg hrpow_nonneg]
    rw [h1, h2] at hnorm
    exact hnorm
  have hcoef_nonneg : (0:ℝ) ≤ Kβ * A * L ^ (1 - beta) := by
    apply mul_nonneg _ (Real.rpow_nonneg hLpos.le _)
    exact mul_nonneg hKβ.le hApos.le
  have hstep : Kβ * A * L ^ (1 - beta) * (Real.log L) ^ 2
      ≤ Kβ * A * L ^ (1 - beta) * L ^ (beta - delta) :=
    mul_le_mul_of_nonneg_left hle hcoef_nonneg
  have hpow : L ^ (1 - beta) * L ^ (beta - delta) = L ^ (1 - delta) := by
    rw [← Real.rpow_add hLpos]
    congr 1
    ring
  have heq : Kβ * A * L ^ (1 - beta) * L ^ (beta - delta) = Kβ * A * L ^ (1 - delta) := by
    calc Kβ * A * L ^ (1 - beta) * L ^ (beta - delta)
        = Kβ * A * (L ^ (1 - beta) * L ^ (beta - delta)) := by ring
      _ = Kβ * A * L ^ (1 - delta) := by rw [hpow]
  calc (W : ℝ) ≤ Kβ * A * L ^ (1 - beta) * (Real.log L) ^ 2 := hW
    _ ≤ Kβ * A * L ^ (1 - beta) * L ^ (beta - delta) := hstep
    _ = Kβ * A * L ^ (1 - delta) := heq
