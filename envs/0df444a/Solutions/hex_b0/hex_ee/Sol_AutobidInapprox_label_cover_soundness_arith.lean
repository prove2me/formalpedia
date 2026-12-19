-- Prove2me | solution 1 for AutobidInapprox.label_cover_soundness_arith
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T18:22:31.45324+00:00
-- url     : https://prove2.me/submissions/4db285c2-dee3-4fea-af8f-f2f2f5e4e3b8

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

theorem solution (δ ε γ : ℝ) (hδ : 0 < δ) (hε : 0 < ε)
    (hγ1 : γ ≤ 1) (nV nE s : ℕ) (M K η S : ℝ) (hM : M = (1 + ε) / δ)
    (hη : η * (nV * (s * M + K) + 5 * nE * s) ≤ δ * nE) (hS : S ≤ δ * nE) :
    η * (nV * (s * M + K) + 5 * nE * s) + γ * nE + (1 - γ) * S + nE * (1 + ε) / M
      ≤ 3 * δ * nE + γ * (1 - δ) * nE := by
  have hM' : (nE : ℝ) * (1 + ε) / M = δ * nE := by
    rw [hM]; field_simp
  have h2 : (1 - γ) * S ≤ (1 - γ) * (δ * nE) :=
    mul_le_mul_of_nonneg_left hS (by linarith)
  rw [hM']
  nlinarith
