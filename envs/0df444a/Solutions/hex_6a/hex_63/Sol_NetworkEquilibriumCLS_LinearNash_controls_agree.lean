-- Prove2me | solution 1 for NetworkEquilibriumCLS.LinearNash.controls_agree
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T22:42:48.93654+00:00
-- url     : https://prove2.me/submissions/fc8c65fd-6ddb-4b5d-8618-b8f1823d7f2e

import Mathlib
import Theorems.hex_05.hex_b4.Thm_NetworkEquilibriumCLS_LinearNash_potential_derivatives

open NetworkEquilibriumCLS.LinearNash

theorem solution :
    ∀ (m n : ℕ), 0 < m → 0 < n →
    ∀ (p : Quadratic m) (h : BooleanPolynomial n) (v : Coordinate m n → ℝ),
      IsNormalized p → FunctionKKT (potential p h) v →
      ∀ q, controlS v q = controlT v q ∧ controlT v q = controlAverage v q := by
  intro m n hm hn p h v hN hK q
  obtain ⟨hcube, hk⟩ := hK
  have d := potential_derivatives m n hm hn p h v hN hcube q ⟨0, hm⟩
  have gs := d.2.2.1
  have gt := d.2.2.2
  have hS := hk (sIndex q)
  have hT := hk (tIndex q)
  have cs := hcube (sIndex q)
  have ct := hcube (tIndex q)
  simp only [controlS, controlT] at gs gt ⊢
  rw [gs] at hS; rw [gt] at hT
  have hst : v (sIndex q) = v (tIndex q) := by
    rcases lt_trichotomy (v (sIndex q)) (v (tIndex q)) with hlt | heq | hgt
    · have h1 := hS.2 (by linarith)
      have h2 := hT.1 (by linarith)
      linarith
    · exact heq
    · have h1 := hS.1 (by linarith)
      have h2 := hT.2 (by linarith)
      linarith
  refine ⟨hst, ?_⟩
  simp only [controlAverage, controlS, controlT]
  rw [hst]; ring
