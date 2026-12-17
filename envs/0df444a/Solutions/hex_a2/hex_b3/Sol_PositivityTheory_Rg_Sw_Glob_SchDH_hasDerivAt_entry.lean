-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.Glob.SchDH.hasDerivAt_entry
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-14T05:58:07.940027+00:00
-- url     : https://prove2.me/submissions/1e3b76ca-7abd-4303-a354-ad94655143be

import Mathlib
set_option maxHeartbeats 400000

noncomputable section
open Filter Topology MvPolynomial Set
open scoped ContDiff
variable {m n : ℕ}

theorem solution (X : Matrix (Fin m) (Fin m) ℂ) (a c : Fin m) :
    HasDerivAt (fun t : ℝ => (NormedSpace.exp ((t : ℂ) • X)) a c) (X a c) 0 := by
  let _ : NormedRing (Matrix (Fin m) (Fin m) ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix (Fin m) (Fin m) ℂ) := Matrix.linftyOpNormedAlgebra
  let _ : NormedAlgebra ℝ (Matrix (Fin m) (Fin m) ℂ) := NormedAlgebra.restrictScalars ℝ ℂ _
  have h := hasDerivAt_exp_smul_const' (𝕂 := ℝ) (𝔸 := Matrix (Fin m) (Fin m) ℂ) X (0 : ℝ)
  have h2 : HasDerivAt (fun t : ℝ => NormedSpace.exp ((t : ℂ) • X)) (NormedSpace.exp ((0 : ℝ) • X) * X) 0 := by
    have e : (fun t : ℝ => NormedSpace.exp ((t : ℂ) • X)) = (fun u : ℝ => NormedSpace.exp (u • X)) := by
      funext t; rw [Complex.coe_smul]
    rw [e]
    simp only [zero_smul, NormedSpace.exp_zero, one_mul]
    exact h.congr_deriv (by simp)
  have h3 := (hasDerivAt_pi.1 ((hasDerivAt_pi.1 h2) a)) c
  simpa using h3

