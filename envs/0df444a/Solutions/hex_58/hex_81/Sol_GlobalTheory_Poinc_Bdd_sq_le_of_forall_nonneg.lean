-- Prove2me | solution 1 for GlobalTheory.Poinc.Bdd.sq_le_of_forall_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T12:58:18.814419+00:00
-- url     : https://prove2.me/submissions/4f4bd457-a209-46ec-9cf7-65da2325db48

import Mathlib
set_option autoImplicit false
noncomputable section
theorem solution {A B D : ℤ} (h : ∀ s t : ℤ, 0 ≤ s * s * A + 2 * (s * t) * B + t * t * D) :
    B * B ≤ A * D := by
  have hA := h 1 0
  have hD := h 0 1
  have h1 := h D (-B)
  have h2 := h B (-A)
  by_contra hc
  push Not at hc
  have hA' : 0 ≤ A := by simpa using hA
  have hD' : 0 ≤ D := by simpa using hD
  have e1 : D * (A * D - B * B) ≥ 0 := by nlinarith
  have e2 : A * (A * D - B * B) ≥ 0 := by nlinarith
  have hneg : A * D - B * B < 0 := by linarith
  have hD0 : D ≤ 0 := by by_contra x; push Not at x; nlinarith
  have hA0 : A ≤ 0 := by by_contra x; push Not at x; nlinarith
  have : A = 0 := by omega
  have : D = 0 := by omega
  subst_vars
  have a := h 1 1
  have b := h 1 (-1)
  have : B = 0 := by nlinarith
  subst this
  simp at hc
