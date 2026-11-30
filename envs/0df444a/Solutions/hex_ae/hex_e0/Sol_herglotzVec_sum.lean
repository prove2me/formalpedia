-- Prove2me | solution 1 for herglotzVec_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:38:28.057702+00:00
-- url     : https://prove2.me/submissions/d392ad19-0bfb-4c21-b331-91fd2f8d9b22

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Complex
theorem _root_.solution {m : ℕ} (k : ℝ) (a : Fin m → CircFun) (c : Fin m → ℂ) (z : ℂ) :
    herglotzVec k (∑ i, c i • a i) z = ∑ i, c i • herglotzVec k (a i) z := by
  simp only [herglotzVec, herglotzDir, Finset.sum_mul, smul_mul_assoc, map_sum, map_smul]
