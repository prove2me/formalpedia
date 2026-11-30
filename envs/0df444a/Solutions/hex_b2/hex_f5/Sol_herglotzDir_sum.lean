-- Prove2me | solution 1 for herglotzDir_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:32:31.370644+00:00
-- url     : https://prove2.me/submissions/8490411d-1f0d-4067-b0bf-852526b0c863

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution {m : ℕ} (k : ℝ) (a : Fin m → CircFun) (c : Fin m → ℂ) (z : ℂ) :
    herglotzDir k (∑ i, c i • a i) z = ∑ i, c i • herglotzDir k (a i) z := by
  simp only [herglotzDir, Finset.sum_mul, smul_mul_assoc]
