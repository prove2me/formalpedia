-- Prove2me | solution 1 for herglotzWave_eq_integral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:29:23.538136+00:00
-- url     : https://prove2.me/submissions/ef1c9b52-b72e-4be4-a0c8-5909cad69841

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_8b.hex_04.Thm_circCoeff_apply


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution (k : ℝ) (a : CircFun) (z : ℂ) :
    herglotzWave k a z = ∫ x, herglotzDir k a z x ∂AddCircle.haarAddCircle := by
  rw [herglotzWave, circCoeff_apply, fourierCoeff]
  simp
