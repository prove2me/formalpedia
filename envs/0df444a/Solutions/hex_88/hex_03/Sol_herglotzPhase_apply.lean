-- Prove2me | solution 1 for herglotzPhase_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T17:23:11.762464+00:00
-- url     : https://prove2.me/submissions/eb79b3a0-4af5-44ae-aad4-d09d8db9e91a

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Complex
theorem _root_.solution (k : ℝ) (w : ℂ) :
    herglotzPhase k w = (-(I * k / 2)) • (w • (fourier (-1) : CircFun) +
      conj w • (fourier 1 : CircFun)) := by
  simp [herglotzPhase]
