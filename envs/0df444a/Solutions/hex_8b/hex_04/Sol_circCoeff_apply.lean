-- Prove2me | solution 1 for circCoeff_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T17:23:01.764346+00:00
-- url     : https://prove2.me/submissions/2a2ff17b-f611-47c3-9680-309fe8c46dab

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Complex
theorem _root_.solution (j : ℤ) (g : CircFun) : circCoeff j g = fourierCoeff g j := by
  simp only [circCoeff, ContinuousLinearMap.coe_comp', Function.comp_apply, lpEvalZ,
    LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  change (fourierBasis (T := 2 * π)).repr
      (ContinuousMap.toLp (E := ℂ) 2 (@AddCircle.haarAddCircle (2 * π) _) ℂ g) j = _
  rw [fourierBasis_repr, fourierCoeff_toLp]
