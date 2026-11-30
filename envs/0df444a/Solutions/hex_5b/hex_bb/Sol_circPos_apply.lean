-- Prove2me | solution 1 for circPos_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T17:36:10.162262+00:00
-- url     : https://prove2.me/submissions/8e5e91e6-b912-4acb-bc19-b7b614e0cff8

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_8b.hex_04.Thm_circCoeff_apply

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Complex
theorem _root_.solution (g : CircFun) (n : ℕ) : circPos g n = circCoeff ((n : ℤ) + 1) g := by
  rw [circCoeff_apply]
  simp only [circPos, ContinuousLinearMap.coe_comp', Function.comp_apply, shiftZ,
    LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  change (fourierBasis (T := 2 * π)).repr
      (ContinuousMap.toLp (E := ℂ) 2 (@AddCircle.haarAddCircle (2 * π) _) ℂ g)
      ((n : ℤ) + 1) = _
  rw [fourierBasis_repr, fourierCoeff_toLp]
