-- Prove2me | solution 1 for DirichletTransform.continuous_positiveCpow
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:13:27.467714+00:00
-- url     : https://prove2.me/submissions/9c293d8c-3e2f-4287-a7cb-9cda2d19fe48

module
public import Definitions.hex_39.hex_d6.Def_Pochhammer_Gamma
public import Definitions.hex_94.hex_a5.Def_Pochhammer_ComplexPowMeasurable
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Definitions.hex_a8.hex_39.Def_Pochhammer_PositiveCpow

set_option autoImplicit true
@[expose] public section
open Complex Set Filter
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
namespace DirichletTransform
theorem _root_.solution {a : ℂ} (ha : 0 < a.re) :
    Continuous (positiveCpow a) := by
  have ha0 : a ≠ 0 := by intro h; simp [h] at ha
  have heq : positiveCpow a = fun x : ℝ => ((max x 0 : ℝ) : ℂ) ^ a := by
    funext x
    by_cases hx : 0 < x
    · simp [positiveCpow, hx, max_eq_left hx.le]
    · simp [positiveCpow, hx, max_eq_right (le_of_not_gt hx), zero_cpow ha0]
  rw [heq]
  exact (continuous_ofReal_cpow_const ha).comp (continuous_id.max continuous_const)
end DirichletTransform
