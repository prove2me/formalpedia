-- Prove2me | solution 1 for DirichletTransform.continuous_positiveGammaPower
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:34:50.221395+00:00
-- url     : https://prove2.me/submissions/131d1117-2ad5-44a7-aa93-f6047ae90dc2

module
public import Definitions.hex_39.hex_d6.Def_Pochhammer_Gamma
public import Definitions.hex_94.hex_a5.Def_Pochhammer_ComplexPowMeasurable
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Definitions.hex_a8.hex_39.Def_Pochhammer_PositiveCpow
public import Theorems.hex_99.hex_ad.Thm_DirichletTransform_continuous_positiveCpow

set_option autoImplicit true
@[expose] public section
open Complex Set Filter
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
namespace DirichletTransform
theorem _root_.solution {a : ℂ} (ha : 1 < a.re) :
    Continuous (positiveGammaPower a) :=
  (continuous_positiveCpow (by simp only [sub_re, one_re]; linarith)).div_const _
end DirichletTransform
