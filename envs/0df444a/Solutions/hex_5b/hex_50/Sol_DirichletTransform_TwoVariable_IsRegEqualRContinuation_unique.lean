-- Prove2me | solution 1 for DirichletTransform.TwoVariable.IsRegEqualRContinuation.unique
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:10:05.455708+00:00
-- url     : https://prove2.me/submissions/cbe8f66b-3b0a-4148-b82f-c3f74721af09

module
public import Definitions.hex_cf.hex_7a.Def_Carlson_TwoVariable_QuadraticContinuation
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Definitions.hex_53.hex_1c.Def_Carlson_TwoVariable_EqualParameter

set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform DirichletTransform.TwoVariable
namespace DirichletTransform.TwoVariable
namespace IsRegEqualRContinuation
theorem _root_.solution {t x y : ℂ} {F G : ℂ → ℂ}
    (hF : IsRegEqualRContinuation t x y F) (hG : IsRegEqualRContinuation t x y G) : F = G := by
  apply hF.1.eq_of_eventuallyEq hG.1 (z₀ := (1 : ℂ))
  filter_upwards [Complex.continuous_re.continuousAt.eventually_const_lt
    (show (0 : ℝ) < (1 : ℂ).re by norm_num)] with β hβ
  rw [hF.2 β hβ, hG.2 β hβ]
end IsRegEqualRContinuation
end DirichletTransform.TwoVariable
