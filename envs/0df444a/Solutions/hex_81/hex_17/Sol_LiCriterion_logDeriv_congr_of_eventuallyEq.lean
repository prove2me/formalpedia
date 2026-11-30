-- Prove2me | solution 1 for LiCriterion.logDeriv_congr_of_eventuallyEq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T09:59:20.832801+00:00
-- url     : https://prove2.me/submissions/2ef91bdc-2c55-4890-ae34-8a6246da9b05

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Topology.NhdsWithin
import Definitions.hex_db.hex_9e.Def_Lc_LiCriterion_LogDerivPole

set_option autoImplicit false
open scoped Topology
open Filter
open LiCriterion
namespace LiCriterion
theorem _root_.solution (f g : ℂ → ℂ) (z : ℂ) (h : f =ᶠ[𝓝 z] g) :
    _root_.logDeriv f z = _root_.logDeriv g z := by
  have hder : deriv f z = deriv g z := Filter.EventuallyEq.deriv_eq (f₁ := f) (f := g) (x := z) h
  have hval : f z = g z := Filter.EventuallyEq.eq_of_nhds h
  simp [_root_.logDeriv, hder, hval]
end LiCriterion
