-- Prove2me | solution 1 for LiCriterion.deriv_conj_eq_of_conj_invariant
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T09:33:21.144686+00:00
-- url     : https://prove2.me/submissions/0182e446-1a81-4d8b-8fb3-6558d5358e74

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Definitions.hex_a4.hex_43.Def_Lc_LiCriterion_Pringsheim

set_option autoImplicit false
open Complex
open scoped ComplexConjugate
open LiCriterion
namespace LiCriterion
theorem _root_.solution (f : ℂ → ℂ) (hf : ∀ z, f (conj z) = conj (f z)) (z : ℂ) :
    deriv f (conj z) = conj (deriv f z) := by
  classical
  by_cases hd : DifferentiableAt ℂ f z
  · have hder : HasDerivAt f (deriv f z) z := hd.hasDerivAt
    have hconj :
        HasDerivAt (conj ∘ f ∘ conj) (conj (deriv f z)) (conj z) :=
      (HasDerivAt.conj_conj (f := f) (f' := deriv f z) (x := z) hder)
    have hfun : (conj ∘ f ∘ conj) = f := by
      funext w
      have hw : f w = conj (f (conj w)) := by
        simpa using (hf (conj w))
      simpa [Function.comp_def] using hw.symm
    have hconj' : HasDerivAt f (conj (deriv f z)) (conj z) := by
      simpa [hfun] using hconj
    have hd_conj : DifferentiableAt ℂ f (conj z) := by
      have hd' :
          DifferentiableAt ℂ (conj ∘ f ∘ conj) (conj z) :=
        (DifferentiableAt.conj_conj (f := f) (x := z) hd)
      simpa [hfun] using hd'
    have hder_conj : HasDerivAt f (deriv f (conj z)) (conj z) := hd_conj.hasDerivAt
    exact (hder_conj.unique hconj')
  · have hd_conj : ¬ DifferentiableAt ℂ f (conj z) := by
      intro h
      have h' :
          DifferentiableAt ℂ (conj ∘ f ∘ conj) (conj (conj z)) :=
        (DifferentiableAt.conj_conj (f := f) (x := conj z) h)
      have hfun : (conj ∘ f ∘ conj) = f := by
        funext w
        have hw : f w = conj (f (conj w)) := by
          simpa using (hf (conj w))
        simpa [Function.comp_def] using hw.symm
      have : DifferentiableAt ℂ f z := by simpa [hfun] using h'
      exact hd this
    simp [deriv_zero_of_not_differentiableAt hd, deriv_zero_of_not_differentiableAt hd_conj]
end LiCriterion
