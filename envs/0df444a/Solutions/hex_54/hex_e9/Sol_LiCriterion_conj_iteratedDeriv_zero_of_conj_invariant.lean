-- Prove2me | solution 1 for LiCriterion.conj_iteratedDeriv_zero_of_conj_invariant
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T10:01:35.761557+00:00
-- url     : https://prove2.me/submissions/30d87156-e669-4c6c-b1b0-af98957a9ca0

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Definitions.hex_a4.hex_43.Def_Lc_LiCriterion_Pringsheim
import Theorems.hex_40.hex_fd.Thm_LiCriterion_iteratedDeriv_conj_eq_of_conj_invariant

set_option autoImplicit false
open Complex
open scoped ComplexConjugate
open LiCriterion
namespace LiCriterion
theorem _root_.solution (f : ℂ → ℂ) (hf : ∀ z, f (conj z) = conj (f z))
    (n : ℕ) :
    conj ((deriv^[n] f) 0) = (deriv^[n] f) 0 := by
  have := iteratedDeriv_conj_eq_of_conj_invariant f hf n (0 : ℂ)
  simpa using this.symm
end LiCriterion
