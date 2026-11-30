-- Prove2me | solution 1 for LiCriterion.phi_analytic
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:00:07.41945+00:00
-- url     : https://prove2.me/submissions/b25deca6-aa6d-4661-a87b-8c2436dc5d68

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Algebra.Order.Module.Field
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Calculus.LogDerivUniformlyOn
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Data.EReal.Inv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.MetricSpace.Bounded
import Definitions.hex_ad.hex_7c.Def_Lc_XiZeros
import Definitions.hex_3f.hex_a7.Def_Hadamard_Basic
import Definitions.hex_f3.hex_68.Def_Hadamard_OrderOne_MultipliableFactors
import Definitions.hex_3c.hex_76.Def_Lc_LiCriterion_MobiusMap
import Definitions.hex_0d.hex_85.Def_Lc_LiCriterion_GenusOne
import Definitions.hex_a4.hex_43.Def_Lc_LiCriterion_Pringsheim
import Definitions.hex_57.hex_a2.Def_Lc_LiCriterion_Basic
import Theorems.hex_a7.hex_74.Thm_LiCriterion_f_analytic_of_differentiable

set_option autoImplicit false
open Complex Real Set Function Filter
open scoped Topology ComplexConjugate
set_option linter.style.longFile 5300
open LiCriterion
namespace LiCriterion
theorem _root_.solution {f : ℂ → ℂ} (hf_entire : Differentiable ℂ f)
    {z : ℂ} (hz : ‖z‖ < 1) : AnalyticAt ℂ (phi f) z := by
  unfold phi
  -- phi f = f ∘ (λ w, 1/(1-w))
  apply AnalyticAt.comp
  · -- f is analytic at 1/(1-z)
    exact f_analytic_of_differentiable hf_entire _
  · -- The map w ↦ 1/(1-w) is analytic at z
    have h_ne : (1 : ℂ) - z ≠ 0 := by
      intro h_eq
      have z_eq_one : z = 1 := by
        rw [sub_eq_zero] at h_eq
        exact h_eq.symm
      have norm_one : ‖(1 : ℂ)‖ = 1 := by norm_num
      rw [z_eq_one] at hz
      rw [norm_one] at hz
      exact absurd hz (lt_irrefl 1)
    apply AnalyticAt.div
    · exact analyticAt_const
    · exact analyticAt_const.sub analyticAt_id
    · exact h_ne
end LiCriterion
