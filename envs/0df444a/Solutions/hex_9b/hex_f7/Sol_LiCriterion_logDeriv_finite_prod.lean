-- Prove2me | solution 1 for LiCriterion.logDeriv_finite_prod
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:00:36.746332+00:00
-- url     : https://prove2.me/submissions/0b4beb1d-1664-4644-9128-94942726321b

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
import Theorems.hex_e1.hex_1a.Thm_LiCriterion_differentiableAt_finset_prod
import Theorems.hex_cb.hex_73.Thm_LiCriterion_deriv_single_factor
import Theorems.hex_d4.hex_5d.Thm_Hadamard_canonicalProductPartial_empty
import Theorems.hex_aa.hex_ae.Thm_Hadamard_canonicalProduct_at_zero
attribute [local simp] Hadamard.canonicalProductPartial_empty
attribute [local simp] Hadamard.canonicalProduct_at_zero



set_option autoImplicit false
open Complex Real Set Function Filter
open scoped Topology ComplexConjugate
set_option linter.style.longFile 5300
open LiCriterion
namespace LiCriterion
theorem _root_.solution (S : Finset ℂ) (hS : 0 ∉ S) (s : ℂ) (hs : ∀ ρ ∈ S, s ≠ ρ) :
    let f := fun t => ∏ ρ ∈ S, (1 - t/ρ)
    deriv f s / f s = - ∑ ρ ∈ S, (1 / ρ) / (1 - s/ρ) := by
  -- Prove by induction on S
  induction S using Finset.induction_on with
  | empty =>
    -- Base case: empty product is 1, derivative is 0
    simp only [Finset.prod_empty, Finset.sum_empty]
    rw [deriv_const']
    simp only [zero_div, neg_zero]
  | @insert a T ha ih =>
    -- Inductive step
    intro f
    have ha0 : a ≠ 0 := by
      intro h
      rw [h] at ha
      have : 0 ∈ insert a T := by simp [h]
      exact hS this
    have hT0 : 0 ∉ T := by
      intro h
      have : 0 ∈ insert a T := Finset.mem_insert_of_mem h
      exact hS this
    have hsT : ∀ ρ ∈ T, s ≠ ρ := by
      intros ρ hρ
      exact hs ρ (Finset.mem_insert_of_mem hρ)
    have hsa : s ≠ a := hs a (Finset.mem_insert_self a T)
    -- Key: f(t) = (1 - t/a) * g(t) where g(t) = ∏_{ρ ∈ T} (1 - t/ρ)
    let g := fun t => ∏ ρ ∈ T, (1 - t/ρ)
    -- The product splits
    have prod_split : f = fun t => (1 - t/a) * g t := by
      ext t
      simp only [f, g, Finset.prod_insert ha]
    -- Apply product rule: (fg)' = f'g + fg'
    have deriv_prod : deriv f s = deriv (fun t => 1 - t/a) s * g s + (1 - s/a) * deriv g s := by
      rw [prod_split]
      have h1 : DifferentiableAt ℂ (fun t => (1 : ℂ) - t/a) s := by
        apply DifferentiableAt.sub
        · exact differentiableAt_const (c := (1 : ℂ))
        · apply DifferentiableAt.div_const
          exact differentiableAt_id
      have h2 : DifferentiableAt ℂ g s := by
        simp only [g]
        apply differentiableAt_finset_prod
        intros ρ hρ
        apply DifferentiableAt.sub
        · exact differentiableAt_const (c := (1 : ℂ))
        · apply DifferentiableAt.div_const
          exact differentiableAt_id
      exact deriv_mul h1 h2
    -- Compute f s
    have f_val : f s = (1 - s/a) * g s := by
      simp only [f, g, Finset.prod_insert ha]
    -- Now compute the logarithmic derivative
    calc deriv f s / f s
        = (deriv (fun t => 1 - t/a) s * g s + (1 - s/a) * deriv g s) / ((1 - s/a) * g s) := by
          rw [deriv_prod, f_val]
        _ = deriv (fun t => 1 - t/a) s / (1 - s/a) + deriv g s / g s := by
          -- We need to show:
          -- (deriv (fun t => 1 - t/a) s * g s + (1 - s/a) * deriv g s) / ((1 - s/a) * g s)
          -- = deriv (fun t => 1 - t/a) s / (1 - s/a) + deriv g s / g s
          have h_ne_a : (1 - s/a) ≠ 0 := by
            rw [sub_ne_zero]
            intro h
            have : s/a = 1 := h.symm
            have : s = a := by
              rw [div_eq_one_iff_eq] at this
              · exact this
              · exact ha0
            exact hsa this
          have h_ne_g : g s ≠ 0 := by
            simp only [g]
            apply Finset.prod_ne_zero_iff.mpr
            intros ρ hρ
            rw [sub_ne_zero]
            intro h
            have : s/ρ = 1 := h.symm
            have : s = ρ := by
              have hρ0 : ρ ≠ 0 := by
                intro h0
                rw [h0] at hρ
                exact hT0 hρ
              rw [div_eq_one_iff_eq] at this
              · exact this
              · exact hρ0
            exact hsT ρ hρ this
          -- Split the fraction
          rw [add_div]
          congr 1
          · -- First term: deriv (fun t => 1 - t/a) s * g s / ((1 - s/a) * g s)
            rw [mul_div_mul_right _ _ h_ne_g]
          · -- Second term: (1 - s/a) * deriv g s / ((1 - s/a) * g s)
            rw [mul_div_mul_left _ _ h_ne_a]
        _ = (-1/a) / (1 - s/a) + deriv g s / g s := by
          rw [deriv_single_factor a ha0]
        _ = -1/a / (1 - s/a) + (- ∑ ρ ∈ T, (1 / ρ) / (1 - s/ρ)) := by
          -- Apply induction hypothesis
          have ih_applied := ih hT0 hsT
          rw [ih_applied]
        _ = -(1/a / (1 - s/a) + ∑ ρ ∈ T, (1 / ρ) / (1 - s/ρ)) := by
          ring
        _ = - ∑ ρ ∈ insert a T, (1 / ρ) / (1 - s/ρ) := by
          rw [Finset.sum_insert ha]
end LiCriterion
