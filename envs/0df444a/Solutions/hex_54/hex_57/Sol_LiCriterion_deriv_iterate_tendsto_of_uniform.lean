-- Prove2me | solution 1 for LiCriterion.deriv_iterate_tendsto_of_uniform
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T11:42:47.06671+00:00
-- url     : https://prove2.me/submissions/9f40c2b7-73c4-4ce1-adec-c592633f0c99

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
theorem _root_.solution
    (f : ℕ → ℂ → ℂ) (g : ℂ → ℂ) (z₀ : ℂ) (r : ℝ) (n : ℕ)
    (hrpos : 0 < r)
    (han_partial : ∀ k, AnalyticOnNhd ℂ (f k) (Metric.ball z₀ r))
    (_han_limit : AnalyticOnNhd ℂ g (Metric.ball z₀ r))
    (hunif_conv : TendstoUniformlyOn f g atTop (Metric.ball z₀ r)) :
    Filter.Tendsto (fun k => (deriv^[n] (f k)) z₀ / n.factorial)
      atTop (𝓝 ((deriv^[n] g) z₀ / n.factorial)) := by
  -- Proof by induction on n
  induction n with
  | zero =>
    -- Base case: deriv^[0] = id, so we need f_k(z₀) → g(z₀)
    simp only [Function.iterate_zero, id_eq, Nat.factorial_zero, Nat.cast_one, div_one]
    -- From uniform convergence on the ball, we get pointwise convergence at z₀
    have hz₀ : z₀ ∈ Metric.ball z₀ r := Metric.mem_ball_self hrpos
    exact hunif_conv.tendsto_at hz₀
  | succ n ih =>
    -- Inductive step: prove deriv^[n+1](f_k)(z₀)/(n+1)! → deriv^[n+1](g)(z₀)/(n+1)!
    -- Strategy: iterate derivative convergence n+1 times, then extract pointwise convergence
    -- Helper lemma: uniform convergence of m-th derivatives for m ≤ n+1
    have h_deriv_conv : ∀ m : ℕ, m ≤ n + 1 →
        TendstoLocallyUniformlyOn
          (fun k => deriv^[m] (f k)) (deriv^[m] g) atTop (Metric.ball z₀ r) := by
      intro m hm
      induction m with
      | zero =>
        -- Base: deriv^[0] = id, so this is just hunif_conv converted to locally uniform
        simp only [Function.iterate_zero, id_eq]
        exact hunif_conv.tendstoLocallyUniformlyOn
      | succ m' ih_m' =>
        -- Inductive: apply TendstoLocallyUniformlyOn.deriv
        have hm' : m' ≤ n + 1 := by omega
        have h_prev := ih_m' hm'
        -- Need: eventually all deriv^[m'] (f k) are differentiable
        have h_diff : ∀ᶠ k in atTop, DifferentiableOn ℂ (deriv^[m'] (f k)) (Metric.ball z₀ r) := by
          apply Eventually.of_forall
          intro k
          -- Use: AnalyticOnNhd.iterated_deriv and AnalyticOnNhd.differentiableOn
          have h_iter : AnalyticOnNhd ℂ (deriv^[m'] (f k)) (Metric.ball z₀ r) :=
            (han_partial k).iterated_deriv m'
          exact h_iter.differentiableOn
        -- Ball is open
        have h_open : IsOpen (Metric.ball z₀ r) := Metric.isOpen_ball
        -- Apply the derivative convergence theorem from Mathlib
        -- This is theorem `_root_.TendstoLocallyUniformlyOn.deriv`
        -- from `LocallyUniformLimit.lean` (line 150).
        have h_deriv := TendstoLocallyUniformlyOn.deriv h_prev h_diff h_open
        -- `h_deriv : TendstoLocallyUniformlyOn
        --   (deriv ∘ fun k => deriv^[m'] (f k)) (deriv (deriv^[m'] g))`
        -- We need: TendstoLocallyUniformlyOn (fun k => deriv^[m'+1] (f k)) (deriv^[m'+1] g)
        -- Key: deriv^[m'+1] = deriv ∘ deriv^[m'] by Function.iterate_succ'
        have h_lhs : (fun k => deriv^[m'+1] (f k)) = (deriv ∘ fun k => deriv^[m'] (f k)) := by
          ext k x; simp only [Function.comp_apply, Function.iterate_succ']
        have h_rhs : deriv^[m'+1] g = deriv (deriv^[m'] g) := by
          simp only [Function.iterate_succ', Function.comp_apply]
        rw [h_lhs, h_rhs]
        exact h_deriv
    -- Extract pointwise convergence at z₀ for the (n+1)-th derivative
    have h_conv := h_deriv_conv (n + 1) (le_refl _)
    have hz₀ : z₀ ∈ Metric.ball z₀ r := Metric.mem_ball_self hrpos
    -- Extract pointwise convergence using TendstoLocallyUniformlyOn.tendsto_at
    have h_ptwise : Filter.Tendsto (fun k => (deriv^[n+1] (f k)) z₀)
        atTop (𝓝 ((deriv^[n+1] g) z₀)) :=
      h_conv.tendsto_at hz₀
    -- Divide both sides by (n+1)! to get the desired form
    exact h_ptwise.div_const ((n + 1).factorial : ℂ)
end LiCriterion
