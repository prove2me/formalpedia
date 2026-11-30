-- Prove2me | solution 1 for LiCriterion.coeff_sum_formula_precise_reduction
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:14:35.248863+00:00
-- url     : https://prove2.me/submissions/b564b044-c2c4-4768-ac2d-1a7b12232a1e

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
import Theorems.hex_9a.hex_4d.Thm_LiCriterion_NontrivialZero_ne_zero
import Theorems.hex_85.hex_18.Thm_LiCriterion_NontrivialZero_ne_one
import Theorems.hex_7d.hex_a2.Thm_LiCriterion_taylorCoeff_finite_Li
import Theorems.hex_54.hex_57.Thm_LiCriterion_deriv_iterate_tendsto_of_uniform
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
theorem _root_.solution (n : ℕ)
    (T : ℕ → Finset NontrivialZero) (monoT : Monotone T)
    (cover : (⋃ n, (T n : Set NontrivialZero)) = Set.univ)
    (hunif : ∃ r > 0,
      AnalyticOnNhd ℂ (logDeriv (fun z => riemannXi (1 / (1 - z)))) (Metric.ball 0 r) ∧
      (∀ n, AnalyticOnNhd ℂ
        (logDeriv (fun z => (∏ ρ ∈ (T n).image (fun ρ => ρ.val), (1 - (1 / (1 - z)) / ρ))))
        (Metric.ball 0 r)) ∧
      TendstoUniformlyOn (fun n z =>
        logDeriv (fun w => (∏ ρ ∈ (T n).image (fun ρ => ρ.val), (1 - (1 / (1 - w)) / ρ))) z)
        (logDeriv (fun z => riemannXi (1 / (1 - z)))) atTop (Metric.ball 0 r))
    (hsum : Summable (fun ρ : NontrivialZero =>
      (1 - (1 - 1/(ρ.val)) ^ (-(n+1 : ℤ))))) :
    taylorCoeff riemannXi n
      = ∑' ρ : NontrivialZero, (1 - (1 - 1/(ρ.val)) ^ (-(n+1 : ℤ))) := by
  classical
  -- Define the finite approximants φₙ from T n
  let S : ℕ → Finset ℂ := fun k => (T k).image (fun ρ => ρ.val)
  let fS : ℕ → (ℂ → ℂ) := fun k s => ∏ c ∈ S k, (1 - s/c)
  let φS : ℕ → (ℂ → ℂ) := fun k z => fS k (1/(1-z))
  -- Step 1: finite coefficient identity for each k
  have hfin : ∀ k, (deriv^[n] (logDeriv (φS k))) 0 / n.factorial
          = ∑ c ∈ S k, (1 - (1 - 1/c) ^ (-(n+1 : ℤ))) := by
    intro k
    -- Unfold local definitions
    have hS0 : (0 : ℂ) ∉ S k := by
      intro h
      rcases Finset.mem_image.mp h with ⟨ρ, hρT, hval⟩
      exact (NontrivialZero.ne_zero ρ) (by simp [hval])
    have hS1 : ∀ c ∈ S k, c ≠ (1 : ℂ) := by
      intro c hc
      rcases Finset.mem_image.mp hc with ⟨ρ, hρT, rfl⟩
      exact NontrivialZero.ne_one ρ
    simpa [S, fS, φS] using taylorCoeff_finite_Li (S := S k) hS0 n (by intro c hc; exact hS1 c hc)
  -- Step 2: the left side tends to taylorCoeff riemannXi n by uniform convergence
  -- (Weierstrass/Cauchy coefficient extraction on a small disk around 0)
  have hleft :
      Filter.Tendsto (fun k => (deriv^[n] (logDeriv (φS k))) 0 / n.factorial)
        atTop (𝓝 (taylorCoeff riemannXi n)) := by
    -- Extract r and properties from hunif
    obtain ⟨r, hrpos, han_limit, han_partial, hunif_conv⟩ := hunif
    -- Apply Weierstrass theorem: uniform convergence → convergence of Taylor coefficients
    -- The sequence is: logDeriv (φS k)
    -- The limit is: logDeriv (fun z => riemannXi (1/(1-z)))
    have h_coeffs := deriv_iterate_tendsto_of_uniform
      (fun k => logDeriv (φS k))
      (logDeriv (fun z => riemannXi (1/(1-z))))
      0 r n
      hrpos han_partial han_limit hunif_conv
    -- Key: taylorCoeff is DEFINED as (deriv^[n] (logDeriv (phi f))) 0 / n!
    -- where phi f z = f (1/(1-z))
    -- So taylorCoeff riemannXi n = (deriv^[n] (logDeriv (fun z => riemannXi (1/(1-z))))) 0 / n!
    -- This is exactly the limit that Weierstrass gives us!
    -- h_coeffs gives us convergence to (deriv^[n] (logDeriv (fun z => riemannXi (1/(1-z))))) 0 / n!
    -- By definition, taylorCoeff riemannXi n = (deriv^[n] (logDeriv (phi riemannXi))) 0 / n!
    -- and phi riemannXi z = riemannXi (1/(1-z)) by definition
    -- Therefore these are definitionally equal
    exact h_coeffs
  -- Step 3: the right side tends to the `tsum` by summability and the covering
  have hright :
      Filter.Tendsto (fun k => ∑ c ∈ S k, (1 - (1 - 1/c) ^ (-(n+1 : ℤ))))
        atTop (𝓝 (∑' ρ : NontrivialZero, (1 - (1 - 1/(ρ.val)) ^ (-(n+1 : ℤ))))) := by
    -- Standard "partial sums → tsum" for an increasing exhaustion by finite sets.
    -- Strategy: Use that T k exhausts NontrivialZero and sum over T k first
    -- First rewrite: ∑ c ∈ S k, f(c) = ∑ ρ ∈ T k, f(ρ.val)
    have h_rewrite : ∀ k, ∑ c ∈ S k, (1 - (1 - 1/c) ^ (-(n+1 : ℤ))) =
                           ∑ ρ ∈ T k, (1 - (1 - 1/(ρ.val)) ^ (-(n+1 : ℤ))) := by
      intro k
      simp only [S]
      rw [Finset.sum_image]
      -- Need to show the function ρ ↦ ρ.val is injective on T k
      intro ρ₁ _ ρ₂ _ hval
      exact Subtype.ext hval
    -- Now use that Finset.sum over increasing sets → tsum
    rw [Filter.tendsto_congr' (Filter.Eventually.of_forall h_rewrite)]
    -- Key fact: by cover, every ρ is eventually in T k
    -- So the Finset sums converge to the tsum
    -- Strategy: Use that hsum gives us HasSum, and partial sums → tsum for HasSum
    have h_hassum : HasSum (fun ρ : NontrivialZero => (1 - (1 - 1/(ρ.val)) ^ (-(n+1 : ℤ))))
                           (∑' ρ : NontrivialZero, (1 - (1 - 1/(ρ.val)) ^ (-(n+1 : ℤ)))) := by
      exact Summable.hasSum hsum
    -- HasSum means: Tendsto (fun s : Finset NontrivialZero => ∑ ρ ∈ s, ...) atTop (𝓝 tsum)
    -- We need: Tendsto (fun k : ℕ => ∑ ρ ∈ T k, ...) atTop (𝓝 tsum)
    -- Key: T k tends to atTop in the filter of finite sets (by monotonicity + cover)
    -- First show T tends to atTop
    have hT_atTop : Filter.Tendsto T atTop (atTop : Filter (Finset NontrivialZero)) := by
      apply Monotone.tendsto_atTop_finset monoT
      intro ρ
      -- Every ρ is in ⋃ n, (T n).toSet by cover
      have : ρ ∈ (⋃ n, (T n : Set NontrivialZero)) := by
        rw [cover]
        exact Set.mem_univ ρ
      simp only [Set.mem_iUnion] at this
      exact this
    -- Now compose: if F tends to L along atTop, and T tends to atTop, then F ∘ T tends to L
    have := h_hassum.comp hT_atTop
    exact this
  -- Step 4: pass to the limit on both sides
  -- We have: LHS k → taylorCoeff riemannXi n and RHS k → tsum
  -- And LHS k = RHS k for all k (by hfin)
  -- Therefore the limits must be equal
  -- Rewrite hleft using the equality hfin
  have hleft' : Filter.Tendsto (fun k => ∑ c ∈ S k, (1 - (1 - 1/c) ^ (-(n+1 : ℤ))))
        atTop (𝓝 (taylorCoeff riemannXi n)) := by
    exact Filter.Tendsto.congr' (Filter.Eventually.of_forall hfin) hleft
  -- Two limits of the same sequence must be equal
  exact tendsto_nhds_unique hleft' hright
end LiCriterion
