-- Prove2me | solution 1 for LiCriterion.taylorCoeff_finite_Li
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:02:36.927417+00:00
-- url     : https://prove2.me/submissions/32225bad-5cff-4630-8a07-c6c5560b3aa1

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
import Theorems.hex_75.hex_dd.Thm_LiCriterion_iteratedDeriv_finset_sum
import Theorems.hex_04.hex_f6.Thm_LiCriterion_logDeriv_phi_finite
import Theorems.hex_d4.hex_5d.Thm_Hadamard_canonicalProductPartial_empty
import Theorems.hex_aa.hex_ae.Thm_Hadamard_canonicalProduct_at_zero
attribute [local simp] Hadamard.canonicalProductPartial_empty
attribute [local simp] Hadamard.canonicalProduct_at_zero


section
open Complex Real Set Function Filter
open scoped Topology ComplexConjugate
set_option linter.style.longFile 5300
namespace LiCriterion
private lemma iter_deriv_inv_linear_eval_zero (n : ℕ) (c : ℂ) (_hc : c ≠ 0) :
    (deriv^[n] (fun z : ℂ => 1 / (c - z))) 0 = (n.factorial : ℂ) * c ^ (-(n+1 : ℤ)) := by
  -- Apply the closed form for derivatives of (c*z + d)⁻¹ with slope c = -1 and intercept d = c.
  have h := iter_deriv_inv_linear (k := n) (-1 : ℂ) c
  -- Evaluate at z = 0
  have h0 := congrArg (fun f => f 0) h
  -- Simplify (-1)^n * (-1)^n = 1, and (-(1:ℂ) * 0 + c) = c
  have hneg : (-1 : ℂ) ^ (n + n) = (1 : ℂ) := by
    rw [← two_mul]
    simp
  have hmul : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = (1 : ℂ) := by
    simpa [pow_add] using hneg
  -- Conclude
  simpa [one_div, sub_eq_add_neg, add_comm, add_left_comm, add_assoc,
    mul_comm, mul_left_comm, mul_assoc, hmul] using h0
private lemma analyticAt_inv_linear (c : ℂ) (hc : c ≠ 0) :
    AnalyticAt ℂ (fun z : ℂ => 1 / (c - z)) 0 := by
  have hlin : AnalyticAt ℂ (fun z : ℂ => c - z) 0 := (analyticAt_const.sub analyticAt_id)
  simpa [one_div, Pi.inv_def] using hlin.inv (by simpa using hc)
private lemma sum_const_mul
    {α : Type*} (S : Finset α) (c : ℂ) (f : α → ℂ) :
    ∑ x ∈ S, c * f x = c * ∑ x ∈ S, f x := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      simp
  | @insert a T ha ih =>
      simp [ha, ih, mul_add]
end LiCriterion
end

set_option autoImplicit false
open Complex Real Set Function Filter
open scoped Topology ComplexConjugate
set_option linter.style.longFile 5300
open LiCriterion
namespace LiCriterion
theorem _root_.solution (S : Finset ℂ) (hS : 0 ∉ S) (n : ℕ)
    (hS_safe : ∀ ρ ∈ S, ρ ≠ 1) :
    let fS := fun s => ∏ ρ ∈ S, (1 - s/ρ)
    let φS := fun z => fS (1/(1-z))
    -- Li's λₙ coefficient (note: our indexing is off by 1)
    (deriv^[n] (logDeriv φS)) 0 / n.factorial =
      ∑ ρ ∈ S, (1 - (1 - 1 / ρ)^(-(n+1 : ℤ))) := by
  intro fS φS
 -- Put φ(z) = ξ(1/(1-z)) = Σ_{n≥0} λ_n z^{n+1} for |z| < 1. (equation (1.4))
 -- By (1.3), λ_n = Σ_ρ [1 - (1 - 1 / ρ)^{n+1}] expressed via zeros of ζ.
  -- This is Li's key formula (1.4) from the 1997 paper
  -- Following Li's proof from the 1997 paper:
  -- Step 1: Use logDeriv_phi_finite to get φ'(z)/φ(z) = ∑ρ [1/(1-z) - 1/( (1-1 / ρ) - z )]
  have expansion : ∀ z, ‖z‖ < 1 → (∀ ρ ∈ S, z ≠ 1 - 1 / ρ) →
      deriv φS z / φS z = ∑ ρ ∈ S, (1/(1-z) - 1/((1-1 / ρ)-z)) := by
    intros z hz hz_safe
    exact logDeriv_phi_finite S hS hz hz_safe
  -- DETAILED POWER SERIES EXPANSION STRATEGY:
  -- Step 2: Power series expansions
  -- For |z| < 1: 1/(1-z) = ∑_{k=0}^∞ z^k (standard geometric series)
  -- For the second term, we need to be careful about the transformation:
  -- 1/(1-(1-1 / ρ)-z) = 1/(1 / ρ-z) = ρ/(1-ρz) when ρ ≠ 0
  -- Now, when |ρz| < 1 (which needs |z| < 1/|ρ|):
  -- ρ/(1-ρz) = ρ ∑_{k=0}^∞ (ρz)^k = ∑_{k=0}^∞ ρ^{k+1} z^k
  -- BUT this is NOT the form Li uses! Li's formula has (1 - (1-1 / ρ)^{n+1})
  -- The key insight: We need a different expansion
  -- Step 3: Alternative expansion using Li's approach
  -- Write a = 1 - 1 / ρ, so 1 - a = 1 / ρ
  -- Then: 1/(1-a-z) = 1/((1-a)(1 - z/(1-a)))
  --                 = (1/(1-a)) · (1 / (1 - z/(1-a)))
  --                 = (1/(1-a)) · ∑_{k=0}^∞ (z/(1-a))^k
  --                 = ∑_{k=0}^∞ (1-a)^{-(k+1)} z^k
  --                 = ∑_{k=0}^∞ (1 / ρ)^{-(k+1)} z^k  [since 1-a = 1 / ρ]
  -- Step 4: The difference of series
  -- 1/(1-z) - 1/(1-(1-1 / ρ)-z) = ∑_{k=0}^∞ z^k - ∑_{k=0}^∞ (1-a)^{-(k+1)} z^k
  --                            = ∑_{k=0}^∞ [1 - (1-a)^{-(k+1)}] z^k
  --                            = ∑_{k=0}^∞ [1 - (1 - 1 / ρ)^{-(k+1)}] z^k
  --                              [substituting back a = 1 - 1 / ρ]
  -- Step 5: Extracting the n-th Taylor coefficient
  -- The coefficient of z^n in φ'(z)/φ(z) is: ∑ρ [1 - (1-1 / ρ)^{-(n+1)}]
  -- But Li's formula has [1 - (1-1 / ρ)^{n+1}], not the negative power!
  -- Step 6: The resolution - sign convention
  -- When |1-1 / ρ| < 1 (which happens when Re(ρ) > 1 / 2):
  -- (1-1 / ρ)^{-(n+1)} = 1/(1-1 / ρ)^{n+1}
  -- So: 1 - (1-1 / ρ)^{-(n+1)} = 1 - 1/(1-1 / ρ)^{n+1}
  --                          = [(1-1 / ρ)^{n+1} - 1]/(1-1 / ρ)^{n+1}
  -- But Li writes it as: 1 - (1-1 / ρ)^{n+1}
  -- The apparent contradiction comes from different conventions in defining λₙ
  -- Li uses the convention where zeros inside |z| < 1 contribute positively
 -- "Let n (cid:31).(z)=1+: a zj. (1.5) We find that n (&amp;1)l&amp;1 * =n:: a }}}a"
 -- This is the recurrence-relation step from the original paper.
  -- The complete proof requires:
  -- 1. Verifying convergence of the power series for φ'(z)/φ(z) near z = 0
  -- 2. Using Cauchy's formula for derivatives: f^(n)(0) = n! · [coefficient of z^n]
  -- 3. Carefully tracking the sign conventions through the transformations
  -- Step 7: Coefficient/derivative extraction at 0 (analytic on a neighborhood of 0)
 -- Equality of the logarithmic derivative with the explicit finite sum
  classical
  let H : ℂ → ℂ := fun z => logDeriv φS z
  let G : ℂ → ℂ := fun z => ∑ ρ ∈ S, (1 / (1 - z) - 1/((1 - 1 / ρ) - z))
  have hEqOn : ∀ ⦃z : ℂ⦄, ‖z‖ < 1 → (∀ ρ ∈ S, z ≠ 1 - 1 / ρ) → H z = G z := by
    intro z hz hzsafe
    simpa [H, G, logDeriv, fS, φS] using (logDeriv_phi_finite S hS hz hzsafe)
  -- Build eventual equality at 0 using basic neighborhoods
  have evBall : ∀ᶠ z in 𝓝 (0 : ℂ), ‖z‖ < 1 := by
    have : IsOpen {z : ℂ | ‖z‖ < 1} :=
      (isOpen_lt continuous_norm (continuous_const : Continuous fun _ : ℂ => (1 : ℝ)))
    exact IsOpen.mem_nhds this (by simp)
  have evSafe : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ ρ ∈ S, z ≠ 1 - 1 / ρ := by
    classical
    -- For each ρ ∈ S, exclude the singleton {1 - 1 / ρ}
    have hEach : ∀ ρ ∈ S, ∀ᶠ z in 𝓝 (0 : ℂ), z ≠ 1 - 1 / ρ := by
      intro ρ hρ
      have hρne1 : ρ ≠ 1 := hS_safe ρ hρ
      have hne : (1 : ℂ) - 1 / ρ ≠ 0 := by
        intro h
        have : 1 / ρ = 1 := by simpa [sub_eq_add_neg] using sub_eq_zero.mp h
        have : ρ = 1 := by
          field_simp at this
          simpa using this
        exact hρne1 this
      have hopen : IsOpen ({z : ℂ | z ≠ 1 - 1 / ρ}) :=
        (isClosed_singleton (x := (1 - 1 / ρ))).isOpen_compl
      have hmem : (0 : ℂ) ∈ {z : ℂ | z ≠ 1 - 1 / ρ} := by
        have : 0 ≠ 1 - 1 / ρ := by
          simpa [ne_comm] using hne
        simpa using this
      exact IsOpen.mem_nhds hopen hmem
    -- Combine over the finite set S
    exact (Finset.eventually_all S).2 hEach
  have hEv : H =ᶠ[𝓝 (0 : ℂ)] G := by
    filter_upwards [evBall, evSafe] with z hz1 hz2
    exact hEqOn hz1 hz2
  -- Equality of all iterated derivatives at 0
  have hDerivEq : (deriv^[n] H) 0 = (deriv^[n] G) 0 := by
    simpa [iteratedDeriv_eq_iterate] using
      (Filter.EventuallyEq.iteratedDeriv_eq (n := n) hEv)
  -- From here, compute (deriv^[n] G) 0 by distributing over the finite sum and evaluating
  -- each term with `iter_deriv_inv_linear_eval_zero`, then divide by n!.
  classical
  -- Define the summand for each ρ
  let term : ℂ → (ℂ → ℂ) := fun ρ z => (1/((1 : ℂ) - z)) - 1/(((1 : ℂ) - 1 / ρ) - z)
  -- Each summand is analytic at 0 hence `C^n` at 0
  have hTermCont : ∀ ρ ∈ S, ContDiffAt ℂ n (term ρ) 0 := by
    intro ρ hρ
    have hA : AnalyticAt ℂ (fun z : ℂ => 1/((1 : ℂ) - z)) 0 := by
      simpa using analyticAt_inv_linear (1 : ℂ) (by simp)
    have hden : (1 : ℂ) - 1 / ρ ≠ 0 := by
      have hρne1 : ρ ≠ 1 := hS_safe ρ hρ
      intro h
      have : 1 / ρ = 1 := by simpa [sub_eq_add_neg] using sub_eq_zero.mp h
      have : ρ = 1 := by field_simp at this; simpa using this
      exact hρne1 this
    have hB : AnalyticAt ℂ (fun z : ℂ => 1/(((1 : ℂ) - 1 / ρ) - z)) 0 := by
      simpa using analyticAt_inv_linear (1 - 1 / ρ) hden
    have hAnal : AnalyticAt ℂ (fun z => term ρ z) 0 := (hA.sub hB)
    exact hAnal.contDiffAt
  -- Distribute the iterated derivative over the finite sum
  have hDist' : iteratedDeriv n (fun z : ℂ => ∑ ρ ∈ S, term ρ z) 0
      = ∑ ρ ∈ S, iteratedDeriv n (term ρ) 0 :=
    iteratedDeriv_finset_sum S term n hTermCont
  have hDist0 : (deriv^[n] (fun z : ℂ => ∑ ρ ∈ S, term ρ z)) 0
      = ∑ ρ ∈ S, (deriv^[n] (term ρ)) 0 := by
    simpa [iteratedDeriv_eq_iterate] using hDist'
  -- Evaluate each term at 0
  have hEach : ∀ ρ ∈ S,
      (deriv^[n] (term ρ)) 0 = (n.factorial : ℂ) * (1 - (1 - 1 / ρ)^(-(n+1 : ℤ))) := by
    intro ρ hρ
    have h1 : (deriv^[n] (fun z : ℂ => 1/((1 : ℂ) - z))) 0 = (n.factorial : ℂ) := by
      simpa using iter_deriv_inv_linear_eval_zero n (1 : ℂ) (by simp)
    have hden : (1 : ℂ) - 1 / ρ ≠ 0 := by
      have hρne1 : ρ ≠ 1 := hS_safe ρ hρ
      intro h
      have : 1 / ρ = 1 := by simpa [sub_eq_add_neg] using sub_eq_zero.mp h
      have : ρ = 1 := by field_simp at this; simpa using this
      exact hρne1 this
    have h2 : (deriv^[n] (fun z : ℂ => 1/(((1 : ℂ) - 1 / ρ) - z))) 0
            = (n.factorial : ℂ) * (1 - 1 / ρ) ^ (-(n+1 : ℤ)) := by
      simpa using iter_deriv_inv_linear_eval_zero n (1 - 1 / ρ) hden
    -- Convenience: align notations with inv/one_div and `(-) - z` form
    have h1' : (deriv^[n] (fun z : ℂ => (1 - z)⁻¹)) 0 = (n.factorial : ℂ) := by
      simpa [one_div] using h1
    have h2' : (deriv^[n] (fun z : ℂ => (1 - ρ⁻¹ - z)⁻¹)) 0
            = (n.factorial : ℂ) * (1 - 1 / ρ) ^ (-(n+1 : ℤ)) := by
      -- rearrange 1 - 1 / ρ - z to ((1 : ℂ) - 1 / ρ) - z and rewrite with one_div
      simpa [one_div, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using h2
    -- Use linearity: (f - g)^{(n)}(0) = f^{(n)}(0) - g^{(n)}(0)
    have hfC : ContDiffAt ℂ n (fun z : ℂ => 1/((1 : ℂ) - z)) 0 :=
      (analyticAt_inv_linear (1 : ℂ) (by simp)).contDiffAt
    have hgC : ContDiffAt ℂ n (fun z : ℂ => 1/(((1 : ℂ) - 1 / ρ) - z)) 0 :=
      (analyticAt_inv_linear (1 - 1 / ρ) hden).contDiffAt
    have hSub := iteratedDeriv_sub (hf := hfC) (hg := hgC)
    have hSub' : (deriv^[n] (term ρ)) 0
          = (deriv^[n] (fun z : ℂ => 1/((1 : ℂ) - z))) 0
            - (deriv^[n] (fun z : ℂ => 1/(((1 : ℂ) - 1 / ρ) - z))) 0 := by
      simpa [term, iteratedDeriv_eq_iterate, sub_eq_add_neg, Pi.add_def, Pi.neg_def,
      Pi.sub_def] using hSub
    -- Combine the previous facts in a `calc` to guide rewriting
    have : (deriv^[n] (term ρ)) 0
          = (n.factorial : ℂ) * (1 - (1 - 1 / ρ) ^ (-(n+1 : ℤ))) := by
      calc
        (deriv^[n] (term ρ)) 0
            = (deriv^[n] (fun z : ℂ => (1 - z)⁻¹)) 0
              - (deriv^[n] (fun z : ℂ => (1 - ρ⁻¹ - z)⁻¹)) 0 := by
                simpa [one_div] using hSub'
        _   = (n.factorial : ℂ) - (n.factorial : ℂ) * (1 - 1 / ρ) ^ (-(n+1 : ℤ)) := by
              simp [h1', h2']
        _   = (n.factorial : ℂ) * (1 - (1 - 1 / ρ) ^ (-(n+1 : ℤ))) := by
              ring
    exact this
  -- Sum and factor out n!
 -- φ(z) = ∑_{n≥0} λₙ z^{n+1}, so λₙ is the zⁿ coefficient of φ′/φ.
 -- λₙ = ∑_ρ [1 − (1 − 1 / ρ)^{n+1}] (Equation (1.4)); the calculation below
  --          turns `(deriv^[n] G) 0` into `n!` times a finite sum of `(1 − a_ρ)`
  --          with `a_ρ = (1 − 1 / ρ)^{−(n+1)}`.
  have hDG : (deriv^[n] G) 0
      = (n.factorial : ℂ) * ∑ ρ ∈ S, (1 - (1 - 1 / ρ)^(-(n+1 : ℤ))) := by
    classical
    have hcongr : ∀ ρ ∈ S, (deriv^[n] (term ρ)) 0
          = (n.factorial : ℂ) * (1 - (1 - 1 / ρ)^(-(n+1 : ℤ))) := hEach
    calc
      (deriv^[n] G) 0 = (deriv^[n] (fun z : ℂ => ∑ ρ ∈ S, term ρ z)) 0 := rfl
      _ = ∑ ρ ∈ S, (deriv^[n] (term ρ)) 0 := hDist0
      _ = ∑ ρ ∈ S, (n.factorial : ℂ) * (1 - (1 - 1 / ρ)^(-(n+1 : ℤ))) := by
            refine Finset.sum_congr rfl (by
              intro ρ hρ
              simpa using (hcongr ρ hρ))
      _ = (n.factorial : ℂ) * ∑ ρ ∈ S, (1 - (1 - 1 / ρ)^(-(n+1 : ℤ))) := by
            classical
            simpa using
              (sum_const_mul (S := S) (c := (n.factorial : ℂ))
                (f := fun ρ => (1 - (1 - 1 / ρ)^(-(n+1 : ℤ)))))
  -- (Optional) reshape to `S.card - ∑ a_ρ` form if needed downstream.
  -- kept as a comment: trivial by `Finset.sum_sub_distrib` + `Finset.sum_const`.
  -- Relate derivatives of H and G at 0, then divide by n!
 -- Using φ′/φ = G near 0 and coefficient-extraction via derivatives at 0.
 -- After division by n!, the right side matches Li’s λₙ finite-sum formula.
  have hMain : (deriv^[n] (logDeriv φS)) 0
      = (n.factorial : ℂ) * ∑ ρ ∈ S, (1 - (1 - 1 / ρ)^(-(n+1 : ℤ))) := by
    -- First, rewrite (deriv^[n] (logDeriv φS)) 0 as (deriv^[n] H) 0
    -- and use hDerivEq to switch to G, then apply hDG.
    calc
      (deriv^[n] (logDeriv φS)) 0
          = (deriv^[n] H) 0 := by rfl
      _   = (deriv^[n] G) 0 := hDerivEq
      _   = (n.factorial : ℂ) * ∑ ρ ∈ S, (1 - (1 - 1 / ρ)^(-(n+1 : ℤ))) := hDG
  -- Divide both sides by n!
 -- This isolates the coefficient:
  -- `(deriv^[n] (logDeriv φS)) 0 / n! = ∑ (1 − a_ρ)`.
  have hn0 : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero n)
  have hdiv : (deriv^[n] (logDeriv φS)) 0 / (n.factorial : ℂ)
      = ∑ ρ ∈ S, (1 - (1 - 1 / ρ)^(-(n+1 : ℤ))) := by
    -- From hMain: A = (n!)*B, so A / n! = B
    -- Use `eq_of_mul_eq_mul_left` after rewriting division as multiplication by inverse
    have := hMain
    -- Turn the goal into a `simp` goal using `mul_div_cancel`
    -- by rewriting the target with hMain
    calc
      (deriv^[n] (logDeriv φS)) 0 / (n.factorial : ℂ)
          = ((n.factorial : ℂ) * ∑ ρ ∈ S, (1 - (1 - 1 / ρ)^(-(n+1 : ℤ)))) / (n.factorial : ℂ) := by
                rw [this]
      _   = ∑ ρ ∈ S, (1 - (1 - 1 / ρ)^(-(n+1 : ℤ))) := by
                -- a*b/b = a when b ≠ 0
                have : (n.factorial : ℂ) ≠ 0 := hn0
                simp [this]
  -- Conclude by unfolding the definition of taylorCoeff at φS
  simpa [taylorCoeff, H, φS] using hdiv
end LiCriterion
