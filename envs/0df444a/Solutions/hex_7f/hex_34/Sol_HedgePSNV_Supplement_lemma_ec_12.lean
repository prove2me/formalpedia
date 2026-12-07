-- Prove2me | solution 1 for HedgePSNV.Supplement.lemma_ec_12
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T02:36:55.878708+00:00
-- url     : https://prove2.me/submissions/2dc4053b-f72b-4d94-8722-529d7d8678e1

import Mathlib
import Definitions.hex_f2.hex_35.Def_HedgePSNV_Supplement_PayoffAssumptions
import Definitions.hex_f7.hex_b6.Def_StochasticOrders_Multivariate_MultivariateOrder_v2

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

open HedgePSNV
open HedgePSNV.Supplement

/-- Lemma EC.12, arXiv:2201.01026v4, p.ec61: for any given `A_1 ⪯ A_2` (defined as
`P(A_1 ∈ U) ≤ P(A_2 ∈ U)` for any upper set `U ⊆ ℝᴶ`), suppose `H_T(q,a)` has increasing
differences in `(q,a)`. Then `E[H_T(q,A_2)] − E[H_T(q,A_1)]` is entry-wise increasing in `q`.

Precisely: `A_1` and `A_2` are `ℝᴶ`-valued random vectors on probability spaces `(Ω₁, P₁)` and
`(Ω₂, P₂)` (possibly different), ordered in the usual multivariate stochastic order; for
decisions `0 ≤ q₁ ≤ q₂`, `E[H(q₁,A_2)] − E[H(q₁,A_1)] ≤ E[H(q₂,A_2)] − E[H(q₂,A_1)]`.

**Formalization Note** The order is the published
`StochasticOrders.Multivariate.MultivariateOrder` (v2: `E[φ(A_1)] ≤ E[φ(A_2)]` for every Borel
increasing `φ` with both expectations finite), which for random vectors on probability spaces is
the upper-set order of the paper with Borel upper sets (Shaked–Shanthikumar (6.B.4); the proof
uses it in this form, p.ec61). The expectations `E[H_T(q, A_i)]` are presupposed: `H(q, ·)` is
Borel and `H(q, A_i)` is integrable for every `q ≥ 0`. Decisions range over `q ≥ 0` (p.ec14). -/
theorem solution {n J : ℕ} (H : (Fin n → ℝ) → (Fin J → ℝ) → ℝ)
    (hH : ∀ q : Fin n → ℝ, Measurable (H q)) (hID : HasIncreasingDifferences H)
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (P₁ : Measure Ω₁) (P₂ : Measure Ω₂) [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (A₁ : Ω₁ → Fin J → ℝ) (A₂ : Ω₂ → Fin J → ℝ)
    (hint₁ : ∀ q : Fin n → ℝ, 0 ≤ q → Integrable (fun ω => H q (A₁ ω)) P₁)
    (hint₂ : ∀ q : Fin n → ℝ, 0 ≤ q → Integrable (fun ω => H q (A₂ ω)) P₂)
    (hord : StochasticOrders.Multivariate.MultivariateOrder P₁ P₂ A₁ A₂) :
    ∀ q₁ q₂ : Fin n → ℝ, 0 ≤ q₁ → q₁ ≤ q₂ →
      (∫ ω, H q₁ (A₂ ω) ∂P₂) - (∫ ω, H q₁ (A₁ ω) ∂P₁) ≤
        (∫ ω, H q₂ (A₂ ω) ∂P₂) - (∫ ω, H q₂ (A₁ ω) ∂P₁) := by
          intro q₁ q₂ h0 h12
          have h0' : 0 ≤ q₂ := le_trans h0 h12
          have key := hord (fun a => H q₂ a - H q₁ a) ((hH q₂).sub (hH q₁))
            (by
              intro a b hab
              have := hID q₁ q₂ a b h0 h12 hab
              simp only
              linarith)
            ((hint₁ q₂ h0').sub (hint₁ q₁ h0))
            ((hint₂ q₂ h0').sub (hint₂ q₁ h0))
          try simp only at key
          rw [integral_sub (hint₁ q₂ h0') (hint₁ q₁ h0), integral_sub (hint₂ q₂ h0') (hint₂ q₁ h0)] at key
          linarith
