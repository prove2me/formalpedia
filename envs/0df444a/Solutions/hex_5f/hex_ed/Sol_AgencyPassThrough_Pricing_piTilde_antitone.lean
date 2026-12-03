-- Prove2me | solution 1 for AgencyPassThrough.Pricing.piTilde_antitone
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:01:37.555811+00:00
-- url     : https://prove2.me/submissions/bc97a311-deff-4745-8cc6-b38772870730

import Definitions.hex_21.hex_58.Def_AgencyPassThrough_Pricing_Model
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open AgencyPassThrough.Pricing

set_option autoImplicit false

theorem solution (q : ℝ → ℝ) (D : Set ℝ)
    (hq : DemandStanding q D) (n : ℕ) (pW : ℝ) (hpW : pW ∈ D) :
    StrictAntiOn (piTilde q) D ∧
      piWr n q pW = (n : ℝ) * lam q pW * q pW := by
  have hqd : DifferentiableOn ℝ q D :=
    hq.smooth.differentiableOn (by norm_num)
  have hqdd : DifferentiableOn ℝ (deriv q) D :=
    (hq.smooth.deriv_of_isOpen hq.isOpen (m := 1) (by norm_num)).differentiableOn
      (by norm_num)
  have hlam : DifferentiableOn ℝ (lam q) D := by
    exact hqd.neg.div hqdd (fun x hx => ne_of_lt (hq.A1 x hx))
  constructor
  · apply strictAntiOn_of_deriv_neg hq.ordConnected.convex
    · exact (hlam.mul hqd).continuousOn
    · intro x hx
      have hxD : x ∈ D := interior_subset hx
      have hnhds : D ∈ nhds x := hq.isOpen.mem_nhds hxD
      have hdlam := (hlam.differentiableAt hnhds).hasDerivAt
      have hdq := (hqd.differentiableAt hnhds).hasDerivAt
      change deriv (lam q * q) x < 0
      rw [(hdlam.mul hdq).deriv]
      have hmul : lam q x * deriv q x = -(q x) := by
        unfold lam
        exact div_mul_cancel₀ _ (ne_of_lt (hq.A1 x hxD))
      rw [hmul]
      have hh := mul_neg_of_neg_of_pos (sub_neg.mpr (hq.A3_lam x hxD)) (hq.q_pos x hxD)
      nlinarith
  · unfold piWr wW
    ring
