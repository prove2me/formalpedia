-- Prove2me | solution 1 for Chemotaxis.Paper3.chiStrong1Formula_le_four_sqrt
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:19:07.221231+00:00
-- url     : https://prove2.me/submissions/45a6aa46-ab07-485f-8830-77158094ab02

import Definitions.hex_87.hex_11.Def_Chemotaxis_Paper3_PersistenceAndStabilityCriteria
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Order.LiminfLimsup

set_option maxSynthPendingDepth 3

section
open Filter Topology
namespace Chemotaxis.Paper3
open Chemotaxis.Paper2
noncomputable section
lemma positiveEquilibrium_fst_pos
    (p : CM2Params) (hab : 0 < p.a ∧ 0 < p.b) :
    0 < (positiveEquilibrium p hab).1 := by
  change 0 < (p.a / p.b) ^ (1 / p.α)
  exact Real.rpow_pos_of_pos (div_pos hab.1 hab.2) _
lemma positiveEquilibrium_snd_pos
    (p : CM2Params) (hab : 0 < p.a ∧ 0 < p.b) :
    0 < (positiveEquilibrium p hab).2 := by
  change 0 < p.ν / p.μ * ((p.a / p.b) ^ (1 / p.α)) ^ p.γ
  exact mul_pos (div_pos p.hν p.hμ)
    (Real.rpow_pos_of_pos
      (Real.rpow_pos_of_pos (div_pos hab.1 hab.2) _) _)
lemma positiveEquilibrium_fst_rpow_alpha
    (p : CM2Params) (hab : 0 < p.a ∧ 0 < p.b) :
    (positiveEquilibrium p hab).1 ^ p.α = p.a / p.b := by
  change ((p.a / p.b) ^ (1 / p.α)) ^ p.α = p.a / p.b
  rw [← Real.rpow_mul (div_pos hab.1 hab.2).le]
  have hα_ne : p.α ≠ 0 := ne_of_gt p.hα
  field_simp [hα_ne]
  rw [Real.rpow_one]
lemma betaTilde_nonneg (beta : ℝ) :
    0 ≤ betaTilde beta := by
  unfold betaTilde
  exact positivePart_nonneg _
lemma betaTilde_eq_zero_of_beta_le_half {beta : ℝ}
    (hbeta : beta ≤ (1 / 2 : ℝ)) :
    betaTilde beta = 0 := by
  unfold betaTilde
  apply positivePart_eq_zero_of_nonpos
  exact le_trans (min_le_right _ _) (by linarith)
lemma betaTilde_le_two_mul {beta : ℝ} (hbeta : 0 ≤ beta) :
    betaTilde beta ≤ 2 * beta := by
  unfold betaTilde
  by_cases hhalf : beta ≤ (1 / 2 : ℝ)
  · rw [positivePart_eq_zero_of_nonpos]
    · nlinarith
    · exact le_trans (min_le_right _ _) (by linarith)
  · have hpos : 0 ≤ min (1 : ℝ) (2 * beta - 1) := by
      exact le_min (by norm_num) (by linarith)
    rw [positivePart_eq_self_of_nonneg hpos]
    exact le_trans (min_le_right _ _) (by linarith)
lemma one_add_betaTilde_mul_le_one_add_rpow
    {beta v : ℝ} (hbeta : 0 ≤ beta) (hv : 0 ≤ v) :
    1 + betaTilde beta * v ≤ (1 + v) ^ (2 * beta) := by
  by_cases hhalf : beta < (1 / 2 : ℝ)
  · have htilde : betaTilde beta = 0 :=
      betaTilde_eq_zero_of_beta_le_half (le_of_lt hhalf)
    rw [htilde, zero_mul, add_zero]
    exact Real.one_le_rpow (by linarith : 1 ≤ 1 + v) (by nlinarith)
  · have hpow : 1 ≤ 2 * beta := by linarith
    have hbern :
        1 + (2 * beta) * v ≤ (1 + v) ^ (2 * beta) := by
      exact one_add_mul_self_le_rpow_one_add (s := v)
        (by linarith : -1 ≤ v) hpow
    have hcoef : betaTilde beta * v ≤ (2 * beta) * v := by
      exact mul_le_mul_of_nonneg_right
        (betaTilde_le_two_mul hbeta) hv
    have hstep :
        1 + betaTilde beta * v ≤ 1 + (2 * beta) * v :=
      by simpa [add_comm] using add_le_add_left hcoef 1
    exact hstep.trans hbern
lemma CAlphaGamma_pos {alpha gamma : ℝ}
    (halpha : 0 < alpha) (_hgamma : 0 < gamma) :
    0 < CAlphaGamma alpha gamma := by
  unfold CAlphaGamma
  by_cases halpha_lt : alpha < 1
  · rw [if_pos halpha_lt]
    exact div_pos
      (sq_pos_of_ne_zero (by linarith : alpha + 1 ≠ 0))
      (by positivity)
  · rw [if_neg halpha_lt]
    by_cases hgamma_le : gamma ≤ 1
    · rw [if_pos hgamma_le]
      norm_num
    · rw [if_neg hgamma_le]
      have hgamma_gt : 1 < gamma := lt_of_not_ge hgamma_le
      exact div_pos
        (sq_pos_of_ne_zero (by linarith : gamma ≠ 0))
        (by linarith)
lemma one_le_CAlphaGamma_mul_alpha_div_gamma_sq
    {alpha gamma : ℝ} (halpha : 0 < alpha) (hgamma : 0 < gamma)
    (hrel : 2 * gamma ≤ alpha + 1) :
    1 ≤ CAlphaGamma alpha gamma * alpha / gamma ^ 2 := by
  unfold CAlphaGamma
  by_cases halpha_lt : alpha < 1
  · rw [if_pos halpha_lt]
    have hgamma_le : gamma ≤ (alpha + 1) / 2 := by linarith
    have hsq : gamma ^ 2 ≤ (alpha + 1) ^ 2 / 4 := by
      nlinarith [sq_nonneg ((alpha + 1) / 2 - gamma)]
    rw [le_div_iff₀ (by positivity : 0 < gamma ^ 2)]
    calc
      1 * gamma ^ 2 = gamma ^ 2 := by ring
      _ ≤ (alpha + 1) ^ 2 / 4 := hsq
      _ = ((alpha + 1) ^ 2 / (4 * alpha)) * alpha := by
        field_simp [ne_of_gt halpha]
  · rw [if_neg halpha_lt]
    have halpha_ge : 1 ≤ alpha := le_of_not_gt halpha_lt
    by_cases hgamma_le : gamma ≤ 1
    · rw [if_pos hgamma_le]
      rw [le_div_iff₀ (by positivity : 0 < gamma ^ 2)]
      nlinarith [sq_nonneg (gamma - 1)]
    · rw [if_neg hgamma_le]
      have hgamma_gt : 1 < gamma := lt_of_not_ge hgamma_le
      rw [le_div_iff₀ (by positivity : 0 < gamma ^ 2)]
      have hden_pos : 0 < 2 * gamma - 1 := by linarith
      rw [div_mul_eq_mul_div]
      rw [le_div_iff₀ hden_pos]
      nlinarith
end
end Chemotaxis.Paper3
end

section
open Chemotaxis.Paper2
namespace Chemotaxis.Paper3
open Chemotaxis.Paper2 (chiBeta)
/-- The common positive prefactor `A = (1+v*)^β / (νγ u*^{m+γ−1})`. -/
 lemma paperPrefactor_pos
    (p : CM2Params) {uStar vStar : ℝ} (huStar : 0 < uStar) (hvStar : 0 ≤ vStar) :
    0 < (1 + vStar) ^ p.β / (p.ν * p.γ * uStar ^ (p.m + p.γ - 1)) :=
  div_pos
    (Real.rpow_pos_of_pos (by linarith : 0 < 1 + vStar) _)
    (mul_pos (mul_pos p.hν p.hγ) (Real.rpow_pos_of_pos huStar _))
/-- `a = b · (u*)^α` at the positive equilibrium. -/
 lemma a_eq_b_mul_rpow
    (p : CM2Params) (hab : 0 < p.a ∧ 0 < p.b) :
    p.a = p.b * (positiveEquilibrium p hab).1 ^ p.α := by
  rw [positiveEquilibrium_fst_rpow_alpha p hab]
  field_simp [ne_of_gt hab.2]
end Chemotaxis.Paper3
end

open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1
open Chemotaxis
open Chemotaxis.Paper3
open Chemotaxis.Paper2 (chiBeta)

theorem solution
    (p : CM2Params) (hab : 0 < p.a ∧ 0 < p.b) (hm : 1 ≤ p.m)
    (hαγ : 2 * p.γ ≤ p.α + 1) :
    chiStrong1Formula p (positiveEquilibrium p hab).1 (positiveEquilibrium p hab).2 ≤
      ((1 + (positiveEquilibrium p hab).2) ^ p.β /
          (p.ν * p.γ * (positiveEquilibrium p hab).1 ^ (p.m + p.γ - 1))) *
        (4 * Real.sqrt (p.a * p.α * p.μ)) := by
  set uStar := (positiveEquilibrium p hab).1 with hu
  set vStar := (positiveEquilibrium p hab).2 with hv
  have huStar : 0 < uStar := positiveEquilibrium_fst_pos p hab
  have hvStar : 0 < vStar := positiveEquilibrium_snd_pos p hab
  set A := (1 + vStar) ^ p.β / (p.ν * p.γ * uStar ^ (p.m + p.γ - 1)) with hA
  have hA_pos : 0 < A := paperPrefactor_pos p huStar hvStar.le
  -- the floor `Φ = A·4√(aαμ)` is nonneg.
  have hΦ_nonneg : 0 ≤ A * (4 * Real.sqrt (p.a * p.α * p.μ)) :=
    mul_nonneg hA_pos.le (by positivity)
  unfold chiStrong1Formula
  rw [Real.sqrt_le_iff]
  refine ⟨hΦ_nonneg, ?_⟩
  -- abbreviations
  have hC : 0 < CAlphaGamma p.α p.γ := CAlphaGamma_pos p.hα p.hγ
  have h2m1 : 0 < 2 * p.m - 1 := by linarith
  have hνsq : 0 < p.ν ^ 2 := pow_pos p.hν 2
  have hγsq : 0 < p.γ ^ 2 := pow_pos p.hγ 2
  have haαμ_nonneg : 0 ≤ p.a * p.α * p.μ :=
    mul_nonneg (mul_nonneg p.ha p.hα.le) p.hμ.le
  -- `(2m−1)·C·α ≥ γ²` from Lemma A.6.
  have hCab : (1 : ℝ) ≤ CAlphaGamma p.α p.γ * p.α / p.γ ^ 2 :=
    one_le_CAlphaGamma_mul_alpha_div_gamma_sq p.hα p.hγ (by linarith)
  have hγ2_le : p.γ ^ 2 ≤ (2 * p.m - 1) * CAlphaGamma p.α p.γ * p.α := by
    rw [le_div_iff₀ hγsq] at hCab
    nlinarith [hCab, h2m1, hC, p.hα, sq_nonneg p.γ, mul_pos hC p.hα]
  -- Bernoulli `(1+v*)^{2β} ≥ 1 + β̃ v*`.
  have hBern : 1 + betaTilde p.β * vStar ≤ (1 + vStar) ^ (2 * p.β) :=
    one_add_betaTilde_mul_le_one_add_rpow p.hβ hvStar.le
  -- expand `Φ²` and `aαμ` via `a = b u*^α`.
  have ha_eq : p.a = p.b * uStar ^ p.α := a_eq_b_mul_rpow p hab
  -- `√(aαμ)² = aαμ`, and `((1+v*)^β)² = (1+v*)^{2β}`.
  have hsq_sqrt : Real.sqrt (p.a * p.α * p.μ) ^ 2 = p.a * p.α * p.μ :=
    Real.sq_sqrt haαμ_nonneg
  have hβrpow : ((1 + vStar) ^ p.β) ^ 2 = (1 + vStar) ^ (2 * p.β) := by
    rw [← Real.rpow_natCast ((1 + vStar) ^ p.β) 2, ← Real.rpow_mul (by positivity)]
    ring_nf
  -- u* power bookkeeping: the clean relation `u*^α · u*^{2γ−α+2m−2} = (u*^{m+γ−1})²`.
  have huden_pos : 0 < uStar ^ (p.m + p.γ - 1) := Real.rpow_pos_of_pos huStar _
  have hu2_pos : 0 < uStar ^ (2 * p.γ - p.α + 2 * p.m - 2) := Real.rpow_pos_of_pos huStar _
  have huα_pos : 0 < uStar ^ p.α := Real.rpow_pos_of_pos huStar _
  have hurel : uStar ^ p.α * uStar ^ (2 * p.γ - p.α + 2 * p.m - 2)
      = (uStar ^ (p.m + p.γ - 1)) ^ 2 := by
    rw [← Real.rpow_natCast (uStar ^ (p.m + p.γ - 1)) 2, ← Real.rpow_mul huStar.le,
      ← Real.rpow_add huStar]
    congr 1; ring
  -- the clean squared-coefficient inequality `γ²(1+β̃v*) ≤ (2m−1)Cα(1+v*)^{2β}`.
  have hkey : p.γ ^ 2 * (1 + betaTilde p.β * vStar)
      ≤ (2 * p.m - 1) * CAlphaGamma p.α p.γ * p.α * (1 + vStar) ^ (2 * p.β) := by
    have hpos1 : (0:ℝ) ≤ (1 + vStar) ^ (2 * p.β) - (1 + betaTilde p.β * vStar) := by
      linarith [hBern]
    nlinarith [hγ2_le, hpos1, mul_pos (mul_pos h2m1 hC) p.hα,
      mul_nonneg (mul_nonneg (mul_nonneg h2m1.le hC.le) p.hα.le) hpos1,
      betaTilde_nonneg p.β, hvStar.le, sq_nonneg p.γ,
      mul_nonneg (sq_nonneg p.γ) (mul_nonneg (betaTilde_nonneg p.β) hvStar.le)]
  -- denominators are positive.
  have hDL_pos : 0 < (2 * p.m - 1) * p.ν ^ 2 * CAlphaGamma p.α p.γ *
      uStar ^ (2 * p.γ - p.α + 2 * p.m - 2) :=
    mul_pos (mul_pos (mul_pos h2m1 hνsq) hC) hu2_pos
  have hAden_pos : 0 < p.ν * p.γ * uStar ^ (p.m + p.γ - 1) :=
    mul_pos (mul_pos p.hν p.hγ) huden_pos
  -- explicit value of `Φ²` over the common denominator `ν²γ²·u*^{2γ−α+2m−2}`.
  have hexp : uStar ^ p.α * uStar ^ (2 * p.γ - p.α + 2 * p.m - 2)
      = uStar ^ (p.m + p.γ - 1) * uStar ^ (p.m + p.γ - 1) := by
    rw [hurel]; ring
  have hΦsq : (A * (4 * Real.sqrt (p.a * p.α * p.μ))) ^ 2
      = (16 * p.b * p.α * p.μ * (1 + vStar) ^ (2 * p.β)) /
          (p.ν ^ 2 * p.γ ^ 2 * uStar ^ (2 * p.γ - p.α + 2 * p.m - 2)) := by
    rw [hA, mul_pow, mul_pow, div_pow, mul_pow, mul_pow, hsq_sqrt, hβrpow, ha_eq]
    rw [div_mul_eq_mul_div, div_eq_div_iff
      (by positivity)
      (ne_of_gt (mul_pos (mul_pos hνsq hγsq) hu2_pos))]
    -- both sides are degree-matched monomials; `hexp` identifies the `u*` powers.
    linear_combination
      (16 * p.b * p.α * p.μ * (1 + vStar) ^ (2 * p.β) * p.ν ^ 2 * p.γ ^ 2) * hexp
  rw [hΦsq]
  -- LHS to single fraction, then compare fractions with the same denominator structure.
  rw [show p.b * (16 * (1 + betaTilde p.β * vStar) * p.μ /
        ((2 * p.m - 1) * p.ν ^ 2 * CAlphaGamma p.α p.γ *
          uStar ^ (2 * p.γ - p.α + 2 * p.m - 2)))
      = (16 * p.b * p.μ * (1 + betaTilde p.β * vStar)) /
        ((2 * p.m - 1) * p.ν ^ 2 * CAlphaGamma p.α p.γ *
          uStar ^ (2 * p.γ - p.α + 2 * p.m - 2)) by ring]
  rw [div_le_div_iff₀ hDL_pos (mul_pos (mul_pos hνsq hγsq) hu2_pos)]
  -- cross-multiply: `hkey` scaled by `16 b μ ν² u*^{2γ−α+2m−2} ≥ 0`.
  have hscale : 0 ≤ 16 * p.b * p.μ * (p.ν ^ 2 *
      uStar ^ (2 * p.γ - p.α + 2 * p.m - 2)) :=
    mul_nonneg
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 16) p.hb) p.hμ.le)
      (mul_nonneg hνsq.le hu2_pos.le)
  nlinarith [mul_le_mul_of_nonneg_left hkey hscale, hu2_pos, hνsq, hγsq,
    p.hb, p.hμ, hC, h2m1]
