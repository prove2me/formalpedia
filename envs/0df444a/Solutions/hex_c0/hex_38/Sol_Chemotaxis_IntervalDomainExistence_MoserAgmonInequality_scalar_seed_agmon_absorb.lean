-- Prove2me | solution 1 for Chemotaxis.IntervalDomainExistence.MoserAgmonInequality.scalar_seed_agmon_absorb
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:15:46.618185+00:00
-- url     : https://prove2.me/submissions/ff6d2f6a-2a26-4f1e-a841-2746ac1e5398

import Definitions.hex_47.hex_9f.Def_Chemotaxis_PDE_Interval_MoserAgmonInequality
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainBootstrap
/-- If `A x ≤ c (d + x)^θ + e` with `0 ≤ θ < 1`, `A > 0`, `c ≥ 0`, `d ≥ 0`,
`e ≥ 0`, `x ≥ 0`, then `x ≤ (4c/A + 1)^{1/(1-θ)} + 2e/A + d`.

This is the key algebraic lemma: linear growth in x dominates sublinear
growth `(d + x)^θ` for θ < 1. -/
lemma sublinear_algebraic_bound
    {A c d e x θ : ℝ}
    (hA : 0 < A) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hx : 0 ≤ x) (hθ_pos : 0 ≤ θ) (hθ_lt : θ < 1)
    (hineq : A * x ≤ c * (d + x) ^ θ + e) :
    x ≤ (4 * c / A + 1) ^ (1 / (1 - θ)) + 2 * e / A + d := by
  -- The proof uses: for s ≥ 0 and θ < 1, s^θ ≤ 1 + s.
  -- So (d+x)^θ ≤ 1 + (d+x). Then A x ≤ c(1 + d + x) + e = c + cd + cx + e.
  -- Hence (A - c) x ≤ c + cd + e. If A > c, done. If A ≤ c, we use a
  -- different bound.
  -- A cleaner approach: (d+x)^θ ≤ max(1, d+x) since θ ≤ 1 and we handle
  -- the two cases.
  -- Actually, simplest: from A x ≤ c(d+x)^θ + e, if x ≤ 2e/A + d then done.
  -- If x > 2e/A + d, then A x - e > A(x - 2e/A - d) + Ad = A(x-d) - e ≥ Ax/2
  -- (when x ≥ 2d + 2e/A), so Ax/2 ≤ c(d+x)^θ ≤ c(2x)^θ (when x ≥ d),
  -- giving x^{1-θ} ≤ 2c·2^θ/A ≤ 4c/A (since 2^θ ≤ 2).
  -- Hence x ≤ (4c/A)^{1/(1-θ)}.
  by_cases hsmall : x ≤ 2 * e / A + d
  · linarith [Real.rpow_nonneg (by positivity : (0:ℝ) ≤ 4 * c / A + 1)
      (1 / (1 - θ))]
  · push Not at hsmall
    -- x > 2e/A + d, so x > d and A*x > 2e, hence A*x - e > A*x/2
    have hx_gt_d : x > d := by linarith [div_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) he) hA.le]
    have hAx_gt : A * x / 2 ≤ c * (d + x) ^ θ := by
      have h1 : A * x - e ≤ c * (d + x) ^ θ := by linarith
      have h2 : A * x / 2 ≤ A * x - e := by
        have : A * x > 2 * e := by
          calc A * x > A * (2 * e / A + d) := by
                exact mul_lt_mul_of_pos_left hsmall hA
            _ = 2 * e + A * d := by
                rw [mul_add, mul_div_cancel₀ _ (ne_of_gt hA)]
            _ ≥ 2 * e := by linarith [mul_nonneg hA.le hd]
        linarith
      linarith
    -- Now: A*x/2 ≤ c*(d+x)^θ ≤ c*(2x)^θ (since d < x so d+x < 2x)
    have hdx_le : d + x ≤ 2 * x := by linarith
    have hdx_pos : 0 < d + x := by linarith
    have h2x_pos : 0 < 2 * x := by linarith
    -- (d+x)^θ ≤ (2x)^θ
    have hpow_mono : (d + x) ^ θ ≤ (2 * x) ^ θ := by
      exact Real.rpow_le_rpow hdx_pos.le hdx_le hθ_pos
    -- A*x/2 ≤ c*(2x)^θ
    have hkey : A * x / 2 ≤ c * (2 * x) ^ θ := by
      calc A * x / 2 ≤ c * (d + x) ^ θ := hAx_gt
        _ ≤ c * (2 * x) ^ θ := mul_le_mul_of_nonneg_left hpow_mono hc
    -- (2x)^θ = 2^θ * x^θ
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hx] at hkey
    -- A*x/2 ≤ c * 2^θ * x^θ
    -- x^{1-θ} ≤ 2c * 2^θ / A
    -- x ≤ (2c * 2^θ / A)^{1/(1-θ)}
    have hone_sub : 0 < 1 - θ := by linarith
    by_cases hc_zero : c = 0
    · -- c = 0, so A*x/2 ≤ 0, hence x ≤ 0, hence x = 0
      simp [hc_zero] at hkey
      have hx0 : x = 0 := le_antisymm (by nlinarith) hx
      rw [hx0]
      linarith [Real.rpow_nonneg (by positivity : (0:ℝ) ≤ 4 * c / A + 1) (1 / (1 - θ)),
        div_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) he) hA.le]
    · have hc_pos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc_zero)
      have hx_pos : 0 < x := by linarith
      -- From A*x/2 ≤ c * 2^θ * x^θ, get x^{1-θ} ≤ 2c*2^θ/A
      have hxθ_pos : 0 < x ^ θ := Real.rpow_pos_of_pos hx_pos θ
      have hdiv : A / 2 * x ^ (1 - θ) ≤ c * (2 : ℝ) ^ θ := by
        -- From hkey: A*x/2 ≤ c * (2^θ * x^θ)
        -- Dividing by x^θ: A/2 * x^{1-θ} ≤ c * 2^θ
        -- x^{1-θ} = x / x^θ (for x > 0)
        have hkey' : A / 2 * x ≤ c * (2 : ℝ) ^ θ * x ^ θ := by linarith
        -- A/2 * x^{1-θ} * x^θ ≤ c * 2^θ * x^θ (multiply both sides)
        -- A/2 * x ≤ c * 2^θ * x^θ (since x^{1-θ} * x^θ = x)
        rw [show A / 2 * x ^ (1 - θ) = A / 2 * x ^ (1 - θ) * x ^ θ * (x ^ θ)⁻¹
          from by rw [mul_assoc, mul_inv_cancel₀ (ne_of_gt hxθ_pos)]; ring]
        rw [show A / 2 * x ^ (1 - θ) * x ^ θ = A / 2 * (x ^ (1 - θ) * x ^ θ) from by ring]
        rw [← Real.rpow_add hx_pos, show (1 - θ) + θ = 1 from by ring, Real.rpow_one]
        exact div_le_of_le_mul₀ (le_of_lt hxθ_pos) (by positivity) hkey'
      -- x^{1-θ} ≤ 2c*2^θ/A ≤ 2c*2/A = 4c/A
      have h2θ_le : (2 : ℝ) ^ θ ≤ 2 := by
        calc (2 : ℝ) ^ θ ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) hθ_lt.le
          _ = 2 := by simp [Real.rpow_one]
      have hx1θ : x ^ (1 - θ) ≤ 2 * c * 2 / A := by
        have h1 : A / 2 * x ^ (1 - θ) ≤ c * 2 := by
          calc A / 2 * x ^ (1 - θ) ≤ c * (2 : ℝ) ^ θ := hdiv
            _ ≤ c * 2 := by exact mul_le_mul_of_nonneg_left h2θ_le hc
        rw [le_div_iff₀ hA]
        calc x ^ (1 - θ) * A = 2 * (A / 2 * x ^ (1 - θ)) := by ring
          _ ≤ 2 * (c * 2) := by linarith
          _ = 2 * c * 2 := by ring
      -- x ≤ (4c/A)^{1/(1-θ)} ≤ (4c/A+1)^{1/(1-θ)} + 2e/A + d
      have hx1θ' : x ^ (1 - θ) ≤ 4 * c / A + 1 := by
        have h4c : 2 * c * 2 / A = 4 * c / A := by ring
        calc x ^ (1 - θ) ≤ 2 * c * 2 / A := hx1θ
          _ = 4 * c / A := h4c
          _ ≤ 4 * c / A + 1 := le_add_of_nonneg_right one_pos.le
      have hexp : (1 - θ) * (1 / (1 - θ)) = 1 := by
        field_simp
      have hx_rpow_id : x = (x ^ (1 - θ)) ^ (1 / (1 - θ)) := by
        rw [← Real.rpow_mul hx, hexp, Real.rpow_one]
      rw [hx_rpow_id]
      calc (x ^ (1 - θ)) ^ (1 / (1 - θ))
          ≤ (4 * c / A + 1) ^ (1 / (1 - θ)) := by
            exact Real.rpow_le_rpow (Real.rpow_nonneg hx (1-θ)) hx1θ'
              (by positivity : 0 ≤ 1 / (1 - θ))
        _ ≤ (4 * c / A + 1) ^ (1 / (1 - θ)) + 2 * e / A + d := by
            linarith [div_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) he) hA.le]
end Chemotaxis.Paper2.IntervalDomainBootstrap
end
end

section
open MeasureTheory Set Filter Topology
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
open scoped Interval
noncomputable section
namespace Chemotaxis.IntervalDomainExistence.MoserAgmonInequality
 lemma sqrt_seed_product_eq
    {M eps S theta alpha : ℝ}
    (hM : 0 ≤ M) (heps : 0 < eps) (hS : 0 < S) :
    2 * Real.sqrt (M * S ^ theta) *
        Real.sqrt ((M / eps) * S ^ alpha) =
      2 * Real.sqrt (M * (M / eps)) * S ^ ((theta + alpha) / 2) := by
  have hMeps : 0 ≤ M / eps := div_nonneg hM heps.le
  have hSnn : 0 ≤ S := hS.le
  have hsqrt_theta : Real.sqrt (S ^ theta) = S ^ (theta / 2) := by
    rw [Real.sqrt_eq_rpow]
    rw [← Real.rpow_mul hSnn]
    congr 1
    ring
  have hsqrt_alpha : Real.sqrt (S ^ alpha) = S ^ (alpha / 2) := by
    rw [Real.sqrt_eq_rpow]
    rw [← Real.rpow_mul hSnn]
    congr 1
    ring
  calc
    2 * Real.sqrt (M * S ^ theta) * Real.sqrt ((M / eps) * S ^ alpha)
        = 2 * (Real.sqrt M * Real.sqrt (S ^ theta)) *
            (Real.sqrt (M / eps) * Real.sqrt (S ^ alpha)) := by
          rw [Real.sqrt_mul hM (S ^ theta), Real.sqrt_mul hMeps (S ^ alpha)]
    _ = 2 * (Real.sqrt M * S ^ (theta / 2)) *
            (Real.sqrt (M / eps) * S ^ (alpha / 2)) := by
          rw [hsqrt_theta, hsqrt_alpha]
    _ = 2 * (Real.sqrt M * Real.sqrt (M / eps)) *
            (S ^ (theta / 2) * S ^ (alpha / 2)) := by ring
    _ = 2 * Real.sqrt (M * (M / eps)) *
            (S ^ (theta / 2) * S ^ (alpha / 2)) := by
          rw [Real.sqrt_mul hM (M / eps)]
    _ = 2 * Real.sqrt (M * (M / eps)) *
            S ^ ((theta + alpha) / 2) := by
          rw [← Real.rpow_add hS]
          congr 2
          ring
end Chemotaxis.IntervalDomainExistence.MoserAgmonInequality
end
end

open MeasureTheory Set Filter Topology
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
open scoped Interval
open Chemotaxis
open Chemotaxis.IntervalDomainExistence
open Chemotaxis.IntervalDomainExistence.MoserAgmonInequality

theorem solution
    {M S G p p0 rho eps : ℝ}
    (hM : 0 ≤ M) (hS : 0 ≤ S) (hG : 0 ≤ G)
    (hp0 : 0 < p0) (hp : p0 ≤ p)
    (hrho : 0 < rho) (hrho_lt : rho < 2 * p0)
    (heps : 0 < eps)
    (hSineq :
      S ≤ 2 * M * S ^ ((p - p0) / p) +
        2 * Real.sqrt (M * S ^ ((p - p0) / p)) * Real.sqrt G) :
    M * S ^ ((p + rho - p0) / p) ≤
      eps * G + scalarSeedAgmonAbsorbConstant M p p0 rho eps := by
  let theta : ℝ := (p - p0) / p
  let alpha : ℝ := (p + rho - p0) / p
  let eta : ℝ := (theta + alpha) / 2
  have hp_pos : 0 < p := lt_of_lt_of_le hp0 hp
  have hp_ne : p ≠ 0 := ne_of_gt hp_pos
  have htheta_nonneg : 0 ≤ theta := by
    dsimp [theta]
    exact div_nonneg (sub_nonneg.mpr hp) hp_pos.le
  have halpha_pos : 0 < alpha := by
    dsimp [alpha]
    exact div_pos (by linarith) hp_pos
  have halpha_nonneg : 0 ≤ alpha := halpha_pos.le
  have htheta_le_alpha : theta ≤ alpha := by
    dsimp [theta, alpha]
    rw [div_le_div_iff_of_pos_right hp_pos]
    linarith
  have htheta_le_eta : theta ≤ eta := by
    dsimp [eta]
    linarith
  have heta_nonneg : 0 ≤ eta := by
    dsimp [eta]
    linarith
  have heta_lt_one : eta < 1 := by
    dsimp [eta, theta, alpha]
    field_simp [hp_ne]
    nlinarith
  let c2 : ℝ := 2 * Real.sqrt (M * (M / eps))
  let c : ℝ := 2 * M + c2
  let B0 : ℝ := (4 * c / 1 + 1) ^ (1 / (1 - eta))
  let B : ℝ := max 1 B0
  have hc2_nonneg : 0 ≤ c2 := by
    dsimp [c2]
    positivity
  have hc_nonneg : 0 ≤ c := by
    dsimp [c]
    nlinarith
  have hB_nonneg : 0 ≤ B := by
    dsimp [B]
    exact le_trans zero_le_one (le_max_left _ _)
  have hC_nonneg : 0 ≤ M * B ^ alpha :=
    mul_nonneg hM (Real.rpow_nonneg hB_nonneg alpha)
  change M * S ^ alpha ≤ eps * G + M * B ^ alpha
  by_cases hlarge : M * S ^ alpha ≤ eps * G
  · have hEG_nonneg : 0 ≤ eps * G := mul_nonneg heps.le hG
    linarith
  · have hS_le_B : S ≤ B := by
      by_cases hSle_one : S ≤ 1
      · exact le_trans hSle_one (le_max_left _ _)
      · have hS_gt_one : 1 < S := lt_of_not_ge hSle_one
        have hS_pos : 0 < S := lt_trans zero_lt_one hS_gt_one
        have hnot : eps * G < M * S ^ alpha := not_le.mp hlarge
        have hG_lt : G < (M * S ^ alpha) / eps := by
          rw [lt_div_iff₀ heps]
          simpa [mul_comm] using hnot
        have hG_le : G ≤ (M / eps) * S ^ alpha := by
          have hEq : (M * S ^ alpha) / eps = (M / eps) * S ^ alpha := by ring
          rw [hEq] at hG_lt
          exact le_of_lt hG_lt
        have hsqrtG_le :
            Real.sqrt G ≤ Real.sqrt ((M / eps) * S ^ alpha) :=
          Real.sqrt_le_sqrt hG_le
        have hcoef_nonneg : 0 ≤ 2 * Real.sqrt (M * S ^ theta) := by
          positivity
        have hterm_le₁ :
            2 * Real.sqrt (M * S ^ theta) * Real.sqrt G ≤
              2 * Real.sqrt (M * S ^ theta) *
                Real.sqrt ((M / eps) * S ^ alpha) := by
          exact mul_le_mul_of_nonneg_left hsqrtG_le hcoef_nonneg
        have hterm_eq :
            2 * Real.sqrt (M * S ^ theta) *
                Real.sqrt ((M / eps) * S ^ alpha) =
              c2 * S ^ eta := by
          dsimp [c2, eta]
          exact sqrt_seed_product_eq hM heps hS_pos
        have htheta_pow_le : S ^ theta ≤ S ^ eta :=
          Real.rpow_le_rpow_of_exponent_le hS_gt_one.le htheta_le_eta
        have hterm_le :
            2 * Real.sqrt (M * S ^ theta) * Real.sqrt G ≤
              c2 * S ^ eta := by
          calc
            2 * Real.sqrt (M * S ^ theta) * Real.sqrt G
                ≤ 2 * Real.sqrt (M * S ^ theta) *
                    Real.sqrt ((M / eps) * S ^ alpha) := hterm_le₁
            _ = c2 * S ^ eta := hterm_eq
        have hfirst_le : 2 * M * S ^ theta ≤ 2 * M * S ^ eta := by
          exact mul_le_mul_of_nonneg_left htheta_pow_le (by nlinarith [hM])
        have hS_sub : S ≤ c * S ^ eta := by
          calc
            S ≤ 2 * M * S ^ theta +
                2 * Real.sqrt (M * S ^ theta) * Real.sqrt G := by
                  simpa [theta] using hSineq
            _ ≤ 2 * M * S ^ eta + c2 * S ^ eta := by
                  exact add_le_add hfirst_le hterm_le
            _ = c * S ^ eta := by
                  dsimp [c]
                  ring
        have hS_bound0 : S ≤ B0 := by
          have hsub :=
            Chemotaxis.Paper2.IntervalDomainBootstrap.sublinear_algebraic_bound
              (A := 1) (c := c) (d := 0) (e := 0) (x := S) (θ := eta)
              (by norm_num) hc_nonneg (by norm_num) (by norm_num) hS
              heta_nonneg heta_lt_one ?_
          · dsimp [B0]
            simpa using hsub
          · simpa [zero_add, one_mul, add_zero] using hS_sub
        exact le_trans hS_bound0 (le_max_right _ _)
    have hpow_le : S ^ alpha ≤ B ^ alpha :=
      Real.rpow_le_rpow hS hS_le_B halpha_nonneg
    have hleft_le : M * S ^ alpha ≤ M * B ^ alpha :=
      mul_le_mul_of_nonneg_left hpow_le hM
    have hEG_nonneg : 0 ≤ eps * G := mul_nonneg heps.le hG
    exact le_trans hleft_le (by linarith)
