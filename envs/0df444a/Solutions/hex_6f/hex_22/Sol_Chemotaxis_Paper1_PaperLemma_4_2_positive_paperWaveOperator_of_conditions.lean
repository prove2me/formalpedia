-- Prove2me | solution 1 for Chemotaxis.Paper1.PaperLemma_4_2_positive_paperWaveOperator_of_conditions
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:24:56.245584+00:00
-- url     : https://prove2.me/submissions/f71b1dd2-f712-45a2-90ef-d83c258ababd

import Mathlib
import Theorems.hex_3b.hex_c5.Thm_Chemotaxis_Paper1_PaperLemma42PositiveKTermEstimate_of_elliptic_estimates

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper1
open Filter Topology Set Real MeasureTheory intervalIntegral
noncomputable section
namespace Chemotaxis.Paper1
namespace PositivePaperLemma42ExactConditions
theorem chi_lt_half
    {p : CMParams} {c κ κtilde M : ℝ}
    (h : PositivePaperLemma42ExactConditions p c κ κtilde M) :
    p.χ < (1 / 2 : ℝ) :=
  lt_of_lt_of_le h.hχ_small (min_le_left _ _)
theorem chi_abs_eq
    {p : CMParams} {c κ κtilde M : ℝ}
    (h : PositivePaperLemma42ExactConditions p c κ κtilde M) :
    |p.χ| = p.χ :=
  abs_of_nonneg h.hχ_nonneg
theorem chi_abs_le_one
    {p : CMParams} {c κ κtilde M : ℝ}
    (h : PositivePaperLemma42ExactConditions p c κ κtilde M) :
    |p.χ| ≤ 1 := by
  rw [h.chi_abs_eq]
  linarith [h.chi_lt_half]
theorem one_sub_abs_chi_nonneg
    {p : CMParams} {c κ κtilde M : ℝ}
    (h : PositivePaperLemma42ExactConditions p c κ κtilde M) :
    0 ≤ 1 - |p.χ| := by
  linarith [h.chi_abs_le_one]
theorem kappaTilde_le_one
    {p : CMParams} {c κ κtilde M : ℝ}
    (h : PositivePaperLemma42ExactConditions p c κ κtilde M) :
    κtilde ≤ 1 := by
  exact le_trans h.hrange
      (le_trans (min_le_right _ _) (min_le_right _ _))
theorem kappaTilde_le_one_plus_alpha_mul_kappa
    {p : CMParams} {c κ κtilde M : ℝ}
    (h : PositivePaperLemma42ExactConditions p c κ κtilde M) :
    κtilde ≤ (p.α + 1) * κ := by
  have hle : κtilde ≤ (1 + p.α) * κ :=
    le_trans h.hrange (min_le_left _ _)
  convert hle using 1
  ring
theorem den_pos
    {p : CMParams} {c κ κtilde M : ℝ}
    (h : PositivePaperLemma42ExactConditions p c κ κtilde M) :
    0 < paperSpeedDenominator c κtilde := by
  simpa [paperSpeedDenominator] using
    lowerBarrierRaw_speed_denominator_pos h.hκ0 h.hκ1 h.hgap
      h.kappaTilde_le_one h.hc
end PositivePaperLemma42ExactConditions
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology Set Real MeasureTheory intervalIntegral
noncomputable section
namespace Chemotaxis.Paper1
theorem paperSubsolutionK_nonneg_of_positive_conditions
    {p : CMParams} {c κ κtilde M : ℝ}
    (h : PositivePaperLemma42ExactConditions p c κ κtilde M) :
    0 ≤ paperSubsolutionK M κ κtilde p.m p.γ :=
  paperSubsolutionK_nonneg
    (le_trans zero_le_one h.hM) h.hκ0.le (le_trans h.hκ0.le h.hgap.le)
    (le_trans zero_le_one p.hm) (le_trans zero_le_one p.hγ)
theorem paperDMin_pos_of_positive_conditions
    {p : CMParams} {c κ κtilde M : ℝ}
    (h : PositivePaperLemma42ExactConditions p c κ κtilde M) :
    0 < paperDMin p.χ M κ κtilde p.m p.γ c := by
  unfold paperDMin
  have hnum_pos :
      0 < 1 + |p.χ| * paperSubsolutionK M κ κtilde p.m p.γ := by
    have hmul_nonneg :
        0 ≤ |p.χ| * paperSubsolutionK M κ κtilde p.m p.γ :=
      mul_nonneg (abs_nonneg p.χ)
        (paperSubsolutionK_nonneg_of_positive_conditions h)
    linarith
  exact div_pos hnum_pos h.den_pos
theorem D_pos_of_positive_paperDMin_lt
    {p : CMParams} {c κ κtilde M D : ℝ}
    (h : PositivePaperLemma42ExactConditions p c κ κtilde M)
    (hD : paperDMin p.χ M κ κtilde p.m p.γ c < D) :
    0 < D :=
  lt_trans (paperDMin_pos_of_positive_conditions h) hD
theorem lowerBarrierRaw_pos_on_positive_paper_region
    {p : CMParams} {c κ κtilde M D x : ℝ}
    (h : PositivePaperLemma42ExactConditions p c κ κtilde M)
    (hD : paperDMin p.χ M κ κtilde p.m p.γ c < D)
    (hx : x ∈ Set.Ioi (lowerBarrierXMinus κ κtilde D)) :
    0 < lowerBarrierRaw κ κtilde D x := by
  exact lowerBarrierRaw_pos_of_xminus_lt
    (sub_pos.mpr h.hgap) (D_pos_of_positive_paperDMin_lt h hD) hx
theorem lowerBarrierRaw_nonneg_on_positive_paper_region
    {p : CMParams} {c κ κtilde M D x : ℝ}
    (h : PositivePaperLemma42ExactConditions p c κ κtilde M)
    (hD : paperDMin p.χ M κ κtilde p.m p.γ c < D)
    (hx : x ∈ Set.Ioi (lowerBarrierXMinus κ κtilde D)) :
    0 ≤ lowerBarrierRaw κ κtilde D x :=
  (lowerBarrierRaw_pos_on_positive_paper_region h hD hx).le
theorem PaperLemma42EllipticVEstimate_of_positive_conditions
    {p : CMParams} {c κ κtilde M : ℝ}
    (hcond : PositivePaperLemma42ExactConditions p c κ κtilde M) :
    PaperLemma42EllipticVEstimate p κ M := by
  intro u hu x hx
  by_cases hcrit : p.γ * κ = 1
  · rw [paperEllipticVxBound, if_pos hcrit]
    exact frozenElliptic_le_paperVxBound_critical hcrit hcond.hM hu hx
  · by_cases hsub : p.γ * κ < 1
    · rw [paperEllipticVxBound, if_neg hcrit, if_pos hsub]
      exact frozenElliptic_le_paperVxBound_subcritical hcond.hκ0 hsub hu x
    · have hsuper : 1 < p.γ * κ :=
        lt_of_le_of_ne (le_of_not_gt hsub) (Ne.symm hcrit)
      rw [paperEllipticVxBound, if_neg hcrit, if_neg hsub]
      exact frozenElliptic_le_paperVxBound_supercritical hsuper hcond.hM hu hx
theorem PaperLemma42EllipticVxEstimate_of_positive_conditions
    {p : CMParams} {c κ κtilde M : ℝ}
    (hcond : PositivePaperLemma42ExactConditions p c κ κtilde M) :
    PaperLemma42EllipticVxEstimate p κ M := by
  intro u hu x hx
  have hVx_abs := frozenElliptic_deriv_abs_le p hu.cunif_bdd hu.nonneg x
  refine le_trans hVx_abs ?_
  exact PaperLemma42EllipticVEstimate_of_positive_conditions hcond u hu x hx
theorem PaperLemma42LogisticEstimate_of_positive_conditions
    {p : CMParams} {c κ κtilde M D : ℝ}
    (hcond : PositivePaperLemma42ExactConditions p c κ κtilde M)
    (hD : paperDMin p.χ M κ κtilde p.m p.γ c < D)
    (hD_ge_one : 1 ≤ D) :
    PaperLemma42LogisticEstimate p c κ κtilde M D := by
  intro u hu x hx
  have hgap_pos : 0 < κtilde - κ := sub_pos.mpr hcond.hgap
  have hx_nonneg : 0 ≤ x := by
    exact le_trans
      (lowerBarrierXMinus_nonneg_of_one_le_D hgap_pos hD_ge_one) hx.le
  have hD_pos : 0 < D := D_pos_of_positive_paperDMin_lt hcond hD
  have hW_pos :
      0 < lowerBarrierRaw κ κtilde D x :=
    lowerBarrierRaw_pos_of_xminus_lt hgap_pos hD_pos hx
  have hW_le_exp :
      lowerBarrierRaw κ κtilde D x ≤ Real.exp (-κ * x) :=
    lowerBarrierRaw_le_exp hD_pos.le
  have hα1_pos : 0 < p.α + 1 := by linarith [p.hα]
  have hpow :
      lowerBarrierRaw κ κtilde D x *
          (lowerBarrierRaw κ κtilde D x) ^ p.α =
        (lowerBarrierRaw κ κtilde D x) ^ (p.α + 1) := by
    calc
      lowerBarrierRaw κ κtilde D x *
          (lowerBarrierRaw κ κtilde D x) ^ p.α =
        (lowerBarrierRaw κ κtilde D x) ^ (1 : ℝ) *
          (lowerBarrierRaw κ κtilde D x) ^ p.α := by
          rw [Real.rpow_one]
      _ = (lowerBarrierRaw κ κtilde D x) ^ ((1 : ℝ) + p.α) := by
          rw [← Real.rpow_add hW_pos]
      _ = (lowerBarrierRaw κ κtilde D x) ^ (p.α + 1) := by
          congr 1
          ring
  rw [hpow]
  calc
    (lowerBarrierRaw κ κtilde D x) ^ (p.α + 1)
        ≤ (Real.exp (-κ * x)) ^ (p.α + 1) :=
      Real.rpow_le_rpow hW_pos.le hW_le_exp hα1_pos.le
    _ = Real.exp (-(p.α + 1) * κ * x) := by
      rw [← Real.exp_mul]
      congr 1
      ring
    _ ≤ Real.exp (-κtilde * x) := by
      apply Real.exp_le_exp.mpr
      have hκtilde_le := hcond.kappaTilde_le_one_plus_alpha_mul_kappa
      nlinarith
theorem PaperLemma42PositiveKTermEstimate_of_positive_conditions
    {p : CMParams} {c κ κtilde M D : ℝ}
    (hcond : PositivePaperLemma42ExactConditions p c κ κtilde M)
    (hD : paperDMin p.χ M κ κtilde p.m p.γ c < D)
    (hD_ge_one : 1 ≤ D) :
    PaperLemma42PositiveKTermEstimate p c κ κtilde M D :=
  PaperLemma42PositiveKTermEstimate_of_elliptic_estimates hcond hD hD_ge_one
    (PaperLemma42EllipticVEstimate_of_positive_conditions hcond)
    (PaperLemma42EllipticVxEstimate_of_positive_conditions hcond)
theorem PaperLemma42PositiveBadTermEstimate_of_components
    {p : CMParams} {c κ κtilde M D : ℝ}
    (hcond : PositivePaperLemma42ExactConditions p c κ κtilde M)
    (hD : paperDMin p.χ M κ κtilde p.m p.γ c < D)
    (hlog : PaperLemma42LogisticEstimate p c κ κtilde M D)
    (hK : PaperLemma42PositiveKTermEstimate p c κ κtilde M D) :
    PaperLemma42PositiveBadTermEstimate p c κ κtilde M D := by
  intro u hu x hx
  have hlog_x := hlog u hu x hx
  have hK_x := hK u hu x hx
  set W : ℝ → ℝ := lowerBarrierRaw κ κtilde D
  have hW_nonneg : 0 ≤ W x := by
    change 0 ≤ lowerBarrierRaw κ κtilde D x
    exact lowerBarrierRaw_nonneg_on_positive_paper_region hcond hD hx
  have hlog_nonneg : 0 ≤ W x * (W x) ^ p.α :=
    mul_nonneg hW_nonneg (Real.rpow_nonneg hW_nonneg p.α)
  have hcoef_nonneg := hcond.one_sub_abs_chi_nonneg
  have hcoef_le_one : 1 - |p.χ| ≤ 1 := by
    exact sub_le_self _ (abs_nonneg p.χ)
  have hlog_weight :
      (1 - |p.χ|) * (W x * (W x) ^ p.α) ≤
        Real.exp (-κtilde * x) := by
    have hmul :
        (1 - |p.χ|) * (W x * (W x) ^ p.α) ≤
          W x * (W x) ^ p.α := by
      nlinarith
    exact le_trans hmul (by simpa [W] using hlog_x)
  have hχK := mul_le_mul_of_nonneg_left hK_x (abs_nonneg p.χ)
  calc
    paperLemma42PositiveBadTerm p u W x
        ≤ Real.exp (-κtilde * x) +
            |p.χ| *
              (paperSubsolutionK M κ κtilde p.m p.γ *
                Real.exp (-κtilde * x)) := by
          dsimp [paperLemma42PositiveBadTerm]
          exact add_le_add hlog_weight hχK
    _ = (1 + |p.χ| * paperSubsolutionK M κ κtilde p.m p.γ) *
          Real.exp (-κtilde * x) := by
        ring
theorem PaperLemma42PositivePointwiseEstimate_of_badTermEstimate
    {p : CMParams} {c κ κtilde M D : ℝ}
    (hcond : PositivePaperLemma42ExactConditions p c κ κtilde M)
    (hD : paperDMin p.χ M κ κtilde p.m p.γ c < D)
    (hbad : PaperLemma42PositiveBadTermEstimate p c κ κtilde M D) :
    PaperLemma42PositivePointwiseEstimate p c κ κtilde M D := by
  intro u hu x hx
  set W : ℝ → ℝ := lowerBarrierRaw κ κtilde D with hWdef
  set V : ℝ → ℝ := frozenElliptic p u with hVdef
  set lin : ℝ := D * paperSpeedDenominator c κtilde * Real.exp (-κtilde * x)
  set chem : ℝ := -p.χ * p.m * (W x) ^ (p.m - 1) * deriv V x * deriv W x
  set vBad : ℝ := |p.χ| * (W x * (W x) ^ (p.m - 1) * V x)
  set logistic : ℝ := W x * (W x) ^ p.α
  set derivBad : ℝ :=
    |p.χ| * (p.m * (W x) ^ (p.m - 1) *
      |deriv V x| * |deriv W x|)
  have hW_pos : 0 < W x := by
    rw [hWdef]
    exact lowerBarrierRaw_pos_on_positive_paper_region hcond hD hx
  have hW_nonneg : 0 ≤ W x := hW_pos.le
  have hWpow_nonneg : 0 ≤ (W x) ^ (p.m - 1) :=
    Real.rpow_nonneg hW_nonneg _
  have hχ_abs : p.χ = |p.χ| := by
    rw [hcond.chi_abs_eq]
  have hcoef_nonneg :
      0 ≤ |p.χ| * (p.m * (W x) ^ (p.m - 1)) := by
    exact mul_nonneg (abs_nonneg p.χ)
      (mul_nonneg (le_trans zero_le_one p.hm) hWpow_nonneg)
  have hcoef_nonpos :
      -(|p.χ| * (p.m * (W x) ^ (p.m - 1))) ≤ 0 := by
    exact neg_nonpos.mpr hcoef_nonneg
  have hprod_upper :
      deriv V x * deriv W x ≤ |deriv V x| * |deriv W x| := by
    have h := le_abs_self (deriv V x * deriv W x)
    rwa [abs_mul] at h
  have hchem_lower : -derivBad ≤ chem := by
    have hmul := mul_le_mul_of_nonpos_left hprod_upper hcoef_nonpos
    calc
      -derivBad
          = -(|p.χ| * (p.m * (W x) ^ (p.m - 1))) *
              (|deriv V x| * |deriv W x|) := by
            dsimp [derivBad]
            ring
      _ ≤ -(|p.χ| * (p.m * (W x) ^ (p.m - 1))) *
              (deriv V x * deriv W x) := hmul
      _ = chem := by
            dsimp [chem]
            rw [hχ_abs]
            rw [abs_of_nonneg (abs_nonneg p.χ)]
            ring
  have hpow_alpha_raw :
      (lowerBarrierRaw κ κtilde D x) ^ (p.m + p.γ - 1) =
        (lowerBarrierRaw κ κtilde D x) ^ p.α := by
    rw [hcond.hα_eq]
  have hop :
      paperWaveOperator p c u W x =
        lin + chem - vBad - (1 - |p.χ|) * logistic := by
    rw [hWdef]
    rw [paperWaveOperator_lowerBarrierRaw_eq_of_kappa_speed p u x
      (ne_of_gt hcond.hκ0) hcond.hc]
    dsimp [lin, chem, vBad, logistic]
    rw [hVdef, hWdef]
    rw [hχ_abs, hpow_alpha_raw]
    rw [abs_of_nonneg (abs_nonneg p.χ)]
    ring_nf
  have hbad_eq :
      paperLemma42PositiveBadTerm p u W x =
        (1 - |p.χ|) * logistic + derivBad + vBad := by
    dsimp [paperLemma42PositiveBadTerm, logistic, derivBad, vBad]
    rw [hVdef]
    ring
  have hop_lower :
      lin - paperLemma42PositiveBadTerm p u W x ≤
        paperWaveOperator p c u W x := by
    rw [hbad_eq, hop]
    nlinarith [hchem_lower]
  have hbad_x := hbad u hu x hx
  rw [← hWdef] at hbad_x
  have hleft :
      (D * paperSpeedDenominator c κtilde - 1 -
          |p.χ| * paperSubsolutionK M κ κtilde p.m p.γ) *
          Real.exp (-κtilde * x) =
        lin -
          (1 + |p.χ| * paperSubsolutionK M κ κtilde p.m p.γ) *
            Real.exp (-κtilde * x) := by
    dsimp [lin]
    ring
  rw [hleft]
  exact le_trans (sub_le_sub_left hbad_x lin) hop_lower
theorem PaperLemma_4_2_positive_paperWaveOperator_from_pointwise_estimate
    {p : CMParams} {c κ κtilde M D : ℝ}
    (hcond : PositivePaperLemma42ExactConditions p c κ κtilde M)
    (hD : paperDMin p.χ M κ κtilde p.m p.γ c < D)
    (hpoint : PaperLemma42PositivePointwiseEstimate p c κ κtilde M D)
    (u : ℝ → ℝ) (hu : InWaveTrapSet κ M u) :
    IsPaperFrozenSubSolutionOn p c u (lowerBarrierRaw κ κtilde D)
      (Set.Ioi (lowerBarrierXMinus κ κtilde D)) := by
  intro x hx
  exact le_trans
    (paperDMin_margin_nonneg_exp (χ := p.χ) (M := M) (κ := κ)
      (κtilde := κtilde) (m := p.m) (gamma := p.γ) (c := c) (D := D)
      (x := x) hcond.den_pos hD)
    (hpoint u hu x hx)
theorem PaperLemma_4_2_positive_paperWaveOperator_from_components
    {p : CMParams} {c κ κtilde M D : ℝ}
    (hcond : PositivePaperLemma42ExactConditions p c κ κtilde M)
    (hD : paperDMin p.χ M κ κtilde p.m p.γ c < D)
    (hlog : PaperLemma42LogisticEstimate p c κ κtilde M D)
    (hK : PaperLemma42PositiveKTermEstimate p c κ κtilde M D)
    (u : ℝ → ℝ) (hu : InWaveTrapSet κ M u) :
    IsPaperFrozenSubSolutionOn p c u (lowerBarrierRaw κ κtilde D)
      (Set.Ioi (lowerBarrierXMinus κ κtilde D)) := by
  exact PaperLemma_4_2_positive_paperWaveOperator_from_pointwise_estimate
    hcond hD
    (PaperLemma42PositivePointwiseEstimate_of_badTermEstimate hcond hD
      (PaperLemma42PositiveBadTermEstimate_of_components hcond hD hlog hK))
    u hu
end Chemotaxis.Paper1
end
end

open Chemotaxis.Paper1
open Filter Topology Set Real MeasureTheory intervalIntegral
open Chemotaxis

theorem solution
    {p : CMParams} {c κ κtilde M D : ℝ}
    (hcond : PositivePaperLemma42ExactConditions p c κ κtilde M)
    (hD : paperDMin p.χ M κ κtilde p.m p.γ c < D)
    (hD_ge_one : 1 ≤ D)
    (u : ℝ → ℝ) (hu : InWaveTrapSet κ M u) :
    IsPaperFrozenSubSolutionOn p c u (lowerBarrierRaw κ κtilde D)
      (Set.Ioi (lowerBarrierXMinus κ κtilde D)) :=
  PaperLemma_4_2_positive_paperWaveOperator_from_components hcond hD
    (PaperLemma42LogisticEstimate_of_positive_conditions hcond hD hD_ge_one)
    (PaperLemma42PositiveKTermEstimate_of_positive_conditions
      hcond hD hD_ge_one)
    u hu
