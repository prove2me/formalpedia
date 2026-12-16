-- Prove2me | solution 1 for Chemotaxis.Paper2.IntervalDomainTheorem13StrongLogisticConstruction.weighted_gradient_moment_absorb
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:17:36.062033+00:00
-- url     : https://prove2.me/submissions/89b51060-84f6-44c2-ac34-4c049f87be9b

import Definitions.hex_00.hex_80.Def_Chemotaxis_Paper2_IntervalDomainC2Extraction
import Definitions.hex_43.hex_08.Def_Chemotaxis_Paper2_IntervalDomainMFlux
import Definitions.hex_a3.hex_bf.Def_Chemotaxis_Paper2_IntervalDomainMMass
import Definitions.hex_5e.hex_4a.Def_Chemotaxis_Paper2_IntervalDomainMWeightedGradient
import Definitions.hex_12.hex_83.Def_Chemotaxis_Paper2_IntervalDomainTheorem13LogisticPowerBounds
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
import Mathlib.Analysis.Convex.Integral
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
import Mathlib.MeasureTheory.Integral.DominatedConvergence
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
import Mathlib.Topology.TietzeExtension
import Theorems.hex_79.hex_11.Thm_Chemotaxis_Paper2_IntervalDomainM_elliptic_log_gradient_bound
import Theorems.hex_f7.hex_78.Thm_Chemotaxis_Paper2_IntervalDomainM_elliptic_power_preestimate
import Theorems.hex_5f.hex_34.Thm_Chemotaxis_Paper3_interval_elliptic_lower_bound_of_source_ge

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper2
open Filter Topology
namespace Chemotaxis.Paper2
noncomputable section
lemma Theta_beta_pos {beta : ℝ} (hbeta : 0 < beta) :
    0 < Theta_beta beta := by
  unfold Theta_beta
  positivity
lemma Theta_beta_zero :
    Theta_beta 0 = 1 := by
  norm_num [Theta_beta]
lemma Theta_beta_pos_of_nonneg {beta : ℝ} (hbeta : 0 ≤ beta) :
    0 < Theta_beta beta := by
  by_cases hzero : beta = 0
  · subst beta
    rw [Theta_beta_zero]
    norm_num
  · exact Theta_beta_pos (lt_of_le_of_ne hbeta (Ne.symm hzero))
lemma Psi_beta_eq_beta_mul_Theta_beta {beta : ℝ} (hbeta : 0 < beta) :
    Psi_beta beta = beta * Theta_beta beta := by
  have hden_pos : 0 < 1 + beta := by linarith
  unfold Psi_beta Theta_beta
  rw [Real.div_rpow hbeta.le hden_pos.le]
  rw [show 1 + beta = beta + 1 by ring]
  rw [Real.rpow_add_one hbeta.ne' beta]
  have hden_nonneg : 0 ≤ beta + 1 := by linarith
  rw [Real.rpow_neg hden_nonneg]
  field_simp [ne_of_gt (Real.rpow_pos_of_pos (by linarith : 0 < beta + 1) (beta + 1))]
/-- Direct scalar form of Paper2 Lemma 2.5, without going through the
theorem-shaped `Prop` wrapper. -/
theorem Lemma_2_5_direct
    {beta v : ℝ} (hbeta : 0 < beta) (hv : 0 < v) :
    beta * v / (1 + v) ^ (1 + beta) ≤ Psi_beta beta := by
  have hden_pos : 0 < 1 + beta := by linarith
  have hvden_pos : 0 < 1 + v := by linarith
  have hweights : 1 / (1 + beta) + beta / (1 + beta) = 1 := by
    field_simp [ne_of_gt hden_pos]
  have hgm :=
    Real.geom_mean_le_arith_mean2_weighted
      (show 0 ≤ 1 / (1 + beta) by positivity)
      (show 0 ≤ beta / (1 + beta) by positivity)
      (mul_nonneg hbeta.le hv.le)
      (show 0 ≤ (1 : ℝ) by norm_num)
      hweights
      (p₁ := beta * v) (p₂ := 1)
  have hgm' :
      (beta * v) ^ (1 / (1 + beta)) ≤ beta * (1 + v) / (1 + beta) := by
    calc
      (beta * v) ^ (1 / (1 + beta))
          ≤ beta / (beta + 1) + (beta + 1)⁻¹ * (beta * v) := by
            simpa [Real.one_rpow, one_div, add_comm] using hgm
      _ = beta * (1 + v) / (1 + beta) := by
            field_simp [ne_of_gt hden_pos]
            ring
  have hpow :=
    Real.rpow_le_rpow
      (Real.rpow_nonneg (mul_nonneg hbeta.le hv.le) _)
      hgm' (show 0 ≤ 1 + beta by linarith)
  have hleft_eq :
      ((beta * v) ^ (1 / (1 + beta))) ^ (1 + beta) = beta * v := by
    rw [← Real.rpow_mul (mul_nonneg hbeta.le hv.le)]
    have hprod : 1 / (1 + beta) * (1 + beta) = 1 := by
      field_simp [ne_of_gt hden_pos]
    rw [hprod, Real.rpow_one]
  have hrhs_eq :
      (beta * (1 + v) / (1 + beta)) ^ (1 + beta) =
        Psi_beta beta * (1 + v) ^ (1 + beta) := by
    have hbase : beta * (1 + v) / (1 + beta) = (beta / (1 + beta)) * (1 + v) := by
      ring
    rw [hbase]
    rw [Real.mul_rpow (div_nonneg hbeta.le hden_pos.le) hvden_pos.le]
    rfl
  have hmain : beta * v ≤ Psi_beta beta * (1 + v) ^ (1 + beta) := by
    rw [hleft_eq, hrhs_eq] at hpow
    exact hpow
  have hden_rpow_pos : 0 < (1 + v) ^ (1 + beta) :=
    Real.rpow_pos_of_pos hvden_pos _
  exact (div_le_iff₀ hden_rpow_pos).mpr hmain
/-- Normalized `Theta_beta` form of Paper2 Lemma 2.5.  This is the same sharp
bound after dividing the Lemma 2.5 expression by the positive parameter
`beta`. -/
theorem Lemma_2_5_normalized_Theta_bound
    {beta v : ℝ} (hbeta : 0 < beta) (hv : 0 < v) :
    v / (1 + v) ^ (1 + beta) ≤ Theta_beta beta := by
  have h :=
    Chemotaxis.Paper2.Lemma_2_5_direct (beta := beta) (v := v) hbeta hv
  rw [Psi_beta_eq_beta_mul_Theta_beta hbeta] at h
  have hmul :
      beta * (v / (1 + v) ^ (1 + beta)) ≤
        beta * Theta_beta beta := by
    simpa [mul_div_assoc] using h
  exact le_of_mul_le_mul_left hmul hbeta
end
end Chemotaxis.Paper2
end

section
open MeasureTheory Set
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalEllipticCharacterization
open Chemotaxis.Paper2
noncomputable section
namespace Chemotaxis.IntervalDomainExistence.IntervalAgmonInterpolation
/-- Scalar Young absorption for real powers, localized here to keep the uniform
Agmon bridge independent of the higher-level a-priori files. -/
theorem scalar_rpow_young_absorb
    {r s A eps x : ℝ} (hr : 0 < r) (hrs : r < s)
    (hA : 0 ≤ A) (heps : 0 < eps) (hx : 0 ≤ x) :
    A * x ^ r ≤ eps * x ^ s +
      ((A / (eps * (s / r)) ^ (r / s)) ^ (s / (s - r))) /
        (s / (s - r)) := by
  let pExp : ℝ := s / r
  let qExp : ℝ := s / (s - r)
  have hp_gt : 1 < pExp := by
    dsimp [pExp]
    rw [one_lt_div hr]
    exact hrs
  have hq_gt : 1 < qExp := by
    dsimp [qExp]
    have hsr : 0 < s - r := sub_pos.mpr hrs
    rw [one_lt_div hsr]
    linarith
  have hp_pos : 0 < pExp := lt_trans zero_lt_one hp_gt
  have hp_ne : pExp ≠ 0 := ne_of_gt hp_pos
  have hpq : pExp.HolderConjugate qExp := by
    rw [Real.holderConjugate_iff]
    refine ⟨hp_gt, ?_⟩
    dsimp [pExp, qExp]
    field_simp [ne_of_gt hr, ne_of_gt (sub_pos.mpr hrs),
      ne_of_gt (lt_trans hr hrs)]
    ring
  let B : ℝ := (eps * pExp) ^ (1 / pExp)
  have hB_pos : 0 < B := by
    dsimp [B]
    exact Real.rpow_pos_of_pos (mul_pos heps hp_pos) _
  have hleft_nonneg : 0 ≤ B * x ^ r :=
    mul_nonneg hB_pos.le (Real.rpow_nonneg hx _)
  have hright_nonneg : 0 ≤ A / B := div_nonneg hA hB_pos.le
  have hY := Real.young_inequality_of_nonneg
    (a := B * x ^ r) (b := A / B) hleft_nonneg hright_nonneg hpq
  have hab : (B * x ^ r) * (A / B) = A * x ^ r := by
    field_simp [ne_of_gt hB_pos]
  have hBp : B ^ pExp = eps * pExp := by
    dsimp [B]
    rw [← Real.rpow_mul (mul_pos heps hp_pos).le]
    have : (1 / pExp) * pExp = 1 := by field_simp [hp_ne]
    rw [this, Real.rpow_one]
  have hxrp : (x ^ r) ^ pExp = x ^ s := by
    rw [← Real.rpow_mul hx]
    dsimp [pExp]
    have : r * (s / r) = s := by field_simp [ne_of_gt hr]
    rw [this]
  have hterm1 : (B * x ^ r) ^ pExp / pExp = eps * x ^ s := by
    rw [Real.mul_rpow hB_pos.le (Real.rpow_nonneg hx _), hBp, hxrp]
    field_simp [ne_of_gt hp_pos]
  calc
    A * x ^ r = (B * x ^ r) * (A / B) := hab.symm
    _ ≤ (B * x ^ r) ^ pExp / pExp + (A / B) ^ qExp / qExp := hY
    _ = eps * x ^ s + (A / B) ^ qExp / qExp := by rw [hterm1]
    _ = eps * x ^ s +
        ((A / (eps * (s / r)) ^ (r / s)) ^ (s / (s - r))) /
          (s / (s - r)) := by
      congr 1
      dsimp [B, pExp, qExp]
      congr 2
      rw [show 1 / (s / r) = r / s by
        field_simp [ne_of_gt hr, ne_of_gt (lt_trans hr hrs)]]
end Chemotaxis.IntervalDomainExistence.IntervalAgmonInterpolation
end
end

section
open MeasureTheory
open scoped Topology
namespace Chemotaxis.Paper2
open Chemotaxis.IntervalDomain
open Chemotaxis.PDE Chemotaxis.IntervalEllipticCharacterization
open Chemotaxis.Paper2.IntervalDomainEnergyStep
open Chemotaxis.IntervalFullKernelRegularity
/-- Continuity of `deriv (lift f)` on the closed `[0,1]` from closed-`C²` and the
genuine endpoint Neumann values `derivWithin (lift f) [0,1] {0,1} = 0`. -/
theorem deriv_intervalDomainLift_continuousOn_Icc_of_regularity
    {f : intervalDomainPoint → ℝ}
    (hf : ContDiffOn ℝ 2 (intervalDomainLift f) (Set.Icc (0 : ℝ) 1))
    (hdw0 : derivWithin (intervalDomainLift f) (Set.Icc (0 : ℝ) 1) 0 = 0)
    (hdw1 : derivWithin (intervalDomainLift f) (Set.Icc (0 : ℝ) 1) 1 = 0) :
    ContinuousOn (deriv (intervalDomainLift f)) (Set.Icc (0:ℝ) 1) := by
  refine (continuousOn_derivWithin_of_contDiffOn_two hf).congr ?_
  intro x hx
  rcases eq_or_lt_of_le hx.1 with hx0 | hx0
  · rw [← hx0, deriv_intervalDomainLift_eq_zero_at_zero, hdw0]
  · rcases eq_or_lt_of_le hx.2 with hx1 | hx1
    · rw [hx1, deriv_intervalDomainLift_eq_zero_at_one, hdw1]
    · exact deriv_eq_derivWithin_interior ⟨hx0, hx1⟩
end Chemotaxis.Paper2
end

section
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain MeasureTheory Set
open scoped Topology
namespace Chemotaxis.Paper2.IntervalDomainM
noncomputable section
open Chemotaxis.Paper2.IntervalDomainEnergyStep
theorem solution_lift_pos_Icc
    {p : CM2Params} {T t : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < intervalDomainLift (u t) x := by
  intro x hx
  exact (u_pos hsol ht.1 ht.2 ⟨x, hx⟩).trans_eq
    (intervalDomainLift_apply_of_mem (u t) hx).symm
end
end Chemotaxis.Paper2.IntervalDomainM
end

section
open Chemotaxis.PDE
open Chemotaxis.Paper2
open MeasureTheory Set
open scoped Topology Interval
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalEllipticCharacterization
noncomputable section
namespace Chemotaxis.Paper2
theorem elliptic_log_weight_pointwise
    {mu q V d : ℝ} (hmu : 0 < mu) (hq : 1 < q) (hV : 0 < V)
    (hd : |d| ≤ Real.sqrt mu * V) :
    |d| ^ (2 * q) / V ^ q ≤ mu ^ q * V ^ q := by
  have h2q : 0 ≤ 2 * q := mul_nonneg (by norm_num) (zero_lt_one.trans hq).le
  have hden : 0 < V ^ q := Real.rpow_pos_of_pos hV _
  have hpowle : |d| ^ (2 * q) ≤ (Real.sqrt mu * V) ^ (2 * q) :=
    Real.rpow_le_rpow (abs_nonneg d) hd h2q
  calc
    |d| ^ (2 * q) / V ^ q ≤ (Real.sqrt mu * V) ^ (2 * q) / V ^ q :=
      (div_le_div_iff_of_pos_right hden).2 hpowle
    _ = mu ^ q * V ^ q := by
      have hk : 0 ≤ Real.sqrt mu := Real.sqrt_nonneg _
      have hkpow : (Real.sqrt mu) ^ (2 * q) = mu ^ q := by
        calc
          (Real.sqrt mu) ^ (2 * q) =
              ((Real.sqrt mu) ^ (2 : ℝ)) ^ q := Real.rpow_mul hk 2 q
          _ = mu ^ q := by
            have hs : (Real.sqrt mu) ^ (2 : ℝ) = mu := by
              simpa using Real.sq_sqrt hmu.le
            rw [hs]
      have hVpow : V ^ (2 * q) / V ^ q = V ^ q := by
        rw [← Real.rpow_sub hV]
        congr 1
        ring
      rw [Real.mul_rpow hk hV.le, hkpow]
      calc
        mu ^ q * V ^ (2 * q) / V ^ q = mu ^ q * (V ^ (2 * q) / V ^ q) := by ring
        _ = mu ^ q * V ^ q := by rw [hVpow]
theorem elliptic_denominator_weight_pointwise
    {mu beta q V d : ℝ} (hmu : 0 < mu) (hbeta : 0 ≤ beta)
    (hq : 1 < q) (hV : 0 < V)
    (hd : |d| ≤ Real.sqrt mu * V) :
    |d| ^ (2 * q) / (1 + V) ^ ((1 + beta) * q) ≤
      (Theta_beta beta) ^ q * (mu ^ q * V ^ q) := by
  have hbase : 0 < 1 + V := by linarith
  have hratio_nonneg : 0 ≤ V / (1 + V) ^ (1 + beta) :=
    div_nonneg hV.le (Real.rpow_nonneg hbase.le _)
  have htheta : V / (1 + V) ^ (1 + beta) ≤ Theta_beta beta := by
    by_cases hb0 : beta = 0
    · subst beta
      rw [Theta_beta_zero]
      norm_num [Real.rpow_one]
      exact (div_le_one hbase).2 (by linarith)
    · exact Lemma_2_5_normalized_Theta_bound
        (lt_of_le_of_ne hbeta (Ne.symm hb0)) hV
  have hratioPow :
      (V / (1 + V) ^ (1 + beta)) ^ q ≤ (Theta_beta beta) ^ q :=
    Real.rpow_le_rpow hratio_nonneg htheta (zero_lt_one.trans hq).le
  have hfactor :
      |d| ^ (2 * q) / (1 + V) ^ ((1 + beta) * q) =
        (|d| ^ (2 * q) / V ^ q) *
          (V / (1 + V) ^ (1 + beta)) ^ q := by
    rw [Real.div_rpow hV.le (Real.rpow_nonneg hbase.le _),
      ← Real.rpow_mul hbase.le]
    field_simp [ne_of_gt (Real.rpow_pos_of_pos hV q),
      ne_of_gt (Real.rpow_pos_of_pos hbase ((1 + beta) * q))]
  rw [hfactor]
  have hfirst := elliptic_log_weight_pointwise hmu hq hV hd
  have hmul := mul_le_mul hfirst hratioPow (Real.rpow_nonneg hratio_nonneg q)
    (mul_nonneg (Real.rpow_nonneg hmu.le q) (Real.rpow_nonneg hV.le q))
  simpa [mul_comm, mul_left_comm, mul_assoc] using hmul
theorem ellipticSourceYoungConstant_pos
    (p : CM2Params) {q : ℝ} (hq : 1 < q) :
    0 < ellipticSourceYoungConstant p q := by
  simp only [ellipticSourceYoungConstant, dif_pos hq]
  exact (Classical.choose_spec
    (elliptic_source_young_exists p.hμ p.hν hq)).1
theorem ellipticSourceYoungConstant_bound
    (p : CM2Params) {q : ℝ} (hq : 1 < q) :
    ∀ A B : ℝ, 0 ≤ A → 0 ≤ B →
      p.ν * A * B ^ (q - 1) ≤
        p.μ / 2 * B ^ q + ellipticSourceYoungConstant p q * A ^ q := by
  simp only [ellipticSourceYoungConstant, dif_pos hq]
  exact (Classical.choose_spec
    (elliptic_source_young_exists p.hμ p.hν hq)).2
theorem intervalDomainWeightedGradientConstant_pos
    (p : CM2Params) {q : ℝ} (hq : 1 < q) :
    0 < intervalDomainWeightedGradientConstant p q := by
  unfold intervalDomainWeightedGradientConstant
  exact mul_pos (Real.rpow_pos_of_pos p.hμ _)
    (div_pos (mul_pos (by norm_num) (ellipticSourceYoungConstant_pos p hq)) p.hμ)
end Chemotaxis.Paper2
end
end

section
open Chemotaxis.Paper2
open MeasureTheory Set Filter Topology
open scoped Topology Interval
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalEllipticCharacterization
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainM
theorem exists_uniform_u_lower_at_time
    {p : CM2Params} {T t : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    ∃ δ > 0, ∀ x : intervalDomain.Point, δ ≤ u t x := by
  let U : ℝ → ℝ := intervalDomainLift (u t)
  have hcont : ContinuousOn U (Set.Icc (0 : ℝ) 1) := by
    simpa [U] using solution_lift_continuousOn_Icc hsol ⟨ht0, htT⟩
  obtain ⟨x0, hx0, hmin⟩ :=
    isCompact_Icc.exists_isMinOn ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ hcont
  let δ := U x0
  have hδ : 0 < δ := by
    dsimp [δ]
    exact solution_lift_pos_Icc hsol ⟨ht0, htT⟩ x0 hx0
  refine ⟨δ, hδ, ?_⟩
  intro x
  have hx := hmin x.2
  change U x0 ≤ U x.1 at hx
  exact hx.trans_eq (intervalDomainLift_coe_apply (u t) x)
theorem classical_v_lower_of_u_lower_at_time
    {p : CM2Params} {T t δ : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T)
    (hδ : 0 < δ) (hu : ∀ x : intervalDomain.Point, δ ≤ u t x) :
    ∀ x : intervalDomain.Point, p.ν / p.μ * δ ^ p.γ ≤ v t x := by
  let U : ℝ → ℝ := intervalDomainLift (u t)
  let V : ℝ → ℝ := intervalDomainLift (v t)
  have ht : t ∈ Set.Ioo (0 : ℝ) T := ⟨ht0, htT⟩
  have hV2 : ContDiffOn ℝ 2 V (Set.Icc (0 : ℝ) 1) := by
    simpa [V] using (hsol.regularity.2.2.2.2.1 t ht).2.1
  have hVcont : ContinuousOn V (Set.Icc (0 : ℝ) 1) := hV2.continuousOn
  have hd2 : ∀ y ∈ Set.Ioo (0 : ℝ) 1,
      DifferentiableAt ℝ (deriv V) y := by
    intro y hy
    exact ((Chemotaxis.MinPersistenceAtoms.contDiffOn_two_hasDerivAt_pair
      isOpen_Ioo (hV2.mono Set.Ioo_subset_Icc_self) hy).2).differentiableAt
  have hPDE : ∀ y ∈ Set.Ioo (0 : ℝ) 1,
      deriv (deriv V) y = p.μ * V y - p.ν * (U y) ^ p.γ := by
    intro y hy
    simpa [U, V] using v_xx_eq_reaction_lift hsol ht0 htT hy.1 hy.2
  have hSrc : ∀ y ∈ Set.Ioo (0 : ℝ) 1,
      p.ν * δ ^ p.γ ≤ p.ν * (U y) ^ p.γ := by
    intro y hy
    have hyu : δ ≤ U y := by
      simpa [U, intervalDomainLift, Set.Ioo_subset_Icc_self hy] using
        hu (⟨y, Set.Ioo_subset_Icc_self hy⟩ : intervalDomain.Point)
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hδ.le hyu p.hγ.le) p.hν.le
  have hneu := hsol.regularity.2.2.2.1 t ht
  have hlower := Chemotaxis.Paper3.interval_elliptic_lower_bound_of_source_ge
    (V := V) (Src := fun y => p.ν * (U y) ^ p.γ)
    (mu := p.μ) (c0 := p.ν * δ ^ p.γ)
    p.hμ hVcont hd2 hPDE hSrc hneu.2.1 hneu.2.2
  intro x
  have hx := hlower x.1 x.2
  have hconst : (p.ν * δ ^ p.γ) / p.μ = p.ν / p.μ * δ ^ p.γ := by ring
  rw [hconst] at hx
  exact hx.trans_eq (intervalDomainLift_coe_apply (v t) x)
theorem solution_lift_v_pos_Icc
    {p : CM2Params} {T t : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < intervalDomainLift (v t) x := by
  obtain ⟨δ, hδ, hu⟩ := exists_uniform_u_lower_at_time hsol ht0 htT
  have hv := classical_v_lower_of_u_lower_at_time hsol ht0 htT hδ hu
  have hc : 0 < p.ν / p.μ * δ ^ p.γ :=
    mul_pos (div_pos p.hν p.hμ) (Real.rpow_pos_of_pos hδ _)
  intro x hx
  have h := hv (⟨x, hx⟩ : intervalDomain.Point)
  simpa [intervalDomainLift, hx] using hc.trans_le h
theorem deriv_v_continuousOn_Icc
    {p : CM2Params} {T t : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    ContinuousOn (deriv (intervalDomainLift (v t))) (Set.Icc (0 : ℝ) 1) := by
  have ht : t ∈ Set.Ioo (0 : ℝ) T := ⟨ht0, htT⟩
  have hV := (hsol.regularity.2.2.2.2.1 t ht).2
  have hdw0 : derivWithin (intervalDomainLift (v t)) (Set.Icc (0 : ℝ) 1) 0 = 0 := by
    let X0 : intervalDomain.Point := ⟨0, ⟨le_rfl, zero_le_one⟩⟩
    have hbd : X0 ∈ intervalDomainM.boundary := Or.inl rfl
    have hN := (hsol.neumann ht.1 ht.2 hbd).2
    have hnormal : derivWithin (intervalDomainLift (v t)) (Set.Ici (0 : ℝ)) 0 = 0 := by
      simpa [intervalDomainM, intervalDomainNormalDeriv, X0] using hN
    have hsets : (Set.Icc (0 : ℝ) 1 : Set ℝ) =ᶠ[𝓝 (0 : ℝ)] Set.Ici 0 := by
      filter_upwards [Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with y hy
      apply propext
      constructor
      · exact fun h => h.1
      · exact fun h => ⟨h, le_of_lt hy⟩
    rwa [derivWithin_congr_set hsets]
  have hdw1 : derivWithin (intervalDomainLift (v t)) (Set.Icc (0 : ℝ) 1) 1 = 0 := by
    let X1 : intervalDomain.Point := ⟨1, ⟨zero_le_one, le_rfl⟩⟩
    have hbd : X1 ∈ intervalDomainM.boundary := Or.inr rfl
    have hN := (hsol.neumann ht.1 ht.2 hbd).2
    have hnormal : derivWithin (intervalDomainLift (v t)) (Set.Iic (1 : ℝ)) 1 = 0 := by
      simpa [intervalDomainM, intervalDomainNormalDeriv, X1] using hN
    have hsets : (Set.Icc (0 : ℝ) 1 : Set ℝ) =ᶠ[𝓝 (1 : ℝ)] Set.Iic 1 := by
      filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with y hy
      apply propext
      constructor
      · exact fun h => h.2
      · exact fun h => ⟨le_of_lt hy, h⟩
    rwa [derivWithin_congr_set hsets]
  exact deriv_intervalDomainLift_continuousOn_Icc_of_regularity
    hV.1 hdw0 hdw1
theorem elliptic_power_estimate_of_young
    {p : CM2Params} {T t q C0 : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) (hq : 1 < q)
    (hY : ∀ A B : ℝ, 0 ≤ A → 0 ≤ B →
      p.ν * A * B ^ (q - 1) ≤ p.μ / 2 * B ^ q + C0 * A ^ q) :
    (∫ x in (0 : ℝ)..1, intervalDomainLift (v t) x ^ q) ≤
      (2 * C0 / p.μ) * (∫ x in (0 : ℝ)..1,
        intervalDomainLift (u t) x ^ (p.γ * q)) := by
  let V : ℝ → ℝ := intervalDomainLift (v t)
  let U : ℝ → ℝ := intervalDomainLift (u t)
  have ht : t ∈ Set.Ioo (0 : ℝ) T := ⟨ht0, htT⟩
  have hVpos : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < V x := by
    simpa [V] using solution_lift_v_pos_Icc hsol ht0 htT
  have hUpos : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < U x := by
    intro x hx
    simpa [U] using solution_lift_pos_Icc hsol ht x hx
  have hVcont : ContinuousOn V (Set.Icc (0 : ℝ) 1) := by
    simpa [V] using (hsol.regularity.2.2.2.2.1 t ht).2.1.continuousOn
  have hUcont : ContinuousOn U (Set.Icc (0 : ℝ) 1) := by
    simpa [U] using solution_lift_continuousOn_Icc hsol ht
  have hVqint : IntervalIntegrable (fun x => V x ^ q) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le zero_le_one]
    exact hVcont.rpow_const (fun x hx => Or.inl (ne_of_gt (hVpos x hx)))
  have hUqint : IntervalIntegrable (fun x => U x ^ (p.γ * q)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le zero_le_one]
    exact hUcont.rpow_const (fun x hx => Or.inl (ne_of_gt (hUpos x hx)))
  have hsourceInt : IntervalIntegrable
      (fun x => p.ν * (U x ^ p.γ * V x ^ (q - 1))) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le zero_le_one]
    exact continuousOn_const.mul
      ((hUcont.rpow_const (fun x hx => Or.inl (ne_of_gt (hUpos x hx)))).mul
        (hVcont.rpow_const (fun x hx => Or.inl (ne_of_gt (hVpos x hx)))))
  have hrightInt : IntervalIntegrable
      (fun x => p.μ / 2 * V x ^ q + C0 * U x ^ (p.γ * q)) volume 0 1 :=
    (hVqint.const_mul (p.μ / 2)).add (hUqint.const_mul C0)
  have hpoint : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      p.ν * (U x ^ p.γ * V x ^ (q - 1)) ≤
        p.μ / 2 * V x ^ q + C0 * U x ^ (p.γ * q) := by
    intro x hx
    have hy := hY (U x ^ p.γ) (V x)
      (Real.rpow_nonneg (hUpos x hx).le _) (hVpos x hx).le
    have hpow : (U x ^ p.γ) ^ q = U x ^ (p.γ * q) := by
      rw [← Real.rpow_mul (hUpos x hx).le]
    simpa [mul_assoc, hpow] using hy
  have hint_le :
      (∫ x in (0 : ℝ)..1, p.ν * (U x ^ p.γ * V x ^ (q - 1))) ≤
        ∫ x in (0 : ℝ)..1, p.μ / 2 * V x ^ q + C0 * U x ^ (p.γ * q) :=
    intervalIntegral.integral_mono_on (by norm_num) hsourceInt hrightInt hpoint
  have hpre := elliptic_power_preestimate hsol ht0 htT hq
  have hcombined :
      p.μ * (∫ x in (0 : ℝ)..1, V x ^ q) ≤
        p.μ / 2 * (∫ x in (0 : ℝ)..1, V x ^ q) +
          C0 * (∫ x in (0 : ℝ)..1, U x ^ (p.γ * q)) := by
    calc
      _ ≤ p.ν * (∫ x in (0 : ℝ)..1, U x ^ p.γ * V x ^ (q - 1)) := by
        simpa [V, U] using hpre
      _ = ∫ x in (0 : ℝ)..1, p.ν * (U x ^ p.γ * V x ^ (q - 1)) := by
        rw [intervalIntegral.integral_const_mul]
      _ ≤ _ := hint_le
      _ = _ := by
        rw [intervalIntegral.integral_add
            (hVqint.const_mul (p.μ / 2)) (hUqint.const_mul C0),
          intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul]
  have hhalf : p.μ / 2 * (∫ x in (0 : ℝ)..1, V x ^ q) ≤
      C0 * (∫ x in (0 : ℝ)..1, U x ^ (p.γ * q)) := by linarith
  change (∫ x in (0 : ℝ)..1, V x ^ q) ≤
    (2 * C0 / p.μ) * (∫ x in (0 : ℝ)..1, U x ^ (p.γ * q))
  rw [show (2 * C0 / p.μ) * (∫ x in (0 : ℝ)..1, U x ^ (p.γ * q)) =
      (2 * C0 * (∫ x in (0 : ℝ)..1, U x ^ (p.γ * q))) / p.μ by ring]
  apply (le_div_iff₀ p.hμ).2
  nlinarith
/-- The weighted-gradient half of Proposition 2.2, in the exact form used by
the finite descent and the critical `rho = gamma` bootstrap. -/
theorem weighted_one_add_v_gradient_estimate
    {p : CM2Params} {T q beta : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (hq : 1 < q) (hbeta : 0 ≤ beta) :
    ∀ t, 0 < t → t < T →
      (∫ x in (0 : ℝ)..1,
        |deriv (intervalDomainLift (v t)) x| ^ (2 * q) /
          (1 + intervalDomainLift (v t) x) ^ ((1 + beta) * q)) ≤
        (Theta_beta beta) ^ q * intervalDomainWeightedGradientConstant p q *
          (∫ x in (0 : ℝ)..1,
            intervalDomainLift (u t) x ^ (p.γ * q)) := by
  let C0 : ℝ := ellipticSourceYoungConstant p q
  have hC0 : 0 < C0 := ellipticSourceYoungConstant_pos p hq
  have hY := ellipticSourceYoungConstant_bound p hq
  let Mstar : ℝ := intervalDomainWeightedGradientConstant p q
  intro t ht0 htT
  let V : ℝ → ℝ := intervalDomainLift (v t)
  let U : ℝ → ℝ := intervalDomainLift (u t)
  have ht : t ∈ Set.Ioo (0 : ℝ) T := ⟨ht0, htT⟩
  have hVpos : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < V x := by
    simpa [V] using solution_lift_v_pos_Icc hsol ht0 htT
  have hVcont : ContinuousOn V (Set.Icc (0 : ℝ) 1) := by
    simpa [V] using (hsol.regularity.2.2.2.2.1 t ht).2.1.continuousOn
  have hdVcont : ContinuousOn (deriv V) (Set.Icc (0 : ℝ) 1) := by
    simpa [V] using deriv_v_continuousOn_Icc hsol ht0 htT
  have hlog : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |deriv V x| ≤ Real.sqrt p.μ * V x := by
    simpa [V] using elliptic_log_gradient_bound hsol ht0 htT
  have hnumcont : ContinuousOn (fun x => |deriv V x| ^ (2 * q))
      (Set.Icc (0 : ℝ) 1) :=
    hdVcont.abs.rpow_const (fun _ _ => Or.inr (by linarith))
  have hbasecont : ContinuousOn (fun x => 1 + V x) (Set.Icc (0 : ℝ) 1) :=
    continuousOn_const.add hVcont
  have hdencont : ContinuousOn
      (fun x => (1 + V x) ^ ((1 + beta) * q)) (Set.Icc (0 : ℝ) 1) :=
    hbasecont.rpow_const (fun x hx => Or.inl
      (ne_of_gt (show 0 < 1 + V x by linarith [hVpos x hx])))
  have hint : IntervalIntegrable
      (fun x => |deriv V x| ^ (2 * q) /
        (1 + V x) ^ ((1 + beta) * q)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le zero_le_one]
    exact hnumcont.div hdencont (fun x hx => ne_of_gt
      (Real.rpow_pos_of_pos (by have := hVpos x hx; linarith) _))
  have hVqint : IntervalIntegrable (fun x => V x ^ q) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le zero_le_one]
    exact hVcont.rpow_const (fun x hx => Or.inl (ne_of_gt (hVpos x hx)))
  have hraw :
      (∫ x in (0 : ℝ)..1,
        |deriv V x| ^ (2 * q) / (1 + V x) ^ ((1 + beta) * q)) ≤
        (Theta_beta beta) ^ q *
          (p.μ ^ q * (∫ x in (0 : ℝ)..1, V x ^ q)) := by
    calc
      _ ≤ ∫ x in (0 : ℝ)..1,
          (Theta_beta beta) ^ q * (p.μ ^ q * V x ^ q) :=
        intervalIntegral.integral_mono_on (by norm_num) hint
          (by simpa [mul_assoc] using
            hVqint.const_mul ((Theta_beta beta) ^ q * p.μ ^ q))
          (fun x hx => by
            simpa [mul_assoc] using
              Chemotaxis.Paper2.elliptic_denominator_weight_pointwise
                p.hμ hbeta hq (hVpos x hx) (hlog x hx))
      _ = _ := by
        rw [show (fun x => (Theta_beta beta) ^ q * (p.μ ^ q * V x ^ q)) =
            fun x => ((Theta_beta beta) ^ q * p.μ ^ q) * V x ^ q by
              funext x; ring,
          intervalIntegral.integral_const_mul]
        ring
  have hpower := elliptic_power_estimate_of_young
    hsol ht0 htT hq hY
  calc
    _ ≤ (Theta_beta beta) ^ q *
        (p.μ ^ q * (∫ x in (0 : ℝ)..1, V x ^ q)) := hraw
    _ ≤ (Theta_beta beta) ^ q *
        (p.μ ^ q * ((2 * C0 / p.μ) *
          (∫ x in (0 : ℝ)..1, U x ^ (p.γ * q)))) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (by simpa [V, U] using hpower)
          (Real.rpow_nonneg p.hμ.le q))
        (Real.rpow_nonneg (Theta_beta_pos_of_nonneg hbeta).le q)
    _ = (Theta_beta beta) ^ q * Mstar *
        (∫ x in (0 : ℝ)..1, U x ^ (p.γ * q)) := by
      dsimp [Mstar, intervalDomainWeightedGradientConstant, C0]
      ring
end Chemotaxis.Paper2.IntervalDomainM
end
end

section
open MeasureTheory Set Filter Topology
open scoped Topology Interval
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalDomainExistence.IntervalAgmonInterpolation
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainTheorem13StrongLogisticConstruction
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.Paper2.IntervalDomainEnergyStep
/-- Scalar Young with the second factor retained as its conjugate power. -/
theorem rpow_mul_young_absorb
    {r s eps U W : ℝ} (hr : 0 < r) (hrs : r < s)
    (heps : 0 < eps) (hU : 0 ≤ U) (hW : 0 ≤ W) :
    let q := s / (s - r)
    let d := (eps * (s / r)) ^ (r / s)
    U ^ r * W ≤ eps * U ^ s + (1 / (d ^ q * q)) * W ^ q := by
  dsimp only
  let q : ℝ := s / (s - r)
  let d : ℝ := (eps * (s / r)) ^ (r / s)
  have hs : 0 < s := lt_trans hr hrs
  have hsr : 0 < s - r := sub_pos.mpr hrs
  have hq : 1 < q := by
    dsimp [q]
    rw [one_lt_div hsr]
    linarith
  have hq0 : 0 < q := lt_trans zero_lt_one hq
  have hsrdiv : 0 < s / r := div_pos hs hr
  have hd : 0 < d := by
    dsimp [d]
    exact Real.rpow_pos_of_pos (mul_pos heps hsrdiv) _
  have hy := scalar_rpow_young_absorb hr hrs hW heps hU
  have hquot :
      ((W / d) ^ q) / q = (1 / (d ^ q * q)) * W ^ q := by
    rw [Real.div_rpow hW hd.le]
    field_simp [ne_of_gt (Real.rpow_pos_of_pos hd q), ne_of_gt hq0]
  change W * U ^ r ≤ eps * U ^ s + ((W / d) ^ q) / q at hy
  rw [hquot] at hy
  calc
    U ^ r * W = W * U ^ r := by ring
    _ ≤ eps * U ^ s + (1 / (d ^ q * q)) * W ^ q := hy
    _ = eps * U ^ s +
        (1 / (((eps * (s / r)) ^ (r / s)) ^ (s / (s - r)) *
          (s / (s - r)))) * W ^ (s / (s - r)) := by
      dsimp [q, d]
/-- Algebra identifying the conjugate power of the weighted gradient
factor with the exact integrand in Proposition 2.2. -/
theorem weighted_gradient_factor_rpow
    {q beta Vx V : ℝ} (hq : 0 ≤ q) (hV : 0 ≤ V) :
    (|Vx| ^ 2 / (1 + V) ^ (1 + beta)) ^ q =
      |Vx| ^ (2 * q) / (1 + V) ^ ((1 + beta) * q) := by
  have _ := hq
  have hbase : 0 ≤ 1 + V := by linarith
  rw [Real.div_rpow (sq_nonneg _) (Real.rpow_nonneg hbase _),
    ← Real.rpow_mul hbase]
  have habs : 0 ≤ |Vx| := abs_nonneg _
  rw [show |Vx| ^ (2 : ℕ) = |Vx| ^ (2 : ℝ) by
      simp,
    ← Real.rpow_mul habs]
end Chemotaxis.Paper2.IntervalDomainTheorem13StrongLogisticConstruction
end
end

open MeasureTheory Set Filter Topology
open scoped Topology Interval
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalDomainExistence.IntervalAgmonInterpolation
open Chemotaxis
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainTheorem13StrongLogisticConstruction
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.Paper2.IntervalDomainEnergyStep

theorem solution
    {p : CM2Params} {T r s beta eps : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (hbeta : 0 ≤ beta) (hr : 0 < r) (hrs : r < s)
    (hgamma : p.γ * (s / (s - r)) < s) (heps : 0 < eps) :
    0 ≤ weightedGradientMomentAbsorbConstant p r s beta eps ∧
      ∀ t, 0 < t → t < T →
      (∫ x in (0 : ℝ)..1,
        intervalDomainLift (u t) x ^ r *
          (|deriv (intervalDomainLift (v t)) x| ^ 2 /
            (1 + intervalDomainLift (v t) x) ^ (1 + beta))) ≤
        eps * (∫ x in (0 : ℝ)..1,
          intervalDomainLift (u t) x ^ s) +
            weightedGradientMomentAbsorbConstant p r s beta eps := by
  let q : ℝ := s / (s - r)
  let eps1 : ℝ := eps / 2
  let d : ℝ := (eps1 * (s / r)) ^ (r / s)
  let A : ℝ := 1 / (d ^ q * q)
  have hs : 0 < s := lt_trans hr hrs
  have hsr : 0 < s - r := sub_pos.mpr hrs
  have hq : 1 < q := by
    dsimp [q]
    rw [one_lt_div hsr]
    linarith
  have hq0 : 0 < q := lt_trans zero_lt_one hq
  have heps1 : 0 < eps1 := div_pos heps (by norm_num)
  have hsrdiv : 0 < s / r := div_pos hs hr
  have hd : 0 < d := by
    dsimp [d]
    exact Real.rpow_pos_of_pos (mul_pos heps1 hsrdiv) _
  have hA : 0 ≤ A := by
    dsimp [A]
    positivity
  have hweighted := weighted_one_add_v_gradient_estimate hsol hq hbeta
  let Mstar : ℝ := intervalDomainWeightedGradientConstant p q
  have hMstar : 0 < Mstar := intervalDomainWeightedGradientConstant_pos p hq
  let B : ℝ := A * (Theta_beta beta) ^ q * Mstar
  have htheta : 0 ≤ Theta_beta beta :=
    (Theta_beta_pos_of_nonneg hbeta).le
  have hB : 0 ≤ B := by
    dsimp [B]
    positivity
  have hgamma0 : 0 < p.γ * q := mul_pos p.hγ hq0
  let K : ℝ := ((B / (eps1 * (s / (p.γ * q))) ^
      ((p.γ * q) / s)) ^ (s / (s - p.γ * q))) /
        (s / (s - p.γ * q))
  have hK : 0 ≤ K := by
    dsimp [K]
    have hden1 : 0 ≤ eps1 * (s / (p.γ * q)) := by positivity
    have hden2 : 0 < s / (s - p.γ * q) :=
      div_pos hs (sub_pos.mpr (by simpa [q] using hgamma))
    exact div_nonneg
      (Real.rpow_nonneg (div_nonneg hB (Real.rpow_nonneg hden1 _)) _)
      hden2.le
  have hKfixed : K = weightedGradientMomentAbsorbConstant p r s beta eps := by
    simp only [K, weightedGradientMomentAbsorbConstant, q, eps1, d, A, B, Mstar]
  refine ⟨by simpa [hKfixed] using hK, ?_⟩
  intro t ht0 htT
  let U : ℝ → ℝ := intervalDomainLift (u t)
  let V : ℝ → ℝ := intervalDomainLift (v t)
  let W : ℝ → ℝ := fun x =>
    |deriv V x| ^ 2 / (1 + V x) ^ (1 + beta)
  have ht : t ∈ Ioo (0 : ℝ) T := ⟨ht0, htT⟩
  have hUpos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < U x := by
    simpa [U] using solution_lift_pos_Icc hsol ht
  have hVnonneg : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ V x := by
    simpa [V] using lift_v_nonneg_Icc hsol ht0 htT
  have hWnonneg : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ W x := by
    intro x hx
    dsimp [W]
    exact div_nonneg (sq_nonneg _) (Real.rpow_nonneg (by linarith [hVnonneg x hx]) _)
  have hUcont := solution_lift_continuousOn_Icc hsol ht
  have hVcont : ContinuousOn V (Icc (0 : ℝ) 1) := by
    simpa [V] using (hsol.regularity.2.2.2.2.1 t ht).2.1.continuousOn
  have hdVcont : ContinuousOn (deriv V) (Icc (0 : ℝ) 1) := by
    simpa [V] using deriv_v_continuousOn_Icc hsol ht0 htT
  have hWcont : ContinuousOn W (Icc (0 : ℝ) 1) := by
    dsimp [W]
    exact (hdVcont.abs.pow 2).div
      ((continuousOn_const.add hVcont).rpow_const (fun x hx => Or.inl
        (ne_of_gt (show 0 < 1 + V x by linarith [hVnonneg x hx]))))
      (fun x hx => ne_of_gt
        (Real.rpow_pos_of_pos (by linarith [hVnonneg x hx]) _))
  have hleftInt : IntervalIntegrable (fun x => U x ^ r * W x) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le zero_le_one]
    exact (hUcont.rpow_const (fun x hx => Or.inl
      (ne_of_gt (hUpos x hx)))).mul hWcont
  have hUsInt : IntervalIntegrable (fun x => U x ^ s) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le zero_le_one]
    exact hUcont.rpow_const (fun x hx => Or.inl (ne_of_gt (hUpos x hx)))
  have hWqInt : IntervalIntegrable (fun x => W x ^ q) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le zero_le_one]
    exact hWcont.rpow_const (fun _ _ => Or.inr hq0.le)
  have hfirst :
      (∫ x in (0 : ℝ)..1, U x ^ r * W x) ≤
        eps1 * (∫ x in (0 : ℝ)..1, U x ^ s) +
          A * (∫ x in (0 : ℝ)..1, W x ^ q) := by
    calc
      _ ≤ ∫ x in (0 : ℝ)..1,
          eps1 * U x ^ s + A * W x ^ q :=
        intervalIntegral.integral_mono_on (by norm_num) hleftInt
          ((hUsInt.const_mul eps1).add (hWqInt.const_mul A))
          (fun x hx => by
            simpa [q, d, A, eps1] using rpow_mul_young_absorb
              hr hrs heps1 (hUpos x hx).le (hWnonneg x hx))
      _ = _ := by
        rw [intervalIntegral.integral_add (hUsInt.const_mul eps1)
          (hWqInt.const_mul A), intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul]
  have hWqeq : (∫ x in (0 : ℝ)..1, W x ^ q) =
      ∫ x in (0 : ℝ)..1,
        |deriv V x| ^ (2 * q) /
          (1 + V x) ^ ((1 + beta) * q) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le zero_le_one] at hx
    exact weighted_gradient_factor_rpow hq0.le (hVnonneg x hx)
  have hweighted_t := hweighted t ht0 htT
  rw [← hWqeq] at hweighted_t
  have hsecond0 : A * (∫ x in (0 : ℝ)..1, W x ^ q) ≤
      B * (∫ x in (0 : ℝ)..1, U x ^ (p.γ * q)) := by
    have hmul := mul_le_mul_of_nonneg_left hweighted_t hA
    simpa [B, U, V, mul_assoc] using hmul
  have hUgInt : IntervalIntegrable (fun x => U x ^ (p.γ * q)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le zero_le_one]
    exact hUcont.rpow_const (fun x hx => Or.inl (ne_of_gt (hUpos x hx)))
  have hsecond1 :
      B * (∫ x in (0 : ℝ)..1, U x ^ (p.γ * q)) ≤
        eps1 * (∫ x in (0 : ℝ)..1, U x ^ s) + K := by
    calc
      _ = ∫ x in (0 : ℝ)..1, B * U x ^ (p.γ * q) := by
        rw [intervalIntegral.integral_const_mul]
      _ ≤ ∫ x in (0 : ℝ)..1, eps1 * U x ^ s + K :=
        intervalIntegral.integral_mono_on (by norm_num)
          (hUgInt.const_mul B) ((hUsInt.const_mul eps1).add intervalIntegrable_const)
          (fun x hx => by
            have hy := scalar_rpow_young_absorb hgamma0
              (by simpa [q] using hgamma) hB heps1 (hUpos x hx).le
            simpa [K, q] using hy)
      _ = eps1 * (∫ x in (0 : ℝ)..1, U x ^ s) + K := by
        rw [intervalIntegral.integral_add (hUsInt.const_mul eps1)
          intervalIntegrable_const, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const]
        norm_num [smul_eq_mul]
  rw [← hKfixed]
  dsimp [U, V, W] at hfirst ⊢
  dsimp [eps1] at hfirst hsecond1
  nlinarith
