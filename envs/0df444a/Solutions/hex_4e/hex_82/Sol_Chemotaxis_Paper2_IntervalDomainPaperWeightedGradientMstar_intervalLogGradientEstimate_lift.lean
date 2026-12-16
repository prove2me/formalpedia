-- Prove2me | solution 1 for Chemotaxis.Paper2.IntervalDomainPaperWeightedGradientMstar.intervalLogGradientEstimate_lift
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:10:56.00164+00:00
-- url     : https://prove2.me/submissions/3cbf71cd-d721-499c-8eeb-70b403233df7

import Definitions.hex_f3.hex_06.Def_Chemotaxis_PDE_Interval_IntervalEllipticCharacterization
import Definitions.hex_a2.hex_ac.Def_Chemotaxis_PDE_Interval_IntervalFullKernelBoundaryRegularity
import Definitions.hex_00.hex_80.Def_Chemotaxis_Paper2_IntervalDomainC2Extraction
import Definitions.hex_c9.hex_82.Def_Chemotaxis_Paper2_IntervalDomainMLpTimeLeibniz
import Definitions.hex_a3.hex_bf.Def_Chemotaxis_Paper2_IntervalDomainMMass
import Definitions.hex_5e.hex_4a.Def_Chemotaxis_Paper2_IntervalDomainMWeightedGradient
import Definitions.hex_9a.hex_e5.Def_Chemotaxis_Paper2_IntervalDomainPaperWeightedGradientMstar
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Abs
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
import Mathlib.Analysis.InnerProductSpace.NormPow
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
import Mathlib.Topology.Algebra.Order.LiminfLimsup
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
open MeasureTheory
open scoped Topology
namespace Chemotaxis.Paper2
open Chemotaxis.IntervalDomain
open Chemotaxis.PDE Chemotaxis.IntervalEllipticCharacterization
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
end Chemotaxis.Paper2.IntervalDomainM
end
end

section
open MeasureTheory Set Filter Topology
open scoped Topology Interval
open Chemotaxis.IntervalDomain
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainPaperWeightedGradientMstar
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainM
/-- Explicit source Young inequality, with no choice-valued constant. -/
lemma paperEllipticSourceYoungConstant_bound
    (p : CM2Params) {q : ℝ} (hq : 1 < q) :
    ∀ A B : ℝ, 0 ≤ A → 0 ≤ B →
      p.ν * A * B ^ (q - 1) ≤
        p.μ / 2 * B ^ q + paperEllipticSourceYoungConstant p q * A ^ q := by
  intro A B hA hB
  let pH : ℝ := q / (q - 1)
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hqm1 : 0 < q - 1 := sub_pos.mpr hq
  have hpH : 1 < pH := by
    dsimp [pH]
    rw [one_lt_div hqm1]
    linarith
  have hpH0 : 0 < pH := zero_lt_one.trans hpH
  have hpHne : pH ≠ 0 := hpH0.ne'
  have hconj : pH.HolderConjugate q := by
    rw [Real.holderConjugate_iff]
    refine ⟨hpH, ?_⟩
    dsimp [pH]
    field_simp [hq0.ne', hqm1.ne']
    ring
  let scale : ℝ := ((p.μ / 2) * pH) ^ (1 / pH)
  have hscale : 0 < scale := by
    dsimp [scale]
    exact Real.rpow_pos_of_pos
      (mul_pos (div_pos p.hμ (by norm_num)) hpH0) _
  have hleft : 0 ≤ scale * B ^ (q - 1) :=
    mul_nonneg hscale.le (Real.rpow_nonneg hB _)
  have hright : 0 ≤ p.ν * A / scale :=
    div_nonneg (mul_nonneg p.hν.le hA) hscale.le
  have hY := Real.young_inequality_of_nonneg
    (a := scale * B ^ (q - 1)) (b := p.ν * A / scale)
    hleft hright hconj
  have hprod :
      (scale * B ^ (q - 1)) * (p.ν * A / scale) =
        p.ν * A * B ^ (q - 1) := by
    field_simp [hscale.ne']
  have hscalePow : scale ^ pH = (p.μ / 2) * pH := by
    dsimp [scale]
    rw [← Real.rpow_mul (mul_pos (div_pos p.hμ (by norm_num)) hpH0).le]
    have hone : (1 / pH) * pH = 1 := by field_simp [hpHne]
    rw [hone, Real.rpow_one]
  have hBpow : (B ^ (q - 1)) ^ pH = B ^ q := by
    rw [← Real.rpow_mul hB]
    dsimp [pH]
    have he : (q - 1) * (q / (q - 1)) = q := by
      field_simp [hqm1.ne']
    rw [he]
  have hterm1 :
      (scale * B ^ (q - 1)) ^ pH / pH = p.μ / 2 * B ^ q := by
    rw [Real.mul_rpow hscale.le (Real.rpow_nonneg hB _), hscalePow, hBpow]
    field_simp [hpHne]
  have hterm2 :
      (p.ν * A / scale) ^ q / q =
        paperEllipticSourceYoungConstant p q * A ^ q := by
    have hbase : p.ν * A / scale = (p.ν / scale) * A := by ring
    rw [hbase, Real.mul_rpow (div_nonneg p.hν.le hscale.le) hA]
    dsimp [paperEllipticSourceYoungConstant, pH, scale]
    ring
  calc
    p.ν * A * B ^ (q - 1) =
        (scale * B ^ (q - 1)) * (p.ν * A / scale) := hprod.symm
    _ ≤ (scale * B ^ (q - 1)) ^ pH / pH +
        (p.ν * A / scale) ^ q / q := hY
    _ = p.μ / 2 * B ^ q +
        paperEllipticSourceYoungConstant p q * A ^ q := by
      rw [hterm1, hterm2]
end Chemotaxis.Paper2.IntervalDomainPaperWeightedGradientMstar
end
end

open MeasureTheory Set Filter Topology
open scoped Topology Interval
open Chemotaxis.IntervalDomain
open Chemotaxis
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainPaperWeightedGradientMstar
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainM

theorem solution
    {p : CM2Params} {T q beta : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (hq : 1 < q) (hbeta : 0 ≤ beta) :
    ∀ t, 0 < t → t < T →
      (∫ x in (0 : ℝ)..1,
          |deriv (intervalDomainLift (v t)) x| ^ (2 * q) /
            intervalDomainLift (v t) x ^ q) ≤
        intervalLogGradientMstar p q *
          (∫ x in (0 : ℝ)..1,
            intervalDomainLift (u t) x ^ (p.γ * q)) ∧
      (∫ x in (0 : ℝ)..1,
          |deriv (intervalDomainLift (v t)) x| ^ (2 * q) /
            (1 + intervalDomainLift (v t) x) ^ ((1 + beta) * q)) ≤
        (Theta_beta beta) ^ q * intervalLogGradientMstar p q *
          (∫ x in (0 : ℝ)..1,
            intervalDomainLift (u t) x ^ (p.γ * q)) := by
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
  have hVqcont : ContinuousOn (fun x => V x ^ q) (Set.Icc (0 : ℝ) 1) :=
    hVcont.rpow_const (fun x hx => Or.inl (ne_of_gt (hVpos x hx)))
  have hVqint : IntervalIntegrable (fun x => V x ^ q) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    simpa [Set.uIcc_of_le zero_le_one] using hVqcont
  have hnumcont : ContinuousOn (fun x => |deriv V x| ^ (2 * q))
      (Set.Icc (0 : ℝ) 1) :=
    hdVcont.abs.rpow_const (fun _ _ => Or.inr (by linarith))
  have hfirstCont : ContinuousOn
      (fun x => |deriv V x| ^ (2 * q) / V x ^ q) (Set.Icc (0 : ℝ) 1) :=
    hnumcont.div hVqcont
      (fun x hx => ne_of_gt (Real.rpow_pos_of_pos (hVpos x hx) q))
  have hfirstInt : IntervalIntegrable
      (fun x => |deriv V x| ^ (2 * q) / V x ^ q) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    simpa [Set.uIcc_of_le zero_le_one] using hfirstCont
  have hfirstRaw :
      (∫ x in (0 : ℝ)..1, |deriv V x| ^ (2 * q) / V x ^ q) ≤
        p.μ ^ q * (∫ x in (0 : ℝ)..1, V x ^ q) := by
    calc
      _ ≤ ∫ x in (0 : ℝ)..1, p.μ ^ q * V x ^ q :=
        intervalIntegral.integral_mono_on (by norm_num) hfirstInt
          (hVqint.const_mul (p.μ ^ q))
          (fun x hx => elliptic_log_weight_pointwise
            p.hμ hq (hVpos x hx) (hlog x hx))
      _ = p.μ ^ q * (∫ x in (0 : ℝ)..1, V x ^ q) := by
        rw [intervalIntegral.integral_const_mul]
  have hpower := elliptic_power_estimate_of_young hsol ht0 htT hq
    (paperEllipticSourceYoungConstant_bound p hq)
  have hLogBound :
      (∫ x in (0 : ℝ)..1, |deriv V x| ^ (2 * q) / V x ^ q) ≤
        intervalLogGradientMstar p q *
          (∫ x in (0 : ℝ)..1, U x ^ (p.γ * q)) := by
    calc
      _ ≤ p.μ ^ q * (∫ x in (0 : ℝ)..1, V x ^ q) := hfirstRaw
      _ ≤ p.μ ^ q *
          ((2 * paperEllipticSourceYoungConstant p q / p.μ) *
            (∫ x in (0 : ℝ)..1, U x ^ (p.γ * q))) :=
        mul_le_mul_of_nonneg_left (by simpa [V, U] using hpower)
          (Real.rpow_nonneg p.hμ.le q)
      _ = intervalLogGradientMstar p q *
          (∫ x in (0 : ℝ)..1, U x ^ (p.γ * q)) := by
        unfold intervalLogGradientMstar
        ring
  have hbaseCont : ContinuousOn (fun x => 1 + V x) (Set.Icc (0 : ℝ) 1) :=
    continuousOn_const.add hVcont
  have hdenCont : ContinuousOn
      (fun x => (1 + V x) ^ ((1 + beta) * q)) (Set.Icc (0 : ℝ) 1) :=
    hbaseCont.rpow_const (fun x hx => Or.inl (by
      have := hVpos x hx
      positivity))
  have hsecondCont : ContinuousOn
      (fun x => |deriv V x| ^ (2 * q) /
        (1 + V x) ^ ((1 + beta) * q)) (Set.Icc (0 : ℝ) 1) :=
    hnumcont.div hdenCont (fun x hx => ne_of_gt
      (Real.rpow_pos_of_pos (by have := hVpos x hx; linarith) _))
  have hsecondInt : IntervalIntegrable
      (fun x => |deriv V x| ^ (2 * q) /
        (1 + V x) ^ ((1 + beta) * q)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    simpa [Set.uIcc_of_le zero_le_one] using hsecondCont
  have htheta0 : 0 ≤ Theta_beta beta ^ q :=
    Real.rpow_nonneg (Theta_beta_pos_of_nonneg hbeta).le _
  have hsecondRaw :
      (∫ x in (0 : ℝ)..1,
          |deriv V x| ^ (2 * q) / (1 + V x) ^ ((1 + beta) * q)) ≤
        (Theta_beta beta) ^ q *
          (p.μ ^ q * (∫ x in (0 : ℝ)..1, V x ^ q)) := by
    calc
      _ ≤ ∫ x in (0 : ℝ)..1,
          (Theta_beta beta) ^ q * (p.μ ^ q * V x ^ q) :=
        intervalIntegral.integral_mono_on (by norm_num) hsecondInt
          (by simpa [mul_assoc] using
            hVqint.const_mul ((Theta_beta beta) ^ q * p.μ ^ q))
          (fun x hx => by
            simpa [mul_assoc] using elliptic_denominator_weight_pointwise
              p.hμ hbeta hq (hVpos x hx) (hlog x hx))
      _ = (Theta_beta beta) ^ q *
          (p.μ ^ q * (∫ x in (0 : ℝ)..1, V x ^ q)) := by
        rw [show (fun x => (Theta_beta beta) ^ q * (p.μ ^ q * V x ^ q)) =
            fun x => ((Theta_beta beta) ^ q * p.μ ^ q) * V x ^ q by
              funext x; ring,
          intervalIntegral.integral_const_mul]
        ring
  have hShiftBound :
      (∫ x in (0 : ℝ)..1,
          |deriv V x| ^ (2 * q) / (1 + V x) ^ ((1 + beta) * q)) ≤
        (Theta_beta beta) ^ q * intervalLogGradientMstar p q *
          (∫ x in (0 : ℝ)..1, U x ^ (p.γ * q)) := by
    calc
      _ ≤ (Theta_beta beta) ^ q *
          (p.μ ^ q * (∫ x in (0 : ℝ)..1, V x ^ q)) := hsecondRaw
      _ ≤ (Theta_beta beta) ^ q *
          (p.μ ^ q *
            ((2 * paperEllipticSourceYoungConstant p q / p.μ) *
              (∫ x in (0 : ℝ)..1, U x ^ (p.γ * q)))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (by simpa [V, U] using hpower)
            (Real.rpow_nonneg p.hμ.le q)) htheta0
      _ = (Theta_beta beta) ^ q * intervalLogGradientMstar p q *
          (∫ x in (0 : ℝ)..1, U x ^ (p.γ * q)) := by
        unfold intervalLogGradientMstar
        ring
  exact ⟨by simpa [V, U] using hLogBound,
    by simpa [V, U] using hShiftBound⟩
