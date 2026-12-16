-- Prove2me | solution 1 for Chemotaxis.Paper2.intervalDomain_elliptic_log_gradient_bound
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:29:17.848727+00:00
-- url     : https://prove2.me/submissions/145a39e6-f1be-4589-961d-79714d293e82

import Definitions.hex_27.hex_4b.Def_Chemotaxis_PDE_Interval_MoserDxJointContinuity
import Definitions.hex_00.hex_80.Def_Chemotaxis_Paper2_IntervalDomainC2Extraction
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

set_option maxSynthPendingDepth 3

open Chemotaxis.PDE
open Chemotaxis.Paper2
open MeasureTheory Set
open scoped Topology Interval
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalEllipticCharacterization
open Chemotaxis

theorem solution
    {p : CM2Params} {T t : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |deriv (intervalDomainLift (v t)) x| ≤
        Real.sqrt p.μ * intervalDomainLift (v t) x := by
  let V : ℝ → ℝ := intervalDomainLift (v t)
  let U : ℝ → ℝ := intervalDomainLift (u t)
  let k : ℝ := Real.sqrt p.μ
  have ht : t ∈ Set.Ioo (0 : ℝ) T := ⟨ht0, htT⟩
  have hk : 0 < k := by
    simpa [k] using Real.sqrt_pos_of_pos p.hμ
  have hk_sq : k ^ 2 = p.μ := by
    simpa [k] using Real.sq_sqrt p.hμ.le
  have hV2 : ContDiffOn ℝ 2 V (Set.Icc (0 : ℝ) 1) := by
    simpa [V] using (hsol.regularity.2.2.2.2.1 t ht).2.1
  have hV1 : ContDiffOn ℝ 1 V (Set.Icc (0 : ℝ) 1) :=
    hV2.of_le (by norm_num)
  have hdV1 : ContDiffOn ℝ 1 (deriv V) (Set.Icc (0 : ℝ) 1) := by
    simpa [V] using
      (resolverGradReal_contDiffOn_Icc hsol ht).congr
        (fun x hx => solution_lift_v_deriv_eq_resolverGrad_Icc hsol ht hx)
  have hV_nonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ V x := by
    simpa [V] using solution_lift_v_nonneg_Icc hsol ht
  have hU_pos : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < U x := by
    intro x hx
    simpa [U, intervalDomainLift, Set.Ioo_subset_Icc_self hx] using
      (hsol.u_pos_prime (x :=
        (⟨x, Set.Ioo_subset_Icc_self hx⟩ : intervalDomain.Point)) ht0 htT)
  have hVxx : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      deriv (deriv V) x = p.μ * V x - p.ν * (U x) ^ p.γ := by
    intro x hx
    simpa [V, U] using
      intervalDomain_v_xx_eq_reaction_lift hsol ht0 htT hx.1 hx.2
  have hNeu0 : deriv V 0 = 0 := by
    simpa [V] using (hsol.regularity.2.2.2.2.1 t ht).2.2.1
  have hNeu1 : deriv V 1 = 0 := by
    simpa [V] using (hsol.regularity.2.2.2.2.1 t ht).2.2.2
  let F : ℝ → ℝ := fun x => Real.exp (k * x) * (deriv V x - k * V x)
  let G : ℝ → ℝ := fun x => Real.exp (-k * x) * (deriv V x + k * V x)
  have hExpF_cont : Continuous (fun x : ℝ => Real.exp (k * x)) := by
    simpa [Function.comp_def] using
      Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hExpG_cont : Continuous (fun x : ℝ => Real.exp (-k * x)) := by
    simpa [Function.comp_def] using
      Real.continuous_exp.comp ((continuous_const.mul continuous_id).neg)
  have hF_cont : ContinuousOn F (Set.Icc (0 : ℝ) 1) := by
    exact hExpF_cont.continuousOn.mul
      (hdV1.continuousOn.sub (continuousOn_const.mul hV1.continuousOn))
  have hG_cont : ContinuousOn G (Set.Icc (0 : ℝ) 1) := by
    exact hExpG_cont.continuousOn.mul
      (hdV1.continuousOn.add (continuousOn_const.mul hV1.continuousOn))
  have hF_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt F
        (Real.exp (k * x) * (deriv (deriv V) x - k ^ 2 * V x)) x := by
    intro x hx
    have hpair := Chemotaxis.MinPersistenceAtoms.contDiffOn_two_hasDerivAt_pair
      isOpen_Ioo (hV2.mono Set.Ioo_subset_Icc_self) hx
    have hexp : HasDerivAt (fun z : ℝ => Real.exp (k * z))
        (k * Real.exp (k * x)) x := by
      refine ((Real.hasDerivAt_exp (k * x)).comp x
        ((hasDerivAt_id x).const_mul k)).congr_deriv ?_
      simp only [mul_one]
      ring
    refine (hexp.mul (hpair.2.sub (hpair.1.const_mul k))).congr_deriv ?_
    simp only [Pi.sub_apply]
    ring
  have hG_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt G
        (Real.exp (-k * x) * (deriv (deriv V) x - k ^ 2 * V x)) x := by
    intro x hx
    have hpair := Chemotaxis.MinPersistenceAtoms.contDiffOn_two_hasDerivAt_pair
      isOpen_Ioo (hV2.mono Set.Ioo_subset_Icc_self) hx
    have hexp : HasDerivAt (fun z : ℝ => Real.exp (-k * z))
        ((-k) * Real.exp (-k * x)) x := by
      refine ((Real.hasDerivAt_exp (-k * x)).comp x
        ((hasDerivAt_id x).const_mul (-k))).congr_deriv ?_
      simp only [mul_one]
      ring
    refine (hexp.mul (hpair.2.add (hpair.1.const_mul k))).congr_deriv ?_
    simp only [Pi.add_apply]
    ring
  have hF_anti : AntitoneOn F (Set.Icc (0 : ℝ) 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) hF_cont ?_ ?_
    · intro x hx
      rw [interior_Icc] at hx
      exact (hF_deriv x hx).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hF_deriv x hx).deriv, hVxx x hx, hk_sq]
      have hsrc : 0 ≤ p.ν * (U x) ^ p.γ :=
        mul_nonneg p.hν.le (Real.rpow_nonneg (hU_pos x hx).le _)
      calc
        Real.exp (k * x) *
              (p.μ * V x - p.ν * U x ^ p.γ - p.μ * V x) =
            -(Real.exp (k * x) * (p.ν * U x ^ p.γ)) := by ring
        _ ≤ 0 := neg_nonpos.mpr (mul_nonneg (Real.exp_pos _).le hsrc)
  have hG_anti : AntitoneOn G (Set.Icc (0 : ℝ) 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) hG_cont ?_ ?_
    · intro x hx
      rw [interior_Icc] at hx
      exact (hG_deriv x hx).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hG_deriv x hx).deriv, hVxx x hx, hk_sq]
      have hsrc : 0 ≤ p.ν * (U x) ^ p.γ :=
        mul_nonneg p.hν.le (Real.rpow_nonneg (hU_pos x hx).le _)
      calc
        Real.exp (-k * x) *
              (p.μ * V x - p.ν * U x ^ p.γ - p.μ * V x) =
            -(Real.exp (-k * x) * (p.ν * U x ^ p.γ)) := by ring
        _ ≤ 0 := neg_nonpos.mpr (mul_nonneg (Real.exp_pos _).le hsrc)
  intro x hx
  have hFle : F x ≤ F 0 := hF_anti (by norm_num) hx hx.1
  have hF0 : F 0 = -k * V 0 := by simp [F, hNeu0]
  have hdV_upper : deriv V x ≤ k * V x := by
    rw [hF0] at hFle
    have hexp : 0 < Real.exp (k * x) := Real.exp_pos _
    have hV0 := hV_nonneg 0 (by norm_num)
    dsimp [F] at hFle
    nlinarith
  have hGge : G 1 ≤ G x := hG_anti hx (by norm_num) hx.2
  have hG1 : G 1 = Real.exp (-k) * (k * V 1) := by
    simp [G, hNeu1]
  have hdV_lower : -k * V x ≤ deriv V x := by
    rw [hG1] at hGge
    have hexp : 0 < Real.exp (-k * x) := Real.exp_pos _
    have hV1nn := hV_nonneg 1 (by norm_num)
    dsimp [G] at hGge
    have hG1nn : 0 ≤ Real.exp (-k) * (k * V 1) := by positivity
    have hprod : 0 ≤ Real.exp (-k * x) * (deriv V x + k * V x) :=
      hG1nn.trans hGge
    have hsum : 0 ≤ deriv V x + k * V x :=
      (mul_nonneg_iff_of_pos_left hexp).mp hprod
    linarith
  rw [abs_le]
  exact ⟨by linarith, hdV_upper⟩
