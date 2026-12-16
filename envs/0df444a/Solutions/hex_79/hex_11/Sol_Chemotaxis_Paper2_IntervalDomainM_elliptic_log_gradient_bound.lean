-- Prove2me | solution 1 for Chemotaxis.Paper2.IntervalDomainM.elliptic_log_gradient_bound
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:10:32.981774+00:00
-- url     : https://prove2.me/submissions/1247b230-21bd-4a22-8edf-ec8a557a3382

import Definitions.hex_f3.hex_06.Def_Chemotaxis_PDE_Interval_IntervalEllipticCharacterization
import Definitions.hex_a2.hex_ac.Def_Chemotaxis_PDE_Interval_IntervalFullKernelBoundaryRegularity
import Definitions.hex_00.hex_80.Def_Chemotaxis_Paper2_IntervalDomainC2Extraction
import Definitions.hex_c9.hex_82.Def_Chemotaxis_Paper2_IntervalDomainMLpTimeLeibniz
import Definitions.hex_5e.hex_4a.Def_Chemotaxis_Paper2_IntervalDomainMWeightedGradient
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
open MeasureTheory Set Filter Topology
open scoped Topology Interval
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalEllipticCharacterization
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainM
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
end Chemotaxis.Paper2.IntervalDomainM
end
end

open Chemotaxis.Paper2
open MeasureTheory Set Filter Topology
open scoped Topology Interval
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalEllipticCharacterization
open Chemotaxis
open Chemotaxis.Paper2.IntervalDomainM

theorem solution
    {p : CM2Params} {T t : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |deriv (intervalDomainLift (v t)) x| ≤
        Real.sqrt p.μ * intervalDomainLift (v t) x := by
  let V : ℝ → ℝ := intervalDomainLift (v t)
  let U : ℝ → ℝ := intervalDomainLift (u t)
  let k : ℝ := Real.sqrt p.μ
  have ht : t ∈ Set.Ioo (0 : ℝ) T := ⟨ht0, htT⟩
  have hk : 0 < k := by simpa [k] using Real.sqrt_pos_of_pos p.hμ
  have hk2 : k ^ 2 = p.μ := by simpa [k] using Real.sq_sqrt p.hμ.le
  have hV2 : ContDiffOn ℝ 2 V (Set.Icc (0 : ℝ) 1) := by
    simpa [V] using (hsol.regularity.2.2.2.2.1 t ht).2.1
  have hdVcont : ContinuousOn (deriv V) (Set.Icc (0 : ℝ) 1) := by
    simpa [V] using deriv_v_continuousOn_Icc hsol ht0 htT
  have hVnonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ V x := by
    intro x hx
    simpa [V, intervalDomainLift, hx] using
      hsol.v_nonneg (x := (⟨x, hx⟩ : intervalDomain.Point)) ht0 htT
  have hUpos : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < U x := by
    intro x hx
    simpa [U, intervalDomainLift, Set.Ioo_subset_Icc_self hx] using
      u_pos hsol ht0 htT (⟨x, Set.Ioo_subset_Icc_self hx⟩ : intervalDomain.Point)
  have hVxx : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      deriv (deriv V) x = p.μ * V x - p.ν * U x ^ p.γ := by
    intro x hx
    simpa [V, U] using v_xx_eq_reaction_lift hsol ht0 htT hx.1 hx.2
  have hNeu0 : deriv V 0 = 0 := by
    simpa [V] using (hsol.regularity.2.2.2.2.1 t ht).2.2.1
  have hNeu1 : deriv V 1 = 0 := by
    simpa [V] using (hsol.regularity.2.2.2.2.1 t ht).2.2.2
  let F : ℝ → ℝ := fun x => Real.exp (k * x) * (deriv V x - k * V x)
  let G : ℝ → ℝ := fun x => Real.exp (-k * x) * (deriv V x + k * V x)
  have hExpF : Continuous (fun x : ℝ => Real.exp (k*x)) := by
    simpa [Function.comp_def] using
      Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hExpG : Continuous (fun x : ℝ => Real.exp (-k*x)) := by
    simpa [Function.comp_def] using
      Real.continuous_exp.comp ((continuous_const.mul continuous_id).neg)
  have hFcont : ContinuousOn F (Set.Icc (0 : ℝ) 1) :=
    hExpF.continuousOn.mul
      (hdVcont.sub (continuousOn_const.mul hV2.continuousOn))
  have hGcont : ContinuousOn G (Set.Icc (0 : ℝ) 1) :=
    hExpG.continuousOn.mul
      (hdVcont.add (continuousOn_const.mul hV2.continuousOn))
  have hFderiv : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt F (Real.exp (k*x) * (deriv (deriv V) x - k^2*V x)) x := by
    intro x hx
    have hp := Chemotaxis.MinPersistenceAtoms.contDiffOn_two_hasDerivAt_pair
      isOpen_Ioo (hV2.mono Set.Ioo_subset_Icc_self) hx
    have he : HasDerivAt (fun z : ℝ => Real.exp (k*z))
        (k * Real.exp (k*x)) x := by
      refine ((Real.hasDerivAt_exp (k*x)).comp x
        ((hasDerivAt_id x).const_mul k)).congr_deriv ?_
      simp only [mul_one]
      ring
    refine (he.mul (hp.2.sub (hp.1.const_mul k))).congr_deriv ?_
    simp only [Pi.sub_apply]
    ring
  have hGderiv : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt G (Real.exp (-k*x) * (deriv (deriv V) x - k^2*V x)) x := by
    intro x hx
    have hp := Chemotaxis.MinPersistenceAtoms.contDiffOn_two_hasDerivAt_pair
      isOpen_Ioo (hV2.mono Set.Ioo_subset_Icc_self) hx
    have he : HasDerivAt (fun z : ℝ => Real.exp (-k*z))
        ((-k) * Real.exp (-k*x)) x := by
      refine ((Real.hasDerivAt_exp (-k*x)).comp x
        ((hasDerivAt_id x).const_mul (-k))).congr_deriv ?_
      simp only [mul_one]
      ring
    refine (he.mul (hp.2.add (hp.1.const_mul k))).congr_deriv ?_
    simp only [Pi.add_apply]
    ring
  have hFanti : AntitoneOn F (Set.Icc (0 : ℝ) 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) hFcont ?_ ?_
    · intro x hx
      rw [interior_Icc] at hx
      exact (hFderiv x hx).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hFderiv x hx).deriv, hVxx x hx, hk2]
      have hs : 0 ≤ p.ν * U x ^ p.γ :=
        mul_nonneg p.hν.le (Real.rpow_nonneg (hUpos x hx).le _)
      calc
        Real.exp (k*x) * (p.μ * V x - p.ν * U x ^ p.γ - p.μ * V x) =
            -(Real.exp (k*x) * (p.ν * U x ^ p.γ)) := by ring
        _ ≤ 0 := neg_nonpos.mpr (mul_nonneg (Real.exp_pos (k*x)).le hs)
  have hGanti : AntitoneOn G (Set.Icc (0 : ℝ) 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) hGcont ?_ ?_
    · intro x hx
      rw [interior_Icc] at hx
      exact (hGderiv x hx).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hGderiv x hx).deriv, hVxx x hx, hk2]
      have hs : 0 ≤ p.ν * U x ^ p.γ :=
        mul_nonneg p.hν.le (Real.rpow_nonneg (hUpos x hx).le _)
      calc
        Real.exp (-k*x) * (p.μ * V x - p.ν * U x ^ p.γ - p.μ * V x) =
            -(Real.exp (-k*x) * (p.ν * U x ^ p.γ)) := by ring
        _ ≤ 0 := neg_nonpos.mpr (mul_nonneg (Real.exp_pos (-k*x)).le hs)
  intro x hx
  have hFle := hFanti (by norm_num) hx hx.1
  have hupper : deriv V x ≤ k * V x := by
    have hV0 := hVnonneg 0 (by norm_num)
    simp [F, hNeu0] at hFle
    nlinarith [Real.exp_pos (k*x)]
  have hGle := hGanti hx (by norm_num) hx.2
  have hlower : -k * V x ≤ deriv V x := by
    have hV1 := hVnonneg 1 (by norm_num)
    have hnonneg : 0 ≤ Real.exp (-k) * (k * V 1) := by positivity
    have hG1 : G 1 = Real.exp (-k) * (k * V 1) := by simp [G, hNeu1]
    rw [hG1] at hGle
    have hprod : 0 ≤ Real.exp (-k*x) * (deriv V x + k*V x) := by
      simpa [G] using hnonneg.trans hGle
    have := (mul_nonneg_iff_of_pos_left (Real.exp_pos (-k*x))).mp hprod
    linarith
  rw [abs_le]
  exact ⟨by linarith, hupper⟩
