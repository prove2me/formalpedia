-- Prove2me | solution 1 for Chemotaxis.Paper3.exists_fullNonlinearRemainderFluxExpansionData_of_strong_slice_with_constants
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:13:00.938665+00:00
-- url     : https://prove2.me/submissions/bfa214eb-044d-45b9-9304-2996a1bd3529

import Definitions.hex_ca.hex_be.Def_Chemotaxis_PDE_Interval_IntervalChemFluxLipschitz
import Definitions.hex_aa.hex_ca.Def_Chemotaxis_Paper3_IntervalDomainFluxExpansionNonlinearSnapshot
import Definitions.hex_3f.hex_38.Def_Chemotaxis_Paper3_IntervalDomainFullNonlinearFluxExpansion
import Definitions.hex_b4.hex_a3.Def_Chemotaxis_Paper3_IntervalDomainLogisticRemainderCoeffs
import Definitions.hex_8c.hex_32.Def_Chemotaxis_Paper3_IntervalDomainPhysicalFluxDerivativeExpansion
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Dist
import Mathlib.Logic.Equiv.Nat
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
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
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.UniformApproximation

set_option maxSynthPendingDepth 3

section
namespace Chemotaxis.Paper3
open Real
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
 theorem abs_seven_sum_le
    (a b c d e f g : ℝ) :
    |a + b + c + d + e + f + g| ≤
      |a| + |b| + |c| + |d| + |e| + |f| + |g| := by
  calc
    |a + b + c + d + e + f + g| ≤ |a + b + c + d + e + f| + |g| :=
      abs_add_le _ _
    _ ≤ (|a + b + c + d + e| + |f|) + |g| := by
      gcongr
      exact abs_add_le _ _
    _ ≤ ((|a + b + c + d| + |e|) + |f|) + |g| := by
      gcongr
      exact abs_add_le _ _
    _ ≤ (((|a + b + c| + |d|) + |e|) + |f|) + |g| := by
      gcongr
      exact abs_add_le _ _
    _ ≤ ((((|a + b| + |c|) + |d|) + |e|) + |f|) + |g| := by
      gcongr
      exact abs_add_le _ _
    _ ≤ |a| + |b| + |c| + |d| + |e| + |f| + |g| := by
      have hab := abs_add_le a b
      linarith
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Route-(a) pointwise majorant.  Only the bounded factors are absorbed into
the quadratic constant; `z1xx`, `z2xx`, and `zxx` are left as `L²` factors. -/
theorem paper3EliminatedFluxRemainderDerivativeValue_fluxExpansion
    (H : EliminatedFluxDerivativeExpansionBounds)
    {uStar qStar w wx z1x z1xx z2x z2xx qDiff qx zx zxx : ℝ}
    (hw : |w| ≤ H.M) (hwx : |wx| ≤ H.M)
    (hu : |uStar + w| ≤ H.U)
    (hz1x : |z1x| ≤ H.Cz1x * H.L)
    (hz2x : |z2x| ≤ H.Cz2x * H.M * H.L)
    (hqDiff : |qDiff| ≤ H.Cq * H.L)
    (hqx : |qx| ≤ H.Cqx * H.L)
    (hzx : |zx| ≤ H.Czx * H.L) :
    |paper3EliminatedFluxRemainderDerivativeValue
        uStar qStar w wx z1x z1xx z2x z2xx qDiff qx zx zxx| ≤
      eliminatedFluxDerivativeExpansionConstant H qStar * H.M * H.L +
        |qStar| * H.M * |z1xx| +
        H.U * |qStar| * |z2xx| +
        H.U * H.Cq * H.L * |zxx| := by
  have hM0 := H.M_nonneg
  have hL0 := H.L_nonneg
  have hU0 := H.U_nonneg
  have hz1c0 := H.Cz1x_nonneg
  have hz2c0 := H.Cz2x_nonneg
  have hq0 := H.Cq_nonneg
  have hqx0 := H.Cqx_nonneg
  have hzx0 := H.Czx_nonneg
  have hL1 : H.L ≤ 1 := H.L_le_M.trans H.M_le_one
  have hMM : H.M * H.M ≤ H.M := by
    calc
      H.M * H.M ≤ H.M * 1 :=
        mul_le_mul_of_nonneg_left H.M_le_one H.M_nonneg
      _ = H.M := mul_one _
  have hLL : H.L * H.L ≤ H.M * H.L :=
    mul_le_mul_of_nonneg_right H.L_le_M H.L_nonneg
  have hMLL : H.M * H.L * H.L ≤ H.M * H.L := by
    nlinarith [mul_nonneg H.M_nonneg H.L_nonneg]
  have h1 : |wx * qStar * z1x| ≤
      (|qStar| * H.Cz1x) * H.M * H.L := by
    rw [abs_mul, abs_mul]
    calc
      _ ≤ H.M * |qStar| * (H.Cz1x * H.L) := by gcongr
      _ = _ := by ring
  have h2 : |w * qStar * z1xx| ≤ |qStar| * H.M * |z1xx| := by
    rw [abs_mul, abs_mul]
    calc
      _ ≤ H.M * |qStar| * |z1xx| := by gcongr
      _ = _ := by ring
  have h3 : |wx * qStar * z2x| ≤
      (|qStar| * H.Cz2x) * H.M * H.L := by
    rw [abs_mul, abs_mul]
    calc
      _ ≤ H.M * |qStar| * (H.Cz2x * H.M * H.L) := by gcongr
      _ = (|qStar| * H.Cz2x) * (H.M * H.M) * H.L := by ring
      _ ≤ (|qStar| * H.Cz2x) * H.M * H.L := by
        gcongr
  have h4 : |(uStar + w) * qStar * z2xx| ≤
      H.U * |qStar| * |z2xx| := by
    rw [abs_mul, abs_mul]
    gcongr
  have h5 : |wx * qDiff * zx| ≤
      (H.Cq * H.Czx) * H.M * H.L := by
    rw [abs_mul, abs_mul]
    calc
      _ ≤ H.M * (H.Cq * H.L) * (H.Czx * H.L) := by gcongr
      _ = (H.Cq * H.Czx) * (H.M * H.L * H.L) := by ring
      _ ≤ (H.Cq * H.Czx) * (H.M * H.L) :=
        mul_le_mul_of_nonneg_left hMLL
          (mul_nonneg H.Cq_nonneg H.Czx_nonneg)
      _ = _ := by ring
  have h6 : |(uStar + w) * qx * zx| ≤
      (H.U * H.Cqx * H.Czx) * H.M * H.L := by
    rw [abs_mul, abs_mul]
    calc
      _ ≤ H.U * (H.Cqx * H.L) * (H.Czx * H.L) := by gcongr
      _ = (H.U * H.Cqx * H.Czx) * (H.L * H.L) := by ring
      _ ≤ (H.U * H.Cqx * H.Czx) * (H.M * H.L) :=
        mul_le_mul_of_nonneg_left hLL
          (mul_nonneg (mul_nonneg H.U_nonneg H.Cqx_nonneg) H.Czx_nonneg)
      _ = _ := by ring
  have h7 : |(uStar + w) * qDiff * zxx| ≤
      H.U * H.Cq * H.L * |zxx| := by
    rw [abs_mul, abs_mul]
    calc
      _ ≤ H.U * (H.Cq * H.L) * |zxx| := by gcongr
      _ = _ := by ring
  unfold paper3EliminatedFluxRemainderDerivativeValue
  have hsum := abs_seven_sum_le
    (wx * qStar * z1x) (w * qStar * z1xx)
    (wx * qStar * z2x) ((uStar + w) * qStar * z2xx)
    (wx * qDiff * zx) ((uStar + w) * qx * zx)
    ((uStar + w) * qDiff * zxx)
  unfold eliminatedFluxDerivativeExpansionConstant
  linarith
end
end Chemotaxis.Paper3
end

section
open Chemotaxis.Paper2
namespace Chemotaxis.Paper3
open Real
open Chemotaxis.PDE
open Chemotaxis.PDE.SectorialOperator
open Chemotaxis.HeatKernelGradientEstimates
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
lemma paper3ResolvedSourceValue_series_summable
    (p : CM2Params) {a : ℕ → ℝ}
    (ha : Summable fun k => (a k) ^ 2) (x : ℝ) :
    Summable fun k : ℕ =>
      a k * intervalNeumannResolverWeight p k *
        unitIntervalCosineMode k x := by
  let m : ℕ → ℝ := fun k =>
    intervalNeumannResolverWeight p k * unitIntervalCosineMode k x
  have hm : Summable fun k => (m k) ^ 2 := by
    refine Summable.of_nonneg_of_le (fun k => sq_nonneg _) ?_
      (intervalNeumannResolverWeight_sq_summable p)
    intro k
    have hcos : (unitIntervalCosineMode k x) ^ 2 ≤ 1 := by
      rw [sq_le_one_iff_abs_le_one]
      exact Real.abs_cos_le_one _
    dsimp [m]
    rw [mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _) hcos
  have hprod : Summable fun k : ℕ => a k * m k := by
    apply Summable.of_norm
    refine Summable.of_nonneg_of_le (fun k => norm_nonneg _) ?_
      ((ha.add hm).mul_left (1 / 2))
    intro k
    rw [Real.norm_eq_abs, abs_mul]
    nlinarith [sq_abs (a k), sq_abs (m k),
      sq_nonneg (|a k| - |m k|)]
  convert hprod using 1
  funext k
  dsimp [m]
  ring
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
theorem paper3ResolvedSourceValue_add
    (p : CM2Params) {a b : ℕ → ℝ}
    (ha : Summable fun k => (a k) ^ 2)
    (hb : Summable fun k => (b k) ^ 2) (x : ℝ) :
    paper3ResolvedSourceValue p (fun k => a k + b k) x =
      paper3ResolvedSourceValue p a x + paper3ResolvedSourceValue p b x := by
  unfold paper3ResolvedSourceValue
  rw [← (paper3ResolvedSourceValue_series_summable p ha x).tsum_add
    (paper3ResolvedSourceValue_series_summable p hb x)]
  refine tsum_congr (fun k => ?_)
  ring
end
end Chemotaxis.Paper3
end

section
namespace Chemotaxis.Paper3
open Real
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
theorem paper3SensitivityDerivativeValue_abs_le
    {beta v vx : ℝ} (hbeta : 0 ≤ beta) (hv : 0 ≤ v) :
    |paper3SensitivityDerivativeValue beta v vx| ≤ beta * |vx| := by
  have hbase : (1 : ℝ) ≤ 1 + v := by linarith
  have hexp : -beta - 1 ≤ 0 := by linarith
  have hpowle : (1 + v) ^ (-beta - 1) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hbase hexp
  have hpow0 : 0 ≤ (1 + v) ^ (-beta - 1) :=
    Real.rpow_nonneg (by linarith) _
  unfold paper3SensitivityDerivativeValue
  rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg hbeta, abs_of_nonneg hpow0]
  have hbetaPow : beta * (1 + v) ^ (-beta - 1) ≤ beta := by
    simpa using mul_le_mul_of_nonneg_left hpowle hbeta
  exact mul_le_mul_of_nonneg_right hbetaPow (abs_nonneg _)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
theorem paper3SensitivityFactor_sub_abs_le
    {beta v₁ v₂ : ℝ} (hbeta : 0 ≤ beta)
    (hv₁ : 0 ≤ v₁) (hv₂ : 0 ≤ v₂) :
    |paper3SensitivityFactor beta v₁ - paper3SensitivityFactor beta v₂| ≤
      beta * |v₁ - v₂| := by
  simpa [paper3SensitivityFactor] using
    Chemotaxis.IntervalChemFluxLipschitz.oneAddRpow_neg_lipschitz
      hbeta hv₁ hv₂
end
end Chemotaxis.Paper3
end

section
open Chemotaxis.Paper2
namespace Chemotaxis.Paper3
open MeasureTheory Real
open Chemotaxis.PDE
open Chemotaxis.PDE.ResolventEstimate
open Chemotaxis.IntervalDomain
open Chemotaxis.HeatKernelGradientEstimates
open Chemotaxis.IntervalResolverGradientTransfer
open Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.IntervalResolverWeakBounds
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Exact value-series decomposition of the elliptic signal perturbation. -/
theorem paper3IntervalResolver_value_sub_eq_signalComponents
    (p : CM2Params) (uStar : ℝ)
    (u : intervalDomainPoint → ℝ)
    (hlin : IntervalIntegrable
      (paper3IntervalEllipticLinearProfile p uStar u) volume 0 1)
    (hrem : IntervalIntegrable
      (paper3IntervalEllipticRemainderProfile p uStar u) volume 0 1)
    (hsource_u : Summable fun k : ℕ =>
      ((intervalNeumannResolverSourceCoeff p u k).re) ^ 2)
    (hsource_star : Summable fun k : ℕ =>
      ((intervalNeumannResolverSourceCoeff p (fun _ => uStar) k).re) ^ 2)
    (hsource_lin : Summable fun k : ℕ =>
      (paper3LinearEllipticSourceCoeffReal p uStar u k) ^ 2)
    (hsource_rem : Summable fun k : ℕ =>
      (paper3QuadraticEllipticSourceCoeffReal p uStar u k) ^ 2)
    (x : intervalDomainPoint) :
    intervalNeumannResolverR p u x -
        intervalNeumannResolverR p (fun _ => uStar) x =
      paper3LinearSignalValue p uStar u x.1 +
        paper3QuadraticSignalValue p uStar u x.1 := by
  rw [resolverR_apply_eq, resolverR_apply_eq]
  have hsub :=
    (resolver_cosineSeries_summable_of_sourceL2 p hsource_u x.1).tsum_sub
      (resolver_cosineSeries_summable_of_sourceL2 p hsource_star x.1)
  simp only [unitIntervalCosineMode] at hsub
  rw [← hsub]
  simp only [paper3LinearSignalValue, paper3QuadraticSignalValue]
  rw [← paper3ResolvedSourceValue_add p hsource_lin hsource_rem x.1]
  unfold paper3ResolvedSourceValue
  refine tsum_congr (fun k => ?_)
  have hsplit := intervalNeumannResolverCoeff_split
    p uStar u k hlin hrem
  have hre := congrArg Complex.re hsplit
  simp only [Complex.add_re] at hre
  rw [hre, paper3IntervalEllipticLinearResolvedCoeff_re_eq,
    paper3IntervalEllipticRemainderResolvedCoeff_re_eq]
  simp only [unitIntervalCosineMode]
  ring
end
end Chemotaxis.Paper3
end

section
open Chemotaxis.Paper2
namespace Chemotaxis.Paper3
open Chemotaxis.PDE
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.IntervalResolverGradientTransfer
open Chemotaxis.IntervalDomainResolverStrictPos
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- The Neumann resolver of the constant density `uStar` is the constant
`nu*uStar^gamma/mu`. -/
theorem intervalNeumannResolverR_const
    (p : CM2Params) (uStar : ℝ) (x : intervalDomainPoint) :
    intervalNeumannResolverR p (fun _ => uStar) x =
      p.ν * uStar ^ p.γ / p.μ := by
  rw [resolverR_apply_eq]
  have hterm : ∀ k : ℕ,
      (intervalNeumannResolverCoeff p (fun _ => uStar) k).re *
          Real.cos ((k : ℝ) * Real.pi * x.1) =
        cosineCoeffs (fun _ : ℝ => p.ν * uStar ^ p.γ) k *
          unitIntervalCosineMode k x.1 /
            (p.μ + unitIntervalCosineEigenvalue k) := by
    intro k
    rw [resolverCoeff_re_eq,
      intervalNeumannResolverSourceCoeff_const_re]
    simp only [unitIntervalCosineMode, unitIntervalCosineEigenvalue,
      unitIntervalNeumannSpectrum]
    ring
  rw [tsum_congr hterm]
  exact const_reconstruction p (p.ν * uStar ^ p.γ) x.1
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- The equilibrium elliptic relation identifies the constant resolver with
the prescribed chemical equilibrium. -/
theorem intervalNeumannResolverR_const_eq_vStar
    (p : CM2Params) {uStar vStar : ℝ}
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (x : intervalDomainPoint) :
    intervalNeumannResolverR p (fun _ => uStar) x = vStar := by
  rw [intervalNeumannResolverR_const]
  rw [div_eq_iff p.hμ.ne']
  simpa [mul_comm] using heq.elliptic_relation.symm
end
end Chemotaxis.Paper3
end

section
namespace Chemotaxis.Paper3
open MeasureTheory Set
open Chemotaxis.PDE
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
open Chemotaxis.IntervalResolverWeakBounds
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- At every interior point, the physical chemical perturbation is exactly the
sum of the resolved linear signal and its nonlinear source correction. -/
theorem solution_lift_v_sub_eq_signalComponents
    {p : CM2Params} {T t uStar vStar : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (ht : t ∈ Set.Ioo (0 : ℝ) T)
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (H : IntervalSolutionSignalSplitData p uStar (u t))
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    intervalDomainLift (v t) x - vStar =
      paper3LinearSignalValue p uStar (u t) x +
        paper3QuadraticSignalValue p uStar (u t) x := by
  let xp : intervalDomainPoint := ⟨x, Set.Ioo_subset_Icc_self hx⟩
  have hv := solution_v_eq_resolver_pointwise_of_solution_interior hsol ht hx
  have hsplit := paper3IntervalResolver_value_sub_eq_signalComponents
    p uStar (u t) H.linear_integrable H.remainder_integrable
    H.source_sq_summable H.equilibrium_source_sq_summable
    H.linear_source_sq_summable H.remainder_source_sq_summable xp
  have hconst := intervalNeumannResolverR_const_eq_vStar p heq xp
  dsimp [xp] at hv hsplit hconst
  linarith
end
end Chemotaxis.Paper3
end

open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1
open Chemotaxis
open Chemotaxis.Paper3
open MeasureTheory Set Real
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalNeumannFullKernel
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint

theorem solution
    {p : CM2Params} {T t uStar vStar M : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : Chemotaxis.Paper2.IsPaper2ClassicalSolution
      intervalDomain p T u v)
    (ht : t ∈ Set.Ioo (0 : ℝ) T)
    (hm : p.m = 1)
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (Hsplit : IntervalSolutionSignalSplitData p uStar (u t))
    (Hlin : ResolvedSourceProfileRegularity
      (paper3IntervalEllipticLinearProfile p uStar (u t)))
    (Hquad : ResolvedSourceProfileRegularity
      (paper3IntervalEllipticRemainderProfile p uStar (u t)))
    (C Klog : ℝ) (hC : 0 < C) (hKlog : 0 < Klog)
    (hsignal : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |paper3LinearSignalValue p uStar (u t) x| ≤ C * M ∧
      |paper3LinearSignalGradient p uStar (u t) x| ≤ C * M ∧
      |paper3LinearSignalLaplacian p uStar (u t) x| ≤ C * M ∧
      |paper3QuadraticSignalValue p uStar (u t) x| ≤ C * M ^ 2 ∧
      |paper3QuadraticSignalGradient p uStar (u t) x| ≤ C * M ^ 2 ∧
      |paper3QuadraticSignalLaplacian p uStar (u t) x| ≤ C * M ^ 2)
    (hlogQuad : ∀ x ∈ Set.Icc (uStar / 2) (3 * uStar / 2),
      |paper3LogisticReaction p x + p.a * p.α * (x - uStar)| ≤
        Klog * |x - uStar| ^ 2)
    (hM0 : 0 ≤ M) (hM1 : M ≤ 1)
    (hu_near : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      intervalDomainLift (u t) x ∈ Set.Icc (uStar / 2) (3 * uStar / 2))
    (hphi : MemLp (paper3IntervalPerturbationProfile uStar (u t)) 2
      (intervalMeasure 1))
    (hphi_sup : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |paper3IntervalPerturbationProfile uStar (u t) x| ≤ M)
    (hphi_l2 : intervalL2Size
      (paper3IntervalPerturbationProfile uStar (u t)) ≤ M)
    (hphiInt : IntervalIntegrable
      (paper3IntervalPerturbationProfile uStar (u t)) volume 0 1)
    (hreact : IntervalIntegrable
      (fun x => paper3LogisticReaction p (intervalDomainLift (u t) x))
      volume 0 1)
    (hlog_meas : AEStronglyMeasurable
      (paper3IntervalLogisticRemainderProfile p uStar (u t))
      (intervalMeasure 1))
    (hwx : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      |deriv (intervalDomainLift (u t)) x| ≤ M)
    (hfluxDerivInt : IntervalIntegrable
      (deriv (paper3ChemFluxRemainderProfileM
        p uStar vStar (u t) (v t))) volume 0 1) :
    ∃ H : FullNonlinearRemainderFluxExpansionData
        (paper3FullModeNonlinearRemainderCoeffM
          p uStar vStar u v t),
      H.flux.bounds.M = M ∧ H.flux.bounds.L = M ∧
        H.toL2Data.quadraticConstant =
          paper3FluxExpansionFullQuadraticConstant p uStar vStar C Klog := by
  let U : ℝ := uStar + 1
  let B : EliminatedFluxDerivativeExpansionBounds :=
    { M := M
      L := M
      U := U
      Cz1x := C
      Cz2x := C
      Cq := 2 * p.β * C
      Cqx := 2 * p.β * C
      Czx := 2 * C
      M_nonneg := hM0
      M_le_one := hM1
      L_nonneg := hM0
      L_le_M := le_rfl
      U_nonneg := by dsimp [U]; linarith [heq.u_pos]
      Cz1x_nonneg := hC.le
      Cz2x_nonneg := hC.le
      Cq_nonneg := mul_nonneg (mul_nonneg (by norm_num) p.hβ) hC.le
      Cqx_nonneg := mul_nonneg (mul_nonneg (by norm_num) p.hβ) hC.le
      Czx_nonneg := by positivity }
  let z1xx : ℝ → ℝ := paper3LinearSignalLaplacian p uStar (u t)
  let z2xx : ℝ → ℝ := paper3QuadraticSignalLaplacian p uStar (u t)
  let zxx : ℝ → ℝ := fun x => z1xx x + z2xx x
  let fluxDeriv : ℝ → ℝ :=
    deriv (paper3ChemFluxRemainderProfileM p uStar vStar (u t) (v t))
  have hM_sq_le : M ^ 2 ≤ M := by nlinarith
  have hz1xx_bound : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |z1xx x| ≤ C * M := by
    intro x hx
    exact (hsignal x hx).2.2.1
  have hz2xx_bound : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |z2xx x| ≤ C * M ^ 2 := by
    intro x hx
    exact (hsignal x hx).2.2.2.2.2
  have hzxx_bound : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |zxx x| ≤ (2 * C) * M := by
    intro x hx
    dsimp [zxx]
    calc
      |z1xx x + z2xx x| ≤ |z1xx x| + |z2xx x| := abs_add_le _ _
      _ ≤ C * M + C * M ^ 2 :=
        add_le_add (hz1xx_bound x hx) (hz2xx_bound x hx)
      _ ≤ (2 * C) * M := by
        nlinarith [mul_nonneg hC.le hM0]
  have hz1xx_mem : MemLp z1xx 2 (intervalMeasure 1) := by
    apply memLp_two_of_hasDerivAt_Ioo_and_abs_bound_Icc
      (mul_nonneg hC.le hM0)
    · intro x hx
      exact paper3LinearSignalGradient_hasDerivAt_laplacian
        p uStar (u t) Hlin hx
    · exact hz1xx_bound
  have hz2xx_mem : MemLp z2xx 2 (intervalMeasure 1) := by
    apply memLp_two_of_hasDerivAt_Ioo_and_abs_bound_Icc
      (mul_nonneg hC.le (sq_nonneg M))
    · intro x hx
      exact paper3QuadraticSignalGradient_hasDerivAt_laplacian
        p uStar (u t) Hquad hx
    · exact hz2xx_bound
  have hzxx_mem : MemLp zxx 2 (intervalMeasure 1) := by
    exact hz1xx_mem.add hz2xx_mem
  have hz1xx_l2 : intervalL2Size z1xx ≤ C * M :=
    intervalL2Size_le_of_pointwise_abs_bound
      (mul_nonneg hC.le hM0) hz1xx_mem
      (fun x hx => hz1xx_bound x (Set.Ioo_subset_Icc_self hx))
  have hz2xx_l2 : intervalL2Size z2xx ≤ C * M * M := by
    have h := intervalL2Size_le_of_pointwise_abs_bound
      (mul_nonneg hC.le (sq_nonneg M)) hz2xx_mem
      (fun x hx => hz2xx_bound x (Set.Ioo_subset_Icc_self hx))
    simpa [pow_two, mul_assoc] using h
  have hzxx_l2 : intervalL2Size zxx ≤ (2 * C) * M :=
    intervalL2Size_le_of_pointwise_abs_bound
      (mul_nonneg (by positivity) hM0) hzxx_mem
      (fun x hx => hzxx_bound x (Set.Ioo_subset_Icc_self hx))
  have hU : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      |uStar + (intervalDomainLift (u t) x - uStar)| ≤ U := by
    intro x hx
    have hp := hphi_sup x (Set.Ioo_subset_Icc_self hx)
    dsimp [paper3IntervalPerturbationProfile] at hp
    dsimp [U]
    calc
      |uStar + (intervalDomainLift (u t) x - uStar)| ≤
          |uStar| + |intervalDomainLift (u t) x - uStar| := abs_add_le _ _
      _ ≤ uStar + M := by
        rw [abs_of_pos heq.u_pos]
        gcongr
      _ ≤ uStar + 1 := by linarith
  have hz1x : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      |paper3LinearSignalGradient p uStar (u t) x| ≤ C * M := by
    intro x hx
    exact (hsignal x (Set.Ioo_subset_Icc_self hx)).2.1
  have hz2x : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      |paper3QuadraticSignalGradient p uStar (u t) x| ≤ C * M * M := by
    intro x hx
    simpa [pow_two, mul_assoc] using
      (hsignal x (Set.Ioo_subset_Icc_self hx)).2.2.2.2.1
  have hzx : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      |paper3LinearSignalGradient p uStar (u t) x +
          paper3QuadraticSignalGradient p uStar (u t) x| ≤
        (2 * C) * M := by
    intro x hx
    calc
      _ ≤ |paper3LinearSignalGradient p uStar (u t) x| +
          |paper3QuadraticSignalGradient p uStar (u t) x| := abs_add_le _ _
      _ ≤ C * M + C * M * M := add_le_add (hz1x x hx) (hz2x x hx)
      _ ≤ (2 * C) * M := by
        nlinarith [mul_nonneg hC.le hM0]
  have hqDiff : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      |paper3SensitivityFactor p.β (intervalDomainLift (v t) x) -
          paper3SensitivityFactor p.β vStar| ≤
        (2 * p.β * C) * M := by
    intro x hx
    have hv0 := Chemotaxis.Paper2.solution_lift_v_nonneg_Icc
      hsol ht x (Set.Ioo_subset_Icc_self hx)
    have hsens := paper3SensitivityFactor_sub_abs_le
      p.hβ hv0 heq.v_nonneg
    have hsplit := solution_lift_v_sub_eq_signalComponents
      hsol ht heq Hsplit hx
    calc
      _ ≤ p.β * |intervalDomainLift (v t) x - vStar| := hsens
      _ = p.β * |paper3LinearSignalValue p uStar (u t) x +
          paper3QuadraticSignalValue p uStar (u t) x| := by rw [hsplit]
      _ ≤ p.β * (|paper3LinearSignalValue p uStar (u t) x| +
          |paper3QuadraticSignalValue p uStar (u t) x|) := by
        exact mul_le_mul_of_nonneg_left (abs_add_le _ _) p.hβ
      _ ≤ p.β * (C * M + C * M ^ 2) := by
        exact mul_le_mul_of_nonneg_left
          (add_le_add
            (hsignal x (Set.Ioo_subset_Icc_self hx)).1
            (hsignal x (Set.Ioo_subset_Icc_self hx)).2.2.2.1) p.hβ
      _ ≤ (2 * p.β * C) * M := by
        nlinarith [mul_nonneg p.hβ hC.le, mul_nonneg hC.le hM0]
  have hqx : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      |paper3SensitivityDerivativeValue p.β
          (intervalDomainLift (v t) x)
          (deriv (intervalDomainLift (v t)) x)| ≤
        (2 * p.β * C) * M := by
    intro x hx
    have hv0 := Chemotaxis.Paper2.solution_lift_v_nonneg_Icc
      hsol ht x (Set.Ioo_subset_Icc_self hx)
    have hsens := paper3SensitivityDerivativeValue_abs_le
      (vx := deriv (intervalDomainLift (v t)) x) p.hβ hv0
    have hgrad := solution_lift_v_deriv_eq_signalGradientComponents
      hsol ht heq Hsplit (Set.Ioo_subset_Icc_self hx)
    calc
      _ ≤ p.β * |deriv (intervalDomainLift (v t)) x| := hsens
      _ = p.β * |paper3LinearSignalGradient p uStar (u t) x +
          paper3QuadraticSignalGradient p uStar (u t) x| := by rw [hgrad]
      _ ≤ p.β * ((2 * C) * M) :=
        mul_le_mul_of_nonneg_left (hzx x hx) p.hβ
      _ = (2 * p.β * C) * M := by ring
  have hfluxBound : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      |fluxDeriv x| ≤
        eliminatedFluxDerivativeExpansionConstant B
            (paper3SensitivityFactor p.β vStar) * B.M * B.L +
          |paper3SensitivityFactor p.β vStar| * B.M * |z1xx x| +
          B.U * |paper3SensitivityFactor p.β vStar| * |z2xx x| +
          B.U * B.Cq * B.L * |zxx x| := by
    intro x hx
    have hder := solution_paper3ChemFluxRemainderProfileM_hasDerivAt_fluxExpansion
      hsol ht hm heq Hsplit Hlin Hquad hx
    rw [show fluxDeriv x =
        paper3EliminatedFluxRemainderDerivativeValue
          uStar (paper3SensitivityFactor p.β vStar)
          (intervalDomainLift (u t) x - uStar)
          (deriv (intervalDomainLift (u t)) x)
          (paper3LinearSignalGradient p uStar (u t) x) (z1xx x)
          (paper3QuadraticSignalGradient p uStar (u t) x) (z2xx x)
          (paper3SensitivityFactor p.β (intervalDomainLift (v t) x) -
            paper3SensitivityFactor p.β vStar)
          (paper3SensitivityDerivativeValue p.β
            (intervalDomainLift (v t) x)
            (deriv (intervalDomainLift (v t)) x))
          (paper3LinearSignalGradient p uStar (u t) x +
            paper3QuadraticSignalGradient p uStar (u t) x)
          (zxx x) by simpa [fluxDeriv, z1xx, z2xx, zxx] using hder.deriv]
    apply paper3EliminatedFluxRemainderDerivativeValue_fluxExpansion B
    · exact hphi_sup x (Set.Ioo_subset_Icc_self hx)
    · exact hwx x hx
    · exact hU x hx
    · simpa [B] using hz1x x hx
    · simpa [B] using hz2x x hx
    · simpa [B] using hqDiff x hx
    · simpa [B] using hqx x hx
    · simpa [B] using hzx x hx
  let f0 : ℝ → ℝ := fun _x =>
    eliminatedFluxDerivativeExpansionConstant B
      (paper3SensitivityFactor p.β vStar) * B.M * B.L
  let f1 : ℝ → ℝ := fun x =>
    |paper3SensitivityFactor p.β vStar| * B.M * |z1xx x|
  let f2 : ℝ → ℝ := fun x =>
    B.U * |paper3SensitivityFactor p.β vStar| * |z2xx x|
  let f3 : ℝ → ℝ := fun x => B.U * B.Cq * B.L * |zxx x|
  let majorant : ℝ → ℝ := fun x => ((f0 x + f1 x) + f2 x) + f3 x
  have hmajorant_mem : MemLp majorant 2 (intervalMeasure 1) := by
    have hf0 : MemLp f0 2 (intervalMeasure 1) := memLp_const _
    have hf1 : MemLp f1 2 (intervalMeasure 1) := by
      have hz := hz1xx_mem.abs.const_mul
        (|paper3SensitivityFactor p.β vStar| * B.M)
      simpa [f1] using hz
    have hf2 : MemLp f2 2 (intervalMeasure 1) := by
      have hz := hz2xx_mem.abs.const_mul
        (B.U * |paper3SensitivityFactor p.β vStar|)
      simpa [f2] using hz
    have hf3 : MemLp f3 2 (intervalMeasure 1) := by
      have hz := hzxx_mem.abs.const_mul (B.U * B.Cq * B.L)
      simpa [f3] using hz
    exact ((hf0.add hf1).add hf2).add hf3
  have hmajorant_nonneg : ∀ x, 0 ≤ majorant x := by
    intro x
    dsimp [majorant, f0, f1, f2, f3]
    have hK := eliminatedFluxDerivativeExpansionConstant_nonneg B
      (paper3SensitivityFactor p.β vStar)
    have h0 : 0 ≤ eliminatedFluxDerivativeExpansionConstant B
        (paper3SensitivityFactor p.β vStar) * B.M * B.L :=
      mul_nonneg (mul_nonneg hK B.M_nonneg) B.L_nonneg
    have h1 : 0 ≤ |paper3SensitivityFactor p.β vStar| * B.M *
        |z1xx x| :=
      mul_nonneg (mul_nonneg (abs_nonneg _) B.M_nonneg) (abs_nonneg _)
    have h2 : 0 ≤ B.U * |paper3SensitivityFactor p.β vStar| *
        |z2xx x| :=
      mul_nonneg (mul_nonneg B.U_nonneg (abs_nonneg _)) (abs_nonneg _)
    have h3 : 0 ≤ B.U * B.Cq * B.L * |zxx x| :=
      mul_nonneg (mul_nonneg (mul_nonneg B.U_nonneg B.Cq_nonneg)
        B.L_nonneg) (abs_nonneg _)
    exact add_nonneg (add_nonneg (add_nonneg h0 h1) h2) h3
  have hflux_mem : MemLp fluxDeriv 2 (intervalMeasure 1) := by
    apply memLp_two_of_pointwise_mul_Ioo (B := 1) (by norm_num)
      (measurable_deriv _).aestronglyMeasurable hmajorant_mem
    intro x hx
    rw [one_mul, abs_of_nonneg (hmajorant_nonneg x)]
    exact hfluxBound x hx
  have hlogPoint : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      |paper3IntervalLogisticRemainderProfile p uStar (u t) x| ≤
        (Klog * M) * |paper3IntervalPerturbationProfile uStar (u t) x| := by
    intro x hx
    have hq := hlogQuad (intervalDomainLift (u t) x)
      (hu_near x (Set.Ioo_subset_Icc_self hx))
    have hs := hphi_sup x (Set.Ioo_subset_Icc_self hx)
    dsimp [paper3IntervalLogisticRemainderProfile,
      paper3IntervalPerturbationProfile, paper3LogisticRemainder] at hq ⊢
    calc
      _ ≤ Klog * |intervalDomainLift (u t) x - uStar| ^ 2 := hq
      _ ≤ (Klog * M) * |intervalDomainLift (u t) x - uStar| := by
        have hnonneg : 0 ≤ |intervalDomainLift (u t) x - uStar| := abs_nonneg _
        have hprod : 0 ≤ Klog * |intervalDomainLift (u t) x - uStar| *
            (M - |intervalDomainLift (u t) x - uStar|) :=
          mul_nonneg (mul_nonneg hKlog.le hnonneg) (sub_nonneg.mpr hs)
        nlinarith
  have hlog_mem : MemLp
      (paper3IntervalLogisticRemainderProfile p uStar (u t)) 2
      (intervalMeasure 1) :=
    memLp_two_of_pointwise_mul_Ioo
      (mul_nonneg hKlog.le hM0) hlog_meas hphi hlogPoint
  have hlog_l2 : intervalL2Size
      (paper3IntervalLogisticRemainderProfile p uStar (u t)) ≤
        Klog * M * M := by
    have hmul := intervalL2Size_le_of_pointwise_mul
      (mul_nonneg hKlog.le hM0) hlog_mem hphi hlogPoint
    calc
      _ ≤ (Klog * M) * intervalL2Size
          (paper3IntervalPerturbationProfile uStar (u t)) := hmul
      _ ≤ (Klog * M) * M :=
        mul_le_mul_of_nonneg_left hphi_l2 (mul_nonneg hKlog.le hM0)
  let Hflux : EliminatedFluxDerivativeExpansionL2Data :=
    { bounds := B
      qStar := paper3SensitivityFactor p.β vStar
      Cz1xx := C
      Cz2xx := C
      Czxx := 2 * C
      profile := fluxDeriv
      z1xx := z1xx
      z2xx := z2xx
      zxx := zxx
      Cz1xx_nonneg := hC.le
      Cz2xx_nonneg := hC.le
      Czxx_nonneg := by positivity
      profile_memLp := hflux_mem
      z1xx_memLp := hz1xx_mem
      z2xx_memLp := hz2xx_mem
      zxx_memLp := hzxx_mem
      profile_bound := hfluxBound
      z1xx_l2 := by simpa [B] using hz1xx_l2
      z2xx_l2 := by simpa [B] using hz2xx_l2
      zxx_l2 := by simpa [B] using hzxx_l2 }
  let Hfull : FullNonlinearRemainderFluxExpansionData
      (paper3FullModeNonlinearRemainderCoeffM
        p uStar vStar u v t) :=
    { chi := p.χ₀
      flux := Hflux
      Klog := Klog
      logProfile := paper3IntervalLogisticRemainderProfile p uStar (u t)
      Klog_nonneg := hKlog.le
      log_memLp := hlog_mem
      log_l2 := by simpa [Hflux, B] using hlog_l2
      coeff_eq := by
        intro n
        rw [paper3FullModeNonlinearRemainderCoeffM_eq_parts,
          paper3ChemotaxisRemainderCoeffM_eq_fluxExpansion_cosine
            hsol ht hm heq Hsplit Hlin Hquad hfluxDerivInt n,
          paper3LogisticRemainderCoeffM_eq_cosine
            p uStar u t n hreact hphiInt] }
  refine ⟨Hfull, rfl, rfl, ?_⟩
  simp only [Hfull, FullNonlinearRemainderFluxExpansionData.toL2Data,
    FullNonlinearRemainderL2Data.quadraticConstant,
    FullNonlinearRemainderFluxExpansionData.chemConstant, Hflux,
    EliminatedFluxDerivativeExpansionL2Data.l2Constant, B,
    eliminatedFluxDerivativeExpansionConstant,
    paper3FluxExpansionFullQuadraticConstant, paper3FluxExpansionL2Constant, U]
