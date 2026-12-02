-- Prove2me | solution 1 for OAI.Analysis.PDE.Dirichlet.hasC4PathLimits_of_uniform_fourth
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T14:01:37.460684+00:00
-- url     : https://prove2.me/submissions/b22d6895-3940-4427-b679-6a8ac94ab65c

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.Module.ZLattice.Summable
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.BoxIntegral.Box.SubboxInduction
import Mathlib.Analysis.BoxIntegral.Partition.Measure
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.Implicit
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.FourierMultiplier
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Group.Submodule
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Normed.Operator.CompleteCodomain
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Quaternion
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Pi.Interval
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Tactic
import Mathlib.Tactic.Choose
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.MetricSpace.CoveringNumbers
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.Topology.UniformSpace.CompleteSeparated
import Mathlib.Topology.UnitInterval
import Definitions.hex_fe.hex_c1.Def_OAIQ538LSB009
import Theorems.hex_06.hex_94.Thm_OAI_Analysis_PDE_Dirichlet_BanachPathLimit_exists_closed_fourth_derivative
import Theorems.hex_fa.hex_9e.Thm_OAI_Analysis_PDE_Schauder_InteriorThirdPathData_boundary_third_estimate
import Theorems.hex_5f.hex_12.Thm_OAI_Analysis_PDE_Schauder_moore_interior_third_physical_schauder

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_DerivativeLimit
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

/-- Locally uniform convergence of the first two derivatives identifies both
derivative limits with the actual derivatives of the pointwise limit. -/
theorem second_fderiv_of_locally_uniform_limit
    {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {Ω : Set E} (hΩ : IsOpen Ω) {u : ℕ → E → Y} {v : E → Y}
    {G : E → E →L[ℝ] Y} {H : E → E →L[ℝ] E →L[ℝ] Y}
    (hu : ∀ k, ContDiff ℝ 2 (u k))
    (hv : ∀ x ∈ Ω, Tendsto (fun k ↦ u k x) atTop (𝓝 (v x)))
    (hG : TendstoLocallyUniformlyOn (fun k ↦ fderiv ℝ (u k)) G atTop Ω)
    (hH : TendstoLocallyUniformlyOn (fun k ↦ fderiv ℝ (fderiv ℝ (u k))) H atTop Ω) :
    ∀ x ∈ Ω, fderiv ℝ v x = G x ∧ fderiv ℝ (fderiv ℝ v) x = H x := by
  have hv' (x) (hx : x ∈ Ω) : HasFDerivAt v (G x) x :=
    hasFDerivAt_of_tendstoLocallyUniformlyOn hΩ hG
      (fun k x _ ↦ ((hu k).differentiable (by norm_num) x).hasFDerivAt) hv hx
  have hG' (x) (hx : x ∈ Ω) : HasFDerivAt G (H x) x :=
    hasFDerivAt_of_tendstoLocallyUniformlyOn hΩ hH
      (fun k x _ ↦ (((hu k).fderiv_right (m := 1) (by norm_num)).differentiable
        (by norm_num) x).hasFDerivAt) (fun x hx ↦ hG.tendsto_at hx) hx
  intro x hx
  refine ⟨(hv' x hx).fderiv, ?_⟩
  have he : fderiv ℝ v =ᶠ[𝓝 x] G :=
    Filter.eventually_of_mem (hΩ.mem_nhds hx) (fun y hy ↦ (hv' y hy).fderiv)
  exact he.fderiv_eq.trans (hG' x hx).fderiv

/-- The same limit is genuinely C² on the open domain. Continuity of the
second derivative is obtained from locally uniform convergence. -/
theorem contDiffOn_two_of_locally_uniform_derivatives
    {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {Ω : Set E} (hΩ : IsOpen Ω) {u : ℕ → E → Y} {v : E → Y}
    {G : E → E →L[ℝ] Y} {H : E → E →L[ℝ] E →L[ℝ] Y}
    (hu : ∀ k, ContDiff ℝ 2 (u k))
    (hv : ∀ x ∈ Ω, Tendsto (fun k ↦ u k x) atTop (𝓝 (v x)))
    (hG : TendstoLocallyUniformlyOn (fun k ↦ fderiv ℝ (u k)) G atTop Ω)
    (hH : TendstoLocallyUniformlyOn (fun k ↦ fderiv ℝ (fderiv ℝ (u k))) H atTop Ω) :
    ContDiffOn ℝ 2 v Ω := by
  have hv' (x) (hx : x ∈ Ω) : HasFDerivAt v (G x) x :=
    hasFDerivAt_of_tendstoLocallyUniformlyOn hΩ hG
      (fun k x _ ↦ ((hu k).differentiable (by norm_num) x).hasFDerivAt) hv hx
  have hG' (x) (hx : x ∈ Ω) : HasFDerivAt G (H x) x :=
    hasFDerivAt_of_tendstoLocallyUniformlyOn hΩ hH
      (fun k x _ ↦ (((hu k).fderiv_right (m := 1) (by norm_num)).differentiable
        (by norm_num) x).hasFDerivAt) (fun x hx ↦ hG.tendsto_at hx) hx
  have hHcont : ContinuousOn H Ω := hH.continuousOn (Frequently.of_forall (fun k ↦
    ((((hu k).fderiv_right (m := 1) (by norm_num)).fderiv_right
      (m := 0) (by norm_num)).continuous).continuousOn))
  have hGcont : ContDiffOn ℝ 1 G Ω := by
    change ContDiffOn ℝ (0 + 1) G Ω
    rw [contDiffOn_succ_iff_fderiv_of_isOpen hΩ]
    refine ⟨fun x hx ↦ (hG' x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    rw [contDiffOn_zero]
    exact hHcont.congr (fun x hx ↦ (hG' x hx).fderiv)
  change ContDiffOn ℝ (1 + 1) v Ω
  rw [contDiffOn_succ_iff_fderiv_of_isOpen hΩ]
  exact ⟨fun x hx ↦ (hv' x hx).differentiableAt.differentiableWithinAt, by simp,
    hGcont.congr (fun x hx ↦ (hv' x hx).fderiv)⟩

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_HolderCompactness
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Metric Filter
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

/-- Quantitative Hölder control gives equicontinuity with one modulus for the
whole family, as needed by the compactness step of the continuity method. -/
theorem equicontinuous_of_uniform_holder
    {E Y ι : Type*} [PseudoMetricSpace E] [NormedAddCommGroup Y]
    {u : ι → E → Y} {α C : ℝ} (hα : 0 < α)
    (hu : ∀ i x y, ‖u i x - u i y‖ ≤ C * (dist x y) ^ α) : Equicontinuous u := by
  intro x₀
  rw [Metric.equicontinuousAt_iff]
  intro ε hε
  have ht : Tendsto (fun d : ℝ ↦ C * d ^ α) (𝓝 0) (𝓝 0) := by
    simpa [Real.zero_rpow hα.ne'] using
      (show Continuous (fun d : ℝ ↦ C * d ^ α) from
        continuous_const.mul (Real.continuous_rpow_const hα.le)).tendsto 0
  obtain ⟨δ, hδ, hsmall⟩ := Metric.mem_nhds_iff.mp (ht (Iio_mem_nhds hε))
  refine ⟨δ, hδ, ?_⟩
  intro x hx i
  have hd : dist x₀ x ∈ ball (0 : ℝ) δ := by
    simpa only [mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg dist_nonneg,
      dist_comm x₀ x] using hx
  have hb : dist (u i x₀) (u i x) ≤ C * (dist x₀ x) ^ α := by
    simpa only [dist_eq_norm] using hu i x₀ x
  exact hb.trans_lt (hsmall hd)

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_JetCompactness
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Metric Filter
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

theorem equicontinuous_pair {E Y Z ι : Type*} [PseudoMetricSpace E]
    [PseudoMetricSpace Y] [PseudoMetricSpace Z] {f : ι → E → Y} {g : ι → E → Z}
    (hf : Equicontinuous f) (hg : Equicontinuous g) :
    Equicontinuous (fun i x ↦ (f i x, g i x)) := by
  intro x₀
  rw [Metric.equicontinuousAt_iff]
  intro ε hε
  obtain ⟨δ₁, hδ₁, h₁⟩ := Metric.equicontinuousAt_iff.mp (hf x₀) ε hε
  obtain ⟨δ₂, hδ₂, h₂⟩ := Metric.equicontinuousAt_iff.mp (hg x₀) ε hε
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
  intro x hx i
  exact max_lt (h₁ x (hx.trans_le (min_le_left _ _)) i)
    (h₂ x (hx.trans_le (min_le_right _ _)) i)

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.Normed_Function_Holder_C2HolderBanach
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace C2Holder

variable {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ}

attribute [local instance] OAI.Analysis.Normed.Function.Holder.firstDerivativeNormedGroup
attribute [local instance] OAI.Analysis.Normed.Function.Holder.firstDerivativeNormedSpace
attribute [local instance] OAI.Analysis.Normed.Function.Holder.secondDerivativeNormedGroup
attribute [local instance] OAI.Analysis.Normed.Function.Holder.secondDerivativeNormedSpace
theorem norm_firstDerivative_le (f : C2Holder (F := F) hΩK α) :
    ‖C2Holder.firstDerivative f‖ ≤ ‖f‖ := (le_max_left _ _).trans (le_max_right _ _)

theorem secondDerivative_holder (f : C2Holder (F := F) hΩK α) (x y : K) :
    ‖C2Holder.secondDerivative f x - C2Holder.secondDerivative f y‖ ≤ ‖f‖ * (dist x y) ^ α := by
  have hh := OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le f.val.2.2 x y
  exact hh.trans (mul_le_mul_of_nonneg_right
    ((le_max_right _ _).trans (le_max_right _ _)) (Real.rpow_nonneg dist_nonneg _))

end C2Holder
end OAI.Analysis.Normed.Function.Holder
end
end

section
-- module Solutions.OAIQ538LS.Normed_Function_Holder_C2HolderNorm
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set
open scoped BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder

namespace C2Holder

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ}

attribute [local instance] OAI.Analysis.Normed.Function.Holder.C2Holder.normFirstDerivativeNormedGroup
attribute [local instance] OAI.Analysis.Normed.Function.Holder.C2Holder.normFirstDerivativeNormedSpace
attribute [local instance] OAI.Analysis.Normed.Function.Holder.C2Holder.normSecondDerivativeNormedGroup
local instance normSecondDerivativeNormedSpace_r951f0e_1 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) :=
  inferInstance
/-- Uniform bounds on the actual jet and the Hessian's Hölder differences
control the Banach norm, in particular for differences of approximating solutions. -/
theorem norm_le_of_bounds (hα : 0 ≤ α) {C : ℝ} (hC : 0 ≤ C)
    (f : C2Holder (F := F) hΩK α)
    (h₀ : ∀ x, ‖C2Holder.value f x‖ ≤ C)
    (h₁ : ∀ x, ‖C2Holder.firstDerivative f x‖ ≤ C)
    (h₂ : ∀ x, ‖C2Holder.secondDerivative f x‖ ≤ C)
    (hh : ∀ x y, ‖C2Holder.secondDerivative f x - C2Holder.secondDerivative f y‖ ≤ C * (dist x y) ^ α) :
    ‖f‖ ≤ C := by
  have hb₀ : ‖f.val.1‖ ≤ C := (BoundedContinuousFunction.norm_le hC).mpr h₀
  have hb₁ : ‖f.val.2.1‖ ≤ C := (BoundedContinuousFunction.norm_le hC).mpr h₁
  have hb₂ : ‖f.val.2.2‖ ≤ C := OAI.Analysis.Normed.Function.Holder.HolderMap.norm_le_of_bounds hα hC _ h₂ hh
  exact max_le hb₀ (max_le hb₁ hb₂)

end C2Holder
end OAI.Analysis.Normed.Function.Holder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_LatticeHolder
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Module Metric
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

/-- Shift both points by the same lattice element before using a local
Hölder estimate. Independently reducing the two points to a cell would
not preserve their distance and would be insufficient at cell faces. -/
theorem lattice_holder_of_thickened_cell {E P V F J ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [Fintype ι]
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} {r : E → ℝ}
    (hr : LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (g : J → E → F) (hg : ∀ p, LatticePeriodic e b (g p))
    {α C M : ℝ} (hα : 0 ≤ α) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hnorm : ∀ p x, r x ≤ 0 → ‖g p x‖ ≤ M)
    (hholder : ∀ p x, x ∈ cthickening 1 (latticeSublevelCell e b K r) ∩ {z | r z ≤ 0} →
      ∀ y, y ∈ cthickening 1 (latticeSublevelCell e b K r) ∩ {z | r z ≤ 0} →
        ‖g p x - g p y‖ ≤ C * (dist x y) ^ α) :
    ∀ p x, r x ≤ 0 → ∀ y, r y ≤ 0 →
      ‖g p x - g p y‖ ≤ (C + 2 * M) * (dist x y) ^ α := by
  intro p x hx y hy
  by_cases hxy : dist x y ≤ 1
  · let l : Submodule.span ℤ (Set.range b) := -ZSpan.floor b (e x).1
    let t : E := e.symm ((l : P), 0)
    have hrep : t + x = latticeRepresentative e b x := by
      change e.symm ((l : P), 0) + x = _
      rw [← lattice_translate_eq]
      simp only [l, latticeRepresentative, ZSpan.fract_apply, Submodule.coe_neg, sub_eq_add_neg]
    have hcell : t + x ∈ latticeSublevelCell e b K r := by
      rw [hrep]
      exact latticeRepresentative_mem_sublevelCell e b hr hbounded hx
    have hshift (z : E) : g p (t + z) = g p z := by
      simpa only [lattice_translate_eq, t] using hg p z l
    have hrshift (z : E) : r (t + z) = r z := by
      simpa only [lattice_translate_eq, t] using hr z l
    have hball : closedBall (t + x) 1 ⊆ cthickening 1 (latticeSublevelCell e b K r) :=
      (closedBall_subset_cthickening_singleton _ _).trans
        (cthickening_subset_of_subset 1 (singleton_subset_iff.mpr hcell))
    have hx' : t + x ∈ cthickening 1 (latticeSublevelCell e b K r) ∩ {z | r z ≤ 0} :=
      ⟨hball (by simp), by change r (t + x) ≤ 0; rwa [hrshift]⟩
    have hy' : t + y ∈ cthickening 1 (latticeSublevelCell e b K r) ∩ {z | r z ≤ 0} := by
      refine ⟨hball ?_, by change r (t + y) ≤ 0; rwa [hrshift]⟩
      simpa only [mem_closedBall, dist_add_left, dist_comm y x] using hxy
    have hh := hholder p (t + x) hx' (t + y) hy'
    rw [hshift, hshift, dist_add_left] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg dist_nonneg _))
  · have hdist : 1 ≤ (dist x y) ^ α := Real.one_le_rpow (le_of_lt (lt_of_not_ge hxy)) hα
    calc
      ‖g p x - g p y‖ ≤ ‖g p x‖ + ‖g p y‖ := norm_sub_le _ _
      _ ≤ 2 * M := by linarith [hnorm p x hx, hnorm p y hy]
      _ ≤ C + 2 * M := by linarith
      _ ≤ (C + 2 * M) * (dist x y) ^ α := le_mul_of_one_le_right (by positivity) hdist

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.Calculus_Coefficients_Lattice
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter Metric Module
open scoped Topology
noncomputable section
namespace OAI.Analysis.Calculus.Coefficients

open OAI.Analysis.PDE.Dirichlet

variable {E P V F ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [Fintype ι]

theorem periodic_global_bound_holder_of_compact_bounds
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} {r : E → ℝ}
    (hK : IsCompact K) (hr : Continuous r) (hrp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (u : ℕ → E → F) (hu : ∀ j, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (u j))
    {α : ℝ} (hα : 0 ≤ α)
    (hb : ∀ S : Set E, IsCompact S → ∃ C : ℝ, 0 < C ∧
      (∀ j x, x ∈ S → ‖u j x‖ ≤ C) ∧
      (∀ j x, x ∈ S → ∀ y, y ∈ S → ‖u j x-u j y‖ ≤ C*dist x y^α)) :
    ∃ C : ℝ, 0 < C ∧
      (∀ j x, r x ≤ 0 → ‖u j x‖ ≤ C) ∧
      (∀ j x, r x ≤ 0 → ∀ y, r y ≤ 0 → ‖u j x-u j y‖ ≤ C*dist x y^α) := by
  let S := OAI.Analysis.PDE.Dirichlet.latticeSublevelCell e b K r
  have hS : IsCompact S := OAI.Analysis.PDE.Dirichlet.isCompact_latticeSublevelCell e b hK hr
  obtain ⟨C,hC,hCB,hCH⟩ := hb (cthickening 1 S) hS.cthickening
  have hsub : S ⊆ cthickening 1 S := by
    intro x hx
    exact ((closedBall_subset_cthickening_singleton x 1).trans
      (cthickening_subset_of_subset 1 (singleton_subset_iff.mpr hx))) (by simp)
  have hB j x (hx : r x ≤ 0) : ‖u j x‖ ≤ C := by
    rw [← (hu j).representative x]
    exact hCB j _ (hsub (OAI.Analysis.PDE.Dirichlet.latticeRepresentative_mem_sublevelCell e b hrp hbounded hx))
  have hH := OAI.Analysis.PDE.Dirichlet.lattice_holder_of_thickened_cell e b hrp hbounded u hu hα hC.le hC.le hB
    (fun j x hx y hy ↦ hCH j x hx.1 y hy.1)
  refine ⟨C+2*C,by positivity,?_,hH⟩
  intro j x hx
  exact (hB j x hx).trans (by linarith)

end OAI.Analysis.Calculus.Coefficients
end
end

section
-- module Solutions.OAIQ538LS.Normed_Function_Holder_C2HolderOperator
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set
open scoped BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder.C2Holder

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ}

attribute [local instance] OAI.Analysis.Normed.Function.Holder.C2Holder.operatorFirstDerivativeNormedGroup
attribute [local instance] OAI.Analysis.Normed.Function.Holder.C2Holder.operatorFirstDerivativeNormedSpace
attribute [local instance] OAI.Analysis.Normed.Function.Holder.C2Holder.operatorSecondDerivativeNormedGroup
attribute [local instance] OAI.Analysis.Normed.Function.Holder.C2Holder.operatorSecondDerivativeNormedSpace
attribute [local instance] OAI.Analysis.Normed.Function.Holder.C2Holder.coefficientNormedGroup
attribute [local instance] OAI.Analysis.Normed.Function.Holder.C2Holder.coefficientNormedSpace
theorem norm_hessianCLM_apply_le (f : C2Holder (F := F) hΩK α) :
    ‖C2Holder.hessianCLM f‖ ≤ ‖f‖ := (le_max_right _ _).trans (le_max_right _ _)

end OAI.Analysis.Normed.Function.Holder.C2Holder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_LevelSet
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Filter Set
open scoped Topology

noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem real_linear_form_range_top (g : E →L[ℝ] ℝ) (hg : g ≠ 0) : g.range = ⊤ := by
  obtain ⟨w, hw⟩ := linear_form_exists_negative g hg
  apply LinearMap.range_eq_top.mpr
  intro t
  refine ⟨(t / g w) • w, ?_⟩
  change g ((t / g w) • w) = t
  simp only [map_smul, smul_eq_mul]
  exact div_mul_cancel₀ _ hw.ne

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Flattening
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! A genuine boundary-flattening chart obtained from the inverse function
theorem.  Its differential at the base point is the identity. -/

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem flatteningMap_base (r : E → ℝ) (x : E) (g : E →L[ℝ] ℝ) (w : E) :
    flatteningMap r x g w x = 0 := by simp [flatteningMap]

theorem flatteningMap_level (r : E → ℝ) (x : E) (g : E →L[ℝ] ℝ) (w : E)
    (hw : g w = 1) (y : E) : g (flatteningMap r x g w y) = r y - r x := by
  simp only [flatteningMap, map_add, map_smul, hw, smul_eq_mul, mul_one]
  ring

theorem contDiff_flatteningMap {r : E → ℝ} {n : WithTop ℕ∞}
    (hr : ContDiff ℝ n r) (x : E) (g : E →L[ℝ] ℝ) (w : E) :
    ContDiff ℝ n (flatteningMap r x g w) := by
  exact (contDiff_id.sub contDiff_const).add
    (((hr.sub contDiff_const).sub (g.contDiff.comp (contDiff_id.sub contDiff_const))).smul contDiff_const)

theorem hasFDerivAt_flatteningMap {r : E → ℝ} {x : E} {g : E →L[ℝ] ℝ}
    (hr : HasFDerivAt r g x) (w : E) :
    HasFDerivAt (flatteningMap r x g w) (ContinuousLinearMap.id ℝ E) x := by
  have hid : HasFDerivAt (fun y : E => y - x) (ContinuousLinearMap.id ℝ E) x := by
    simpa using (hasFDerivAt_id x).sub_const x
  have hg : HasFDerivAt (fun y : E => g (y - x)) g x := by
    simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using g.hasFDerivAt.comp x hid
  have hz : HasFDerivAt (fun y => r y - r x - g (y - x)) (0 : E →L[ℝ] ℝ) x := by
    simpa using! (hr.sub_const (r x)).sub hg
  have h := hid.add (hz.smul_const w)
  change HasFDerivAt (flatteningMap r x g w)
    (ContinuousLinearMap.id ℝ E + (0 : E →L[ℝ] ℝ).smulRight w) x at h
  simpa using h

/-- Near every regular level point there is a C³ inverse chart taking the
linear half-space exactly to the original sublevel domain. -/
theorem exists_boundary_flattening [CompleteSpace E]
    {r : E → ℝ} (hr : ContDiff ℝ 3 r) (x : E) (hg : fderiv ℝ r x ≠ 0) :
    ∃ (w : E) (F : E → E) (R : ℝ), 0 < R ∧ fderiv ℝ r x w = 1 ∧ F 0 = x ∧
      HasFDerivAt F (ContinuousLinearMap.id ℝ E) 0 ∧
      (∀ y ∈ Metric.closedBall 0 R, ContDiffAt ℝ 3 F y) ∧
      (∀ y ∈ Metric.closedBall 0 R, flatteningMap r x (fderiv ℝ r x) w (F y) = y) ∧
      (∀ y ∈ Metric.closedBall 0 R, r (F y) - r x = fderiv ℝ r x y) := by
  have hsurj := OAI.Analysis.PDE.Dirichlet.real_linear_form_range_top (fderiv ℝ r x) hg
  obtain ⟨w, hw⟩ := LinearMap.range_eq_top.mp hsurj 1
  let P := flatteningMap r x (fderiv ℝ r x) w
  have hP : ContDiffAt ℝ 3 P x := (contDiff_flatteningMap hr x _ w).contDiffAt
  have hd : HasFDerivAt P (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) x :=
    hasFDerivAt_flatteningMap (hr.differentiable (by norm_num) x).hasFDerivAt w
  let F := hP.localInverse hd (by norm_num)
  have hPx : P x = 0 := flatteningMap_base r x _ w
  have hF0 : F 0 = x := by rw [← hPx]; exact hP.localInverse_apply_image hd (by norm_num)
  have hF : ContDiffAt ℝ 3 F 0 := by
    rw [← hPx]; exact hP.to_localInverse hd (by norm_num)
  have hstrict := hP.hasStrictFDerivAt' hd (by norm_num)
  have hDF : HasFDerivAt F (ContinuousLinearMap.id ℝ E) 0 := by
    simpa [F, ContDiffAt.localInverse, hstrict, hPx] using hstrict.to_localInverse.hasFDerivAt
  have hinv : ∀ᶠ y in 𝓝 (0 : E), P (F y) = y := by
    simpa [F, ContDiffAt.localInverse, hstrict, hPx] using hstrict.eventually_right_inverse
  have hgood : ∀ᶠ y in 𝓝 (0 : E), ContDiffAt ℝ 3 F y ∧ P (F y) = y :=
    (hF.eventually (by norm_num)).and hinv
  obtain ⟨ε, hε, heps⟩ := Metric.mem_nhds_iff.mp hgood
  have hsmall : Metric.closedBall (0 : E) (ε / 2) ⊆ Metric.ball 0 ε :=
    Metric.closedBall_subset_ball (by linarith)
  refine ⟨w, F, ε / 2, by positivity, hw, hF0, hDF,
    (fun y hy => (heps (hsmall hy)).1), (fun y hy => (heps (hsmall hy)).2), ?_⟩
  intro y hy
  have he := congrArg (fderiv ℝ r x) (heps (hsmall hy)).2
  rwa [flatteningMap_level r x _ w hw] at he

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Chart_Bounds
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set Filter
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem eventually_C3_derivative_bounds {f : E → F} {x : E} (hf : ContDiffAt ℝ 3 f x) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ y in 𝓝 x,
      ContDiffAt ℝ 3 f y ∧ ‖fderiv ℝ f y‖ ≤ C ∧
      ‖iteratedFDeriv ℝ 2 f y‖ ≤ C ∧
      ‖iteratedFDeriv ℝ 3 f y‖ ≤ C := by
  have h1 : ContDiffAt ℝ 2 (fderiv ℝ f) x := hf.fderiv_right (by norm_num)
  have h2 : ContinuousAt (iteratedFDeriv ℝ 2 f) x := hf.continuousAt_iteratedFDeriv (by norm_num)
  have h3 : ContinuousAt (iteratedFDeriv ℝ 3 f) x := hf.continuousAt_iteratedFDeriv (by norm_num)
  let C := ‖fderiv ℝ f x‖ + ‖iteratedFDeriv ℝ 2 f x‖ + ‖iteratedFDeriv ℝ 3 f x‖ + 1
  have hC : 0 < C := by dsimp [C] <;> positivity
  have h1C : ‖fderiv ℝ f x‖ < C := by
    dsimp [C] <;> linarith [norm_nonneg (iteratedFDeriv ℝ 2 f x), norm_nonneg (iteratedFDeriv ℝ 3 f x)]
  have h2C : ‖iteratedFDeriv ℝ 2 f x‖ < C := by
    dsimp [C] <;> linarith [norm_nonneg (fderiv ℝ f x), norm_nonneg (iteratedFDeriv ℝ 3 f x)]
  have h3C : ‖iteratedFDeriv ℝ 3 f x‖ < C := by
    dsimp [C] <;> linarith [norm_nonneg (fderiv ℝ f x), norm_nonneg (iteratedFDeriv ℝ 2 f x)]
  refine ⟨C, hC, ?_⟩
  filter_upwards [hf.eventually (by norm_num),
    h1.continuousAt.norm.tendsto.eventually (eventually_lt_nhds h1C),
    h2.norm.tendsto.eventually (eventually_lt_nhds h2C),
    h3.norm.tendsto.eventually (eventually_lt_nhds h3C)] with y hy h1y h2y h3y
  exact ⟨hy, h1y.le, h2y.le, h3y.le⟩

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_InversePullback
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem clm_left_inverse_comm (D J : E →L[ℝ] E)
    (hJD : J.comp D = ContinuousLinearMap.id ℝ E) : D.comp J = ContinuousLinearMap.id ℝ E := by
  have hleft : Function.LeftInverse J D := fun v => congrArg (fun T : E →L[ℝ] E => T v) hJD
  have hsurj : Function.Surjective D := LinearMap.surjective_of_injective (f := D.toLinearMap) hleft.injective
  ext v
  obtain ⟨w, rfl⟩ := hsurj v
  change D (J (D w)) = D w
  rw [hleft w]

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Normal
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceHolderMap _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem exists_inward_unit_normal (g : E →L[ℝ] ℝ) (hg : g ≠ 0) :
    ∃ (v : E) (c : ℝ), ‖v‖ = 1 ∧ 0 < c ∧ ∀ y, g y = -c * inner ℝ v y := by
  let ξ := (toDual ℝ E).symm g
  have hξ : ξ ≠ 0 := by
    intro hz
    have h := congrArg (toDual ℝ E) hz
    apply hg
    simpa [ξ] using h
  have hp : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  let v := -(‖ξ‖⁻¹ : ℝ) • ξ
  refine ⟨v, ‖ξ‖, ?_, hp, ?_⟩
  · simp [v, norm_smul, hp.ne']
  · intro y
    have he : inner ℝ ξ y = g y := by
      change ((toDual ℝ E) ((toDual ℝ E).symm g)) y = _
      rw [LinearIsometryEquiv.apply_symm_apply]
    simp only [v, real_inner_smul_left, he]
    field_simp

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_NormalizedChart
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceHolderMap _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Normalized globally smooth charts agreeing with the actual local IFT
chart near the closed unit ball, with image in any prescribed neighborhood. -/

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set Filter InnerProductSpace
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem exists_doubled_boundary_chart {r : E → ℝ} (hr : ContDiff ℝ 3 r)
    (x : E) (hg : fderiv ℝ r x ≠ 0) {U : Set E} (hU : IsOpen U) (hxU : x ∈ U) :
    ∃ (v : E) (c : ℝ) (G P : E → E), ‖v‖ = 1 ∧ 0 < c ∧
      ContDiff ℝ 3 G ∧ ContDiff ℝ 3 P ∧ G 0 = x ∧
      ∀ z ∈ Metric.closedBall 0 2,
        G z ∈ U ∧ (fun y => P (G y)) =ᶠ[𝓝 z] id ∧
        r (G z) - r x = -c * inner ℝ v z := by
  obtain ⟨v, c0, hv, hc0, hnormal⟩ := exists_inward_unit_normal (fderiv ℝ r x) hg
  obtain ⟨w, F, R, hR, hw, hF0, hDF, hF, hright, hlevel⟩ := exists_boundary_flattening hr x hg
  have hFU : ∀ᶠ y in 𝓝 (0 : E), F y ∈ U := by
    have hh := hDF.continuousAt.tendsto.eventually (hU.mem_nhds (show F 0 ∈ U by simpa [hF0]))
    exact hh
  have hgood : ∀ᶠ y in 𝓝 (0 : E), y ∈ Metric.ball 0 R ∧ F y ∈ U :=
    Filter.Eventually.and (Metric.ball_mem_nhds (0 : E) hR) hFU
  obtain ⟨ε, hε, heps⟩ := Metric.mem_nhds_iff.mp hgood
  let ρ := ε / 8
  have hρ : 0 < ρ := by dsimp [ρ] <;> positivity
  let S : E → E := fun z => F (ρ • z)
  let P : E → E := fun y => ρ⁻¹ • flatteningMap r x (fderiv ℝ r x) w y
  have hscaled (z : E) (hz : ‖z‖ ≤ 4) : ρ • z ∈ Metric.ball (0 : E) ε := by
    simp only [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hρ]
    dsimp [ρ]
    nlinarith
  have hinR (z : E) (hz : ‖z‖ ≤ 4) : ρ • z ∈ Metric.closedBall (0 : E) R :=
    Metric.ball_subset_closedBall (heps (hscaled z hz)).1
  have hS (z : E) (hz : z ∈ Metric.closedBall (0 : E) 2) : ContDiffAt ℝ 3 S z := by
    have hz' : ‖z‖ ≤ 4 := by have := Metric.mem_closedBall.mp hz; simp only [dist_zero_right] at this <;> linarith
    exact (hF _ (hinR z hz')).comp z (contDiffAt_const.smul contDiffAt_id)
  obtain ⟨G, hG, hGS⟩ := exists_contDiff_extension_near_compact (k := 3) (isCompact_closedBall (0 : E) 2)
    (fun z hz => by simpa using hS z hz)
  have hG0 : G 0 = x := by
    rw [(hGS 0 (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)).eq_of_nhds]
    simpa [S] using hF0
  have hP : ContDiff ℝ 3 P := contDiff_const.smul (contDiff_flatteningMap hr x _ w)
  refine ⟨v, ρ * c0, G, P, hv, mul_pos hρ hc0, by simpa using hG, hP, hG0, ?_⟩
  intro z hz
  have hz1 : ‖z‖ ≤ 2 := by simpa using hz
  have hGSz := (hGS z hz).eq_of_nhds
  refine ⟨?_, ?_, ?_⟩
  · rw [hGSz]
    exact (heps (hscaled z (by linarith))).2
  · have hznear : z ∈ Metric.ball (0 : E) 4 := by simpa using (show ‖z‖ < 4 by linarith)
    filter_upwards [hGS z hz, Metric.isOpen_ball.mem_nhds hznear] with y hy hyball
    rw [hy]
    have hnorm : ‖y‖ ≤ 4 := by have := Metric.mem_ball.mp hyball; simp only [dist_zero_right] at this; exact this.le
    change ρ⁻¹ • flatteningMap r x (fderiv ℝ r x) w (F (ρ • y)) = y
    rw [hright _ (hinR y hnorm), smul_smul, inv_mul_cancel₀ hρ.ne', one_smul]
  · rw [hGSz]
    change r (F (ρ • z)) - r x = _
    rw [hlevel _ (hinR z (by linarith)), hnormal]
    simp only [real_inner_smul_right]
    ring

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Chart_Constants
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set Filter
open scoped Topology

section General
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem compact_C3_derivative_bounds {f : E → F} (hf : ContDiff ℝ 3 f)
    {K : Set E} (hK : IsCompact K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x ∈ K,
      ‖fderiv ℝ f x‖ ≤ C ∧ ‖iteratedFDeriv ℝ 2 f x‖ ≤ C ∧ ‖iteratedFDeriv ℝ 3 f x‖ ≤ C := by
  have hc (j : ℕ) (hj : j ≤ 3) : Continuous (fun x => ‖iteratedFDeriv ℝ j f x‖) :=
    continuous_iff_continuousAt.mpr fun x =>
      (hf.contDiffAt.continuousAt_iteratedFDeriv (by exact_mod_cast hj)).norm
  obtain ⟨C1, hC1⟩ := hK.exists_bound_of_continuousOn (hc 1 (by norm_num)).continuousOn
  obtain ⟨C2, hC2⟩ := hK.exists_bound_of_continuousOn (hc 2 (by norm_num)).continuousOn
  obtain ⟨C3, hC3⟩ := hK.exists_bound_of_continuousOn (hc 3 (by norm_num)).continuousOn
  let C := max 1 (max C1 (max C2 C3))
  have h1 : C1 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have h2 : C2 ≤ C := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have h3 : C3 ≤ C := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨C, le_max_left _ _, ?_⟩
  intro x hx
  refine ⟨?_, ?_, ?_⟩
  · exact (by simpa [norm_iteratedFDeriv_one] using hC1 x hx : ‖fderiv ℝ f x‖ ≤ C1).trans h1
  · exact (by simpa using hC2 x hx : ‖iteratedFDeriv ℝ 2 f x‖ ≤ C2).trans h2
  · exact (by simpa using hC3 x hx : ‖iteratedFDeriv ℝ 3 f x‖ ≤ C3).trans h3

end General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem chart_jacobians_inverse {P G : E → E} {z : E}
    (hP : DifferentiableAt ℝ P (G z)) (hG : DifferentiableAt ℝ G z)
    (hinv : (fun y => P (G y)) =ᶠ[𝓝 z] id) :
    (fderiv ℝ P (G z)).comp (fderiv ℝ G z) = ContinuousLinearMap.id ℝ E ∧
    (fderiv ℝ G z).comp (fderiv ℝ P (G z)) = ContinuousLinearMap.id ℝ E := by
  have hd := hinv.fderiv_eq (𝕜 := ℝ)
  change fderiv ℝ (P ∘ G) z = fderiv ℝ id z at hd
  rw [(hP.hasFDerivAt.comp z hG.hasFDerivAt).fderiv] at hd
  have hleft : (fderiv ℝ P (G z)).comp (fderiv ℝ G z) = ContinuousLinearMap.id ℝ E := by
    simpa using hd
  exact ⟨hleft, clm_left_inverse_comm (fderiv ℝ G z) (fderiv ℝ P (G z)) hleft⟩

theorem exists_bounded_normalized_chart {r : E → ℝ} (hr : ContDiff ℝ 3 r)
    (x : E) (hg : fderiv ℝ r x ≠ 0) {U : Set E} (hU : IsOpen U) (hxU : x ∈ U) :
    ∃ (v : E) (c C : ℝ) (G P : E → E), ‖v‖ = 1 ∧ 0 < c ∧ 1 ≤ C ∧
      ContDiff ℝ 3 G ∧ ContDiff ℝ 3 P ∧ G 0 = x ∧
      ∀ z ∈ Metric.closedBall 0 2,
        G z ∈ U ∧ (fun y => P (G y)) =ᶠ[𝓝 z] id ∧
        r (G z) - r x = -c * inner ℝ v z ∧
        ‖fderiv ℝ G z‖ ≤ C ∧ ‖iteratedFDeriv ℝ 2 G z‖ ≤ C ∧
        ‖iteratedFDeriv ℝ 3 G z‖ ≤ C ∧ ‖fderiv ℝ P (G z)‖ ≤ C := by
  obtain ⟨v, c, G, P, hv, hc, hG, hP, hG0, hchart⟩ := exists_doubled_boundary_chart hr x hg hU hxU
  obtain ⟨C1, hC1, hB1⟩ := compact_C3_derivative_bounds hG (isCompact_closedBall (0 : E) 2)
  obtain ⟨C2, hC2, hB2⟩ := compact_C3_derivative_bounds hP
    ((isCompact_closedBall (0 : E) 2).image hG.continuous)
  refine ⟨v, c, max C1 C2, G, P, hv, hc, hC1.trans (le_max_left _ _), hG, hP, hG0, ?_⟩
  intro z hz
  have h1 := hB1 z hz
  have h2 := hB2 (G z) ⟨z, hz, rfl⟩
  exact ⟨(hchart z hz).1, (hchart z hz).2.1, (hchart z hz).2.2,
    h1.1.trans (le_max_left _ _), h1.2.1.trans (le_max_left _ _),
    h1.2.2.trans (le_max_left _ _), h2.1.trans (le_max_right _ _)⟩

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Chart_Coverage
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceHolderMap _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The normalized IFT charts cover genuine physical neighborhoods, and
their inverse coordinates are Lipschitz there. -/

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem chart_local_left_inverse {P G : E → E} {z : E}
    (hP : DifferentiableAt ℝ P (G z)) (hG : ContDiff ℝ 3 G)
    (hinv : (fun y => P (G y)) =ᶠ[𝓝 z] id) :
    (fun y => G (P y)) =ᶠ[𝓝 (G z)] id := by
  have hJ := chart_jacobians_inverse hP (hG.differentiable (by norm_num) z) hinv
  let A : E ≃L[ℝ] E := ContinuousLinearEquiv.equivOfInverse (fderiv ℝ G z) (fderiv ℝ P (G z))
    (fun y => congrArg (fun L : E →L[ℝ] E => L y) hJ.1)
    (fun y => congrArg (fun L : E →L[ℝ] E => L y) hJ.2)
  have ha : HasStrictFDerivAt G (A : E →L[ℝ] E) z :=
    hG.hasStrictFDerivAt (by norm_num)
  have heq := ha.localInverse_unique hinv
  filter_upwards [heq, ha.eventually_right_inverse] with y hy hy'
  rw [hy]
  exact hy'

theorem exists_chart_coverage {P G : E → E} {x : E}
    (hP : ContDiff ℝ 3 P) (hG : ContDiff ℝ 3 G) (hG0 : G 0 = x)
    (hinv : (fun y => P (G y)) =ᶠ[𝓝 (0 : E)] id) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 < C ∧
      (∀ y ∈ Metric.closedBall x ρ, G (P y) = y ∧ ‖P y‖ ≤ 1 / 8) ∧
      (∀ y ∈ Metric.closedBall x ρ, ∀ y' ∈ Metric.closedBall x ρ,
        ‖P y - P y'‖ ≤ C * ‖y - y'‖) := by
  have hPx : P x = 0 := by simpa [hG0] using hinv.eq_of_nhds
  have hleft : (fun y => G (P y)) =ᶠ[𝓝 x] id := by
    simpa only [hG0] using chart_local_left_inverse (hP.differentiable (by norm_num) (G 0)) hG hinv
  have hsmall : ∀ᶠ y in 𝓝 x, ‖P y‖ < 1 / 8 := by
    have hc : ContinuousAt (fun y => ‖P y‖) x := (hP.contDiffAt (x := x)).continuousAt.norm
    exact hc.tendsto.eventually (eventually_lt_nhds (by rw [hPx, norm_zero]; norm_num))
  obtain ⟨C, hC, hbound⟩ := eventually_C3_derivative_bounds (hP.contDiffAt (x := x))
  have hgood : ∀ᶠ y in 𝓝 x, G (P y) = y ∧ ‖P y‖ < 1 / 8 ∧ ‖fderiv ℝ P y‖ ≤ C := by
    filter_upwards [hleft, hsmall, hbound] with y hy hs hb
    exact ⟨hy, hs, hb.2.1⟩
  obtain ⟨ε, hε, heps⟩ := Metric.mem_nhds_iff.mp hgood
  refine ⟨ε / 2, C, by positivity, hC, ?_, ?_⟩
  · intro y hy
    have hh := heps (Metric.closedBall_subset_ball (by linarith : ε / 2 < ε) hy)
    exact ⟨hh.1, hh.2.1.le⟩
  · intro y hy y' hy'
    apply Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z (_ : z ∈ Metric.closedBall x (ε / 2)) => hP.differentiable (by norm_num) z)
      _ (convex_closedBall _ _) hy' hy
    intro z hz
    exact (heps (Metric.closedBall_subset_ball (by linarith : ε / 2 < ε) hz)).2.2

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_PeriodicChartCoverage
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Physical neighborhoods covered by a fixed coordinate chart.  The
right-inverse identity is derived from the chart's left-inverse germ. -/

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- A left-inverse chart germ gives a genuine open physical neighborhood,
with inverse coordinates in any prescribed ball. -/
theorem exists_inverse_chart_neighborhood {P G : E → E} {a : E}
    (hP : ContDiff ℝ 3 P) (hG : ContDiff ℝ 3 G) (hG0 : G 0 = a)
    (hinv : (fun z => P (G z)) =ᶠ[𝓝 (0 : E)] id)
    {δ : ℝ} (hδ : 0 < δ) :
    P a = 0 ∧ ∃ R : ℝ, 0 < R ∧ ∃ V : Set E,
      IsOpen V ∧ a ∈ V ∧ Metric.closedBall a R ⊆ V ∧
      (∀ x ∈ V, G (P x) = x) ∧ MapsTo P V (Metric.ball 0 δ) := by
  have hPa : P a = 0 := by simpa [hG0] using hinv.eq_of_nhds
  have hleft : (fun x => G (P x)) =ᶠ[𝓝 a] id := by
    simpa only [hG0] using
      chart_local_left_inverse (hP.differentiable (by norm_num) (G 0)) hG hinv
  have hsmall : ∀ᶠ x in 𝓝 a, ‖P x‖ < δ := by
    have hc : ContinuousAt (fun x => ‖P x‖) a := hP.continuous.continuousAt.norm
    exact hc.tendsto.eventually
      (eventually_lt_nhds (by simpa only [hPa, norm_zero] using hδ))
  have hgood : ∀ᶠ x in 𝓝 a, G (P x) = x ∧ ‖P x‖ < δ := by
    filter_upwards [hleft, hsmall] with x hx hs
    exact ⟨hx, hs⟩
  obtain ⟨ε, hε, heps⟩ := Metric.mem_nhds_iff.mp hgood
  refine ⟨hPa, ε / 2, by positivity, Metric.ball a ε,
    Metric.isOpen_ball, Metric.mem_ball_self hε,
    Metric.closedBall_subset_ball (by linarith), ?_, ?_⟩
  · intro x hx
    exact (heps hx).1
  · intro x hx
    simpa only [Metric.mem_ball, dist_zero_right] using (heps hx).2

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Closed_DerivativeTrace
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Continuous traces of a function and its interior derivative give the
actual one-sided derivative on a closed convex patch. -/
theorem hasFDerivWithinAt_closure_of_continuous_trace
    {Ω : Set E} (hΩ : IsOpen Ω) (hc : Convex ℝ Ω)
    {f : E → F} {G : E → E →L[ℝ] F}
    (hf : ContinuousOn f (closure Ω)) (hG : ContinuousOn G (closure Ω))
    (hd : ∀ x ∈ Ω, HasFDerivAt f (G x) x)
    {x : E} (hx : x ∈ closure Ω) :
    HasFDerivWithinAt f (G x) (closure Ω) x := by
  apply hasFDerivWithinAt_closure_of_tendsto_fderiv
    (fun y hy => (hd y hy).differentiableAt.differentiableWithinAt) hc hΩ
    (fun y hy => (hf y hy).mono subset_closure)
  have he : G =ᶠ[𝓝[Ω] x] fderiv ℝ f := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (hd y hy).fderiv.symm
  exact ((hG x hx).mono subset_closure).congr' he

attribute [local instance] OAI.Analysis.PDE.Dirichlet.closedTraceFirstGroup
attribute [local instance] OAI.Analysis.PDE.Dirichlet.closedTraceFirstSpace
local instance closedTraceSecondGroup_r951f0e_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance closedTraceSecondSpace_r951f0e_1 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance closedTraceThirdGroup_r951f0e_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance closedTraceThirdSpace_r951f0e_1 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance closedTraceFourthGroup_r951f0e_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance closedTraceFourthSpace_r951f0e_1 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] F) := inferInstance
/-- A specified one-sided derivative field suffices to bootstrap finite
regularity. No global extension or uniqueness of derivatives is assumed. -/
theorem contDiffOn_succ_of_derivative_field (n : ℕ) {S : Set E}
    {f : E → F} {G : E → E →L[ℝ] F}
    (hG : ContDiffOn ℝ n G S)
    (hd : ∀ x ∈ S, HasFDerivWithinAt f (G x) S x) :
    ContDiffOn ℝ (n+1) f S := by
  apply (contDiffOn_succ_iff_hasFDerivWithinAt (n := (n : ℕ∞ω)) (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)).mpr
  intro x hx
  rw [insert_eq_of_mem hx]
  exact ⟨S, self_mem_nhdsWithin, by simp, G, hd, hG⟩

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_ChartDerivativeTrace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Continuous interior derivative data extend to the physical boundary
through an actual smooth chart. The physical domain need not be convex. -/
theorem hasFDerivWithinAt_of_chart_trace
    {Ω D S K : Set E} (hS : IsOpen S) (hc : Convex ℝ S)
    {G P : E → E} (hG : ContDiff ℝ 1 G) (hP : ContDiff ℝ 1 P)
    (hGD : MapsTo G (closure S) D) (hGΩ : MapsTo G S Ω)
    (hPK : MapsTo P K (closure S))
    {a : E} (hPa : P a ∈ closure S) (hK : K ∈ 𝓝[D] a)
    (hinv : (fun x => G (P x)) =ᶠ[𝓝 a] id)
    {f : E → F} {A : E → E →L[ℝ] F}
    (hf : ContinuousOn f D) (hA : ContinuousOn A D)
    (hd : ∀ x ∈ Ω, HasFDerivAt f (A x) x) :
    HasFDerivWithinAt f (A a) D a := by
  let B := fun z => (A (G z)).comp (fderiv ℝ G z)
  have hfG : ContinuousOn (fun z => f (G z)) (closure S) :=
    hf.comp hG.continuous.continuousOn hGD
  have hB : ContinuousOn B (closure S) :=
    (hA.comp hG.continuous.continuousOn hGD).clm_comp
      (hG.continuous_fderiv (by norm_num)).continuousOn
  have hdG : ∀ z ∈ S, HasFDerivAt (fun y => f (G y)) (B z) z := by
    intro z hz
    exact (hd (G z) (hGΩ hz)).comp z
      ((hG.differentiable (by norm_num) z).hasFDerivAt)
  have hclosed := hasFDerivWithinAt_closure_of_continuous_trace hS hc hfG hB hdG hPa
  have hcomposed := hclosed.comp a
    ((hP.differentiable (by norm_num) a).hasFDerivAt.hasFDerivWithinAt) hPK
  have hGP : G (P a) = a := hinv.eq_of_nhds
  have hlinear : (fderiv ℝ G (P a)).comp (fderiv ℝ P a) =
      ContinuousLinearMap.id ℝ E := by
    have hh := hinv.fderiv_eq (𝕜 := ℝ)
    change fderiv ℝ (G ∘ P) a = fderiv ℝ id a at hh
    rw [((hG.differentiable (by norm_num) (P a)).hasFDerivAt.comp a
      ((hP.differentiable (by norm_num) a).hasFDerivAt)).fderiv, fderiv_id] at hh
    exact hh
  have hder : (B (P a)).comp (fderiv ℝ P a) = A a := by
    dsimp [B]
    rw [ContinuousLinearMap.comp_assoc, hlinear, ContinuousLinearMap.comp_id, hGP]
  rw [hder] at hcomposed
  have he : (fun x => f (G (P x))) =ᶠ[𝓝 a] f := hinv.fun_comp f
  exact (hcomposed.congr_of_eventuallyEq
    (he.symm.filter_mono nhdsWithin_le_nhds) he.symm.eq_of_nhds).mono_of_mem_nhdsWithin hK

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_SlopeFromGradient
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]

omit [FiniteDimensional ℝ E] [Nontrivial E] in
theorem convex_closedHalfBall (v : E) : Convex ℝ (closedHalfBall v) := by
  intro x hx y hy a b ha hb hab
  refine ⟨?_, ?_⟩
  · have hx' : x ∈ Metric.closedBall (0 : E) 1 := by simpa using hx.1
    have hy' : y ∈ Metric.closedBall (0 : E) 1 := by simpa using hy.1
    simpa using (convex_closedBall (0 : E) 1) hx' hy' ha hb hab
  · simpa [inner_add_right, real_inner_smul_right] using
      add_nonneg (mul_nonneg ha hx.2) (mul_nonneg hb hy.2)

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Density
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The equation extends to the flat boundary by continuity.  Its prescribed
log density has a genuine Lipschitz bound in chart coordinates. -/

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set InnerProductSpace OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem flat_boundary_mem_closure_halfBall {v z : E} (hv : ‖v‖ = 1)
    (hz : ‖z‖ < 1) (hvz : inner ℝ v z = 0) : z ∈ closure (openHalfBall v) := by
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  let t := min ((1 - ‖z‖) / 2) (ε / 2)
  have ht : 0 < t := lt_min (by linarith) (by linarith)
  have ht1 : t ≤ (1 - ‖z‖) / 2 := min_le_left _ _
  have ht2 : t ≤ ε / 2 := min_le_right _ _
  refine ⟨z + t • v, ⟨?_, ?_⟩, ?_⟩
  · have hn : ‖t • v‖ = t := by simp [norm_smul, abs_of_pos ht, hv]
    exact (norm_add_le _ _).trans_lt (by rw [hn]; linarith)
  · simp only [inner_add_right, real_inner_smul_right, hvz, real_inner_self_eq_norm_sq, hv]
    nlinarith
  · have hn : dist (z + t • v) z = t := by
      simp [dist_eq_norm, norm_smul, abs_of_pos ht, hv]
    simpa only [dist_comm z] using (hn.trans_lt (by linarith : t < ε))

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_RegularDomainTrace
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter InnerProductSpace
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.PDE.Elliptic

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [FiniteDimensional ℝ E] [Nontrivial E] in
private theorem openHalfBall_open (v : E) : IsOpen (OAI.Analysis.PDE.Elliptic.openHalfBall v) :=
  (isOpen_lt continuous_norm continuous_const).inter
    (isOpen_lt continuous_const (innerSL ℝ v).continuous)

omit [FiniteDimensional ℝ E] [Nontrivial E] in
private theorem openHalfBall_convex (v : E) : Convex ℝ (OAI.Analysis.PDE.Elliptic.openHalfBall v) := by
  have he : OAI.Analysis.PDE.Elliptic.openHalfBall v = Metric.ball 0 1 ∩ (innerSL ℝ v) ⁻¹' Ioi 0 := by
    ext x
    simp [OAI.Analysis.PDE.Elliptic.openHalfBall, Metric.mem_ball, dist_zero_right]
  rw [he]
  exact (convex_ball _ _).inter ((convex_Ioi 0).linear_preimage (innerSL ℝ v).toLinearMap)

omit [FiniteDimensional ℝ E] [Nontrivial E] in
private theorem closure_openHalfBall_subset (v : E) :
    closure (OAI.Analysis.PDE.Elliptic.openHalfBall v) ⊆ OAI.Analysis.PDE.Elliptic.closedHalfBall v := by
  apply closure_minimal
  · intro x hx
    exact ⟨hx.1.le, hx.2.le⟩
  exact (isClosed_le continuous_norm continuous_const).inter
    (isClosed_le continuous_const (innerSL ℝ v).continuous)

omit [Nontrivial E] [FiniteDimensional ℝ E] in
private theorem mem_closure_openHalfBall {v z : E} (hv : ‖v‖ = 1)
    (hn : ‖z‖ < 1) (hi : 0 ≤ inner ℝ v z) : z ∈ closure (OAI.Analysis.PDE.Elliptic.openHalfBall v) := by
  rcases hi.eq_or_lt with he | hp
  · exact OAI.Analysis.PDE.Elliptic.flat_boundary_mem_closure_halfBall hv hn he.symm
  · exact subset_closure ⟨hn, hp⟩

omit [Nontrivial E] in
/-- On a regular C³ sublevel domain, continuous traces of the interior
derivative are the actual derivatives within the closed domain. No
convexity of the physical domain or smooth extension of f is assumed. -/
theorem hasFDerivWithinAt_regular_sublevel_of_continuous_trace
    {r : E → ℝ} (hr : ContDiff ℝ 3 r)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {f : E → F} {A : E → E →L[ℝ] F}
    (hf : ContinuousOn f {x | r x ≤ 0})
    (hA : ContinuousOn A {x | r x ≤ 0})
    (hd : ∀ x, r x < 0 → HasFDerivAt f (A x) x)
    {a : E} (ha : r a ≤ 0) :
    HasFDerivWithinAt f (A a) {x | r x ≤ 0} a := by
  by_cases hzero : r a = 0
  · obtain ⟨v, c, C, G, P, hv, hc, _, hG, hP, hG0, hchart⟩ :=
      OAI.Analysis.PDE.Elliptic.exists_bounded_normalized_chart hr a (hreg a hzero) isOpen_univ (mem_univ a)
    have hz : (0 : E) ∈ Metric.closedBall 0 2 := by simp
    obtain ⟨hPa, R, hR, V, hV, haV, _, hGP, hPV⟩ :=
      OAI.Analysis.PDE.Elliptic.exists_inverse_chart_neighborhood hP hG hG0 (hchart 0 hz).2.1
        (by norm_num : (0 : ℝ) < 1/2)
    have hball (z : E) (hz : ‖z‖ ≤ 1) : z ∈ Metric.closedBall 0 2 := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using (hz.trans (by norm_num : (1 : ℝ) ≤ 2))
    have hlevel (z : E) (hz : ‖z‖ ≤ 1) : r (G z) = -c * inner ℝ v z := by
      simpa only [hzero, sub_zero] using (hchart z (hball z hz)).2.2.1
    have hGD : MapsTo G (closure (OAI.Analysis.PDE.Elliptic.openHalfBall v)) {x | r x ≤ 0} := by
      intro z hz
      have hh := closure_openHalfBall_subset v hz
      change r (G z) ≤ 0
      rw [hlevel z hh.1]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) hh.2
    have hGΩ : MapsTo G (OAI.Analysis.PDE.Elliptic.openHalfBall v) {x | r x < 0} := by
      intro z hz
      change r (G z) < 0
      rw [hlevel z hz.1.le]
      exact mul_neg_of_neg_of_pos (neg_neg_of_pos hc) hz.2
    have hPK : MapsTo P (V ∩ {x | r x ≤ 0}) (closure (OAI.Analysis.PDE.Elliptic.openHalfBall v)) := by
      intro y hy
      have hn : ‖P y‖ < 1/2 := by
        simpa only [Metric.mem_ball, dist_zero_right] using hPV hy.1
      have hn1 : ‖P y‖ < 1 := hn.trans (by norm_num)
      apply mem_closure_openHalfBall hv hn1
      have hval := hlevel (P y) hn1.le
      rw [hGP y hy.1] at hval
      have hnonpos : r y ≤ 0 := hy.2
      nlinarith
    have hK : V ∩ {x | r x ≤ 0} ∈ 𝓝[{x | r x ≤ 0}] a :=
      inter_mem (mem_nhdsWithin_of_mem_nhds (hV.mem_nhds haV)) self_mem_nhdsWithin
    have hinv : (fun x => G (P x)) =ᶠ[𝓝 a] id := by
      filter_upwards [hV.mem_nhds haV] with x hx
      exact hGP x hx
    have hPclosure : P a ∈ closure (OAI.Analysis.PDE.Elliptic.openHalfBall v) := by
      rw [hPa]
      exact mem_closure_openHalfBall hv (by simp) (by simp)
    exact hasFDerivWithinAt_of_chart_trace (openHalfBall_open v) (openHalfBall_convex v)
      (hG.of_le (by norm_num)) (hP.of_le (by norm_num)) hGD hGΩ hPK hPclosure hK hinv hf hA hd
  · exact (hd a (lt_of_le_of_ne ha hzero)).hasFDerivWithinAt

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Closed_HigherRegularity
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Normed.Function.Holder

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

attribute [local instance] OAI.Analysis.PDE.Dirichlet.closedHigherFirstGroup
attribute [local instance] OAI.Analysis.PDE.Dirichlet.closedHigherFirstSpace
attribute [local instance] OAI.Analysis.PDE.Dirichlet.closedHigherSecondGroup
attribute [local instance] OAI.Analysis.PDE.Dirichlet.closedHigherSecondSpace
attribute [local instance] OAI.Analysis.PDE.Dirichlet.closedHigherThirdGroup
local instance closedHigherThirdSpace_r951f0e_1 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance closedHigherFourthGroup_r951f0e_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance closedHigherFourthSpace_r951f0e_1 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] F) := inferInstance
omit [Nontrivial E] in
/-- Continuous derivative traces give C³ regularity on the entire closed
regular domain, including nonconvex boundary patches. -/
theorem contDiffOn_three_regular_sublevel_of_continuous_traces
    {r : E → ℝ} (hr : ContDiff ℝ 3 r)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {f : E → F} {G : E → E →L[ℝ] F}
    {H : E → E →L[ℝ] E →L[ℝ] F}
    {T : E → E →L[ℝ] E →L[ℝ] E →L[ℝ] F}
    (hf : ContinuousOn f {x | r x ≤ 0}) (hG : ContinuousOn G {x | r x ≤ 0})
    (hH : ContinuousOn H {x | r x ≤ 0}) (hT : ContinuousOn T {x | r x ≤ 0})
    (hd₀ : ∀ x, r x < 0 → HasFDerivAt f (G x) x)
    (hd₁ : ∀ x, r x < 0 → HasFDerivAt G (H x) x)
    (hd₂ : ∀ x, r x < 0 → HasFDerivAt H (T x) x) :
    ContDiffOn ℝ 3 f {x | r x ≤ 0} := by
  have hH₁ : ContDiffOn ℝ 1 H {x | r x ≤ 0} :=
    contDiffOn_succ_of_derivative_field 0 (contDiffOn_zero.mpr hT)
      (fun x hx => hasFDerivWithinAt_regular_sublevel_of_continuous_trace hr hreg hH hT hd₂ hx)
  have hG₂ : ContDiffOn ℝ 2 G {x | r x ≤ 0} :=
    contDiffOn_succ_of_derivative_field 1 hH₁
      (fun x hx => hasFDerivWithinAt_regular_sublevel_of_continuous_trace hr hreg hG hH hd₁ hx)
  exact contDiffOn_succ_of_derivative_field 2 hG₂
    (fun x hx => hasFDerivWithinAt_regular_sublevel_of_continuous_trace hr hreg hf hG hd₀ hx)

omit [Nontrivial E] in
theorem contDiffOn_four_regular_sublevel_of_continuous_traces
    {r : E → ℝ} (hr : ContDiff ℝ 3 r)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {f : E → F} {G : E → E →L[ℝ] F}
    {H : E → E →L[ℝ] E →L[ℝ] F}
    {T : E → E →L[ℝ] E →L[ℝ] E →L[ℝ] F}
    {Q : E → E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] F}
    (hf : ContinuousOn f {x | r x ≤ 0}) (hG : ContinuousOn G {x | r x ≤ 0})
    (hH : ContinuousOn H {x | r x ≤ 0}) (hT : ContinuousOn T {x | r x ≤ 0})
    (hQ : ContinuousOn Q {x | r x ≤ 0})
    (hd₀ : ∀ x, r x < 0 → HasFDerivAt f (G x) x)
    (hd₁ : ∀ x, r x < 0 → HasFDerivAt G (H x) x)
    (hd₂ : ∀ x, r x < 0 → HasFDerivAt H (T x) x)
    (hd₃ : ∀ x, r x < 0 → HasFDerivAt T (Q x) x) :
    ContDiffOn ℝ 4 f {x | r x ≤ 0} := by
  have hG₃ : ContDiffOn ℝ 3 G {x | r x ≤ 0} :=
    contDiffOn_three_regular_sublevel_of_continuous_traces hr hreg hG hH hT hQ hd₁ hd₂ hd₃
  exact contDiffOn_succ_of_derivative_field 3 hG₃
    (fun x hx => hasFDerivWithinAt_regular_sublevel_of_continuous_trace hr hreg hf hG hd₀ hx)

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_LocalCompactness
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceHolderMap
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Metric Filter Topology
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

/-- Arzelà--Ascoli on a locally compact second-countable domain, with one
subsequence converging locally uniformly everywhere, not one subsequence
for each chosen compact set. -/
theorem exists_locally_uniform_limit_of_equicontinuous
    {E Y : Type*} [TopologicalSpace E] [LocallyCompactSpace E] [SecondCountableTopology E]
    [NormedAddCommGroup Y] [ProperSpace Y] [SecondCountableTopology Y]
    (u : ℕ → E → Y) (hu : ∀ k, Continuous (u k))
    {M : ℝ} (hbound : ∀ k x, ‖u k x‖ ≤ M) (heq : Equicontinuous u) :
    ∃ v : E → Y, Continuous v ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      TendstoLocallyUniformly (fun k ↦ u (φ k)) v atTop := by
  classical
  let f : ℕ → C(E, Y) := fun k ↦ ⟨u k, hu k⟩
  have hrange : ∀ g : Set.range f, ∃ k, g.val = f k := fun g ↦
    let ⟨k, hk⟩ := g.property
    ⟨k, hk.symm⟩
  choose j hj using hrange
  have heq' : Equicontinuous ((↑) : Set.range f → E → Y) := by
    convert heq.comp j using 1
    all_goals try with_reducible_and_instances rfl
    funext g x
    change g.val x = u (j g) x
    rw [hj g]
    rfl
  let : T2Space (UniformOnFun E Y {K | IsCompact K}) :=
    UniformOnFun.t2Space_of_covering (by
      apply eq_univ_iff_forall.mpr
      intro x
      exact mem_sUnion_of_mem (mem_singleton x) isCompact_singleton)
  have hclosed : IsClosedEmbedding (ContinuousMap.toUniformOnFunIsCompact :
      C(E, Y) → UniformOnFun E Y {K | IsCompact K}) :=
    ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isClosedEmbedding
  have hc : IsCompact (closure (range f)) :=
    ArzelaAscoli.isCompact_closure_of_isClosedEmbedding
      (F := ((↑) : C(E, Y) → E → Y)) (fun K hK ↦ hK) hclosed
      (fun K _ ↦ heq'.equicontinuousOn K) (by
        intro K hK x hx
        refine ⟨closedBall (0 : Y) M, isCompact_closedBall _ _, ?_⟩
        intro g hg
        obtain ⟨k, rfl⟩ := hg
        rw [mem_closedBall, dist_zero_right]
        exact hbound k x)
  obtain ⟨v, _, φ, hφ, hlim⟩ := hc.tendsto_subseq (fun k ↦ subset_closure (mem_range_self k))
  exact ⟨v, v.continuous, φ, hφ, ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp hlim⟩

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_LocalJetCompactness
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Metric Filter
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

theorem exists_three_locally_uniform_limits
    {E Y Z W : Type*} [PseudoMetricSpace E] [LocallyCompactSpace E] [SecondCountableTopology E]
    [NormedAddCommGroup Y] [ProperSpace Y] [SecondCountableTopology Y] [NormedAddCommGroup Z] [ProperSpace Z] [SecondCountableTopology Z]
    [NormedAddCommGroup W] [ProperSpace W] [SecondCountableTopology W]
    (f : ℕ → E → Y) (g : ℕ → E → Z) (h : ℕ → E → W)
    (hf : ∀ k, Continuous (f k)) (hg : ∀ k, Continuous (g k)) (hh : ∀ k, Continuous (h k))
    {A B C : ℝ} (hfB : ∀ k x, ‖f k x‖ ≤ A) (hgB : ∀ k x, ‖g k x‖ ≤ B)
    (hhB : ∀ k x, ‖h k x‖ ≤ C)
    (hfe : Equicontinuous f) (hge : Equicontinuous g) (hhe : Equicontinuous h) :
    ∃ (v : E → Y) (G : E → Z) (H : E → W),
      Continuous v ∧ Continuous G ∧ Continuous H ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      TendstoLocallyUniformly (fun k ↦ f (φ k)) v atTop ∧
      TendstoLocallyUniformly (fun k ↦ g (φ k)) G atTop ∧
      TendstoLocallyUniformly (fun k ↦ h (φ k)) H atTop := by
  let jet : ℕ → E → Y × Z × W := fun k x ↦ (f k x, g k x, h k x)
  have hc (k) : Continuous (jet k) := (hf k).prodMk ((hg k).prodMk (hh k))
  have hb (k x) : ‖jet k x‖ ≤ max A (max B C) :=
    max_le_max (hfB k x) (max_le_max (hgB k x) (hhB k x))
  have he : Equicontinuous jet := equicontinuous_pair hfe (equicontinuous_pair hge hhe)
  obtain ⟨w, hw, φ, hφ, hlim⟩ := exists_locally_uniform_limit_of_equicontinuous jet hc hb he
  refine ⟨fun x ↦ (w x).1, fun x ↦ (w x).2.1, fun x ↦ (w x).2.2,
    hw.fst, hw.snd.fst, hw.snd.snd, φ, hφ, ?_, ?_, ?_⟩
  · exact uniformContinuous_fst.comp_tendstoLocallyUniformly hlim
  · exact (uniformContinuous_fst.comp uniformContinuous_snd).comp_tendstoLocallyUniformly hlim
  · exact (uniformContinuous_snd.comp uniformContinuous_snd).comp_tendstoLocallyUniformly hlim


end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_LocalSolutionLimit
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Metric Filter
open scoped Topology Matrix ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore

theorem locally_uniform_limit_zeroExtend {E Y : Type*} [TopologicalSpace E]
    [UniformSpace Y] [Zero Y] {Ω : Set E} {u : ℕ → E → Y} {v : Ω → Y}
    (h : TendstoLocallyUniformly (fun k (x : Ω) ↦ u k x) v atTop) :
    TendstoLocallyUniformlyOn u (zeroExtend v) atTop Ω := by
  rw [tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe]
  have heq : (zeroExtend v) ∘ ((↑) : Ω → E) = v := by
    funext x
    exact zeroExtend_apply v x.property
  rw [heq]
  exact h

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_ThirdDerivativeLimit
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

/-- The third derivative of the actual value limit is identified by
locally uniform convergence of the full third-order jet. -/
theorem third_fderiv_of_locally_uniform_limit
    {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {Ω : Set E} (hΩ : IsOpen Ω) {u : ℕ → E → Y} {v : E → Y}
    {G : E → E →L[ℝ] Y} {H : E → E →L[ℝ] E →L[ℝ] Y}
    {T : E → E →L[ℝ] E →L[ℝ] E →L[ℝ] Y}
    (hu : ∀ k, ContDiff ℝ 3 (u k))
    (hv : ∀ x ∈ Ω, Tendsto (fun k => u k x) atTop (𝓝 (v x)))
    (hG : TendstoLocallyUniformlyOn (fun k => fderiv ℝ (u k)) G atTop Ω)
    (hH : TendstoLocallyUniformlyOn (fun k => fderiv ℝ (fderiv ℝ (u k))) H atTop Ω)
    (hT : TendstoLocallyUniformlyOn (fun k => fderiv ℝ (fderiv ℝ (fderiv ℝ (u k)))) T atTop Ω) :
    ∀ x ∈ Ω, fderiv ℝ (fderiv ℝ (fderiv ℝ v)) x = T x := by
  have htwo := second_fderiv_of_locally_uniform_limit hΩ
    (fun k => (hu k).of_le (by norm_num)) hv hG hH
  have hd (x) (hx : x ∈ Ω) : HasFDerivAt H (T x) x :=
    hasFDerivAt_of_tendstoLocallyUniformlyOn hΩ hT
      (fun k x _ => ((((hu k).fderiv_right (m := 2) (by norm_num)).fderiv_right
        (m := 1) (by norm_num)).differentiable (by norm_num) x).hasFDerivAt)
      (fun x hx => hH.tendsto_at hx) hx
  intro x hx
  have he : fderiv ℝ (fderiv ℝ v) =ᶠ[𝓝 x] H :=
    Filter.eventually_of_mem (hΩ.mem_nhds hx) (fun y hy => (htwo y hy).2)
  exact he.fderiv_eq.trans (hd x hx).fderiv

theorem contDiffOn_three_of_locally_uniform_derivatives
    {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {Ω : Set E} (hΩ : IsOpen Ω) {u : ℕ → E → Y} {v : E → Y}
    {G : E → E →L[ℝ] Y} {H : E → E →L[ℝ] E →L[ℝ] Y}
    {T : E → E →L[ℝ] E →L[ℝ] E →L[ℝ] Y}
    (hu : ∀ k, ContDiff ℝ 3 (u k))
    (hv : ∀ x ∈ Ω, Tendsto (fun k => u k x) atTop (𝓝 (v x)))
    (hG : TendstoLocallyUniformlyOn (fun k => fderiv ℝ (u k)) G atTop Ω)
    (hH : TendstoLocallyUniformlyOn (fun k => fderiv ℝ (fderiv ℝ (u k))) H atTop Ω)
    (hT : TendstoLocallyUniformlyOn (fun k => fderiv ℝ (fderiv ℝ (fderiv ℝ (u k)))) T atTop Ω) :
    ContDiffOn ℝ 3 v Ω := by
  have hv' (x) (hx : x ∈ Ω) : HasFDerivAt v (G x) x :=
    hasFDerivAt_of_tendstoLocallyUniformlyOn hΩ hG
      (fun k x _ => ((hu k).differentiable (by norm_num) x).hasFDerivAt) hv hx
  have hGtwo : ContDiffOn ℝ 2 G Ω :=
    contDiffOn_two_of_locally_uniform_derivatives hΩ
      (fun k => (hu k).fderiv_right (by norm_num)) (fun x hx => hG.tendsto_at hx) hH hT
  change ContDiffOn ℝ (2+1) v Ω
  rw [contDiffOn_succ_iff_fderiv_of_isOpen hΩ]
  exact ⟨fun x hx => (hv' x hx).differentiableAt.differentiableWithinAt, by simp,
    hGtwo.congr (fun x hx => (hv' x hx).fderiv)⟩

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Boundary_Lipschitz
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Metric
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.PDE.Elliptic

/-- A uniform derivative bound on a regular closed sublevel gives a local
Lipschitz bound there. This uses the convex flattened half-ball and never
assumes that the physical sublevel is convex. -/
theorem lipschitz_near_regular_sublevel {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {r : E → ℝ} (hr : ContDiff ℝ 3 r) (x : E)
    (hrx : r x = 0) (hreg : fderiv ℝ r x ≠ 0) {M : ℝ} (hM : 0 ≤ M) :
    ∃ ρ L : ℝ, 0 < ρ ∧ 0 < L ∧ ∀ f : E → F, ContDiff ℝ 1 f →
      (∀ z, r z ≤ 0 → ‖fderiv ℝ f z‖ ≤ M) →
      ∀ y ∈ closedBall x ρ, r y ≤ 0 → ∀ z ∈ closedBall x ρ, r z ≤ 0 →
        ‖f y - f z‖ ≤ L * ‖y - z‖ := by
  obtain ⟨v, c, C, G, P, hv, hc, hC, hG, hP, hG0, hchart⟩ :=
    OAI.Analysis.PDE.Elliptic.exists_bounded_normalized_chart hr x hreg isOpen_univ (mem_univ x)
  obtain ⟨ρ, Cp, hρ, hCp, hcover, hLip⟩ := OAI.Analysis.PDE.Elliptic.exists_chart_coverage hP hG hG0
    (hchart 0 (by simp)).2.1
  have hC0 : 0 ≤ C := le_trans (by norm_num) hC
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have hlarge (q : E) (hq : q ∈ OAI.Analysis.PDE.Elliptic.closedHalfBall v) : q ∈ closedBall (0 : E) 2 := by
    simp only [mem_closedBall, dist_zero_right]
    linarith [hq.1]
  have hlevel (q : E) (hq : q ∈ OAI.Analysis.PDE.Elliptic.closedHalfBall v) : r (G q) ≤ 0 := by
    have hh := (hchart q (hlarge q hq)).2.2.1
    rw [hrx, sub_zero] at hh
    rw [hh]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) hq.2
  have hcoord (y : E) (hy : y ∈ closedBall x ρ) (hry : r y ≤ 0) : P y ∈ OAI.Analysis.PDE.Elliptic.closedHalfBall v := by
    have hpy := (hcover y hy).2
    have hpy2 : P y ∈ closedBall (0 : E) 2 := by
      simp only [mem_closedBall, dist_zero_right]
      linarith
    have hh := (hchart (P y) hpy2).2.2.1
    rw [(hcover y hy).1, hrx, sub_zero] at hh
    exact ⟨by linarith, by nlinarith⟩
  refine ⟨ρ, (M + 1) * C * Cp, hρ, by positivity, ?_⟩
  intro f hf hDf y hy hry z hz hrz
  have hdiff (q : E) (_ : q ∈ OAI.Analysis.PDE.Elliptic.closedHalfBall v) : DifferentiableAt ℝ (f ∘ G) q :=
    (hf.differentiable (by norm_num) (G q)).comp q (hG.differentiable (by norm_num) q)
  have hbound (q : E) (hq : q ∈ OAI.Analysis.PDE.Elliptic.closedHalfBall v) : ‖fderiv ℝ (f ∘ G) q‖ ≤ M * C := by
    rw [fderiv_comp q (hf.differentiable (by norm_num) (G q)) (hG.differentiable (by norm_num) q)]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (hDf (G q) (hlevel q hq)) (hchart q (hlarge q hq)).2.2.2.1
        (norm_nonneg _) hM)
  have hraw := Convex.norm_image_sub_le_of_norm_fderiv_le hdiff hbound (OAI.Analysis.PDE.Elliptic.convex_closedHalfBall v)
    (hcoord z hz hrz) (hcoord y hy hry)
  change ‖f (G (P y)) - f (G (P z))‖ ≤ M * C * ‖P y - P z‖ at hraw
  rw [(hcover y hy).1, (hcover z hz).1] at hraw
  calc
    ‖f y - f z‖ ≤ M * C * ‖P y - P z‖ := hraw
    _ ≤ M * C * (Cp * ‖y - z‖) := mul_le_mul_of_nonneg_left (hLip y hy z hz) (mul_nonneg hM hC0)
    _ ≤ (M + 1) * C * Cp * ‖y - z‖ := by nlinarith [mul_nonneg (mul_nonneg hC0 hCp.le) (norm_nonneg (y - z))]

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Closed_Equicontinuity
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Metric
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

theorem lipschitz_near_closed_sublevel {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {r : E → ℝ} (hr : ContDiff ℝ 3 r)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (x : E) (hx : r x ≤ 0) {M : ℝ} (hM : 0 ≤ M) :
    ∃ ρ L : ℝ, 0 < ρ ∧ 0 < L ∧ ∀ f : E → F, ContDiff ℝ 1 f →
      (∀ z, r z ≤ 0 → ‖fderiv ℝ f z‖ ≤ M) →
      ∀ y ∈ closedBall x ρ, r y ≤ 0 → ∀ z ∈ closedBall x ρ, r z ≤ 0 →
        ‖f y - f z‖ ≤ L * ‖y - z‖ := by
  by_cases hzero : r x = 0
  · exact lipschitz_near_regular_sublevel hr x hzero (hreg x hzero) hM
  have hneg : r x < 0 := lt_of_le_of_ne hx hzero
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
    ((isOpen_lt hr.continuous continuous_const).mem_nhds hneg)
  have hclosed : ∀ y ∈ closedBall x (ε / 2), r y ≤ 0 := by
    intro y hy
    exact (hball (closedBall_subset_ball (by linarith : ε / 2 < ε) hy)).le
  refine ⟨ε / 2, M + 1, by positivity, by positivity, ?_⟩
  intro f hf hDf y hy _ z hz _
  have hh := Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun q (_ : q ∈ closedBall x (ε / 2)) ↦ hf.differentiable (by norm_num) q)
    (fun q hq ↦ hDf q (hclosed q hq)) (convex_closedBall x (ε / 2)) hz hy
  exact hh.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

/-- Actual first derivative bounds give equicontinuity right up to a
regular physical boundary, without a global convexity assumption. -/
theorem equicontinuous_regular_sublevel {E F J : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {r : E → ℝ} (hr : ContDiff ℝ 3 r)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (f : J → E → F) (hf : ∀ j, ContDiff ℝ 1 (f j)) {M : ℝ} (hM : 0 ≤ M)
    (hDf : ∀ j z, r z ≤ 0 → ‖fderiv ℝ (f j) z‖ ≤ M) :
    Equicontinuous (fun j (x : {x | r x ≤ 0}) ↦ f j x) := by
  intro x
  rw [Metric.equicontinuousAt_iff]
  intro ε hε
  obtain ⟨ρ, L, hρ, hL, hb⟩ := lipschitz_near_closed_sublevel (F := F) hr hreg x x.property hM
  refine ⟨min ρ (ε / L), lt_min hρ (div_pos hε hL), ?_⟩
  intro y hy j
  have hyρ : y.val ∈ closedBall x.val ρ := by
    have hh := hy.trans_le (min_le_left ρ (ε / L))
    simpa only [mem_closedBall, Subtype.dist_eq, dist_comm] using hh.le
  have hh := hb (f j) (hf j) (hDf j) x (by simpa using hρ.le) x.property y hyρ y.property
  have hnear : dist x.val y.val < ε / L := by
    simpa only [Subtype.dist_eq, dist_comm] using hy.trans_le (min_le_right ρ (ε / L))
  have hsmall : L * dist x.val y.val < ε := by
    have h := (lt_div_iff₀ hL).mp hnear
    simpa only [mul_comm] using h
  exact (show dist (f j x) (f j y) ≤ L * dist x.val y.val by
    simpa only [dist_eq_norm] using hh).trans_lt hsmall

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_ThirdJetCompactness
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceHolderMap _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Metric Filter
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]

attribute [local instance] OAI.Analysis.PDE.Dirichlet.thirdCompactFirstGroup
attribute [local instance] OAI.Analysis.PDE.Dirichlet.thirdCompactFirstSpace
attribute [local instance] OAI.Analysis.PDE.Dirichlet.thirdCompactSecondGroup
attribute [local instance] OAI.Analysis.PDE.Dirichlet.thirdCompactSecondSpace
attribute [local instance] OAI.Analysis.PDE.Dirichlet.thirdCompactThirdGroup
attribute [local instance] OAI.Analysis.PDE.Dirichlet.thirdCompactThirdSpace
/-- One subsequence retains all four levels of the actual third-order
jet on the entire closed regular domain, including its boundary. Only
the highest jet needs a Hölder bound. -/
theorem exists_third_jet_locally_uniform_limit_on_closed_domain
    {r : E → ℝ} (hr : ContDiff ℝ 3 r)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (u : ℕ → E → ℝ) (hu : ∀ k, ContDiff ℝ 3 (u k))
    {α C M₀ M₁ M₂ M₃ : ℝ} (hα : 0 < α)
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hM₃ : 0 ≤ M₃)
    (h₀ : ∀ k x, r x ≤ 0 → ‖u k x‖ ≤ M₀)
    (h₁ : ∀ k x, r x ≤ 0 → ‖fderiv ℝ (u k) x‖ ≤ M₁)
    (h₂ : ∀ k x, r x ≤ 0 → ‖fderiv ℝ (fderiv ℝ (u k)) x‖ ≤ M₂)
    (h₃ : ∀ k x, r x ≤ 0 → ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (u k))) x‖ ≤ M₃)
    (hholder : ∀ k x, r x ≤ 0 → ∀ y, r y ≤ 0 →
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (u k))) x -
        fderiv ℝ (fderiv ℝ (fderiv ℝ (u k))) y‖ ≤ C*dist x y^α) :
    ∃ (v : {x | r x ≤ 0} → ℝ)
      (G : {x | r x ≤ 0} → E →L[ℝ] ℝ)
      (H : {x | r x ≤ 0} → E →L[ℝ] E →L[ℝ] ℝ)
      (T : {x | r x ≤ 0} → E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ),
      Continuous v ∧ Continuous G ∧ Continuous H ∧ Continuous T ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        TendstoLocallyUniformly (fun k (x : {x | r x ≤ 0}) => u (φ k) x) v atTop ∧
        TendstoLocallyUniformly (fun k (x : {x | r x ≤ 0}) => fderiv ℝ (u (φ k)) x) G atTop ∧
        TendstoLocallyUniformly (fun k (x : {x | r x ≤ 0}) => fderiv ℝ (fderiv ℝ (u (φ k))) x) H atTop ∧
        TendstoLocallyUniformly (fun k (x : {x | r x ≤ 0}) => fderiv ℝ (fderiv ℝ (fderiv ℝ (u (φ k)))) x) T atTop ∧
        (∀ x, ‖T x‖ ≤ M₃) ∧ (∀ x y, ‖T x-T y‖ ≤ C*dist x y^α) := by
  let D := {x | r x ≤ 0}
  let : LocallyCompactSpace D := (isClosed_le hr.continuous continuous_const).locallyCompactSpace
  have hD₁ (k) : ContDiff ℝ 2 (fderiv ℝ (u k)) := (hu k).fderiv_right (by norm_num)
  have hD₂ (k) : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ (u k))) := (hD₁ k).fderiv_right (by norm_num)
  have hD₃ (k) : ContDiff ℝ 0 (fderiv ℝ (fderiv ℝ (fderiv ℝ (u k)))) :=
    (hD₂ k).fderiv_right (by norm_num)
  have he₀ := equicontinuous_regular_sublevel hr hreg u
    (fun k => (hu k).of_le (by norm_num)) hM₁ h₁
  have he₁ := equicontinuous_regular_sublevel hr hreg (fun k => fderiv ℝ (u k))
    (fun k => (hD₁ k).of_le (by norm_num)) hM₂ h₂
  have he₂ := equicontinuous_regular_sublevel hr hreg (fun k => fderiv ℝ (fderiv ℝ (u k)))
    hD₂ hM₃ h₃
  have he₃ : Equicontinuous (fun k (x : D) => fderiv ℝ (fderiv ℝ (fderiv ℝ (u k))) x) :=
    equicontinuous_of_uniform_holder
      (u := fun k (x : D) => fderiv ℝ (fderiv ℝ (fderiv ℝ (u k))) x) hα
      (fun k (x : D) (y : D) => hholder k x x.property y y.property)
  obtain ⟨vG, H, T, hvG, hH, hT, φ, hφ, hvGlim, hHlim, hTlim⟩ :=
    exists_three_locally_uniform_limits
      (fun k (x : D) => (u k x, fderiv ℝ (u k) x))
      (fun k (x : D) => fderiv ℝ (fderiv ℝ (u k)) x)
      (fun k (x : D) => fderiv ℝ (fderiv ℝ (fderiv ℝ (u k))) x)
      (fun k => ((hu k).continuous.comp continuous_subtype_val).prodMk
        ((hD₁ k).continuous.comp continuous_subtype_val))
      (fun k => (hD₂ k).continuous.comp continuous_subtype_val)
      (fun k => (hD₃ k).continuous.comp continuous_subtype_val)
      (fun k x => max_le_max (h₀ k x x.property) (h₁ k x x.property))
      (fun k x => h₂ k x x.property) (fun k x => h₃ k x x.property)
      (equicontinuous_pair he₀ he₁) he₂ he₃
  have hTpoint (x : D) :
      Tendsto (fun k => fderiv ℝ (fderiv ℝ (fderiv ℝ (u (φ k)))) x)
        atTop (𝓝 (T x)) := by
    have h := (locally_uniform_limit_zeroExtend hTlim).tendsto_at x.property
    simpa only [zeroExtend_apply T x.property] using h
  refine ⟨fun x => (vG x).1, fun x => (vG x).2, H, T,
    hvG.fst, hvG.snd, hH, hT, φ, hφ,
    uniformContinuous_fst.comp_tendstoLocallyUniformly hvGlim,
    uniformContinuous_snd.comp_tendstoLocallyUniformly hvGlim, hHlim, hTlim, ?_, ?_⟩
  · intro x
    exact le_of_tendsto ((hTpoint x).norm)
      (Eventually.of_forall (fun k => h₃ (φ k) x x.property))
  · intro x y
    exact le_of_tendsto (((hTpoint x).sub (hTpoint y)).norm)
      (Eventually.of_forall (fun k => hholder (φ k) x x.property y y.property))

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Closed_ThirdLimit
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Normed.Function.Holder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]

attribute [local instance] OAI.Analysis.PDE.Dirichlet.closedThirdFirstGroup
attribute [local instance] OAI.Analysis.PDE.Dirichlet.closedThirdFirstSpace
attribute [local instance] OAI.Analysis.PDE.Dirichlet.closedThirdSecondGroup
attribute [local instance] OAI.Analysis.PDE.Dirichlet.closedThirdSecondSpace
attribute [local instance] OAI.Analysis.PDE.Dirichlet.closedThirdThirdGroup
attribute [local instance] OAI.Analysis.PDE.Dirichlet.closedThirdThirdSpace
/-- A uniform third-jet estimate survives in the actual pointwise limit
as a Hölder field on the closed domain, with the original exponent. Its
interior values are proved to be the third derivatives of that limit. -/
theorem exists_closed_third_derivative_of_uniform_bound
    {r : E → ℝ} (hr : ContDiff ℝ 3 r)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (u : ℕ → E → ℝ) (hu : ∀ k, ContDiff ℝ 3 (u k))
    (v : E → ℝ)
    (hv : ∀ x, r x < 0 → Tendsto (fun k => u k x) atTop (𝓝 (v x)))
    {α C M₀ M₁ M₂ M₃ : ℝ} (hα : 0 < α)
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hM₃ : 0 ≤ M₃)
    (h₀ : ∀ k x, r x ≤ 0 → ‖u k x‖ ≤ M₀)
    (h₁ : ∀ k x, r x ≤ 0 → ‖fderiv ℝ (u k) x‖ ≤ M₁)
    (h₂ : ∀ k x, r x ≤ 0 → ‖fderiv ℝ (fderiv ℝ (u k)) x‖ ≤ M₂)
    (h₃ : ∀ k x, r x ≤ 0 → ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (u k))) x‖ ≤ M₃)
    (hholder : ∀ k x, r x ≤ 0 → ∀ y, r y ≤ 0 →
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (u k))) x -
        fderiv ℝ (fderiv ℝ (fderiv ℝ (u k))) y‖ ≤ C*dist x y^α) :
    ContDiffOn ℝ 3 v {x | r x < 0} ∧
      ∃ T : OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α,
        ‖T‖ ≤ max M₃ C ∧ ∀ x (hx : r x < 0),
          OAI.Analysis.Normed.Function.Holder.HolderMap.value T ⟨x, hx.le⟩ = fderiv ℝ (fderiv ℝ (fderiv ℝ v)) x := by
  obtain ⟨_, G, H, T, _, _, _, hT, φ, hφ, _, hGlim, hHlim, hTlim, hTn, hTh⟩ :=
    exists_third_jet_locally_uniform_limit_on_closed_domain hr hreg u hu hα
      hM₁ hM₂ hM₃ h₀ h₁ h₂ h₃ hholder
  have hΩ : IsOpen {x | r x < 0} := isOpen_lt hr.continuous continuous_const
  have hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0} := by
    intro x hx
    change r x < 0 at hx
    change r x ≤ 0
    exact hx.le
  have hGΩ : TendstoLocallyUniformlyOn (fun k => fderiv ℝ (u (φ k)))
      (zeroExtend G) atTop {x | r x < 0} :=
    (locally_uniform_limit_zeroExtend hGlim).mono hΩD
  have hHΩ : TendstoLocallyUniformlyOn (fun k => fderiv ℝ (fderiv ℝ (u (φ k))))
      (zeroExtend H) atTop {x | r x < 0} :=
    (locally_uniform_limit_zeroExtend hHlim).mono hΩD
  have hTΩ : TendstoLocallyUniformlyOn (fun k => fderiv ℝ (fderiv ℝ (fderiv ℝ (u (φ k)))))
      (zeroExtend T) atTop {x | r x < 0} :=
    (locally_uniform_limit_zeroExtend hTlim).mono hΩD
  have hvφ : ∀ x ∈ {x | r x < 0}, Tendsto (fun k => u (φ k) x) atTop (𝓝 (v x)) :=
    fun x hx => (hv x hx).comp hφ.tendsto_atTop
  have hd := third_fderiv_of_locally_uniform_limit hΩ (fun k => hu (φ k)) hvφ hGΩ hHΩ hTΩ
  refine ⟨contDiffOn_three_of_locally_uniform_derivatives hΩ (fun k => hu (φ k)) hvφ hGΩ hHΩ hTΩ, ?_⟩
  let Q := max M₃ C
  have hQ : 0 ≤ Q := hM₃.trans (le_max_left _ _)
  let T₀ : {x | r x ≤ 0} →ᵇ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
    BoundedContinuousFunction.ofNormedAddCommGroup T hT M₃ hTn
  have hh : ∀ x y, ‖T₀ x-T₀ y‖ ≤ Q*dist x y^α := by
    intro x y
    exact (hTh x y).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Real.rpow_nonneg dist_nonneg _))
  let W := OAI.Analysis.Normed.Function.Holder.HolderMap.ofBounded hα.le T₀ hh
  have hWn : ‖W‖ ≤ Q := by
    apply (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_ofBounded_le hα.le T₀ hQ hh).trans
    apply max_le _ le_rfl
    exact (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le hT hM₃ hTn).trans
      (le_max_left _ _)
  refine ⟨W, hWn, ?_⟩
  intro x hx
  change T ⟨x, hx.le⟩ = _
  exact (zeroExtend_apply T hx.le).symm.trans (hd x hx).symm

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Path_ThirdLimit
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_apply _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_castSucc _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_last _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_apply _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_last _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_castSucc _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_last _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_bilinear _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_bilinearCLM _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_constant _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_finiteProduct _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_listProduct _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_pair _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_sum _root_.OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace.value_lowerHalf _root_.OAI.Analysis.Normed.Function.Holder.fieldEvaluation_apply _root_.OAI.Analysis.Normed.Function.Holder.value_mooreDetField _root_.OAI.Analysis.Normed.Function.Holder.value_pfaffianField _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply _root_.OAI.Analysis.PDE.Concentration.physicalCellLatticeMap_apply _root_.OAI.Analysis.PDE.Concentration.spatialCellLatticeMap_apply _root_.OAI.Analysis.PDE.Dirichlet.coefficientReindex_apply _root_.OAI.Analysis.PDE.Dirichlet.mooreCoefficientJetMap_actual _root_.OAI.Analysis.PDE.Elliptic.value_holderEvaluate _root_.OAI.Analysis.PDE.Elliptic.value_scalarHolderMul _root_.OAI.Analysis.PDE.Schauder.SupportedHolder.value_add _root_.OAI.Analysis.PDE.Schauder.SupportedHolder.value_smul _root_.OAI.Analysis.PDE.Schauder.affineDriftHolder_value _root_.OAI.Analysis.PDE.Schauder.affineGradientHolder_value _root_.OAI.Analysis.PDE.Schauder.compactBoundaryLiftEvaluation_apply _root_.OAI.Analysis.PDE.Schauder.compactC1Holder_value _root_.OAI.Analysis.PDE.Schauder.cutoffFirstHolder_value _root_.OAI.Analysis.PDE.Schauder.cutoffSecondHolder_value _root_.OAI.Analysis.PDE.Schauder.differenceHolder_value _root_.OAI.Analysis.PDE.Schauder.globalC2Evaluation_apply _root_.OAI.Analysis.PDE.Schauder.holderAffinePullback_value _root_.OAI.Analysis.PDE.Schauder.holderGradientEvaluation_value _root_.OAI.Analysis.PDE.Schauder.holderIsometricPullback_apply _root_.OAI.Analysis.PDE.Schauder.holderLinearAffinePullback_value _root_.OAI.Analysis.PDE.Schauder.holderMultiply_value _root_.OAI.Analysis.PDE.Schauder.holderTranslation_value _root_.OAI.Analysis.PDE.Schauder.matrixEntryHolder_value _root_.OAI.Analysis.PDE.Schauder.normalizedHolderCoefficient_value _root_.OAI.Analysis.PDE.Schauder.regularizedTraceEvaluation_apply _root_.OAI.Analysis.PDE.Schauder.value_holderTranspose _root_.OAI.Analysis.PDE.Schauder.value_transformedHessianField
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Module Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local notation "E" => CoordinateSpace n 4

attribute [local instance] OAI.Analysis.PDE.Dirichlet.pathThirdFirstGroup
attribute [local instance] OAI.Analysis.PDE.Dirichlet.pathThirdFirstSpace
attribute [local instance] OAI.Analysis.PDE.Dirichlet.pathThirdSecondGroup
attribute [local instance] OAI.Analysis.PDE.Dirichlet.pathThirdSecondSpace
attribute [local instance] OAI.Analysis.PDE.Dirichlet.pathThirdThirdGroup
attribute [local instance] OAI.Analysis.PDE.Dirichlet.pathThirdThirdSpace
/-- Uniform bounds on the retained smooth solutions give a genuine
closed-domain third-derivative trace for the existing Banach path limit.
No convergence of third derivatives is assumed. -/
theorem BanachPathLimit.exists_closed_third_derivative
    (hn : 1 ≤ n) {e : E ≃L[ℝ] P × V} {lat : Basis ι ℝ P}
    {r B₀ F₀ F₁ : E → ℝ}
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {β t : ℝ}
    {s : ℕ → SmoothPathSolution e lat r B₀ F₀ F₁}
    (L : BanachPathLimit e lat r B₀ F₀ F₁ hΩD β s t)
    (hr : ContDiff ℝ 3 r) (hB₀ : ContDiff ℝ 3 B₀)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {α C M₀ M₁ M₂ M₃ : ℝ} (hα : 0 < α)
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hM₃ : 0 ≤ M₃)
    (h₀ : ∀ j x, r x ≤ 0 → ‖B₀ x+(s j).u x‖ ≤ M₀)
    (h₁ : ∀ j x, r x ≤ 0 → ‖fderiv ℝ (fun y => B₀ y+(s j).u y) x‖ ≤ M₁)
    (h₂ : ∀ j x, r x ≤ 0 → ‖fderiv ℝ (fderiv ℝ (fun y => B₀ y+(s j).u y)) x‖ ≤ M₂)
    (h₃ : ∀ j x, r x ≤ 0 →
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => B₀ y+(s j).u y))) x‖ ≤ M₃)
    (hholder : ∀ j x, r x ≤ 0 → ∀ y, r y ≤ 0 →
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fun z => B₀ z+(s j).u z))) x -
        fderiv ℝ (fderiv ℝ (fderiv ℝ (fun z => B₀ z+(s j).u z))) y‖ ≤ C*dist x y^α) :
    ∃ T : OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α,
      ‖T‖ ≤ max M₃ C ∧ ∀ x (hx : r x < 0),
        OAI.Analysis.Normed.Function.Holder.HolderMap.value T ⟨x, hx.le⟩ =
          fderiv ℝ (fderiv ℝ (fderiv ℝ (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value L.value)))) x := by
  let : NeZero n := ⟨by omega⟩
  have hu (j : ℕ) : ContDiff ℝ 3 (fun x => B₀ x+(s (L.subsequence j)).u x) :=
    hB₀.add ((s (L.subsequence j)).smooth.of_le (by norm_num))
  have hv (x : E) (hx : r x < 0) :
      Tendsto (fun j => B₀ x+(s (L.subsequence j)).u x) atTop
        (𝓝 (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value L.value) x)) := by
    rw [OAI.Analysis.Normed.Function.Holder.boundedZeroExtension_apply (OAI.Analysis.Normed.Function.Holder.C2Holder.value L.value) (x := x) hx.le]
    exact L.converges ⟨x, hx.le⟩
  exact (exists_closed_third_derivative_of_uniform_bound hr hreg _ hu _ hv hα
    hM₁ hM₂ hM₃ (fun j => h₀ (L.subsequence j)) (fun j => h₁ (L.subsequence j))
    (fun j => h₂ (L.subsequence j)) (fun j => h₃ (L.subsequence j))
    (fun j => hholder (L.subsequence j))).2

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Periodic_SmoothJetBounds
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter Module Metric
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A C¹ map has a finite Hölder bound of every exponent at most one on
each compact set, without assuming the compact set is convex. -/
theorem smooth_jet_compact_holder_bound
    (f : E → F) (hf : ContDiff ℝ 1 f) {K : Set E} (hK : IsCompact K)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ (∀ x ∈ K, ‖f x‖ ≤ C) ∧
      ∀ x ∈ K, ∀ y ∈ K, ‖f x-f y‖ ≤ C*dist x y^α := by
  obtain ⟨R,hR⟩ := hK.exists_bound_of_continuousOn continuous_id.continuousOn
  have hsub : K ⊆ closedBall (0 : E) R := by
    intro x hx
    simpa only [mem_closedBall,dist_zero_right,id_eq] using hR x hx
  obtain ⟨L,hL⟩ := hf.contDiffOn.exists_lipschitzOnWith (by norm_num)
    (convex_closedBall (0 : E) R) (isCompact_closedBall (0 : E) R)
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn hf.continuous.continuousOn
  let U := max M 0
  have hU : 0 ≤ U := le_max_right _ _
  have hU' x (hx : x ∈ K) : ‖f x‖ ≤ U := (hM x hx).trans (le_max_left _ _)
  refine ⟨(L : ℝ)+2*U+1,by positivity,?_,?_⟩
  · intro x hx
    exact (hU' x hx).trans (by nlinarith [L.coe_nonneg])
  · intro x hx y hy
    by_cases hd : dist x y ≤ 1
    · have hp := Real.self_le_rpow_of_le_one dist_nonneg hd hα1
      have hxy : ‖f x-f y‖ ≤ (L : ℝ)*dist x y := by
        simpa only [dist_eq_norm] using hL.dist_le_mul x (hsub hx) y (hsub hy)
      exact hxy.trans ((mul_le_mul_of_nonneg_left hp L.coe_nonneg).trans
        (mul_le_mul_of_nonneg_right (by nlinarith) (Real.rpow_nonneg dist_nonneg α)))
    · have hp : 1 ≤ dist x y^α := Real.one_le_rpow (le_of_not_ge hd) hα
      have hb : ‖f x-f y‖ ≤ 2*U := (norm_sub_le _ _).trans (by linarith [hU' x hx,hU' y hy])
      calc
        _ ≤ 2*U := hb
        _ ≤ 2*U*(dist x y)^α := by nlinarith
        _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith [L.coe_nonneg]) (Real.rpow_nonneg dist_nonneg α)

variable {P V ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

theorem periodic_smooth_jet_holder_bound
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r : E → ℝ} (hr : Continuous r) (hrp : LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (f : E → F) (hf : ContDiff ℝ 1 f) (hfp : LatticePeriodic e b f)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ (∀ x, r x ≤ 0 → ‖f x‖ ≤ C) ∧
      ∀ x, r x ≤ 0 → ∀ y, r y ≤ 0 → ‖f x-f y‖ ≤ C*dist x y^α := by
  obtain ⟨C,hC,hCB,hCH⟩ := OAI.Analysis.Calculus.Coefficients.periodic_global_bound_holder_of_compact_bounds
    e b hK hr hrp hbounded (fun _ : ℕ ↦ f) (fun _ ↦ hfp) hα (by
      intro S hS
      obtain ⟨M,hM,hMB,hMH⟩ := smooth_jet_compact_holder_bound f hf hS hα hα1
      exact ⟨M,hM,fun _ ↦ hMB,fun _ ↦ hMH⟩)
  exact ⟨C,hC,hCB 0,hCH 0⟩

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Periodic_HigherJet
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.secondOrderCLM_apply _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_action _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_actionCLM _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_bilinear _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_bilinearCLM _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_constant _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_finiteProduct _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_listProduct _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_lowerHalf _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_map _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_mapCLM _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_pair _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_sum _root_.OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace.value_lowerHalf _root_.OAI.Analysis.Normed.Function.Holder.fieldEvaluation_apply _root_.OAI.Analysis.Normed.Function.Holder.value_mooreDetField _root_.OAI.Analysis.Normed.Function.Holder.value_pfaffianField _root_.OAI.Analysis.PDE.Dirichlet.coefficientReindex_apply _root_.OAI.Analysis.PDE.Elliptic.value_holderEvaluate _root_.OAI.Analysis.PDE.Elliptic.value_scalarHolderMul _root_.OAI.Analysis.PDE.Schauder.SupportedHolder.value_add _root_.OAI.Analysis.PDE.Schauder.SupportedHolder.value_smul _root_.OAI.Analysis.PDE.Schauder.affineDriftHolder_value _root_.OAI.Analysis.PDE.Schauder.affineGradientHolder_value _root_.OAI.Analysis.PDE.Schauder.compactBoundaryLiftEvaluation_apply _root_.OAI.Analysis.PDE.Schauder.compactC1Holder_value _root_.OAI.Analysis.PDE.Schauder.cutoffFirstHolder_value _root_.OAI.Analysis.PDE.Schauder.cutoffSecondHolder_value _root_.OAI.Analysis.PDE.Schauder.differenceHolder_value _root_.OAI.Analysis.PDE.Schauder.globalC2Evaluation_apply _root_.OAI.Analysis.PDE.Schauder.holderAffinePullback_value _root_.OAI.Analysis.PDE.Schauder.holderGradientEvaluation_value _root_.OAI.Analysis.PDE.Schauder.holderIsometricPullback_apply _root_.OAI.Analysis.PDE.Schauder.holderLinearAffinePullback_value _root_.OAI.Analysis.PDE.Schauder.holderMultiply_value _root_.OAI.Analysis.PDE.Schauder.holderTranslation_value _root_.OAI.Analysis.PDE.Schauder.matrixEntryHolder_value _root_.OAI.Analysis.PDE.Schauder.normalizedHolderCoefficient_value _root_.OAI.Analysis.PDE.Schauder.regularizedTraceEvaluation_apply _root_.OAI.Analysis.PDE.Schauder.value_holderTranspose _root_.OAI.Analysis.PDE.Schauder.value_transformedHessianField
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Module
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Normed.Function.Holder

variable {E P V F ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]

/-- Every smooth periodic field supplies a genuine closed-domain Hölder
field; no quantitative bound is required as input. -/
theorem exists_periodic_holder_field
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r : E → ℝ} (hr : Continuous r) (hrp : LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (f : E → F) (hf : ContDiff ℝ 1 f) (hfp : LatticePeriodic e b f)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ T : OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} F α,
      ∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.HolderMap.value T x = f x := by
  obtain ⟨C, _, hn, hh⟩ := periodic_smooth_jet_holder_bound e b hK hr hrp hbounded f hf hfp hα hα1
  let f₀ : {x | r x ≤ 0} →ᵇ F := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => f x) (hf.continuous.comp continuous_subtype_val) C (fun x => hn x x.property)
  have hholder : ∀ x y, ‖f₀ x-f₀ y‖ ≤ C*dist x y^α :=
    fun x y => hh x x.property y y.property
  exact ⟨OAI.Analysis.Normed.Function.Holder.HolderMap.ofBounded hα f₀ hholder, fun _ => rfl⟩

attribute [local instance] OAI.Analysis.PDE.Dirichlet.periodicThirdFirstGroup
attribute [local instance] OAI.Analysis.PDE.Dirichlet.periodicThirdFirstSpace
attribute [local instance] OAI.Analysis.PDE.Dirichlet.periodicThirdSecondGroup
attribute [local instance] OAI.Analysis.PDE.Dirichlet.periodicThirdSecondSpace
attribute [local instance] OAI.Analysis.PDE.Dirichlet.periodicThirdThirdGroup
attribute [local instance] OAI.Analysis.PDE.Dirichlet.periodicThirdThirdSpace
/-- A retained C⁴ periodic solution has an actual third-derivative
Hölder field to which small-error absorption can be applied. -/
theorem exists_periodic_third_derivative_field
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r : E → ℝ} (hr : Continuous r) (hrp : LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (u : E → ℝ) (hu : ContDiff ℝ 4 u) (hup : LatticePeriodic e b u)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ T : OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α,
      ∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.HolderMap.value T x =
        fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x := by
  have h₁ : ContDiff ℝ 3 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have h₂ : ContDiff ℝ 2 (fderiv ℝ (fderiv ℝ u)) := h₁.fderiv_right (by norm_num)
  have h₃ : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ (fderiv ℝ u))) := h₂.fderiv_right (by norm_num)
  exact exists_periodic_holder_field e b hK hr hrp hbounded _ h₃
    hup.fderiv.fderiv.fderiv hα hα1

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Schauder_Compact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Quantitative compact-cover globalization preserving the original
Hölder exponent and the linear dependence on the data norm. -/

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set Metric

theorem compact_family_fixed_holder_of_local
    {X E P : Type*} [PseudoMetricSpace X] [NormedAddCommGroup E]
    {K : Set X} (hK : IsCompact K) (F : P → X → E)
    (N : P → ℝ) (hN : ∀ p, 0 ≤ N p) {α : ℝ} (hα : 0 < α)
    (hlocal : ∀ x ∈ K, ∃ r C : ℝ, 0 < r ∧ 0 < C ∧
      ∀ p y, y ∈ K → dist y x ≤ r →
        ‖F p y‖ ≤ C * N p ∧
        ∀ z, z ∈ K → dist z x ≤ r →
          ‖F p y - F p z‖ ≤ C * N p * dist y z ^ α) :
    ∃ C : ℝ, 0 < C ∧
      (∀ p x, x ∈ K → ‖F p x‖ ≤ C * N p) ∧
      (∀ p x, x ∈ K → ∀ y, y ∈ K → ‖F p x - F p y‖ ≤ C * N p * dist x y ^ α) := by
  classical
  rcases K.eq_empty_or_nonempty with hKe | hKn
  · subst K
    exact ⟨1, zero_lt_one, by simp, by simp⟩
  choose r C hr hC hloc using fun x : K => hlocal x x.property
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x : K => ball (x : X) (r x / 2))
    (fun _ => isOpen_ball) (by
      intro x hx
      exact mem_iUnion.mpr ⟨⟨x, hx⟩, by simpa using half_pos (hr ⟨x, hx⟩)⟩)
  have htn : t.Nonempty := by
    obtain ⟨x, hx⟩ := hKn
    obtain ⟨i, hi, _⟩ := mem_iUnion₂.mp (ht hx)
    exact ⟨i, hi⟩
  let δ := t.inf' htn (fun i => r i / 2)
  let C₀ := t.sup' htn C
  have hδ : 0 < δ := (Finset.lt_inf'_iff htn).2 (fun i _ => half_pos (hr i))
  have hδα : 0 < δ ^ α := Real.rpow_pos_of_pos hδ _
  have hC₀ : 0 < C₀ := by
    obtain ⟨i, hi⟩ := htn
    exact lt_of_lt_of_le (hC i) (Finset.le_sup' C hi)
  have hnorm : ∀ p y, y ∈ K → ‖F p y‖ ≤ C₀ * N p := by
    intro p y hy
    obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.mp (ht hy)
    have hyi' : dist y (i : X) < r i / 2 := hyi
    exact (hloc i p y hy (by linarith [hr i])).1.trans
      (mul_le_mul_of_nonneg_right (Finset.le_sup' C hi) (hN p))
  let D := C₀ + 2 * C₀ / δ ^ α + 1
  have hterm : 0 ≤ 2 * C₀ / δ ^ α := by positivity
  have hCD : C₀ ≤ D := by dsimp [D] <;> linarith
  have hDD : 2 * C₀ / δ ^ α ≤ D := by dsimp [D] <;> linarith
  refine ⟨D, by dsimp [D] <;> positivity, ?_, ?_⟩
  · intro p x hx
    exact (hnorm p x hx).trans (mul_le_mul_of_nonneg_right hCD (hN p))
  · intro p x hx y hy
    by_cases hclose : dist x y < δ
    · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (ht hx)
      have hδi : δ ≤ r i / 2 := Finset.inf'_le _ hi
      have hxi' : dist x (i : X) < r i / 2 := hxi
      have hyi : dist y (i : X) ≤ r i := by
        have ht' := dist_triangle y x (i : X)
        rw [dist_comm y x] at ht'
        linarith
      have hh := (hloc i p x hx (by linarith)).2 y hy hyi
      exact hh.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right ((Finset.le_sup' C hi).trans hCD) (hN p))
          (Real.rpow_nonneg dist_nonneg _))
    · have hfar : δ ≤ dist x y := le_of_not_gt hclose
      have hp : δ ^ α ≤ dist x y ^ α := Real.rpow_le_rpow hδ.le hfar hα.le
      calc
        ‖F p x - F p y‖ ≤ ‖F p x‖ + ‖F p y‖ := norm_sub_le _ _
        _ ≤ 2 * C₀ * N p := by linarith [hnorm p x hx, hnorm p y hy]
        _ = (2 * C₀ / δ ^ α) * N p * δ ^ α := by field_simp
        _ ≤ (2 * C₀ / δ ^ α) * N p * dist x y ^ α :=
          mul_le_mul_of_nonneg_left hp (mul_nonneg hterm (hN p))
        _ ≤ D * N p * dist x y ^ α :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hDD (hN p))
            (Real.rpow_nonneg dist_nonneg _)

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Dirichlet_CompactSchauderAbsorption
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Metric
noncomputable section
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

/-- The loss in passing from a fixed local cover to a global Hölder bound
depends on the cover, not on the function or its local bound. -/
theorem compact_fixed_cover_holder_constant
    {X E : Type*} [MetricSpace X] [CompactSpace X] [NormedAddCommGroup E]
    (r : X → ℝ) (hr : ∀ x, 0 < r x) {α : ℝ} (hα : 0 < α) :
    ∃ C > 0, ∀ (f : X → E) M, 0 ≤ M →
      (∀ x y, dist y x ≤ r x → ‖f y‖ ≤ M ∧
        ∀ z, dist z x ≤ r x → ‖f y-f z‖ ≤ M * dist y z ^ α) →
      (∀ x, ‖f x‖ ≤ C * M) ∧
      (∀ x y, ‖f x-f y‖ ≤ C * M * dist x y ^ α) := by
  let P := {p : (X → E) × ℝ // 0 ≤ p.2 ∧
    ∀ x y, dist y x ≤ r x → ‖p.1 y‖ ≤ p.2 ∧
      ∀ z, dist z x ≤ r x → ‖p.1 y-p.1 z‖ ≤ p.2 * dist y z ^ α}
  have hloc : ∀ x ∈ (univ : Set X), ∃ ρ C : ℝ, 0 < ρ ∧ 0 < C ∧
      ∀ (p : P) y, y ∈ (univ : Set X) → dist y x ≤ ρ →
        ‖p.val.1 y‖ ≤ C * p.val.2 ∧
        ∀ z, z ∈ (univ : Set X) → dist z x ≤ ρ →
          ‖p.val.1 y-p.val.1 z‖ ≤ C * p.val.2 * dist y z ^ α := by
    intro x _
    refine ⟨r x, 1, hr x, zero_lt_one, ?_⟩
    intro p y _ hy
    obtain ⟨hn, hh⟩ := p.property.2 x y hy
    refine ⟨by simpa only [one_mul] using hn, ?_⟩
    intro z _ hz
    simpa only [one_mul] using hh z hz
  obtain ⟨C, hC, hn, hh⟩ := OAI.Analysis.PDE.Elliptic.compact_family_fixed_holder_of_local
    (isCompact_univ : IsCompact (univ : Set X))
    (fun p : P => p.val.1) (fun p : P => p.val.2)
    (fun p => p.property.1) hα hloc
  refine ⟨C, hC, ?_⟩
  intro f M hM hlocal
  let p : P := ⟨(f, M), hM, hlocal⟩
  exact ⟨fun x => hn p x (mem_univ x),
    fun x y => hh p x (mem_univ x) y (mem_univ y)⟩

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Periodic_SchauderAbsorption
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative_sub _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative_sub _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.secondOrderCLM_apply _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.value_sub _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.valueCLM_apply _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_action _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_actionCLM _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_add _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_bilinear _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_bilinearCLM _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_constant _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_finiteProduct _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_listProduct _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_lowerHalf _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_map _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_mapCLM _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_pair _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_smul _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_sum _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_zero _root_.OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace.value_lowerHalf _root_.OAI.Analysis.Normed.Function.Holder.fieldEvaluation_apply _root_.OAI.Analysis.Normed.Function.Holder.value_mooreDetField _root_.OAI.Analysis.Normed.Function.Holder.value_pfaffianField _root_.OAI.Analysis.PDE.Dirichlet.coefficientReindex_apply _root_.OAI.Analysis.PDE.Elliptic.value_holderEvaluate _root_.OAI.Analysis.PDE.Elliptic.value_scalarHolderMul _root_.OAI.Analysis.PDE.Schauder.SupportedHolder.value_add _root_.OAI.Analysis.PDE.Schauder.SupportedHolder.value_smul _root_.OAI.Analysis.PDE.Schauder.affineDriftHolder_value _root_.OAI.Analysis.PDE.Schauder.affineGradientHolder_value _root_.OAI.Analysis.PDE.Schauder.compactBoundaryLiftEvaluation_apply _root_.OAI.Analysis.PDE.Schauder.compactC1Holder_value _root_.OAI.Analysis.PDE.Schauder.cutoffFirstHolder_value _root_.OAI.Analysis.PDE.Schauder.cutoffSecondHolder_value _root_.OAI.Analysis.PDE.Schauder.differenceHolder_value _root_.OAI.Analysis.PDE.Schauder.globalC2Evaluation_apply _root_.OAI.Analysis.PDE.Schauder.holderAffinePullback_value _root_.OAI.Analysis.PDE.Schauder.holderGradientEvaluation_value _root_.OAI.Analysis.PDE.Schauder.holderIsometricPullback_apply _root_.OAI.Analysis.PDE.Schauder.holderLinearAffinePullback_value _root_.OAI.Analysis.PDE.Schauder.holderMultiply_value _root_.OAI.Analysis.PDE.Schauder.holderTranslation_value _root_.OAI.Analysis.PDE.Schauder.matrixEntryHolder_value _root_.OAI.Analysis.PDE.Schauder.normalizedHolderCoefficient_value _root_.OAI.Analysis.PDE.Schauder.regularizedTraceEvaluation_apply _root_.OAI.Analysis.PDE.Schauder.value_holderTranspose _root_.OAI.Analysis.PDE.Schauder.value_transformedHessianField
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Metric Module
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Normed.Function.Holder

variable {E P V F ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]

omit [NormedSpace ℝ F] in
theorem lattice_norm_le_of_thickened_cell
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} {r : E → ℝ}
    (hr : LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (g : E → F) (hg : LatticePeriodic e b g) {M : ℝ}
    (hn : ∀ x, x ∈ cthickening 1 (latticeSublevelCell e b K r) ∩ {x | r x ≤ 0} →
      ‖g x‖ ≤ M) : ∀ x, r x ≤ 0 → ‖g x‖ ≤ M := by
  intro x hx
  let y := latticeRepresentative e b x
  have hy : y ∈ latticeSublevelCell e b K r :=
    latticeRepresentative_mem_sublevelCell e b hr hbounded hx
  have hb : closedBall y 1 ⊆ cthickening 1 (latticeSublevelCell e b K r) :=
    (closedBall_subset_cthickening_singleton _ _).trans
      (cthickening_subset_of_subset 1 (singleton_subset_iff.mpr hy))
  have hys : y ∈ cthickening 1 (latticeSublevelCell e b K r) ∩ {x | r x ≤ 0} :=
    ⟨hb (by simp), hy.2⟩
  have h := hn y hys
  simpa only [y, hg.representative] using h

/-- A Hölder norm on the infinite periodic domain is controlled by a
single thickened fundamental cell. Both points are translated together. -/
theorem lattice_holder_norm_le_of_thickened_cell
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} {r : E → ℝ}
    (hr : LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    {α M : ℝ} (hα : 0 ≤ α) (hM : 0 ≤ M)
    (g : E → F) (hg : LatticePeriodic e b g)
    (v : OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} F α)
    (hv : ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value v x = g x)
    (hn : ∀ x, x ∈ cthickening 1 (latticeSublevelCell e b K r) ∩ {x | r x ≤ 0} →
      ‖g x‖ ≤ M)
    (hh : ∀ x, x ∈ cthickening 1 (latticeSublevelCell e b K r) ∩ {x | r x ≤ 0} →
      ∀ y, y ∈ cthickening 1 (latticeSublevelCell e b K r) ∩ {x | r x ≤ 0} →
        ‖g x-g y‖ ≤ M * dist x y ^ α) :
    ‖v‖ ≤ 3 * M := by
  have hglobal := lattice_norm_le_of_thickened_cell e b hr hbounded g hg hn
  have hholder := lattice_holder_of_thickened_cell e b hr hbounded
    (fun _ : Unit => g) (fun _ => hg) hα hM hM
    (fun _ => hglobal) (fun _ => hh)
  apply OAI.Analysis.Normed.Function.Holder.HolderMap.norm_le_of_bounds hα (by positivity) v
  · intro x
    rw [hv]
    exact (hglobal x x.property).trans (by linarith)
  · intro x y
    rw [hv, hv]
    change ‖g (x : E)-g (y : E)‖ ≤ 3 * M * dist (x : E) (y : E) ^ α
    have h := hholder () x x.property y y.property
    convert h using 1 <;> first | rfl | ring

/-- Fixed-cover absorption on a periodic domain. The error is measured in
the actual global Hölder norm, and the compactness is only of a thickened
fundamental cell, not of the full lifted domain. -/
theorem lattice_holder_norm_absorption [ProperSpace E]
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r : E → ℝ} (hr : Continuous r) (hrp : LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (ρ : ↥(cthickening 1 (latticeSublevelCell e b K r) ∩ {x | r x ≤ 0}) → ℝ)
    (hρ : ∀ x, 0 < ρ x)
    {α : ℝ} (hα : 0 < α) {I : Type*}
    (g : I → E → F) (hg : ∀ i, LatticePeriodic e b (g i))
    (v : I → OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} F α)
    (hv : ∀ i x, OAI.Analysis.Normed.Function.Holder.HolderMap.value (v i) x = g i x)
    (N : I → ℝ) (hN : ∀ i, 0 ≤ N i)
    (hlocal : ∀ ε > 0, ∃ D > 0, ∀ i
      (x y : ↥(cthickening 1 (latticeSublevelCell e b K r) ∩ {x | r x ≤ 0})),
      dist y x ≤ ρ x → ‖g i y‖ ≤ ε * ‖v i‖ + D * N i ∧
      ∀ z : ↥(cthickening 1 (latticeSublevelCell e b K r) ∩ {x | r x ≤ 0}),
        dist z x ≤ ρ x → ‖g i y-g i z‖ ≤
          (ε * ‖v i‖ + D * N i) * dist y z ^ α) :
    ∃ C > 0, ∀ i, ‖v i‖ ≤ C * N i := by
  let S := cthickening 1 (latticeSublevelCell e b K r) ∩ {x | r x ≤ 0}
  have hS : IsCompact S :=
    (isCompact_latticeSublevelCell e b hK hr).cthickening.inter_right
      (isClosed_le hr continuous_const)
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  obtain ⟨A, hA, hcover⟩ := OAI.Analysis.PDE.Schauder.compact_fixed_cover_holder_constant (E := F) ρ hρ hα
  obtain ⟨D, hD, hloc⟩ := hlocal (1 / (6*A)) (by positivity)
  refine ⟨6*A*D, by positivity, ?_⟩
  intro i
  have hNi := hN i
  let M := (1 / (6*A)) * ‖v i‖ + D * N i
  have hM : 0 ≤ M := by dsimp [M] <;> positivity
  obtain ⟨hn, hh⟩ := hcover (fun x : S => g i x) M hM (hloc i)
  have hbound := lattice_holder_norm_le_of_thickened_cell e b hrp hbounded hα.le
    (mul_nonneg hA.le hM) (g i) (hg i) (v i) (hv i)
    (fun x hx => hn ⟨x, hx⟩) (fun x hx y hy => hh ⟨x, hx⟩ ⟨y, hy⟩)
  have heq : 3 * (A * M) = ‖v i‖ / 2 + 3*A*D*N i := by
    dsimp [M]
    field_simp
    ; ring
  rw [heq] at hbound
  nlinarith only [hbound]

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Dirichlet_PointwiseSchauderCover
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Metric
noncomputable section
namespace OAI.Analysis.PDE.Schauder

/-- A finite refinement of arbitrary positive pointwise ball radii. The
refined radius at each point is fixed before any analytic constants are chosen. -/
theorem compact_refined_ball_cover {X : Type*} [MetricSpace X] [CompactSpace X]
    (r : X → ℝ) (hr : ∀ x, 0 < r x) :
    ∃ s : X → ℝ, (∀ x, 0 < s x) ∧ ∃ t : Finset X,
      ∀ x, ∃ c ∈ t, ∀ y, dist y x ≤ s x → dist y c ≤ r c := by
  classical
  obtain ⟨t, ht⟩ := (isCompact_univ : IsCompact (univ : Set X)).elim_finite_subcover
    (fun x => ball x (r x / 2)) (fun _ => isOpen_ball) (by
      intro x _
      exact mem_iUnion.mpr ⟨x, mem_ball_self (half_pos (hr x))⟩)
  have hcover : ∀ x : X, ∃ c, c ∈ t ∧ dist x c < r c / 2 := by
    intro x
    obtain ⟨c, hc⟩ := mem_iUnion.mp (ht (mem_univ x))
    obtain ⟨hct, hxc⟩ := mem_iUnion.mp hc
    exact ⟨c, hct, mem_ball.mp hxc⟩
  choose c hc hxc using hcover
  refine ⟨fun x => r (c x) / 2, fun x => half_pos (hr (c x)), t, ?_⟩
  intro x
  refine ⟨c x, hc x, ?_⟩
  intro y hy
  exact (dist_triangle y x (c x)).trans (by linarith [hxc x])

/-- Pointwise-center constants become one uniform constant after passing to
a fixed finite refinement. The local radius is chosen before the small error. -/
theorem compact_pointwise_jet_constants
    {X F₀ F₁ F₂ I : Type*} [MetricSpace X] [CompactSpace X]
    [NormedAddCommGroup F₀] [NormedAddCommGroup F₁] [NormedAddCommGroup F₂]
    (f₀ : I → X → F₀) (f₁ : I → X → F₁) (f₂ : I → X → F₂)
    (α : ℝ) (H N : I → ℝ) (hN : ∀ i, 0 ≤ N i)
    (hlocal : ∀ x : X, ∃ r > 0, ∀ ε > 0, ∃ D > 0, ∀ i,
      JetBoundOnBall (f₀ i) (f₁ i) (f₂ i) α x r (ε * H i + D * N i)) :
    ∃ r : X → ℝ, (∀ x, 0 < r x) ∧ ∀ ε > 0, ∃ D > 0, ∀ i x,
      JetBoundOnBall (f₀ i) (f₁ i) (f₂ i) α x (r x) (ε * H i + D * N i) := by
  classical
  choose r hr hloc using hlocal
  obtain ⟨s, hs, t, ht⟩ := compact_refined_ball_cover r hr
  refine ⟨s, hs, ?_⟩
  intro ε hε
  choose D hD hbound using (fun x => hloc x ε hε)
  let B := 1 + ∑ x ∈ t, D x
  have hsum : 0 ≤ ∑ x ∈ t, D x := Finset.sum_nonneg (fun x _ => (hD x).le)
  have hB : 0 < B := by dsimp only [B] <;> linarith
  refine ⟨B, hB, ?_⟩
  intro i x
  obtain ⟨c, hct, hc⟩ := ht x
  have hcB : D c ≤ B := by
    have hd := Finset.single_le_sum (fun z (_ : z ∈ t) => (hD z).le) hct
    dsimp only [B]
    linarith
  have hbudget : ε * H i + D c * N i ≤ ε * H i + B * N i :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_right hcB (hN i))
  intro y hy
  obtain ⟨h₀, h₁, h₂, hh⟩ := hbound c i y (hc y hy)
  refine ⟨h₀.trans hbudget, h₁.trans hbudget, h₂.trans hbudget, ?_⟩
  intro z hz
  exact (hh z (hc z hz)).trans
    (mul_le_mul_of_nonneg_right hbudget (Real.rpow_nonneg dist_nonneg _))

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_PointwiseHolderAbsorption
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Metric Module
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Normed.Function.Holder

variable {E P V F ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]

/-- Pointwise-center small-error estimates control an actual global
periodic Hölder field. Applicable directly to third- and fourth-derivative
tensors, without assuming any uniformity of the chosen chart constants. -/
theorem lattice_holder_norm_absorption_of_pointwise
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r : E → ℝ} (hr : Continuous r) (hrp : LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    {α : ℝ} (hα : 0 < α) {I : Type*}
    (g : I → E → F) (hg : ∀ i, LatticePeriodic e b (g i))
    (v : I → OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} F α)
    (hv : ∀ i x, OAI.Analysis.Normed.Function.Holder.HolderMap.value (v i) x = g i x)
    (N : I → ℝ) (hN : ∀ i, 0 ≤ N i)
    (hlocal : ∀ x : ↥(cthickening 1 (latticeSublevelCell e b K r) ∩ {x | r x ≤ 0}),
      ∃ ρ > 0, ∀ ε > 0, ∃ D > 0, ∀ i
      (y : ↥(cthickening 1 (latticeSublevelCell e b K r) ∩ {x | r x ≤ 0})),
      dist y x ≤ ρ → ‖g i y‖ ≤ ε * ‖v i‖ + D * N i ∧
      ∀ z : ↥(cthickening 1 (latticeSublevelCell e b K r) ∩ {x | r x ≤ 0}),
        dist z x ≤ ρ → ‖g i y-g i z‖ ≤
          (ε * ‖v i‖ + D * N i) * dist y z ^ α) :
    ∃ C > 0, ∀ i, ‖v i‖ ≤ C * N i := by
  let S := cthickening 1 (latticeSublevelCell e b K r) ∩ {x | r x ≤ 0}
  have hS : IsCompact S :=
    (isCompact_latticeSublevelCell e b hK hr).cthickening.inter_right
      (isClosed_le hr continuous_const)
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  have hjet : ∀ x : S, ∃ ρ > 0, ∀ ε > 0, ∃ D > 0, ∀ i,
      OAI.Analysis.PDE.Schauder.JetBoundOnBall
        (fun y : S => g i y) (fun y : S => g i y) (fun y : S => g i y)
        α x ρ (ε * ‖v i‖ + D * N i) := by
    intro x
    obtain ⟨ρ, hρ, h⟩ := hlocal x
    refine ⟨ρ, hρ, ?_⟩
    intro ε hε
    obtain ⟨D, hD, hb⟩ := h ε hε
    refine ⟨D, hD, ?_⟩
    intro i y hy
    obtain ⟨hn, hh⟩ := hb i y hy
    exact ⟨hn, hn, hn, hh⟩
  obtain ⟨ρ, hρ, huniform⟩ := OAI.Analysis.PDE.Schauder.compact_pointwise_jet_constants
    (fun i (x : S) => g i x) (fun i (x : S) => g i x) (fun i (x : S) => g i x)
    α (fun i => ‖v i‖) N hN hjet
  apply lattice_holder_norm_absorption e b hK hr hrp hbounded ρ hρ hα g hg v hv N hN
  intro ε hε
  obtain ⟨D, hD, hb⟩ := huniform ε hε
  exact ⟨D, hD, fun i x y hy => (hb i x y hy).2.2⟩

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_JetRestriction
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

theorem exists_holder_restriction {X F : Type*} [MetricSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {K S : Set X} (hSK : S ⊆ K)
    {α : ℝ} (hα : 0 ≤ α) (f : OAI.Analysis.Normed.Function.Holder.HolderMap K F α) :
    ∃ g : OAI.Analysis.Normed.Function.Holder.HolderMap S F α, ‖g‖ ≤ ‖f‖ ∧
      ∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value g x = OAI.Analysis.Normed.Function.Holder.HolderMap.value f ⟨x,hSK x.property⟩ := by
  let ι : S → K := fun x => ⟨x,hSK x.property⟩
  have hι : Continuous ι := by fun_prop
  let v := BoundedContinuousFunction.ofNormedAddCommGroup (fun x : S => OAI.Analysis.Normed.Function.Holder.HolderMap.value f (ι x))
    ((OAI.Analysis.Normed.Function.Holder.HolderMap.value f).continuous.comp hι) ‖f‖ (fun x => OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le f (ι x))
  have hh (x y : S) : ‖v x-v y‖ ≤ ‖f‖*dist x y^α := by
    exact OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le f (ι x) (ι y)
  let g := OAI.Analysis.Normed.Function.Holder.HolderMap.ofBounded hα v hh
  refine ⟨g, ?_, fun _ => rfl⟩
  exact OAI.Analysis.Normed.Function.Holder.HolderMap.norm_le_of_bounds hα (norm_nonneg _) g
    (fun x => OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le f (ι x)) hh

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

local instance restrictionFirstGroup_r951f0e_1 : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
attribute [local instance] OAI.Analysis.PDE.Schauder.restrictionFirstSpace
local instance restrictionSecondGroup_r951f0e_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance restrictionSecondSpace_r951f0e_1 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) := inferInstance
/-- Localize exact stored jets without any loss in their C²,α norm. -/
theorem exists_actual_C2Holder_restriction {Γ K S : Set E} {hΓK : Γ ⊆ K}
    (hSK : S ⊆ K) {α : ℝ} (hα : 0 ≤ α) (u : E → F) (hu : ContDiff ℝ 2 u)
    (U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := F) hΓK α)
    (hU₀ : ∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.value U x = u x)
    (hU₁ : ∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U x = fderiv ℝ u x)
    (hU₂ : ∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U x = fderiv ℝ (fderiv ℝ u) x) :
    ∃ V : OAI.Analysis.Normed.Function.Holder.C2Holder (F := F) (empty_subset S) α, ‖V‖ ≤ ‖U‖ ∧
      (∀ x : S, OAI.Analysis.Normed.Function.Holder.C2Holder.value V x = u x) ∧
      (∀ x : S, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative V x = fderiv ℝ u x) ∧
      (∀ x : S, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative V x = fderiv ℝ (fderiv ℝ u) x) := by
  have h₀ x (hx : x ∈ S) : ‖u x‖ ≤ ‖U‖ := by
    rw [← hU₀ ⟨x,hSK hx⟩]
    exact ((OAI.Analysis.Normed.Function.Holder.C2Holder.value U).norm_coe_le_norm _).trans (OAI.Analysis.Normed.Function.Holder.C2Holder.norm_value_le U)
  have h₁ x (hx : x ∈ S) : ‖fderiv ℝ u x‖ ≤ ‖U‖ := by
    rw [← hU₁ ⟨x,hSK hx⟩]
    exact ((OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U).norm_coe_le_norm _).trans (OAI.Analysis.Normed.Function.Holder.C2Holder.norm_firstDerivative_le U)
  have h₂ x (hx : x ∈ S) : ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ ‖U‖ := by
    rw [← hU₂ ⟨x,hSK hx⟩]
    exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le U.val.2.2 _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hh x (hx : x ∈ S) y (hy : y ∈ S) :
      ‖fderiv ℝ (fderiv ℝ u) x-fderiv ℝ (fderiv ℝ u) y‖ ≤ ‖U‖*dist x y^α := by
    rw [← hU₂ ⟨x,hSK hx⟩, ← hU₂ ⟨y,hSK hy⟩]
    exact OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative_holder U _ _
  let V := OAI.Analysis.Normed.Function.Holder.C2Holder.ofContDiff isOpen_empty (empty_subset S) hα u hu h₀ h₁ h₂ hh
  refine ⟨V, ?_, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  exact OAI.Analysis.Normed.Function.Holder.C2Holder.norm_le_of_bounds hα (norm_nonneg _) V
    (fun x => h₀ x x.property) (fun x => h₁ x x.property) (fun x => h₂ x x.property)
    (fun x y => hh x x.property y y.property)

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Interior_MooreGlobalJet
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_apply _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_castSucc _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_last _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourSlots_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_apply _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_last _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_castSucc _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_last _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative_lowerHalf _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative_lowerHalf _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.value_lowerHalf _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_lowerHalf _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_pair _root_.OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace.value_lowerHalf _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply _root_.OAI.Analysis.PDE.Concentration.physicalCellLatticeMap_apply _root_.OAI.Analysis.PDE.Concentration.spatialCellLatticeMap_apply _root_.OAI.Analysis.PDE.Dirichlet.mooreCoefficientJetMap_actual _root_.OAI.Analysis.PDE.Elliptic.value_holderEvaluate _root_.OAI.Analysis.PDE.Elliptic.value_scalarHolderMul _root_.OAI.Analysis.PDE.Schauder.differenceHolder_value _root_.OAI.Analysis.PDE.Schauder.holderTranslation_value _root_.OAI.Analysis.PDE.Schauder.value_holderTranspose _root_.OAI.Analysis.PDE.Schauder.value_transformedHessianField
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Metric
open scoped Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.LinearAlgebra.Moore

variable {m n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "V" => OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4

attribute [local instance] OAI.Analysis.PDE.Schauder.globalThirdFirstGroup
attribute [local instance] OAI.Analysis.PDE.Schauder.globalThirdFirstSpace
attribute [local instance] OAI.Analysis.PDE.Schauder.globalThirdSecondGroup
attribute [local instance] OAI.Analysis.PDE.Schauder.globalThirdSecondSpace
attribute [local instance] OAI.Analysis.PDE.Schauder.globalThirdThirdGroup
attribute [local instance] OAI.Analysis.PDE.Schauder.globalThirdThirdSpace
/-- Localize the nonlinear interior estimate while retaining the global
third-jet norm. The equation is needed only on the open interior, not at
the boundary of the global jet domain. -/
theorem moore_interior_third_global_jet_schauder (hm : 3 ≤ m)
    (e : E ≃ₗᵢ[ℝ] V) {Γ K O : Set V} {hΓK : Γ ⊆ K}
    (hO : IsOpen O) (hOK : O ⊆ K) {α ell Λ R ρ : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (hell : 0 < ell)
    (hΛ : 0 ≤ Λ) (hR : 0 ≤ R) (hρ : 0 < ρ)
    (x₀ : V) (hball : closedBall x₀ ρ ⊆ O) :
    ∃ δ > 0, ∀ ε > 0, ∃ D > 0,
      ∀ (u f : V → ℝ), ContDiff ℝ 4 u → DifferentiableOn ℝ f O →
      (∀ x ∈ O, OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u x) = f x) →
      ∀ U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΓK α, ‖U‖ ≤ R →
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.value U x = u x) →
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U x = fderiv ℝ u x) →
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U x = fderiv ℝ (fderiv ℝ u) x) →
      (∀ z : V, ell*‖z‖^2 ≤ inner ℝ z (OAI.Analysis.PDE.Dirichlet.detRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u x₀) z)) →
      (∀ z : V, inner ℝ z (OAI.Analysis.PDE.Dirichlet.detRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u x₀) z) ≤ Λ*‖z‖^2) →
      ∀ T : OAI.Analysis.Normed.Function.Holder.HolderMap K (V →L[ℝ] V →L[ℝ] V →L[ℝ] ℝ) α,
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.HolderMap.value T x = fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x) →
      ∀ B, 0 ≤ B → (∀ x ∈ O, ‖fderiv ℝ f x‖ ≤ B) →
      (∀ x ∈ O, ∀ y ∈ O, ‖fderiv ℝ f x-fderiv ℝ f y‖ ≤ B*dist x y^α) →
      (∀ x ∈ closedBall x₀ δ, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x‖ ≤ ε*‖T‖+D*(B+R)) ∧
      (∀ x ∈ closedBall x₀ δ, ∀ y ∈ closedBall x₀ δ,
        ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x-fderiv ℝ (fderiv ℝ (fderiv ℝ u)) y‖ ≤
          (ε*‖T‖+D*(B+R))*‖x-y‖^α) := by
  let S := closedBall x₀ ρ
  have hSK : S ⊆ K := hball.trans hOK
  obtain ⟨δ,hδ,hlocal⟩ := moore_interior_third_physical_schauder
    (hΓK := empty_subset S) hm e hO hball hα hα1 hell hΛ hR hρ x₀ (Subset.refl S)
  refine ⟨δ,hδ,?_⟩
  intro ε hε
  obtain ⟨D,hD,hestimate⟩ := hlocal ε hε
  refine ⟨D,hD,?_⟩
  intro u f hu hf heq U hUn hU₀ hU₁ hU₂ hlower hupper T hT B hB hfn hfh
  obtain ⟨U',hU'n,hU'₀,hU'₁,hU'₂⟩ := exists_actual_C2Holder_restriction hSK hα.le
    u (hu.of_le (by norm_num)) U hU₀ hU₁ hU₂
  obtain ⟨T',hT'n,hT'⟩ := exists_holder_restriction hSK hα.le T
  have hTactual (x : S) : OAI.Analysis.Normed.Function.Holder.HolderMap.value T' x = fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x := by
    rw [hT',hT]
  have hh := hestimate u f hu hf heq U' (hU'n.trans hUn) hU'₁ hU'₂ hlower hupper
    T' hTactual B hB (fun x hx => hfn x (hball hx))
    (fun x hx y hy => hfh x (hball hx) y (hball hy))
  have hbudget : ε*‖T'‖+D*(B+R) ≤ ε*‖T‖+D*(B+R) :=
    add_le_add (mul_le_mul_of_nonneg_left hT'n hε.le) le_rfl
  constructor
  · intro x hx
    exact (hh.1 x hx).trans hbudget
  · intro x hx y hy
    exact (hh.2 x hx y hy).trans
      (mul_le_mul_of_nonneg_right hbudget (Real.rpow_nonneg (norm_nonneg _) _))

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Interior_PathThird
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_apply _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_castSucc _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_last _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourSlots_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_apply _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_last _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_castSucc _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_last _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative_lowerHalf _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative_lowerHalf _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.value_lowerHalf _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_lowerHalf _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_pair _root_.OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace.value_lowerHalf _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply _root_.OAI.Analysis.PDE.Concentration.physicalCellLatticeMap_apply _root_.OAI.Analysis.PDE.Concentration.spatialCellLatticeMap_apply _root_.OAI.Analysis.PDE.Dirichlet.mooreCoefficientJetMap_actual _root_.OAI.Analysis.PDE.Elliptic.value_holderEvaluate _root_.OAI.Analysis.PDE.Elliptic.value_scalarHolderMul _root_.OAI.Analysis.PDE.Schauder.differenceHolder_value _root_.OAI.Analysis.PDE.Schauder.holderTranslation_value _root_.OAI.Analysis.PDE.Schauder.value_holderTranspose _root_.OAI.Analysis.PDE.Schauder.value_transformedHessianField
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Metric Module
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local notation "E" => OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4

attribute [local instance] OAI.Analysis.PDE.Schauder.pathThirdFirstGroup
attribute [local instance] OAI.Analysis.PDE.Schauder.pathThirdFirstSpace
attribute [local instance] OAI.Analysis.PDE.Schauder.pathThirdSecondGroup
attribute [local instance] OAI.Analysis.PDE.Schauder.pathThirdSecondSpace
attribute [local instance] OAI.Analysis.PDE.Schauder.pathThirdThirdGroup
attribute [local instance] OAI.Analysis.PDE.Schauder.pathThirdThirdSpace
/-- A single local radius and constants work for every actual smooth
solution along the fixed nonlinear density path. The data record is
constructed unconditionally by `nonempty_interiorThirdPathData`. -/
theorem InteriorThirdPathData.local_third_estimate
    (e : E ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {r B₀ F₀ F₁ : E → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK) (hn : 3 ≤ n*4)
    (hr : Continuous r) (hB₀ : ContDiff ℝ 4 B₀)
    (hF₀ : ContDiff ℝ 2 F₀) (hF₁ : ContDiff ℝ 2 F₁)
    (x₀ : E) (hx₀ : r x₀ < 0) :
    ∃ δ > 0, ∀ ε > 0, ∃ D > 0,
      ∀ s : OAI.Analysis.PDE.Dirichlet.SmoothPathSolution e lat r B₀ F₀ F₁,
      ∀ T : OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) d.exponent,
      (∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.HolderMap.value T x =
        fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => B₀ y+s.u y))) x) →
      (∀ x ∈ closedBall x₀ δ,
        ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => B₀ y+s.u y))) x‖ ≤ ε*‖T‖+D) ∧
      (∀ x ∈ closedBall x₀ δ, ∀ y ∈ closedBall x₀ δ,
        ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fun z => B₀ z+s.u z))) x-
          fderiv ℝ (fderiv ℝ (fderiv ℝ (fun z => B₀ z+s.u z))) y‖ ≤ (ε*‖T‖+D)*‖x-y‖^d.exponent) := by
  have hO : IsOpen {x | r x < 0} := isOpen_lt hr continuous_const
  obtain ⟨ρ,hρ,hball⟩ := Metric.isOpen_iff.mp hO x₀ hx₀
  have hcball : closedBall x₀ (ρ/2) ⊆ {x | r x < 0} :=
    (closedBall_subset_ball (half_lt_self hρ)).trans hball
  obtain ⟨δ,hδ,hlocal⟩ := moore_interior_third_global_jet_schauder (hΓK := hΩK)
    hn (OAI.Analysis.PDE.Dirichlet.flattenFourSlots n).symm hO hΩK d.exponent_pos d.exponent_lt_one d.lower_pos
    d.upper_nonneg d.normBound_pos.le (half_pos hρ) x₀ hcball
  refine ⟨δ,hδ,?_⟩
  intro ε hε
  obtain ⟨D₀,hD₀,hestimate⟩ := hlocal ε hε
  let D := D₀*(d.densityBound+d.normBound)+1
  have hD : 0 < D := by
    dsimp only [D]
    have hb := d.densityBound_nonneg
    have hR := d.normBound_pos
    positivity
  refine ⟨D,hD,?_⟩
  intro s T hT
  have hh := hestimate (fun y => B₀ y+s.u y) (OAI.Analysis.PDE.Dirichlet.densityPath F₀ F₁ s.t)
    (hB₀.add s.smooth) ((OAI.Analysis.PDE.Dirichlet.contDiff_densityPath hF₀ hF₁ s.t).differentiable (by norm_num)).differentiableOn
    s.equation (d.jets s) (d.jet_norm s) (d.jet_value s) (d.jet_first s) (d.jet_second s)
    (fun v => (d.coefficient_bounds s x₀ hx₀ v).1)
    (fun v => (d.coefficient_bounds s x₀ hx₀ v).2) T hT d.densityBound d.densityBound_nonneg
    (fun x hx => d.density_norm s.t s.parameter x hx.le)
    (fun x hx y hy => d.density_holder s.t s.parameter x hx.le y hy.le)
  have hbudget : ε*‖T‖+D₀*(d.densityBound+d.normBound) ≤ ε*‖T‖+D := by
    dsimp only [D]
    linarith
  constructor
  · intro x hx
    exact (hh.1 x hx).trans hbudget
  · intro x hx y hy
    exact (hh.2 x hx y hy).trans
      (mul_le_mul_of_nonneg_right hbudget (Real.rpow_nonneg (norm_nonneg _) _))

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Dirichlet_PathThirdGlobal
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Metric Module
noncomputable section
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local notation "E" => OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4

attribute [local instance] OAI.Analysis.PDE.Schauder.pathGlobalThirdFirstGroup
attribute [local instance] OAI.Analysis.PDE.Schauder.pathGlobalThirdFirstSpace
attribute [local instance] OAI.Analysis.PDE.Schauder.pathGlobalThirdSecondGroup
attribute [local instance] OAI.Analysis.PDE.Schauder.pathGlobalThirdSecondSpace
attribute [local instance] OAI.Analysis.PDE.Schauder.pathGlobalThirdThirdGroup
attribute [local instance] OAI.Analysis.PDE.Schauder.pathGlobalThirdThirdSpace
/-- Boundary and interior center estimates have the same closed-domain form. -/
theorem InteriorThirdPathData.closed_local_third_estimate
    (e : E ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {r B₀ F₀ F₁ : E → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK) (hn : 3 ≤ n*4)
    (hr : Continuous r) (hB₀ : ContDiff ℝ 4 B₀)
    (hF₀ : ContDiff ℝ 2 F₀) (hF₁ : ContDiff ℝ 2 F₁)
    (hb : BoundaryThirdPathEstimate d) (x₀ : E) (hx₀ : r x₀ ≤ 0) :
    ∃ δ > 0, ∀ ε > 0, ∃ D > 0,
      ∀ s : OAI.Analysis.PDE.Dirichlet.SmoothPathSolution e lat r B₀ F₀ F₁,
      ∀ T : OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) d.exponent,
      (∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.HolderMap.value T x =
        fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => B₀ y+s.u y))) x) →
      (∀ x ∈ closedBall x₀ δ, r x ≤ 0 →
        ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => B₀ y+s.u y))) x‖ ≤ ε*‖T‖+D) ∧
      (∀ x ∈ closedBall x₀ δ, r x ≤ 0 → ∀ y ∈ closedBall x₀ δ, r y ≤ 0 →
        ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fun z => B₀ z+s.u z))) x-
          fderiv ℝ (fderiv ℝ (fderiv ℝ (fun z => B₀ z+s.u z))) y‖ ≤
            (ε*‖T‖+D)*dist x y^d.exponent) := by
  rcases lt_or_eq_of_le hx₀ with hxi | hxb
  · obtain ⟨δ,hδ,hlocal⟩ := d.local_third_estimate e lat hn hr hB₀ hF₀ hF₁ x₀ hxi
    refine ⟨δ,hδ,?_⟩
    intro ε hε
    obtain ⟨D,hD,hestimate⟩ := hlocal ε hε
    refine ⟨D,hD,?_⟩
    intro s T hT
    obtain ⟨hval,hholder⟩ := hestimate s T hT
    exact ⟨fun x hx _ => hval x hx, fun x hx _ y hy _ => by
      simpa only [dist_eq_norm] using hholder x hx y hy⟩
  · exact hb x₀ hxb

/-- The proved interior estimate and the boundary-center estimate give
one uniform global third-derivative Hölder bound. No a priori bound on the
third derivative, or on a fourth derivative, is used in the absorption. -/
theorem InteriorThirdPathData.uniform_third_norm_of_boundary
    (e : E ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : E → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK) (hn : 3 ≤ n*4)
    (hr : Continuous r) (hB₀ : ContDiff ℝ 4 B₀)
    (hF₀ : ContDiff ℝ 2 F₀) (hF₁ : ContDiff ℝ 2 F₁)
    (hrp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat r) (hBp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat B₀)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hb : BoundaryThirdPathEstimate d)
    (T : OAI.Analysis.PDE.Dirichlet.SmoothPathSolution e lat r B₀ F₀ F₁ →
      OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) d.exponent)
    (hT : ∀ s (x : {x | r x ≤ 0}), OAI.Analysis.Normed.Function.Holder.HolderMap.value (T s) x =
      fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => B₀ y+s.u y))) x) :
    ∃ M > 0, ∀ s, ‖T s‖ ≤ M := by
  let g (s : OAI.Analysis.PDE.Dirichlet.SmoothPathSolution e lat r B₀ F₀ F₁) :=
    fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => B₀ y+s.u y)))
  have hgp (s : OAI.Analysis.PDE.Dirichlet.SmoothPathSolution e lat r B₀ F₀ F₁) : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat (g s) :=
    (hBp.add s.periodic).fderiv.fderiv.fderiv
  obtain ⟨M,hM,hbound⟩ := OAI.Analysis.PDE.Dirichlet.lattice_holder_norm_absorption_of_pointwise
    e lat hK hr hrp hbounded d.exponent_pos g hgp T hT
    (fun _ => (1 : ℝ)) (fun _ => zero_le_one) (by
      intro x₀
      have hclosed : r x₀ ≤ 0 := x₀.property.2
      obtain ⟨δ,hδ,hlocal⟩ := d.closed_local_third_estimate
        e lat hn hr hB₀ hF₀ hF₁ hb x₀ hclosed
      refine ⟨δ,hδ,?_⟩
      intro ε hε
      obtain ⟨D,hD,hestimate⟩ := hlocal ε hε
      refine ⟨D,hD,?_⟩
      intro s y hy
      have hyb : (y : E) ∈ closedBall (x₀ : E) δ := hy
      obtain ⟨hval,hholder⟩ := hestimate s (T s) (hT s)
      constructor
      · rw [mul_one]
        exact hval y hyb y.property.2
      · intro z hz
        have hzb : (z : E) ∈ closedBall (x₀ : E) δ := hz
        rw [mul_one]
        exact hholder y hyb y.property.2 z hzb z.property.2)
  exact ⟨M,hM,fun s => by simpa only [mul_one] using hbound s⟩

/-- Construct the actual third-derivative fields and absorb their norms,
without assuming any uniform bound for those fields. -/
theorem InteriorThirdPathData.uniform_third_holder_of_boundary
    (e : E ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : E → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK) (hn : 3 ≤ n*4)
    (hr : Continuous r) (hB₀ : ContDiff ℝ 4 B₀)
    (hF₀ : ContDiff ℝ 2 F₀) (hF₁ : ContDiff ℝ 2 F₁)
    (hrp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat r) (hBp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat B₀)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hb : BoundaryThirdPathEstimate d) :
    ∃ M > 0, ∃ T : OAI.Analysis.PDE.Dirichlet.SmoothPathSolution e lat r B₀ F₀ F₁ →
      OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) d.exponent,
      ∀ s, ‖T s‖ ≤ M ∧ ∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.HolderMap.value (T s) x =
        fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => B₀ y+s.u y))) x := by
  classical
  have hex (s : OAI.Analysis.PDE.Dirichlet.SmoothPathSolution e lat r B₀ F₀ F₁) :=
    OAI.Analysis.PDE.Dirichlet.exists_periodic_third_derivative_field e lat hK hr hrp hbounded
      (fun y => B₀ y+s.u y) (hB₀.add s.smooth) (hBp.add s.periodic)
      d.exponent_pos.le d.exponent_lt_one.le
  choose T hT using hex
  obtain ⟨M,hM,hbound⟩ := d.uniform_third_norm_of_boundary
    e lat hK hn hr hB₀ hF₀ hF₁ hrp hBp hbounded hb T hT
  exact ⟨M,hM,T,fun s => ⟨hbound s,hT s⟩⟩

/-- Pointwise and Hölder forms of the global third derivative bound,
ready for the closed-domain compactness theorem. -/
theorem InteriorThirdPathData.uniform_third_bounds_of_boundary
    (e : E ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : E → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK) (hn : 3 ≤ n*4)
    (hr : Continuous r) (hB₀ : ContDiff ℝ 4 B₀)
    (hF₀ : ContDiff ℝ 2 F₀) (hF₁ : ContDiff ℝ 2 F₁)
    (hrp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat r) (hBp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat B₀)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hb : BoundaryThirdPathEstimate d) :
    ∃ M > 0, ∀ s : OAI.Analysis.PDE.Dirichlet.SmoothPathSolution e lat r B₀ F₀ F₁,
      (∀ x, r x ≤ 0 →
        ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => B₀ y+s.u y))) x‖ ≤ M) ∧
      (∀ x, r x ≤ 0 → ∀ y, r y ≤ 0 →
        ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fun z => B₀ z+s.u z))) x-
          fderiv ℝ (fderiv ℝ (fderiv ℝ (fun z => B₀ z+s.u z))) y‖ ≤
            M*dist x y^d.exponent) := by
  obtain ⟨M,hM,T,hT⟩ := d.uniform_third_holder_of_boundary
    e lat hK hn hr hB₀ hF₀ hF₁ hrp hBp hbounded hb
  refine ⟨M,hM,?_⟩
  intro s
  constructor
  · intro x hx
    simpa only [(hT s).2] using (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le (T s) ⟨x,hx⟩).trans (hT s).1
  · intro x hx y hy
    have h := OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le (T s) ⟨x,hx⟩ ⟨y,hy⟩
    rw [(hT s).2, (hT s).2] at h
    exact h.trans (mul_le_mul_of_nonneg_right (hT s).1 (Real.rpow_nonneg dist_nonneg _))

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Dirichlet_UniformThirdRegularity
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Module
open scoped ContDiff Matrix.Norms.Elementwise ComplexOrder
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.LinearAlgebra.Moore

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local notation "E" => OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4

attribute [local instance] OAI.Analysis.PDE.Schauder.uniformThird1Group
attribute [local instance] OAI.Analysis.PDE.Schauder.uniformThird1Space
local instance uniformThird2Group_r951f0e_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
attribute [local instance] OAI.Analysis.PDE.Schauder.uniformThird2Space
local instance uniformThird3Group_r951f0e_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance uniformThird3Space_r951f0e_1 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
/-- Uniform global third derivatives, including the physical boundary,
without a local-estimate or a higher-derivative hypothesis. -/
theorem InteriorThirdPathData.uniform_third_bounds
    (e : E ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : E → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK) (hn : 3 ≤ n*4)
    (hr : ContDiff ℝ ∞ r) (hB₀ : ContDiff ℝ 4 B₀)
    (hF₀ : ContDiff ℝ 2 F₀) (hF₁ : ContDiff ℝ 2 F₁)
    (hrper : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat r) (hBper : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat B₀)
    (hp₀ : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat F₀) (hp₁ : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat F₁)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K) (hne : {x | r x ≤ 0}.Nonempty)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x) :
    ∃ M > 0, ∀ s : OAI.Analysis.PDE.Dirichlet.SmoothPathSolution e lat r B₀ F₀ F₁,
      (∀ x, r x ≤ 0 → ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => B₀ y+s.u y))) x‖ ≤ M) ∧
      (∀ x, r x ≤ 0 → ∀ y, r y ≤ 0 →
        ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fun z => B₀ z+s.u z))) x-
          fderiv ℝ (fderiv ℝ (fderiv ℝ (fun z => B₀ z+s.u z))) y‖ ≤ M*dist x y^d.exponent) := by
  exact d.uniform_third_bounds_of_boundary e lat hK hn hr.continuous hB₀ hF₀ hF₁
    hrper hBper hbounded (d.boundary_third_estimate e lat hK hn hr hB₀ hF₀ hF₁
      hrper hp₀ hp₁ hbounded hne hreg hpos₀ hpos₁)

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Fourth_LowerJets
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Module
open scoped BoundedContinuousFunction ContDiff
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local notation "E" => CoordinateSpace n 4

theorem exists_holder_field_of_continuous_bounds {X F : Type*} [MetricSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {α M : ℝ} (hα : 0 ≤ α) (hM : 0 ≤ M)
    (f : X → F) (hf : Continuous f) (hb : ∀ x, ‖f x‖ ≤ M)
    (hh : ∀ x y, ‖f x-f y‖ ≤ M*dist x y^α) :
    ∃ U : OAI.Analysis.Normed.Function.Holder.HolderMap X F α, (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value U x=f x) ∧ ‖U‖ ≤ M := by
  let v : X →ᵇ F := BoundedContinuousFunction.ofNormedAddCommGroup f hf M hb
  let U := OAI.Analysis.Normed.Function.Holder.HolderMap.ofBounded hα v hh
  refine ⟨U, fun _ => rfl, ?_⟩
  exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_ofBounded_le hα v hM hh).trans
    (max_le (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ hM _) le_rfl)

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Closed_FourthRegularity
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative_lowerHalf _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative_ofContDiff _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative_sub _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative_lowerHalf _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative_ofContDiff _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative_sub _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.secondOrderCLM_apply _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.value_lowerHalf _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.value_ofContDiff _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.value_sub _root_.OAI.Analysis.PDE.Schauder.globalC2Evaluation_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Normed.Function.Holder

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

attribute [local instance] OAI.Analysis.PDE.Dirichlet.closedFourthRegFirstGroup
attribute [local instance] OAI.Analysis.PDE.Dirichlet.closedFourthRegFirstSpace
attribute [local instance] OAI.Analysis.PDE.Dirichlet.closedFourthRegSecondGroup
attribute [local instance] OAI.Analysis.PDE.Dirichlet.closedFourthRegSecondSpace
attribute [local instance] OAI.Analysis.PDE.Dirichlet.closedFourthRegThirdGroup
attribute [local instance] OAI.Analysis.PDE.Dirichlet.closedFourthRegThirdSpace
attribute [local instance] OAI.Analysis.PDE.Dirichlet.closedFourthRegFourthGroup
local instance closedFourthRegFourthSpace_r951f0e_1 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] F) := inferInstance
omit [Nontrivial E] in
/-- A genuine C² Hölder jet, interior C⁴ regularity, and continuous closed
third/fourth derivative traces imply C⁴ regularity on the closed regular
domain. No differentiability of the zero extensions outside the domain is used. -/
theorem C2Holder.contDiffOn_four_closed_of_traces
    {r : E → ℝ} (hr : ContDiff ℝ 3 r)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := F) hΩD α)
    (hv : ContDiffOn ℝ 4 (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value U)) {x | r x < 0})
    (T : {x | r x ≤ 0} →ᵇ (E →L[ℝ] E →L[ℝ] E →L[ℝ] F))
    (Q : {x | r x ≤ 0} →ᵇ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] F))
    (hT : ∀ x (hx : r x < 0), T ⟨x, hx.le⟩ =
      fderiv ℝ (fderiv ℝ (fderiv ℝ (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value U)))) x)
    (hQ : ∀ x (hx : r x < 0), Q ⟨x, hx.le⟩ =
      fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value U))))) x) :
    ContDiffOn ℝ 4 (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value U)) {x | r x ≤ 0} := by
  have hΩ : IsOpen {x | r x < 0} := isOpen_lt hr.continuous continuous_const
  apply contDiffOn_four_regular_sublevel_of_continuous_traces hr hreg
    (OAI.Analysis.Normed.Function.Holder.continuousOn_boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value U))
    (OAI.Analysis.Normed.Function.Holder.continuousOn_boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U))
    (OAI.Analysis.Normed.Function.Holder.continuousOn_boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U))
    (OAI.Analysis.Normed.Function.Holder.continuousOn_boundedZeroExtension T) (OAI.Analysis.Normed.Function.Holder.continuousOn_boundedZeroExtension Q)
    (fun x hx => OAI.Analysis.Normed.Function.Holder.C2Holder.hasFDerivAt_value_extension U hx)
    (fun x hx => OAI.Analysis.Normed.Function.Holder.C2Holder.hasFDerivAt_first_extension U hx)
  · intro x hx
    rw [OAI.Analysis.Normed.Function.Holder.boundedZeroExtension_apply T (x := x) hx.le, hT x hx]
    have he : OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U) =ᶠ[𝓝 x]
        fderiv ℝ (fderiv ℝ (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value U))) := by
      filter_upwards [hΩ.mem_nhds hx] with y hy
      rw [OAI.Analysis.Normed.Function.Holder.boundedZeroExtension_apply (OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U) (x := y) hy.le]
      exact (OAI.Analysis.Normed.Function.Holder.C2Holder.genuine_derivatives hΩ U hy).2.symm
    have hd := (((hv x hx).contDiffAt (hΩ.mem_nhds hx)).fderiv_right
      (m := 3) (by norm_num)).fderiv_right (m := 2) (by norm_num)
    exact (hd.differentiableAt (by norm_num)).hasFDerivAt.congr_of_eventuallyEq he
  · intro x hx
    rw [OAI.Analysis.Normed.Function.Holder.boundedZeroExtension_apply Q (x := x) hx.le, hQ x hx]
    have he : OAI.Analysis.Normed.Function.Holder.boundedZeroExtension T =ᶠ[𝓝 x]
        fderiv ℝ (fderiv ℝ (fderiv ℝ (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value U)))) := by
      filter_upwards [hΩ.mem_nhds hx] with y hy
      rw [OAI.Analysis.Normed.Function.Holder.boundedZeroExtension_apply T (x := y) hy.le]
      exact hT y hy
    have hd := ((((hv x hx).contDiffAt (hΩ.mem_nhds hx)).fderiv_right
      (m := 3) (by norm_num)).fderiv_right (m := 2) (by norm_num)).fderiv_right
        (m := 1) (by norm_num)
    exact (hd.differentiableAt (by norm_num)).hasFDerivAt.congr_of_eventuallyEq he

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Path_FourthRegularity
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_apply _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_castSucc _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_last _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_apply _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_last _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_castSucc _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_last _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_bilinear _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_bilinearCLM _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_constant _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_finiteProduct _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_listProduct _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_pair _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_sum _root_.OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace.value_lowerHalf _root_.OAI.Analysis.Normed.Function.Holder.fieldEvaluation_apply _root_.OAI.Analysis.Normed.Function.Holder.value_mooreDetField _root_.OAI.Analysis.Normed.Function.Holder.value_pfaffianField _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply _root_.OAI.Analysis.PDE.Concentration.physicalCellLatticeMap_apply _root_.OAI.Analysis.PDE.Concentration.spatialCellLatticeMap_apply _root_.OAI.Analysis.PDE.Dirichlet.coefficientReindex_apply _root_.OAI.Analysis.PDE.Dirichlet.mooreCoefficientJetMap_actual _root_.OAI.Analysis.PDE.Elliptic.value_holderEvaluate _root_.OAI.Analysis.PDE.Elliptic.value_scalarHolderMul _root_.OAI.Analysis.PDE.Schauder.SupportedHolder.value_add _root_.OAI.Analysis.PDE.Schauder.SupportedHolder.value_smul _root_.OAI.Analysis.PDE.Schauder.affineDriftHolder_value _root_.OAI.Analysis.PDE.Schauder.affineGradientHolder_value _root_.OAI.Analysis.PDE.Schauder.compactBoundaryLiftEvaluation_apply _root_.OAI.Analysis.PDE.Schauder.compactC1Holder_value _root_.OAI.Analysis.PDE.Schauder.cutoffFirstHolder_value _root_.OAI.Analysis.PDE.Schauder.cutoffSecondHolder_value _root_.OAI.Analysis.PDE.Schauder.differenceHolder_value _root_.OAI.Analysis.PDE.Schauder.globalC2Evaluation_apply _root_.OAI.Analysis.PDE.Schauder.holderAffinePullback_value _root_.OAI.Analysis.PDE.Schauder.holderGradientEvaluation_value _root_.OAI.Analysis.PDE.Schauder.holderIsometricPullback_apply _root_.OAI.Analysis.PDE.Schauder.holderLinearAffinePullback_value _root_.OAI.Analysis.PDE.Schauder.holderMultiply_value _root_.OAI.Analysis.PDE.Schauder.holderTranslation_value _root_.OAI.Analysis.PDE.Schauder.matrixEntryHolder_value _root_.OAI.Analysis.PDE.Schauder.normalizedHolderCoefficient_value _root_.OAI.Analysis.PDE.Schauder.regularizedTraceEvaluation_apply _root_.OAI.Analysis.PDE.Schauder.value_holderTranspose _root_.OAI.Analysis.PDE.Schauder.value_transformedHessianField
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Module Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local notation "E" => CoordinateSpace n 4

attribute [local instance] OAI.Analysis.PDE.Dirichlet.pathFourthRegFirstGroup
attribute [local instance] OAI.Analysis.PDE.Dirichlet.pathFourthRegFirstSpace
attribute [local instance] OAI.Analysis.PDE.Dirichlet.pathFourthRegSecondGroup
attribute [local instance] OAI.Analysis.PDE.Dirichlet.pathFourthRegSecondSpace
attribute [local instance] OAI.Analysis.PDE.Dirichlet.pathFourthRegThirdGroup
attribute [local instance] OAI.Analysis.PDE.Dirichlet.pathFourthRegThirdSpace
attribute [local instance] OAI.Analysis.PDE.Dirichlet.pathFourthRegFourthGroup
local instance pathFourthRegFourthSpace_r951f0e_1 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
/-- Uniform closed third/fourth jet estimates upgrade the actual Banach
path limit to C⁴ on the entire closed physical domain. -/
theorem BanachPathLimit.contDiffOn_four_closed
    (hn : 1 ≤ n) {e : E ≃L[ℝ] P × V} {lat : Basis ι ℝ P}
    {r B₀ F₀ F₁ : E → ℝ}
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {β t : ℝ}
    {s : ℕ → SmoothPathSolution e lat r B₀ F₀ F₁}
    (L : BanachPathLimit e lat r B₀ F₀ F₁ hΩD β s t)
    (hr : ContDiff ℝ 3 r) (hB₀ : ContDiff ℝ 4 B₀)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {α C₃ C₄ M₀ M₁ M₂ M₃ M₄ : ℝ} (hα : 0 < α)
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hM₃ : 0 ≤ M₃) (hM₄ : 0 ≤ M₄)
    (h₀ : ∀ j x, r x ≤ 0 → ‖B₀ x+(s j).u x‖ ≤ M₀)
    (h₁ : ∀ j x, r x ≤ 0 → ‖fderiv ℝ (fun y => B₀ y+(s j).u y) x‖ ≤ M₁)
    (h₂ : ∀ j x, r x ≤ 0 → ‖fderiv ℝ (fderiv ℝ (fun y => B₀ y+(s j).u y)) x‖ ≤ M₂)
    (h₃ : ∀ j x, r x ≤ 0 →
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => B₀ y+(s j).u y))) x‖ ≤ M₃)
    (h₄ : ∀ j x, r x ≤ 0 →
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => B₀ y+(s j).u y)))) x‖ ≤ M₄)
    (hholder₃ : ∀ j x, r x ≤ 0 → ∀ y, r y ≤ 0 →
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fun z => B₀ z+(s j).u z))) x -
        fderiv ℝ (fderiv ℝ (fderiv ℝ (fun z => B₀ z+(s j).u z))) y‖ ≤ C₃*dist x y^α)
    (hholder₄ : ∀ j x, r x ≤ 0 → ∀ y, r y ≤ 0 →
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (fun z => B₀ z+(s j).u z)))) x -
        fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (fun z => B₀ z+(s j).u z)))) y‖ ≤ C₄*dist x y^α) :
    ContDiffOn ℝ 4 (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value L.value)) {x | r x ≤ 0} := by
  let : NeZero n := ⟨by omega⟩
  obtain ⟨T, _, hT⟩ := L.exists_closed_third_derivative hn hr
    (hB₀.of_le (by norm_num)) hreg hα hM₁ hM₂ hM₃ h₀ h₁ h₂ h₃ hholder₃
  obtain ⟨hv, Q, _, hQ⟩ := L.exists_closed_fourth_derivative hn hr hB₀ hreg
    hα hM₁ hM₂ hM₃ hM₄ h₀ h₁ h₂ h₃ h₄ hholder₄
  exact OAI.Analysis.PDE.Dirichlet.C2Holder.contDiffOn_four_closed_of_traces hr hreg L.value hv
    (OAI.Analysis.Normed.Function.Holder.HolderMap.value T) (OAI.Analysis.Normed.Function.Holder.HolderMap.value Q) hT hQ

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Fourth_Limit
attribute [-simp] _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_pair _root_.OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace.value_lowerHalf _root_.OAI.Analysis.PDE.Schauder.differenceHolder_value _root_.OAI.Analysis.PDE.Schauder.holderTranslation_value _root_.OAI.Analysis.PDE.Schauder.value_holderTranspose _root_.OAI.Analysis.PDE.Schauder.value_transformedHessianField
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Closed C⁴ regularity of actual Banach path limits from uniform fourth
Hölder fields. The third-order estimate is already a consequence of the
fixed data and is not an additional hypothesis in the final theorem. -/
noncomputable section
open Set Module
open scoped ContDiff BoundedContinuousFunction
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder OAI.Analysis.PDE.Elliptic

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local notation "E" => CoordinateSpace n 4

theorem exists_holder_field_half_of_bounds {X F : Type*} [MetricSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {α M : ℝ} (hα : 0 ≤ α) (hM : 0 ≤ M)
    (f : X → F) (hf : Continuous f) (hb : ∀ x, ‖f x‖ ≤ M)
    (hh : ∀ x y, ‖f x-f y‖ ≤ M*dist x y^α) :
    ∃ U : OAI.Analysis.Normed.Function.Holder.HolderMap X F (α/2), (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value U x=f x) ∧ ‖U‖ ≤ 2*M := by
  obtain ⟨U,eU,hU⟩ := exists_holder_field_of_continuous_bounds hα hM f hf hb hh
  exact ⟨OAI.Analysis.Normed.Function.Holder.HolderMap.lowerHalf hα U,eU,
    (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_lowerHalf_le_twice hα U).trans
      (mul_le_mul_of_nonneg_left hU (by norm_num))⟩

attribute [local instance] OAI.Analysis.PDE.Dirichlet.flG1
attribute [local instance] OAI.Analysis.PDE.Dirichlet.flS1
attribute [local instance] OAI.Analysis.PDE.Dirichlet.flG2
attribute [local instance] OAI.Analysis.PDE.Dirichlet.flS2
attribute [local instance] OAI.Analysis.PDE.Dirichlet.flG3
attribute [local instance] OAI.Analysis.PDE.Dirichlet.flS3
attribute [local instance] OAI.Analysis.PDE.Dirichlet.flG4
attribute [local instance] OAI.Analysis.PDE.Dirichlet.flS4
theorem BanachPathLimit.contDiffOn_four_closed_of_holder_fields
    (hn : 1 ≤ n) {e : E ≃L[ℝ] P × V} {lat : Basis ι ℝ P}
    {r B₀ F₀ F₁ : E → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : OAI.Analysis.PDE.Schauder.InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK)
    {β t : ℝ} {s : ℕ → SmoothPathSolution e lat r B₀ F₀ F₁}
    (L : BanachPathLimit e lat r B₀ F₀ F₁ hΩK β s t)
    (hr : ContDiff ℝ 3 r) (hB₀ : ContDiff ℝ 4 B₀)
    (hreg : ∀ x, r x=0 → fderiv ℝ r x ≠ 0)
    {γ M₃ M₄ : ℝ} (hγ : 0 < γ) (hM₃ : 0 ≤ M₃) (hM₄ : 0 ≤ M₄)
    (hthird : ∀ a : SmoothPathSolution e lat r B₀ F₀ F₁,
      ∃ T : OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) γ,
        (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value T x =
          fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => B₀ y+a.u y))) x) ∧ ‖T‖ ≤ M₃)
    (hfourth : ∀ a : SmoothPathSolution e lat r B₀ F₀ F₁,
      OAI.Analysis.PDE.Elliptic.HasFourthHolderBound {x | r x ≤ 0} γ (fun y => B₀ y+a.u y) M₄) :
    ContDiffOn ℝ 4 (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value L.value)) {x | r x ≤ 0} := by
  have h₀ : ∀ j x, r x ≤ 0 → ‖B₀ x+(s j).u x‖ ≤ d.normBound := by
    intro j x hx
    rw [← d.jet_value (s j) ⟨x,hx⟩]
    exact ((OAI.Analysis.Normed.Function.Holder.C2Holder.value (d.jets (s j))).norm_coe_le_norm _).trans
      ((OAI.Analysis.Normed.Function.Holder.C2Holder.norm_value_le _).trans (d.jet_norm _))
  have h₁ : ∀ j x, r x ≤ 0 →
      ‖fderiv ℝ (fun y => B₀ y+(s j).u y) x‖ ≤ d.normBound := by
    intro j x hx
    rw [← d.jet_first (s j) ⟨x,hx⟩]
    exact ((OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative (d.jets (s j))).norm_coe_le_norm _).trans
      ((OAI.Analysis.Normed.Function.Holder.C2Holder.norm_firstDerivative_le _).trans (d.jet_norm _))
  have h₂ : ∀ j x, r x ≤ 0 →
      ‖fderiv ℝ (fderiv ℝ (fun y => B₀ y+(s j).u y)) x‖ ≤ d.normBound := by
    intro j x hx
    rw [← d.jet_second (s j) ⟨x,hx⟩]
    exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le (OAI.Analysis.Normed.Function.Holder.C2Holder.hessianCLM (d.jets (s j))) _).trans
      ((OAI.Analysis.Normed.Function.Holder.C2Holder.norm_hessianCLM_apply_le _).trans (d.jet_norm _))
  apply L.contDiffOn_four_closed hn hr hB₀ hreg hγ
    d.normBound_pos.le d.normBound_pos.le hM₃ hM₄ h₀ h₁ h₂
  · intro j x hx
    obtain ⟨T,eT,hT⟩ := hthird (s j)
    rw [← eT ⟨x,hx⟩]
    exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le T _).trans hT
  · intro j x hx
    obtain ⟨T,eT,hT⟩ := hfourth (s j)
    rw [← eT ⟨x,hx⟩]
    exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le T _).trans hT
  · intro j x hx y hy
    obtain ⟨T,eT,hT⟩ := hthird (s j)
    rw [← eT ⟨x,hx⟩,← eT ⟨y,hy⟩]
    exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le T _ _).trans
      (mul_le_mul_of_nonneg_right hT (Real.rpow_nonneg dist_nonneg _))
  · intro j x hx y hy
    obtain ⟨T,eT,hT⟩ := hfourth (s j)
    rw [← eT ⟨x,hx⟩,← eT ⟨y,hy⟩]
    exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le T _ _).trans
      (mul_le_mul_of_nonneg_right hT (Real.rpow_nonneg dist_nonneg _))

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_ThirdHolderHalf
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_apply _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_castSucc _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_last _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_apply _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_last _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_castSucc _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_last _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_pair _root_.OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace.value_lowerHalf _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply _root_.OAI.Analysis.PDE.Concentration.physicalCellLatticeMap_apply _root_.OAI.Analysis.PDE.Concentration.spatialCellLatticeMap_apply _root_.OAI.Analysis.PDE.Dirichlet.mooreCoefficientJetMap_actual _root_.OAI.Analysis.PDE.Schauder.differenceHolder_value _root_.OAI.Analysis.PDE.Schauder.holderTranslation_value _root_.OAI.Analysis.PDE.Schauder.value_holderTranspose _root_.OAI.Analysis.PDE.Schauder.value_transformedHessianField
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Module
open scoped ContDiff
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local notation "E" => CoordinateSpace n 4
attribute [local instance] flG1 flS1 flG2 flS2 flG3 flS3

theorem _root_.OAI.Analysis.PDE.Schauder.InteriorThirdPathData.uniform_third_holder_fields_half
    (hn : 1 ≤ n) (e : E ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : E → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : OAI.Analysis.PDE.Schauder.InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK)
    (hr : ContDiff ℝ ∞ r) (hB₀ : ContDiff ℝ 4 B₀)
    (hF₀ : ContDiff ℝ 2 F₀) (hF₁ : ContDiff ℝ 2 F₁)
    (hrp : LatticePeriodic e lat r) (hBp : LatticePeriodic e lat B₀)
    (hp₀ : LatticePeriodic e lat F₀) (hp₁ : LatticePeriodic e lat F₁)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K) (hne : {x | r x ≤ 0}.Nonempty)
    (hreg : ∀ x, r x=0 → fderiv ℝ r x ≠ 0)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x) :
    ∃ M > 0, ∀ a : SmoothPathSolution e lat r B₀ F₀ F₁,
      ∃ T : OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) (d.exponent/2),
        (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value T x =
          fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => B₀ y+a.u y))) x) ∧ ‖T‖ ≤ M := by
  obtain ⟨R,hR,hthird⟩ := d.uniform_third_bounds e lat hK (by omega) hr hB₀ hF₀ hF₁
    hrp hBp hp₀ hp₁ hbounded hne hreg hpos₀ hpos₁
  refine ⟨2*R,mul_pos (by norm_num) hR,?_⟩
  intro a
  let f3 := fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => B₀ y+a.u y)))
  have hf3 : Continuous f3 := by
    exact ((((hB₀.add a.smooth).fderiv_right (m := 3) (by norm_num)).fderiv_right
      (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)).continuous
  exact exists_holder_field_half_of_bounds d.exponent_pos.le hR.le
    (fun x : {x | r x ≤ 0} => f3 x) (hf3.comp continuous_subtype_val)
    (fun x => (hthird a).1 x x.property)
    (fun x y => (hthird a).2 x x.property y y.property)

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Fourth_UniformLimit
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_apply _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_castSucc _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_last _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_apply _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_last _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_castSucc _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_last _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_pair _root_.OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace.value_lowerHalf _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply _root_.OAI.Analysis.PDE.Concentration.physicalCellLatticeMap_apply _root_.OAI.Analysis.PDE.Concentration.spatialCellLatticeMap_apply _root_.OAI.Analysis.PDE.Dirichlet.mooreCoefficientJetMap_actual _root_.OAI.Analysis.PDE.Schauder.differenceHolder_value _root_.OAI.Analysis.PDE.Schauder.holderTranslation_value _root_.OAI.Analysis.PDE.Schauder.value_holderTranspose _root_.OAI.Analysis.PDE.Schauder.value_transformedHessianField
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Module
open scoped ContDiff BoundedContinuousFunction
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder OAI.Analysis.PDE.Elliptic

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local notation "E" => CoordinateSpace n 4
attribute [local instance] flG1 flS1 flG2 flS2 flG3 flS3 flG4 flS4

/-- With the data-only third-order estimate already proved, uniform actual
fourth-order Hölder bounds suffice for closed C⁴ regularity of every Banach
path limit. The limit's original C² Hölder exponent is arbitrary. -/
theorem BanachPathLimit.contDiffOn_four_closed_of_uniform_fourth
    (hn : 1 ≤ n) {e : E ≃L[ℝ] P × V} {lat : Basis ι ℝ P}
    {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : E → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : OAI.Analysis.PDE.Schauder.InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK)
    {β t : ℝ} {s : ℕ → SmoothPathSolution e lat r B₀ F₀ F₁}
    (L : BanachPathLimit e lat r B₀ F₀ F₁ hΩK β s t)
    (hr : ContDiff ℝ ∞ r) (hB₀ : ContDiff ℝ 4 B₀)
    (hF₀ : ContDiff ℝ 2 F₀) (hF₁ : ContDiff ℝ 2 F₁)
    (hrp : LatticePeriodic e lat r) (hBp : LatticePeriodic e lat B₀)
    (hp₀ : LatticePeriodic e lat F₀) (hp₁ : LatticePeriodic e lat F₁)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K) (hne : {x | r x ≤ 0}.Nonempty)
    (hreg : ∀ x, r x=0 → fderiv ℝ r x ≠ 0)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x)
    (hfourth : ∃ M > 0, ∀ a : SmoothPathSolution e lat r B₀ F₀ F₁,
      OAI.Analysis.PDE.Elliptic.HasFourthHolderBound {x | r x ≤ 0} (d.exponent/2) (fun y => B₀ y+a.u y) M) :
    ContDiffOn ℝ 4 (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value L.value)) {x | r x ≤ 0} := by
  obtain ⟨R,hR,hthird⟩ := d.uniform_third_holder_fields_half hn e lat hK hr hB₀ hF₀ hF₁
    hrp hBp hp₀ hp₁ hbounded hne hreg hpos₀ hpos₁
  obtain ⟨M,hM,hfourth⟩ := hfourth
  exact L.contDiffOn_four_closed_of_holder_fields hn d (hr.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) hB₀ hreg
    (half_pos d.exponent_pos) hR.le hM.le hthird hfourth

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Boundary_Continuity_Compact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Module
open scoped ContDiff
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder OAI.Analysis.PDE.Elliptic

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local notation "E" => CoordinateSpace (n+1) 4

/-- The actual fourth-order a priori estimate closes the smooth solution
class under the Banach subsequential limits used by the continuity method. -/
theorem hasC4PathLimits_of_uniform_fourth_oai
    (e : E ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : E → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : OAI.Analysis.PDE.Schauder.InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK)
    (hr : ContDiff ℝ ∞ r) (hB₀ : ContDiff ℝ 4 B₀)
    (hF₀ : ContDiff ℝ 2 F₀) (hF₁ : ContDiff ℝ 2 F₁)
    (hrp : LatticePeriodic e lat r) (hBp : LatticePeriodic e lat B₀)
    (hp₀ : LatticePeriodic e lat F₀) (hp₁ : LatticePeriodic e lat F₁)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K) (hne : {x | r x ≤ 0}.Nonempty)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x)
    (hfourth : ∃ M > 0, ∀ a : SmoothPathSolution e lat r B₀ F₀ F₁,
      OAI.Analysis.PDE.Elliptic.HasFourthHolderBound {x | r x ≤ 0} (d.exponent/2) (fun y => B₀ y+a.u y) M) :
    HasC4PathLimits e lat d := by
  intro s t L
  exact L.contDiffOn_four_closed_of_uniform_fourth (by omega) hK d hr hB₀ hF₀ hF₁
    hrp hBp hp₀ hp₁ hbounded hne hreg hpos₀ hpos₁ hfourth

end OAI.Analysis.PDE.Dirichlet
end
end

theorem solution.{u_1, u_2, u_3} : type_of% @OAI.Analysis.PDE.Dirichlet.hasC4PathLimits_of_uniform_fourth_oai.{u_1, u_2, u_3} := @OAI.Analysis.PDE.Dirichlet.hasC4PathLimits_of_uniform_fourth_oai.{u_1, u_2, u_3}
