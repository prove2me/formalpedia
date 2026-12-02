-- Prove2me | solution 1 for OAI.Analysis.PDE.Elliptic.fourth_fderiv_comp
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T13:59:40.630961+00:00
-- url     : https://prove2.me/submissions/1fbfde71-5dfd-418d-9413-939073e4e0a2

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Module.ZLattice.Basic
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
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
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
import Definitions.hex_d4.hex_0a.Def_OAIQ538LSB002
import Definitions.hex_1f.hex_fa.Def_OAIQ538LSB003
import Definitions.hex_ad.hex_0d.Def_OAIQ538LSB004

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_ChainRule
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Filter
open scoped Topology

theorem second_fderiv_comp
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : E → F} {f : F → G} {x : E}
    (hf : ContDiffAt ℝ 2 f (g x)) (hg : ContDiffAt ℝ 2 g x) (v w : E) :
    fderiv ℝ (fderiv ℝ (fun y => f (g y))) x v w =
      fderiv ℝ (fderiv ℝ f) (g x) (fderiv ℝ g x v) (fderiv ℝ g x w) +
      fderiv ℝ f (g x) (fderiv ℝ (fderiv ℝ g) x v w) := by
  have hfg : (fun y => fderiv ℝ (fun z => f (g z)) y) =ᶠ[𝓝 x]
      (fun y => (fderiv ℝ f (g y)).comp (fderiv ℝ g y)) := by
    filter_upwards [hg.eventually (by norm_num),
      hg.continuousAt.tendsto.eventually (hf.eventually (by norm_num))] with y hgy hfy
    exact fderiv_fun_comp y (hfy.differentiableAt (by norm_num)) (hgy.differentiableAt (by norm_num))
  have h1 := ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt.comp x
    (hg.differentiableAt (by norm_num)).hasFDerivAt
  have h2 := ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hd := h1.clm_comp h2
  have he := hfg.fderiv_eq.trans hd.fderiv
  have hh := congrArg (fun L => L v w) he
  simpa [ContinuousLinearMap.comp_apply, add_comm] using hh

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Third_ChainRule
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The actual third Fréchet derivative under a boundary coordinate change. -/

noncomputable section
open Filter
open scoped Topology
namespace OAI.Analysis.PDE.Elliptic

theorem third_fderiv_comp
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : E → F} {f : F → G} {x : E}
    (hf : ContDiffAt ℝ 3 f (g x)) (hg : ContDiffAt ℝ 3 g x) (q v w : E) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => f (g y)))) x q v w =
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (g x)
        (fderiv ℝ g x q) (fderiv ℝ g x v) (fderiv ℝ g x w) +
      fderiv ℝ (fderiv ℝ f) (g x)
        (fderiv ℝ (fderiv ℝ g) x q v) (fderiv ℝ g x w) +
      fderiv ℝ (fderiv ℝ f) (g x)
        (fderiv ℝ g x v) (fderiv ℝ (fderiv ℝ g) x q w) +
      fderiv ℝ (fderiv ℝ f) (g x)
        (fderiv ℝ g x q) (fderiv ℝ (fderiv ℝ g) x v w) +
      fderiv ℝ f (g x) (fderiv ℝ (fderiv ℝ (fderiv ℝ g)) x q v w) := by
  have hfd : DifferentiableAt ℝ f (g x) := hf.differentiableAt (by norm_num)
  have hgd : DifferentiableAt ℝ g x := hg.differentiableAt (by norm_num)
  have hf₁ : ContDiffAt ℝ 2 (fderiv ℝ f) (g x) := hf.fderiv_right (by norm_num)
  have hf₂ : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ f)) (g x) := hf₁.fderiv_right (by norm_num)
  have hg₁ : ContDiffAt ℝ 2 (fderiv ℝ g) x := hg.fderiv_right (by norm_num)
  have hg₂ : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ g)) x := hg₁.fderiv_right (by norm_num)
  have ha := (hf₂.differentiableAt one_ne_zero).hasFDerivAt.comp x hgd.hasFDerivAt
  have hb := (hg₁.differentiableAt (by norm_num)).hasFDerivAt.clm_apply (hasFDerivAt_const v x)
  have hc := (hg₁.differentiableAt (by norm_num)).hasFDerivAt.clm_apply (hasFDerivAt_const w x)
  have hd := (hf₁.differentiableAt (by norm_num)).hasFDerivAt.comp x hgd.hasFDerivAt
  have he := ((hg₂.differentiableAt one_ne_zero).hasFDerivAt.clm_apply
    (hasFDerivAt_const v x)).clm_apply (hasFDerivAt_const w x)
  have hright := ((ha.clm_apply hb).clm_apply hc).add (hd.clm_apply he)
  have hfg : ContDiffAt ℝ 3 (fun y => f (g y)) x := hf.comp x hg
  have hfg₁ : ContDiffAt ℝ 2 (fderiv ℝ (fun y => f (g y))) x :=
    hfg.fderiv_right (by norm_num)
  have hfg₂ : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ (fun y => f (g y)))) x :=
    hfg₁.fderiv_right (by norm_num)
  have hleft := ((hfg₂.differentiableAt one_ne_zero).hasFDerivAt.clm_apply
    (hasFDerivAt_const v x)).clm_apply (hasFDerivAt_const w x)
  have heq : (fun y => fderiv ℝ (fderiv ℝ (fun z => f (g z))) y v w) =ᶠ[𝓝 x]
      (fun y => fderiv ℝ (fderiv ℝ f) (g y) (fderiv ℝ g y v) (fderiv ℝ g y w) +
        fderiv ℝ f (g y) (fderiv ℝ (fderiv ℝ g) y v w)) := by
    filter_upwards [hg.eventually (by norm_num),
      hg.continuousAt.tendsto.eventually (hf.eventually (by norm_num))]
      with y hgy hfy
    exact second_fderiv_comp (hfy.of_le (by norm_num)) (hgy.of_le (by norm_num)) v w
  have hder := hleft.unique (hright.congr_of_eventuallyEq heq)
  have hval := congrArg (fun L => L q) hder
  simpa only [Function.comp_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    add_apply, zero_apply, map_zero, zero_add,
    add_zero, add_assoc, add_left_comm, add_comm] using hval

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Fourth_ChainRule
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Fourth derivatives under a fixed nonlinear coordinate change. -/

noncomputable section
open Filter
open scoped Topology
namespace OAI.Analysis.PDE.Elliptic

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthChainFFirstGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthChainFFirstSpace
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthChainFSecondGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthChainFSecondSpace
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthChainFThirdGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthChainFThirdSpace
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthChainGFirstGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthChainGFirstSpace
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthChainGSecondGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthChainGSecondSpace
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthChainGThirdGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthChainGThirdSpace
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthChainCFirstGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthChainCFirstSpace
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthChainCSecondGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthChainCSecondSpace
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthChainCThirdGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthChainCThirdSpace
private theorem thirdChainTerm1_derivative {g : E → F} {f : F → G} {x : E}
    (hf : ContDiffAt ℝ 4 f (g x)) (hg : ContDiffAt ℝ 4 g x) (v w z : E) :
    DifferentiableAt ℝ (thirdChainTerm1 f g v w z) x ∧ ∀ q,
      fderiv ℝ (thirdChainTerm1 f g v w z) x q =
        (fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ f))) (g x)) ((fderiv ℝ g x) q) ((fderiv ℝ g x) v) ((fderiv ℝ g x) w) ((fderiv ℝ g x) z) +
        (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (g x)) ((fderiv ℝ (fderiv ℝ g) x) q v) ((fderiv ℝ g x) w) ((fderiv ℝ g x) z) +
        (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (g x)) ((fderiv ℝ g x) v) ((fderiv ℝ (fderiv ℝ g) x) q w) ((fderiv ℝ g x) z) +
        (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (g x)) ((fderiv ℝ g x) v) ((fderiv ℝ g x) w) ((fderiv ℝ (fderiv ℝ g) x) q z) := by
  have hgd := (hg.differentiableAt (by norm_num)).hasFDerivAt
  have hf₁ : ContDiffAt ℝ 3 (fderiv ℝ f) (g x) := hf.fderiv_right (by norm_num)
  have hf₂ : ContDiffAt ℝ 2 (fderiv ℝ (fderiv ℝ f)) (g x) := hf₁.fderiv_right (by norm_num)
  have hf₃ : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ (fderiv ℝ f))) (g x) :=
    hf₂.fderiv_right (by norm_num)
  have hg₁ : ContDiffAt ℝ 3 (fderiv ℝ g) x := hg.fderiv_right (by norm_num)
  have hg₂ : ContDiffAt ℝ 2 (fderiv ℝ (fderiv ℝ g)) x := hg₁.fderiv_right (by norm_num)
  have hg₃ : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ (fderiv ℝ g))) x :=
    hg₂.fderiv_right (by norm_num)
  have hF₁ := (hf₁.differentiableAt (by norm_num)).hasFDerivAt.comp x hgd
  have hF₂ := (hf₂.differentiableAt (by norm_num)).hasFDerivAt.comp x hgd
  have hF₃ := (hf₃.differentiableAt one_ne_zero).hasFDerivAt.comp x hgd
  have hG₁ (a : E) := (hg₁.differentiableAt (by norm_num)).hasFDerivAt.clm_apply
    (hasFDerivAt_const a x)
  have hG₂ (a b : E) := ((hg₂.differentiableAt (by norm_num)).hasFDerivAt.clm_apply
    (hasFDerivAt_const a x)).clm_apply (hasFDerivAt_const b x)
  have hG₃ (a b c : E) := (((hg₃.differentiableAt one_ne_zero).hasFDerivAt.clm_apply
    (hasFDerivAt_const a x)).clm_apply (hasFDerivAt_const b x)).clm_apply (hasFDerivAt_const c x)
  have hright := ((hF₃.clm_apply (hG₁ v)).clm_apply (hG₁ w)).clm_apply (hG₁ z)
  refine ⟨hright.differentiableAt, ?_⟩
  intro q
  change fderiv ℝ (fun y => fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (g y) (fderiv ℝ g y v) (fderiv ℝ g y w) (fderiv ℝ g y z)) x q = _
  have hval := congrArg (fun L => L q) hright.fderiv
  simpa only [thirdChainTerm1, Function.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, add_apply, zero_apply, map_zero, zero_add, add_zero,
    add_assoc, add_left_comm, add_comm] using hval

private theorem thirdChainTerm2_derivative {g : E → F} {f : F → G} {x : E}
    (hf : ContDiffAt ℝ 4 f (g x)) (hg : ContDiffAt ℝ 4 g x) (v w z : E) :
    DifferentiableAt ℝ (thirdChainTerm2 f g v w z) x ∧ ∀ q,
      fderiv ℝ (thirdChainTerm2 f g v w z) x q =
        (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (g x)) ((fderiv ℝ g x) q) ((fderiv ℝ (fderiv ℝ g) x) v w) ((fderiv ℝ g x) z) +
        (fderiv ℝ (fderiv ℝ f) (g x)) ((fderiv ℝ (fderiv ℝ (fderiv ℝ g)) x) q v w) ((fderiv ℝ g x) z) +
        (fderiv ℝ (fderiv ℝ f) (g x)) ((fderiv ℝ (fderiv ℝ g) x) v w) ((fderiv ℝ (fderiv ℝ g) x) q z) := by
  have hgd := (hg.differentiableAt (by norm_num)).hasFDerivAt
  have hf₁ : ContDiffAt ℝ 3 (fderiv ℝ f) (g x) := hf.fderiv_right (by norm_num)
  have hf₂ : ContDiffAt ℝ 2 (fderiv ℝ (fderiv ℝ f)) (g x) := hf₁.fderiv_right (by norm_num)
  have hf₃ : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ (fderiv ℝ f))) (g x) :=
    hf₂.fderiv_right (by norm_num)
  have hg₁ : ContDiffAt ℝ 3 (fderiv ℝ g) x := hg.fderiv_right (by norm_num)
  have hg₂ : ContDiffAt ℝ 2 (fderiv ℝ (fderiv ℝ g)) x := hg₁.fderiv_right (by norm_num)
  have hg₃ : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ (fderiv ℝ g))) x :=
    hg₂.fderiv_right (by norm_num)
  have hF₁ := (hf₁.differentiableAt (by norm_num)).hasFDerivAt.comp x hgd
  have hF₂ := (hf₂.differentiableAt (by norm_num)).hasFDerivAt.comp x hgd
  have hF₃ := (hf₃.differentiableAt one_ne_zero).hasFDerivAt.comp x hgd
  have hG₁ (a : E) := (hg₁.differentiableAt (by norm_num)).hasFDerivAt.clm_apply
    (hasFDerivAt_const a x)
  have hG₂ (a b : E) := ((hg₂.differentiableAt (by norm_num)).hasFDerivAt.clm_apply
    (hasFDerivAt_const a x)).clm_apply (hasFDerivAt_const b x)
  have hG₃ (a b c : E) := (((hg₃.differentiableAt one_ne_zero).hasFDerivAt.clm_apply
    (hasFDerivAt_const a x)).clm_apply (hasFDerivAt_const b x)).clm_apply (hasFDerivAt_const c x)
  have hright := (hF₂.clm_apply (hG₂ v w)).clm_apply (hG₁ z)
  refine ⟨hright.differentiableAt, ?_⟩
  intro q
  change fderiv ℝ (fun y => fderiv ℝ (fderiv ℝ f) (g y) (fderiv ℝ (fderiv ℝ g) y v w) (fderiv ℝ g y z)) x q = _
  have hval := congrArg (fun L => L q) hright.fderiv
  simpa only [thirdChainTerm2, Function.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, add_apply, zero_apply, map_zero, zero_add, add_zero,
    add_assoc, add_left_comm, add_comm] using hval

private theorem thirdChainTerm3_derivative {g : E → F} {f : F → G} {x : E}
    (hf : ContDiffAt ℝ 4 f (g x)) (hg : ContDiffAt ℝ 4 g x) (v w z : E) :
    DifferentiableAt ℝ (thirdChainTerm3 f g v w z) x ∧ ∀ q,
      fderiv ℝ (thirdChainTerm3 f g v w z) x q =
        (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (g x)) ((fderiv ℝ g x) q) ((fderiv ℝ g x) w) ((fderiv ℝ (fderiv ℝ g) x) v z) +
        (fderiv ℝ (fderiv ℝ f) (g x)) ((fderiv ℝ (fderiv ℝ g) x) q w) ((fderiv ℝ (fderiv ℝ g) x) v z) +
        (fderiv ℝ (fderiv ℝ f) (g x)) ((fderiv ℝ g x) w) ((fderiv ℝ (fderiv ℝ (fderiv ℝ g)) x) q v z) := by
  have hgd := (hg.differentiableAt (by norm_num)).hasFDerivAt
  have hf₁ : ContDiffAt ℝ 3 (fderiv ℝ f) (g x) := hf.fderiv_right (by norm_num)
  have hf₂ : ContDiffAt ℝ 2 (fderiv ℝ (fderiv ℝ f)) (g x) := hf₁.fderiv_right (by norm_num)
  have hf₃ : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ (fderiv ℝ f))) (g x) :=
    hf₂.fderiv_right (by norm_num)
  have hg₁ : ContDiffAt ℝ 3 (fderiv ℝ g) x := hg.fderiv_right (by norm_num)
  have hg₂ : ContDiffAt ℝ 2 (fderiv ℝ (fderiv ℝ g)) x := hg₁.fderiv_right (by norm_num)
  have hg₃ : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ (fderiv ℝ g))) x :=
    hg₂.fderiv_right (by norm_num)
  have hF₁ := (hf₁.differentiableAt (by norm_num)).hasFDerivAt.comp x hgd
  have hF₂ := (hf₂.differentiableAt (by norm_num)).hasFDerivAt.comp x hgd
  have hF₃ := (hf₃.differentiableAt one_ne_zero).hasFDerivAt.comp x hgd
  have hG₁ (a : E) := (hg₁.differentiableAt (by norm_num)).hasFDerivAt.clm_apply
    (hasFDerivAt_const a x)
  have hG₂ (a b : E) := ((hg₂.differentiableAt (by norm_num)).hasFDerivAt.clm_apply
    (hasFDerivAt_const a x)).clm_apply (hasFDerivAt_const b x)
  have hG₃ (a b c : E) := (((hg₃.differentiableAt one_ne_zero).hasFDerivAt.clm_apply
    (hasFDerivAt_const a x)).clm_apply (hasFDerivAt_const b x)).clm_apply (hasFDerivAt_const c x)
  have hright := (hF₂.clm_apply (hG₁ w)).clm_apply (hG₂ v z)
  refine ⟨hright.differentiableAt, ?_⟩
  intro q
  change fderiv ℝ (fun y => fderiv ℝ (fderiv ℝ f) (g y) (fderiv ℝ g y w) (fderiv ℝ (fderiv ℝ g) y v z)) x q = _
  have hval := congrArg (fun L => L q) hright.fderiv
  simpa only [thirdChainTerm3, Function.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, add_apply, zero_apply, map_zero, zero_add, add_zero,
    add_assoc, add_left_comm, add_comm] using hval

private theorem thirdChainTerm4_derivative {g : E → F} {f : F → G} {x : E}
    (hf : ContDiffAt ℝ 4 f (g x)) (hg : ContDiffAt ℝ 4 g x) (v w z : E) :
    DifferentiableAt ℝ (thirdChainTerm4 f g v w z) x ∧ ∀ q,
      fderiv ℝ (thirdChainTerm4 f g v w z) x q =
        (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (g x)) ((fderiv ℝ g x) q) ((fderiv ℝ g x) v) ((fderiv ℝ (fderiv ℝ g) x) w z) +
        (fderiv ℝ (fderiv ℝ f) (g x)) ((fderiv ℝ (fderiv ℝ g) x) q v) ((fderiv ℝ (fderiv ℝ g) x) w z) +
        (fderiv ℝ (fderiv ℝ f) (g x)) ((fderiv ℝ g x) v) ((fderiv ℝ (fderiv ℝ (fderiv ℝ g)) x) q w z) := by
  have hgd := (hg.differentiableAt (by norm_num)).hasFDerivAt
  have hf₁ : ContDiffAt ℝ 3 (fderiv ℝ f) (g x) := hf.fderiv_right (by norm_num)
  have hf₂ : ContDiffAt ℝ 2 (fderiv ℝ (fderiv ℝ f)) (g x) := hf₁.fderiv_right (by norm_num)
  have hf₃ : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ (fderiv ℝ f))) (g x) :=
    hf₂.fderiv_right (by norm_num)
  have hg₁ : ContDiffAt ℝ 3 (fderiv ℝ g) x := hg.fderiv_right (by norm_num)
  have hg₂ : ContDiffAt ℝ 2 (fderiv ℝ (fderiv ℝ g)) x := hg₁.fderiv_right (by norm_num)
  have hg₃ : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ (fderiv ℝ g))) x :=
    hg₂.fderiv_right (by norm_num)
  have hF₁ := (hf₁.differentiableAt (by norm_num)).hasFDerivAt.comp x hgd
  have hF₂ := (hf₂.differentiableAt (by norm_num)).hasFDerivAt.comp x hgd
  have hF₃ := (hf₃.differentiableAt one_ne_zero).hasFDerivAt.comp x hgd
  have hG₁ (a : E) := (hg₁.differentiableAt (by norm_num)).hasFDerivAt.clm_apply
    (hasFDerivAt_const a x)
  have hG₂ (a b : E) := ((hg₂.differentiableAt (by norm_num)).hasFDerivAt.clm_apply
    (hasFDerivAt_const a x)).clm_apply (hasFDerivAt_const b x)
  have hG₃ (a b c : E) := (((hg₃.differentiableAt one_ne_zero).hasFDerivAt.clm_apply
    (hasFDerivAt_const a x)).clm_apply (hasFDerivAt_const b x)).clm_apply (hasFDerivAt_const c x)
  have hright := (hF₂.clm_apply (hG₁ v)).clm_apply (hG₂ w z)
  refine ⟨hright.differentiableAt, ?_⟩
  intro q
  change fderiv ℝ (fun y => fderiv ℝ (fderiv ℝ f) (g y) (fderiv ℝ g y v) (fderiv ℝ (fderiv ℝ g) y w z)) x q = _
  have hval := congrArg (fun L => L q) hright.fderiv
  simpa only [thirdChainTerm4, Function.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, add_apply, zero_apply, map_zero, zero_add, add_zero,
    add_assoc, add_left_comm, add_comm] using hval

private theorem thirdChainTerm5_derivative {g : E → F} {f : F → G} {x : E}
    (hf : ContDiffAt ℝ 4 f (g x)) (hg : ContDiffAt ℝ 4 g x) (v w z : E) :
    DifferentiableAt ℝ (thirdChainTerm5 f g v w z) x ∧ ∀ q,
      fderiv ℝ (thirdChainTerm5 f g v w z) x q =
        (fderiv ℝ (fderiv ℝ f) (g x)) ((fderiv ℝ g x) q) ((fderiv ℝ (fderiv ℝ (fderiv ℝ g)) x) v w z) +
        (fderiv ℝ f (g x)) ((fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ g))) x) q v w z) := by
  have hgd := (hg.differentiableAt (by norm_num)).hasFDerivAt
  have hf₁ : ContDiffAt ℝ 3 (fderiv ℝ f) (g x) := hf.fderiv_right (by norm_num)
  have hf₂ : ContDiffAt ℝ 2 (fderiv ℝ (fderiv ℝ f)) (g x) := hf₁.fderiv_right (by norm_num)
  have hf₃ : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ (fderiv ℝ f))) (g x) :=
    hf₂.fderiv_right (by norm_num)
  have hg₁ : ContDiffAt ℝ 3 (fderiv ℝ g) x := hg.fderiv_right (by norm_num)
  have hg₂ : ContDiffAt ℝ 2 (fderiv ℝ (fderiv ℝ g)) x := hg₁.fderiv_right (by norm_num)
  have hg₃ : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ (fderiv ℝ g))) x :=
    hg₂.fderiv_right (by norm_num)
  have hF₁ := (hf₁.differentiableAt (by norm_num)).hasFDerivAt.comp x hgd
  have hF₂ := (hf₂.differentiableAt (by norm_num)).hasFDerivAt.comp x hgd
  have hF₃ := (hf₃.differentiableAt one_ne_zero).hasFDerivAt.comp x hgd
  have hG₁ (a : E) := (hg₁.differentiableAt (by norm_num)).hasFDerivAt.clm_apply
    (hasFDerivAt_const a x)
  have hG₂ (a b : E) := ((hg₂.differentiableAt (by norm_num)).hasFDerivAt.clm_apply
    (hasFDerivAt_const a x)).clm_apply (hasFDerivAt_const b x)
  have hG₃ (a b c : E) := (((hg₃.differentiableAt one_ne_zero).hasFDerivAt.clm_apply
    (hasFDerivAt_const a x)).clm_apply (hasFDerivAt_const b x)).clm_apply (hasFDerivAt_const c x)
  have hright := hF₁.clm_apply (hG₃ v w z)
  refine ⟨hright.differentiableAt, ?_⟩
  intro q
  change fderiv ℝ (fun y => fderiv ℝ f (g y) (fderiv ℝ (fderiv ℝ (fderiv ℝ g)) y v w z)) x q = _
  have hval := congrArg (fun L => L q) hright.fderiv
  simpa only [thirdChainTerm5, Function.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, add_apply, zero_apply, map_zero, zero_add, add_zero,
    add_assoc, add_left_comm, add_comm] using hval

theorem fderiv_thirdChainFunction {g : E → F} {f : F → G} {x : E}
    (hf : ContDiffAt ℝ 4 f (g x)) (hg : ContDiffAt ℝ 4 g x) (q v w z : E) :
    fderiv ℝ (thirdChainFunction f g v w z) x q = fourthChainValue
      (fderiv ℝ f (g x)) (fderiv ℝ (fderiv ℝ f) (g x)) (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (g x)) (fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ f))) (g x))
      (fderiv ℝ g x) (fderiv ℝ (fderiv ℝ g) x) (fderiv ℝ (fderiv ℝ (fderiv ℝ g)) x) (fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ g))) x) q v w z := by
  obtain ⟨h1, d1⟩ := thirdChainTerm1_derivative hf hg v w z
  obtain ⟨h2, d2⟩ := thirdChainTerm2_derivative hf hg v w z
  obtain ⟨h3, d3⟩ := thirdChainTerm3_derivative hf hg v w z
  obtain ⟨h4, d4⟩ := thirdChainTerm4_derivative hf hg v w z
  obtain ⟨h5, d5⟩ := thirdChainTerm5_derivative hf hg v w z
  change fderiv ℝ (thirdChainTerm1 f g v w z + thirdChainTerm2 f g v w z +
    thirdChainTerm3 f g v w z + thirdChainTerm4 f g v w z + thirdChainTerm5 f g v w z) x q = _
  rw [fderiv_add (((h1.add h2).add h3).add h4) h5, fderiv_add ((h1.add h2).add h3) h4,
    fderiv_add (h1.add h2) h3, fderiv_add h1 h2]
  simp only [add_apply, d1, d2, d3, d4, d5, fourthChainValue]
  abel

/-- The fourth-order chain rule requires only C⁴ regularity of both maps. -/
theorem fourth_fderiv_comp_oai {g : E → F} {f : F → G} {x : E}
    (hf : ContDiffAt ℝ 4 f (g x)) (hg : ContDiffAt ℝ 4 g x) (q v w z : E) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => f (g y))))) x q v w z = fourthChainValue
      (fderiv ℝ f (g x)) (fderiv ℝ (fderiv ℝ f) (g x)) (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (g x)) (fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ f))) (g x))
      (fderiv ℝ g x) (fderiv ℝ (fderiv ℝ g) x) (fderiv ℝ (fderiv ℝ (fderiv ℝ g)) x) (fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ g))) x) q v w z := by
  have hc₁ : ContDiffAt ℝ 3 (fderiv ℝ (fun y => f (g y))) x :=
    (hf.comp x hg).fderiv_right (by norm_num)
  have hc₂ : ContDiffAt ℝ 2 (fderiv ℝ (fderiv ℝ (fun y => f (g y)))) x :=
    hc₁.fderiv_right (by norm_num)
  have hc₃ : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => f (g y))))) x :=
    hc₂.fderiv_right (by norm_num)
  have hleft := (((hc₃.differentiableAt one_ne_zero).hasFDerivAt.clm_apply
    (hasFDerivAt_const v x)).clm_apply (hasFDerivAt_const w x)).clm_apply (hasFDerivAt_const z x)
  have heq : (fun y => fderiv ℝ (fderiv ℝ (fderiv ℝ (fun a => f (g a)))) y v w z) =ᶠ[𝓝 x]
      (fun y =>
        fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (g y)
          (fderiv ℝ g y v) (fderiv ℝ g y w) (fderiv ℝ g y z) +
        fderiv ℝ (fderiv ℝ f) (g y) (fderiv ℝ (fderiv ℝ g) y v w) (fderiv ℝ g y z) +
        fderiv ℝ (fderiv ℝ f) (g y) (fderiv ℝ g y w) (fderiv ℝ (fderiv ℝ g) y v z) +
        fderiv ℝ (fderiv ℝ f) (g y) (fderiv ℝ g y v) (fderiv ℝ (fderiv ℝ g) y w z) +
        fderiv ℝ f (g y) (fderiv ℝ (fderiv ℝ (fderiv ℝ g)) y v w z)) := by
    filter_upwards [hg.eventually (by norm_num),
      hg.continuousAt.tendsto.eventually (hf.eventually (by norm_num))] with y hgy hfy
    exact third_fderiv_comp (hfy.of_le (by norm_num)) (hgy.of_le (by norm_num)) v w z
  have hleftval := congrArg (fun L => L q) hleft.fderiv
  have hleftid : fderiv ℝ
      (fun y => fderiv ℝ (fderiv ℝ (fderiv ℝ (fun a => f (g a)))) y v w z) x q =
        fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => f (g y))))) x q v w z := by
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      add_apply, zero_apply, map_zero, zero_add, add_zero] using hleftval
  rw [← hleftid]
  exact (congrArg (fun L : E →L[ℝ] G => L q) (heq.fderiv_eq (𝕜 := ℝ))).trans
    (fderiv_thirdChainFunction hf hg q v w z)

end OAI.Analysis.PDE.Elliptic
end
end

theorem solution.{u_1, u_2, u_3} : type_of% @OAI.Analysis.PDE.Elliptic.fourth_fderiv_comp_oai.{u_1, u_2, u_3} := @OAI.Analysis.PDE.Elliptic.fourth_fderiv_comp_oai.{u_1, u_2, u_3}
