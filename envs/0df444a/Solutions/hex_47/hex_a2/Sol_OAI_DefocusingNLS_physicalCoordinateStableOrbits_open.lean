-- Prove2me | solution 1 for OAI.DefocusingNLS.physicalCoordinateStableOrbits_open
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T06:38:38.360657+00:00
-- url     : https://prove2.me/submissions/0b68799d-5bde-433d-9453-6345fbb9377b

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Algebra.Group.Commute.Units
import Mathlib.Algebra.Module.ZLattice.Summable
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Ring.Commute
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Asymptotics
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.Dual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.Normed.Operator.NNNorm
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.Polynomial.Fourier
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Fin.Rev
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Set.UnionLift
import Mathlib.Dynamics.FixedPoints.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Hadamard
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Asymptotics
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.ProductMeasure
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Tactic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Idempotent
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict
import Mathlib.Topology.Algebra.Module.Determinant
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.ContinuousMap.Bounded.Star
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Instances.ENat
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.LocallyFinite
import Mathlib.Topology.MetricSpace.Algebra
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.UniformSpace.CompleteSeparated
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Topology.UniformSpace.UniformConvergenceTopology
import Definitions.hex_92.hex_98.Def_DefocusingNLSTorus
import Definitions.hex_79.hex_0b.Def_OAIQ533NLSB008

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadianFourierSeries
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.instBorelSpaceSubtypePreLpEuclideanSpaceRealFinOfNatNatMemSubmoduleIntFrequencyLatticeComplexAddSubgroupFourierL2 _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.instMeasurableSpaceSubtypePreLpEuclideanSpaceRealFinOfNatNatMemSubmoduleIntFrequencyLatticeComplexAddSubgroupFourierL2 _root_.OAI.DefocusingNLS.instSeparableSpaceSubtypePreLpEuclideanSpaceRealFinOfNatNatMemSubmoduleIntFrequencyLatticeComplexAddSubgroupFourierL2 _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The physical localized Fourier series

Absolute summability gives the actual continuous periodic function on Euclidean
space. Its localized Fourier transform is the limit of the exact finite-cutoff
formula; domination is supplied by the integrable Schwartz cutoff.
-/

open Filter MeasureTheory Topology
open scoped SchwartzMap RealInnerProductSpace

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem continuous_localizedFourierSeries (L : ℝ) (χ : 𝓢(E, ℂ))
    (v : frequencyLattice → ℂ) (hv : Summable (fun n => ‖v n‖)) :
    Continuous (localizedFourierSeries L χ v) := by
  exact (χ.continuous.comp (continuous_const_smul L⁻¹)).mul
    ((continuous_spatialFourierSeries v hv).comp (continuous_const_smul L⁻¹))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_GaussianFourier
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.instBorelSpaceSubtypePreLpEuclideanSpaceRealFinOfNatNatMemSubmoduleIntFrequencyLatticeComplexAddSubgroupFourierL2 _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.instMeasurableSpaceSubtypePreLpEuclideanSpaceRealFinOfNatNatMemSubmoduleIntFrequencyLatticeComplexAddSubgroupFourierL2 _root_.OAI.DefocusingNLS.instSeparableSpaceSubtypePreLpEuclideanSpaceRealFinOfNatNatMemSubmoduleIntFrequencyLatticeComplexAddSubgroupFourierL2 _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Almost-sure Sobolev summability of the Gaussian Fourier coefficients

The underlying independent coefficients are constructed using Mathlib's
countable product measure. Their weighted square sum is almost surely finite
at the exact threshold `α > k + 6` from Corollary 1.2.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace DefocusingNLS

instance instIsProbabilityMeasureForallSubtypeEuclideanSpaceRealFinOfNatNatMemSubmoduleIntFrequencyLatticeComplexFourierGaussianLaw : IsProbabilityMeasure fourierGaussianLaw := by
  unfold fourierGaussianLaw
  first | (set_option synthInstance.maxHeartbeats 20000 in infer_instance) | exact Measure.isProbabilityMeasure_map (by first | fun_prop | assumption | (apply Measurable.aemeasurable; solve_by_elim) | (apply Continuous.aemeasurable; solve_by_elim) | (apply MeasureTheory.MeasurePreserving.aemeasurable; solve_by_elim) | (apply MeasureTheory.Measure.QuasiMeasurePreserving.aemeasurable; solve_by_elim) | exact (continuous_eval_const _).aemeasurable | (apply Measurable.aemeasurable; measurability) | measurability)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SobolevConjugation
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Complex conjugation in the Fourier Sobolev model -/

open scoped ENNReal ComplexConjugate

namespace DefocusingNLS

theorem frequencyCoordinates_neg (n : frequencyLattice) (j : Fin 12) :
    frequencyCoordinates (-n) j = -frequencyCoordinates n j := by
  apply Int.cast_injective (α := ℝ)
  simp only [Int.cast_neg, frequencyCoordinates_coe]
  rfl

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SobolevTranslation
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingNonlinearRemainder_zero _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingRealBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.expandingTransferVector_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply _root_.OAI.DefocusingNLS.spatialFourierCharacter_norm _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Spatial translations on the actual Fourier Sobolev space -/

open Filter Topology
open scoped ENNReal ComplexConjugate

namespace DefocusingNLS

/-- Strong continuity of spatial translation in every represented Sobolev order. -/
theorem continuous_sobolevTranslation (f : FourierL2) :
    Continuous (fun x : SchrodingerTorus => sobolevTranslation x f) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  have hs : Summable (fun n : frequencyLattice => 4 * ‖f n‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      ((lp.memℓp f).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mul_left 4
  have hlim := tendsto_tsum_of_dominated_convergence hs
    (f := fun x n => ‖sobolevTranslation x f n - sobolevTranslation x₀ f n‖ ^ 2)
    (g := fun _ => (0 : ℝ)) (𝓕 := 𝓝 x₀)
    (by
      intro n
      have hc : Continuous (fun x : SchrodingerTorus =>
          ‖sobolevTranslation x f n - sobolevTranslation x₀ f n‖ ^ 2) :=
        ((((torusCharacter n).continuous.fun_mul continuous_const).fun_sub
          continuous_const).norm.fun_pow 2)
      simpa using (hc.continuousAt (x := x₀)).tendsto)
    (Filter.Eventually.of_forall (by
      intro x n
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have hn : ‖sobolevTranslation x f n - sobolevTranslation x₀ f n‖ ≤ 2 * ‖f n‖ := by
        calc
          _ ≤ ‖sobolevTranslation x f n‖ + ‖sobolevTranslation x₀ f n‖ := norm_sub_le _ _
          _ = 2 * ‖f n‖ := by simp <;> ring
      nlinarith [norm_nonneg (sobolevTranslation x f n - sobolevTranslation x₀ f n),
        norm_nonneg (f n)]))
  have hsq : Tendsto (fun x => ‖sobolevTranslation x f - sobolevTranslation x₀ f‖ ^ 2)
      (𝓝 x₀) (𝓝 0) := by
    have heq (x : SchrodingerTorus) := lp.norm_rpow_eq_tsum (p := 2) (by norm_num)
      (sobolevTranslation x f - sobolevTranslation x₀ f)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, lp.coeFn_sub, Pi.sub_apply] at heq
    simpa only [heq, tsum_zero] using hlim
  have hn := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
  have hn' : Tendsto (fun x => ‖sobolevTranslation x f - sobolevTranslation x₀ f‖)
      (𝓝 x₀) (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using hn
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hn'

/-- Spatial shifts and initial data vary jointly continuously in the Sobolev norm. -/
theorem continuous_sobolevTranslation_uncurry :
    Continuous (fun p : SchrodingerTorus × FourierL2 => sobolevTranslation p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  intro p
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hu : ∀ᶠ q : SchrodingerTorus × FourierL2 in 𝓝 p, dist q.2 p.2 < ε / 2 :=
    (continuous_snd.continuousAt.tendsto).eventually
      (Metric.ball_mem_nhds p.2 (by linarith))
  have hs : ∀ᶠ q : SchrodingerTorus × FourierL2 in 𝓝 p,
      dist (sobolevTranslation q.1 p.2) (sobolevTranslation p.1 p.2) < ε / 2 :=
    (((continuous_sobolevTranslation p.2).comp continuous_fst).continuousAt.tendsto).eventually
      (Metric.ball_mem_nhds _ (by linarith))
  filter_upwards [hu, hs] with q hqu hqs
  calc
    _ ≤ dist (sobolevTranslation q.1 q.2) (sobolevTranslation q.1 p.2) +
        dist (sobolevTranslation q.1 p.2) (sobolevTranslation p.1 p.2) := dist_triangle _ _ _
    _ = dist q.2 p.2 + dist (sobolevTranslation q.1 p.2) (sobolevTranslation p.1 p.2) := by
      rw [(sobolevTranslation q.1).dist_map]
    _ < ε := by linarith

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousAnnulusScaling
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Symbol estimates after normalization of a physical annulus

These estimates use the actual decay order `2 * a` of the profile.  The scale
factors cancel in every derivative, before applying a fixed annular cutoff.
-/

open scoped SchwartzMap ContDiff

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem normalizedPhysicalProfile_jet_norm (a R : ℝ) (hR : 0 < R)
    (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q) (n : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ n (normalizedPhysicalProfile a R Q) x‖ =
      R ^ (2 * a) * R ^ n * ‖iteratedFDeriv ℝ n Q (R • x)‖ := by
  have hin : ContDiff ℝ ∞ (fun x : E => Q (R • x)) :=
    hQ.comp (contDiff_id.const_smul R)
  unfold normalizedPhysicalProfile
  rw [iteratedFDeriv_const_smul_apply' ((hin.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)).contDiffAt)]
  rw [iteratedFDeriv_comp_const_smul R (hQ.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top))]
  simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hR.le _),
    abs_of_nonneg (pow_nonneg hR.le n)]
  ring

theorem normalizedPhysicalProfile_symbol_bound (a R D : ℝ) (hR : 0 < R)
    (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q) (n : ℕ) (x : E) (hx : x ≠ 0)
    (hD : ‖iteratedFDeriv ℝ n Q (R • x)‖ ≤
      D * ‖R • x‖ ^ (-2 * a - (n : ℝ))) :
    ‖iteratedFDeriv ℝ n (normalizedPhysicalProfile a R Q) x‖ ≤
      D * ‖x‖ ^ (-2 * a - (n : ℝ)) := by
  have hxp : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hcancel : R ^ (2 * a) * R ^ n * ‖R • x‖ ^ (-2 * a - (n : ℝ)) =
      ‖x‖ ^ (-2 * a - (n : ℝ)) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR,
      Real.mul_rpow hR.le hxp.le, ← Real.rpow_natCast]
    calc
      _ = (R ^ (2 * a) * R ^ (n : ℝ) * R ^ (-2 * a - (n : ℝ))) *
          ‖x‖ ^ (-2 * a - (n : ℝ)) := by ring
      _ = _ := by
        rw [← Real.rpow_add hR, ← Real.rpow_add hR]
        have he : 2 * a + (n : ℝ) + (-2 * a - (n : ℝ)) = 0 := by ring
        rw [he, Real.rpow_zero, one_mul]
  rw [normalizedPhysicalProfile_jet_norm a R hR Q hQ n x]
  calc
    _ ≤ R ^ (2 * a) * R ^ n * (D * ‖R • x‖ ^ (-2 * a - (n : ℝ))) :=
      mul_le_mul_of_nonneg_left hD (mul_nonneg (Real.rpow_nonneg hR.le _) (pow_nonneg hR.le n))
    _ = D * (R ^ (2 * a) * R ^ n * ‖R • x‖ ^ (-2 * a - (n : ℝ))) := by ring
    _ = _ := by rw [hcancel]

theorem normalizedPhysicalProfile_annulus_bound (a R D : ℝ) (ha : 0 < a)
    (hR : 0 < R) (hD : 0 ≤ D) (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q)
    (N n : ℕ) (hn : n ≤ N) (x : E) (hx : (1 / 2 : ℝ) ≤ ‖x‖)
    (hsymbol : ‖iteratedFDeriv ℝ n Q (R • x)‖ ≤
      D * ‖R • x‖ ^ (-2 * a - (n : ℝ))) :
    ‖iteratedFDeriv ℝ n (normalizedPhysicalProfile a R Q) x‖ ≤
      D * (1 / 2 : ℝ) ^ (-2 * a - (N : ℝ)) := by
  have hxp : 0 < ‖x‖ := by linarith
  have hn' : (n : ℝ) ≤ N := by exact_mod_cast hn
  have hp : ‖x‖ ^ (-2 * a - (n : ℝ)) ≤ (1 / 2 : ℝ) ^ (-2 * a - (N : ℝ)) := by
    calc
      _ ≤ (1 / 2 : ℝ) ^ (-2 * a - (n : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) hx
          (by have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg _; linarith)
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
        (by linarith)
  exact (normalizedPhysicalProfile_symbol_bound a R D hR Q hQ n x
    (norm_pos_iff.mp hxp) hsymbol).trans (mul_le_mul_of_nonneg_left hp hD)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousAnnulusBounds
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Uniform Schwartz estimates for normalized annular profile pieces -/

open scoped SchwartzMap ContDiff

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem homogeneousAnnulusPiece_rescale (a R : ℝ) (hR : 0 < R) (κ : 𝓢(E, ℂ))
    (hκ : HasCompactSupport (κ : E → ℂ)) (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q) (y : E) :
    (R ^ (-2 * a) : ℝ) * homogeneousAnnulusPiece a R κ hκ Q hQ (R⁻¹ • y) =
      κ (R⁻¹ • y) * Q y := by
  have hy : R • (R⁻¹ • y) = y := by rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
  have hc : R ^ (-2 * a) * R ^ (2 * a) = 1 := by
    rw [← Real.rpow_add hR]
    have he : -2 * a + 2 * a = 0 := by ring
    rw [he, Real.rpow_zero]
  rw [homogeneousAnnulusPiece_apply, hy]
  change (↑(R ^ (-2 * a)) : ℂ) * (κ (R⁻¹ • y) *
    ((↑(R ^ (2 * a)) : ℂ) * Q y)) = _
  calc
    _ = ((↑(R ^ (-2 * a)) : ℂ) * (↑(R ^ (2 * a)) : ℂ)) *
        (κ (R⁻¹ • y) * Q y) := by ring
    _ = _ := by rw [← Complex.ofReal_mul, hc]; simp

theorem homogeneousAnnulusCutoffConstant_nonneg (κ : 𝓢(E, ℂ)) (N : ℕ) :
    0 ≤ homogeneousAnnulusCutoffConstant κ N := by
  unfold homogeneousAnnulusCutoffConstant
  positivity

theorem homogeneousAnnulusJetConstant_nonneg (a : ℝ) (κ : 𝓢(E, ℂ)) (N : ℕ) :
    0 ≤ homogeneousAnnulusJetConstant a κ N := by
  unfold homogeneousAnnulusJetConstant
  exact mul_nonneg (mul_nonneg (by positivity)
    (homogeneousAnnulusCutoffConstant_nonneg κ N)) (Real.rpow_nonneg (by norm_num) _)

theorem homogeneousAnnulusPiece_jet_bound (a R D : ℝ) (ha : 0 < a)
    (hR : 0 < R) (hD : 0 ≤ D) (κ : 𝓢(E, ℂ))
    (hκ : HasCompactSupport (κ : E → ℂ))
    (hκann : ∀ x ∈ tsupport (κ : E → ℂ), (1 / 2 : ℝ) ≤ ‖x‖ ∧ ‖x‖ ≤ 2)
    (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q) (N : ℕ)
    (hsymbol : ∀ n ≤ N, ∀ y : E, y ≠ 0 →
      ‖iteratedFDeriv ℝ n Q y‖ ≤ D * ‖y‖ ^ (-2 * a - (n : ℝ)))
    (n : ℕ) (hn : n ≤ N) (x : E) :
    (1 + ‖x‖) ^ N * ‖iteratedFDeriv ℝ n
      (homogeneousAnnulusPiece a R κ hκ Q hQ) x‖ ≤
      homogeneousAnnulusJetConstant a κ N * D := by
  let B := D * (1 / 2 : ℝ) ^ (-2 * a - (N : ℝ))
  have hB : 0 ≤ B := mul_nonneg hD (Real.rpow_nonneg (by norm_num) _)
  by_cases hx : x ∈ tsupport (κ : E → ℂ)
  · have hxann := hκann x hx
    have hxs : x ≠ 0 := norm_pos_iff.mp (by linarith [hxann.1])
    have hj (j : ℕ) (hjN : j ≤ N) :
        ‖iteratedFDeriv ℝ j (normalizedPhysicalProfile a R Q) x‖ ≤ B := by
      apply normalizedPhysicalProfile_annulus_bound a R D ha hR hD Q hQ N j hjN x hxann.1
      exact hsymbol j hjN (R • x) (smul_ne_zero hR.ne' hxs)
    have hprod : ‖iteratedFDeriv ℝ n
        (homogeneousAnnulusPiece a R κ hκ Q hQ) x‖ ≤
        (∑ i ∈ Finset.range (n + 1),
          (n.choose i : ℝ) * SchwartzMap.seminorm ℝ 0 i κ) * B := by
      change ‖iteratedFDeriv ℝ n
        (fun y => κ y * normalizedPhysicalProfile a R Q y) x‖ ≤ _
      refine (norm_iteratedFDeriv_mul_le κ.smooth'
        (normalizedPhysicalProfile_contDiff a R Q hQ) x (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)).trans ?_
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i _hi
      have hiN : n - i ≤ N := (Nat.sub_le n i).trans hn
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ κ i x)
          (Nat.cast_nonneg _))
        (hj (n - i) hiN) (norm_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) (apply_nonneg _ _))
    have hsum : (∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) * SchwartzMap.seminorm ℝ 0 i κ) ≤
        homogeneousAnnulusCutoffConstant κ N := by
      unfold homogeneousAnnulusCutoffConstant
      exact Finset.single_le_sum
        (f := fun j : ℕ => ∑ i ∈ Finset.range (j + 1),
          (j.choose i : ℝ) * SchwartzMap.seminorm ℝ 0 i κ)
        (fun j _ => by positivity)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
    have hweight : (1 + ‖x‖) ^ N ≤ (3 : ℝ) ^ N :=
      pow_le_pow_left₀ (by positivity) (by linarith [hxann.2]) _
    calc
      _ ≤ 3 ^ N * (homogeneousAnnulusCutoffConstant κ N * B) :=
        mul_le_mul hweight (hprod.trans (mul_le_mul_of_nonneg_right hsum hB))
          (norm_nonneg _) (by positivity)
      _ = _ := by unfold homogeneousAnnulusJetConstant B; ring
  · have hzero : iteratedFDeriv ℝ n
        (homogeneousAnnulusPiece a R κ hκ Q hQ) x = 0 := by
      by_contra hne
      have hm : x ∈ tsupport (fun y => κ y * normalizedPhysicalProfile a R Q y) :=
        support_iteratedFDeriv_subset n hne
      exact hx (tsupport_mul_subset_left hm)
    rw [hzero, norm_zero, mul_zero]
    exact mul_nonneg (homogeneousAnnulusJetConstant_nonneg a κ N) hD

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingScaleTransfer
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Canonical transfer between expanding-torus norms

The transfer keeps the physical Fourier coefficients in normalized coordinates
and has the exact growth bound `(M / L)^a` when `1 ≤ L ≤ M`.
-/

open scoped ENNReal

namespace DefocusingNLS

theorem expandingScaleTransfer_norm_le (a k L M : ℝ)
    (ha : 0 < a) (hk : 8 < k) (hL : 1 ≤ L) (hLM : L ≤ M) :
    ‖expandingScaleTransfer a k L M ha hk hL hLM‖ ≤ (M / L) ^ a := by
  apply ContinuousLinearMap.opNorm_le_bound _
    (Real.rpow_nonneg (div_nonneg (by linarith) (by linarith)) a)
  exact expandingTransferVector_norm_le a k L M ha hk hL hLM

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SchwartzTorusSampling
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingNonlinearRemainder_zero _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingRealBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.expandingTransferVector_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply _root_.OAI.DefocusingNLS.spatialFourierCharacter_norm _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Schwartz Fourier sampling in the exact expanding-torus space

The sampled coefficients carry the physical volume factor `(2πL)⁻¹²`.
Their exact `Y_L` vectors have norms bounded independently of `L ≥ 1`.
-/

open scoped SchwartzMap ENNReal

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem schwartzTorusSample_coefficient (a k L : ℝ) (ha1 : a < 1) (hk : 8 < k)
    (hL : 1 ≤ L) (K : 𝓢(E, ℂ)) (n : frequencyLattice) :
    expandingFourierCoefficient a k L (schwartzTorusSample a k L ha1 hk hL K) n =
      schwartzLatticeCoefficient L K n := by
  change (((expandingSobolevWeight a k L n)⁻¹ : ℝ) : ℂ) *
      ((expandingSobolevWeight a k L n : ℂ) * schwartzLatticeCoefficient L K n) = _
  rw [← mul_assoc, ← Complex.ofReal_mul,
    inv_mul_cancel₀ (expandingSobolevWeight_pos a k L hL n).ne']
  simp

theorem schwartzTorusSample_function (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L)
    (K : 𝓢(E, ℂ)) (x : SchrodingerTorus) :
    expandingTorusFunction a k L (schwartzTorusSample a k L ha1 hk hL K) x =
      ∑' n, schwartzLatticeCoefficient L K n * torusCharacter n x := by
  rw [expandingTorusFunction_apply a k L ha ha1 hk hL]
  simp only [schwartzTorusSample_coefficient]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SchwartzSamplingDilation
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingNonlinearRemainder_zero _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Exact dilation of the sampled expanding-torus vector

An annulus of physical radius R is sampled at effective period L/R.  The
canonical scale transfer gives exactly the decay factor R^(-a) for 1 ≤ R ≤ L.
-/

open scoped SchwartzMap

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem schwartzTorusSample_homogeneousDilation_norm_le (a k R L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (hR : 1 ≤ R) (hRL : R ≤ L) (K : 𝓢(E, ℂ)) :
    ‖schwartzTorusSample a k L ha1 hk (hR.trans hRL)
        (homogeneousFourierDilation a R (by linarith) K)‖ ≤
      R ^ (-a) * ‖schwartzTorusSample a k (L / R) ha1 hk
        ((le_div_iff₀ (by linarith : 0 < R)).mpr (by simpa using hRL)) K‖ := by
  have hRp : 0 < R := by linarith
  have hLp : 0 < L := by linarith
  have hLR : 1 ≤ L / R := (le_div_iff₀ hRp).mpr (by simpa using hRL)
  have hratio : L / (L / R) = R := by field_simp
  have hp : R ^ (-2 * a) * R ^ a = R ^ (-a) := by
    rw [← Real.rpow_add hRp]
    congr 1
    ring
  rw [schwartzTorusSample_homogeneousDilation a k R L ha ha1 hk hR hRL,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hRp.le _)]
  calc
    _ ≤ R ^ (-2 * a) * ((L / (L / R)) ^ a *
        ‖schwartzTorusSample a k (L / R) ha1 hk hLR K‖) := by
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hRp.le _)
      exact (expandingScaleTransfer a k (L / R) L ha hk hLR
        (div_le_self hLp.le hR)).le_opNorm _ |>.trans
          (mul_le_mul_of_nonneg_right
            (expandingScaleTransfer_norm_le a k (L / R) L ha hk hLR
              (div_le_self hLp.le hR)) (norm_nonneg _))
    _ = _ := by rw [hratio, ← mul_assoc, hp]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SchwartzScaledCutoff
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Uniform finite jets after a slowly varying cutoff

On normalized annuli the extra cutoff is χ(δ x), with 0 < δ ≤ 1.  Its
derivatives cost no inverse scale, so the same finite jet bound is uniform in δ.
-/

open scoped SchwartzMap ContDiff

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem schwartzCutoffJetConstant_nonneg (χ : 𝓢(E, ℂ)) (N : ℕ) :
    0 ≤ schwartzCutoffJetConstant χ N := by
  unfold schwartzCutoffJetConstant
  positivity

theorem schwartzScaledCutoff_jet_bound (δ D : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hD : 0 ≤ D) (χ ψ : 𝓢(E, ℂ)) (hψ : HasCompactSupport (ψ : E → ℂ))
    (N : ℕ)
    (hjet : ∀ n ≤ N, ∀ x : E, (1 + ‖x‖) ^ N * ‖iteratedFDeriv ℝ n ψ x‖ ≤ D)
    (n : ℕ) (hn : n ≤ N) (x : E) :
    (1 + ‖x‖) ^ N * ‖iteratedFDeriv ℝ n (schwartzScaledCutoff δ χ ψ hψ) x‖ ≤
      schwartzCutoffJetConstant χ N * D := by
  have hχ (j : ℕ) : ‖iteratedFDeriv ℝ j (fun y : E => χ (δ • y)) x‖ ≤
      SchwartzMap.seminorm ℝ 0 j χ := by
    have hd : iteratedFDeriv ℝ j (fun y : E => χ (δ • y)) x =
        δ ^ j • iteratedFDeriv ℝ j χ (δ • x) := by
      simpa only using! congrFun
        (iteratedFDeriv_comp_const_smul δ (χ.smooth'.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top))) x
    rw [hd]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos hδ j)]
    calc
      _ ≤ 1 * SchwartzMap.seminorm ℝ 0 j χ :=
        mul_le_mul (pow_le_one₀ hδ.le hδ1)
          (SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ χ j (δ • x))
          (norm_nonneg _) (by positivity)
      _ = _ := one_mul _
  have hp : ‖iteratedFDeriv ℝ n (schwartzScaledCutoff δ χ ψ hψ) x‖ ≤
      ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i ψ x‖ *
          ‖iteratedFDeriv ℝ (n - i) (fun y : E => χ (δ • y)) x‖ := by
    exact norm_iteratedFDeriv_mul_le ψ.smooth'
      (χ.smooth'.comp (contDiff_id.const_smul δ)) x (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
  have hsum : (∑ i ∈ Finset.range (n + 1),
      (n.choose i : ℝ) * SchwartzMap.seminorm ℝ 0 (n - i) χ) ≤
      schwartzCutoffJetConstant χ N := by
    unfold schwartzCutoffJetConstant
    exact Finset.single_le_sum (f := fun j : ℕ => ∑ i ∈ Finset.range (j + 1),
      (j.choose i : ℝ) * SchwartzMap.seminorm ℝ 0 (j - i) χ)
      (fun _ _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
  calc
    _ ≤ (1 + ‖x‖) ^ N * (∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i ψ x‖ *
          ‖iteratedFDeriv ℝ (n - i) (fun y : E => χ (δ • y)) x‖) :=
      mul_le_mul_of_nonneg_left hp (by positivity)
    _ = ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
        ((1 + ‖x‖) ^ N * ‖iteratedFDeriv ℝ i ψ x‖) *
          ‖iteratedFDeriv ℝ (n - i) (fun y : E => χ (δ • y)) x‖ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * D *
        SchwartzMap.seminorm ℝ 0 (n - i) χ := by
      apply Finset.sum_le_sum
      intro i hi
      have hiN : i ≤ N := (Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hn
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hjet i hiN x) (Nat.cast_nonneg _))
        (hχ (n - i)) (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hD)
    _ = (∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) * SchwartzMap.seminorm ℝ 0 (n - i) χ) * D := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hsum hD

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SchwartzCutoffAnnulusSampling
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingNonlinearRemainder_zero _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Uniform samples of cutoff profile annuli

This combines actual symbol jets, a cutoff varying at scale L, and the exact
radius-R sampling law.  All constants are independent of 1 ≤ R ≤ L.
-/

open scoped SchwartzMap ContDiff

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem cutoffProfileAnnulus_physical (a R L : ℝ) (hR : 0 < R) (hL : 0 < L)
    (χ κ : 𝓢(E, ℂ)) (hκ : HasCompactSupport (κ : E → ℂ))
    (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q) (y : E) :
    schwartzPhysicalDilation a R hR (cutoffProfileAnnulus a R L χ κ hκ Q hQ) y =
      κ (R⁻¹ • y) * Q y * χ (L⁻¹ • y) := by
  have harg : (R / L) • (R⁻¹ • y) = L⁻¹ • y := by
    rw [smul_smul]
    congr 1
    field_simp
  rw [schwartzPhysicalDilation_apply]
  change (R ^ (-2 * a) : ℝ) *
    (homogeneousAnnulusPiece a R κ hκ Q hQ (R⁻¹ • y) *
      χ ((R / L) • (R⁻¹ • y))) = _
  rw [harg, ← mul_assoc, homogeneousAnnulusPiece_rescale a R hR]

theorem exists_cutoffProfileAnnulus_sampling_bound (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (χ κ : 𝓢(E, ℂ)) (hκ : HasCompactSupport (κ : E → ℂ))
    (hκann : ∀ x ∈ tsupport (κ : E → ℂ), (1 / 2 : ℝ) ≤ ‖x‖ ∧ ‖x‖ ≤ 2) :
    ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q)
      (D : ℝ), 0 ≤ D →
      (∀ n ≤ N, ∀ y : E, y ≠ 0 →
        ‖iteratedFDeriv ℝ n Q y‖ ≤ D * ‖y‖ ^ (-2 * a - (n : ℝ))) →
      ∀ (R L : ℝ) (hR : 1 ≤ R) (hRL : R ≤ L),
        ‖schwartzTorusSample a k L ha1 hk (hR.trans hRL)
          (radianFourierKernel (schwartzPhysicalDilation a R (by linarith)
            (cutoffProfileAnnulus a R L χ κ hκ Q hQ)))‖ ≤ C * D * R ^ (-a) := by
  obtain ⟨N, C, hC, hbound⟩ := exists_schwartzTorusSample_physicalJet_bound a k ha1 hk
  refine ⟨N, C * schwartzCutoffJetConstant χ N * homogeneousAnnulusJetConstant a κ N,
    mul_nonneg (mul_nonneg hC (schwartzCutoffJetConstant_nonneg χ N))
      (homogeneousAnnulusJetConstant_nonneg a κ N), ?_⟩
  intro Q hQ D hD hsymbol R L hR hRL
  have hRp : 0 < R := by linarith
  have hLp : 0 < L := by linarith
  have hLR : 1 ≤ L / R := (le_div_iff₀ hRp).mpr (by simpa using hRL)
  have hδp : 0 < R / L := div_pos hRp hLp
  have hδ1 : R / L ≤ 1 := (div_le_one hLp).mpr hRL
  have hjet : ∀ n ≤ N, ∀ x : E, (1 + ‖x‖) ^ N *
      ‖iteratedFDeriv ℝ n (cutoffProfileAnnulus a R L χ κ hκ Q hQ) x‖ ≤
        schwartzCutoffJetConstant χ N * (homogeneousAnnulusJetConstant a κ N * D) := by
    intro n hn x
    exact schwartzScaledCutoff_jet_bound (R / L) (homogeneousAnnulusJetConstant a κ N * D)
      hδp hδ1 (mul_nonneg (homogeneousAnnulusJetConstant_nonneg a κ N) hD)
      χ (homogeneousAnnulusPiece a R κ hκ Q hQ)
      (hκ.mul_right (f' := normalizedPhysicalProfile a R Q)) N
      (fun n hn x => homogeneousAnnulusPiece_jet_bound a R D ha hRp hD κ hκ hκann
        Q hQ N hsymbol n hn x) n hn x
  have hj := hbound (cutoffProfileAnnulus a R L χ κ hκ Q hQ)
    (schwartzCutoffJetConstant χ N * (homogeneousAnnulusJetConstant a κ N * D))
    (mul_nonneg (schwartzCutoffJetConstant_nonneg χ N)
      (mul_nonneg (homogeneousAnnulusJetConstant_nonneg a κ N) hD))
    hjet (L / R) hLR
  rw [radianFourierKernel_schwartzPhysicalDilation]
  exact (schwartzTorusSample_homogeneousDilation_norm_le a k R L ha ha1 hk hR hRL
    (radianFourierKernel (cutoffProfileAnnulus a R L χ κ hκ Q hQ))).trans
      ((mul_le_mul_of_nonneg_left hj (Real.rpow_nonneg hRp.le _)).trans_eq (by ring))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousDyadicPartition
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.profileCoreSchwartz_apply _root_.OAI.DefocusingNLS.smoothFrequencyCutoff_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # A concrete smooth dyadic partition in twelve dimensions -/

open Filter
open scoped SchwartzMap Topology

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem homogeneousCoreCutoff_one (x : E) (hx : ‖x‖ ≤ 1 / 2) :
    homogeneousCoreCutoff x = 1 := by
  rw [homogeneousCoreCutoff_apply, homogeneousCoreBump.one_of_mem_closedBall]
  · simp
  · simpa [homogeneousCoreBump, Metric.mem_closedBall, dist_zero_right] using hx

theorem homogeneousCoreCutoff_zero (x : E) (hx : 1 ≤ ‖x‖) :
    homogeneousCoreCutoff x = 0 := by
  rw [homogeneousCoreCutoff_apply, homogeneousCoreBump.zero_of_le_dist]
  · simp
  · simpa [homogeneousCoreBump, dist_zero_right] using hx

theorem homogeneousAnnulusCutoff_support :
    ∀ x ∈ tsupport (homogeneousAnnulusCutoff : E → ℂ),
      (1 / 2 : ℝ) ≤ ‖x‖ ∧ ‖x‖ ≤ 2 := by
  apply closure_minimal ?_ ((isClosed_le continuous_const continuous_norm).inter
    (isClosed_le continuous_norm continuous_const))
  intro x hx
  constructor
  · by_contra h
    change ¬ (1 / 2 : ℝ) ≤ ‖x‖ at h
    have hs : ‖x‖ ≤ 1 / 2 := (lt_of_not_ge h).le
    have hs' : ‖(1 / 2 : ℝ) • x‖ ≤ 1 / 2 := by
      rw [norm_smul, Real.norm_eq_abs]
      norm_num
      linarith [norm_nonneg x]
    exact hx (by
      rw [homogeneousAnnulusCutoff_apply, homogeneousCoreCutoff_one ((1 / 2 : ℝ) • x) hs',
        homogeneousCoreCutoff_one x hs, sub_self])
  · by_contra h
    change ¬ ‖x‖ ≤ (2 : ℝ) at h
    have hs : 1 ≤ ‖x‖ := by linarith [lt_of_not_ge h]
    have hs' : 1 ≤ ‖(1 / 2 : ℝ) • x‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      norm_num
      linarith [lt_of_not_ge h]
    exact hx (by
      rw [homogeneousAnnulusCutoff_apply, homogeneousCoreCutoff_zero ((1 / 2 : ℝ) • x) hs',
        homogeneousCoreCutoff_zero x hs, sub_self])

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SchwartzCoreSampling
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Uniform sampling of the fixed compact core of a profile -/

open scoped SchwartzMap

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem exists_schwartz_weightedJet_bound (ψ : 𝓢(E, ℂ)) (N : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ n ≤ N, ∀ x : E,
      (1 + ‖x‖) ^ N * ‖iteratedFDeriv ℝ n ψ x‖ ≤ D := by
  let D : ℝ := 2 ^ N * (Finset.Iic (N, N)).sup (schwartzSeminormFamily ℝ E ℂ) ψ
  refine ⟨D, by dsimp [D] <;> positivity, ?_⟩
  intro n hn x
  simpa only [D, schwartzSeminormFamily] using!
    SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ)
      (m := (N, N)) (k := N) (n := n) le_rfl hn ψ x

theorem exists_schwartzCore_sampling_bound (a k : ℝ) (ha1 : a < 1) (hk : 8 < k)
    (χ ψ : 𝓢(E, ℂ)) (hψ : HasCompactSupport (ψ : E → ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℝ) (hL : 1 ≤ L),
      ‖schwartzTorusSample a k L ha1 hk hL
        (radianFourierKernel (schwartzScaledCutoff L⁻¹ χ ψ hψ))‖ ≤ C := by
  obtain ⟨N, C, hC, hb⟩ := exists_schwartzTorusSample_physicalJet_bound a k ha1 hk
  obtain ⟨D, hD, hjet⟩ := exists_schwartz_weightedJet_bound ψ N
  let B := schwartzCutoffJetConstant χ N
  have hB : 0 ≤ B := schwartzCutoffJetConstant_nonneg χ N
  refine ⟨C * (B * D), mul_nonneg hC (mul_nonneg hB hD), ?_⟩
  intro L hL
  have hLp : 0 < L := by linarith
  exact hb (schwartzScaledCutoff L⁻¹ χ ψ hψ) (B * D) (mul_nonneg hB hD)
    (fun n hn x => schwartzScaledCutoff_jet_bound L⁻¹ D (inv_pos.mpr hLp)
      ((inv_le_one₀ hLp).mpr hL) hD χ ψ hψ N hjet n hn x) L hL

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SchwartzDyadicCutoff
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.smoothFrequencyCutoff_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Finite physical dyadic assembly of a cutoff profile -/

open scoped SchwartzMap ContDiff

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem homogeneousAnnulusCutoff_zero_core (y : E) (hy : ‖y‖ ≤ 1 / 2) :
    homogeneousAnnulusCutoff y = 0 := by
  have hh : ‖(1 / 2 : ℝ) • y‖ ≤ 1 / 2 := by
    rw [norm_smul, Real.norm_eq_abs]
    norm_num
    linarith [norm_nonneg y]
  rw [homogeneousAnnulusCutoff_apply, homogeneousCoreCutoff_one _ hh,
    homogeneousCoreCutoff_one _ hy, sub_self]

theorem homogeneousAnnulusCutoff_partial_sum (N : ℕ) (y : E) :
    ∑ j ∈ Finset.range N, homogeneousAnnulusCutoff (((2 : ℝ) ^ j)⁻¹ • y) =
      homogeneousCoreCutoff (((2 : ℝ) ^ N)⁻¹ • y) - homogeneousCoreCutoff y := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, homogeneousAnnulusCutoff_apply]
    have he : (1 / 2 : ℝ) • (((2 : ℝ) ^ N)⁻¹ • y) = ((2 : ℝ) ^ (N + 1))⁻¹ • y := by
      rw [smul_smul, pow_succ, mul_inv_rev]
      norm_num
    rw [he]
    ring

theorem cutoffProfileAnnulus_zero_of_large_radius (a R L : ℝ)
    (hL : 0 < L) (hRL : 2 * L ≤ R)
    (χ : 𝓢(E, ℂ)) (hχzero : ∀ y : E, 1 ≤ ‖y‖ → χ y = 0)
    (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q) :
    schwartzPhysicalDilation a R (by linarith)
      (cutoffProfileAnnulus a R L χ homogeneousAnnulusCutoff
        homogeneousAnnulusCutoff_hasCompactSupport Q hQ) = 0 := by
  have hRp : 0 < R := by linarith
  ext y
  rw [cutoffProfileAnnulus_physical a R L hRp hL]
  by_cases hy : L ≤ ‖y‖
  · have hz : χ (L⁻¹ • y) = 0 := by
      apply hχzero
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hL)]
      exact (one_le_inv_mul₀ hL).mpr hy
    simp [hz]
  · have hn : ‖R⁻¹ • y‖ ≤ 1 / 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hRp)]
      apply (inv_mul_le_iff₀ hRp).mpr
      linarith [lt_of_not_ge hy]
    simp [homogeneousAnnulusCutoff_zero_core _ hn]

theorem cutoffProfileSchwartz_dyadic_assembly (a L : ℝ) (hL : 0 < L)
    (χ : 𝓢(E, ℂ)) (hχ : HasCompactSupport (χ : E → ℂ))
    (hχzero : ∀ y : E, 1 ≤ ‖y‖ → χ y = 0)
    (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q) (N : ℕ) (hN : 2 * L ≤ (2 : ℝ) ^ N) :
    cutoffProfileSchwartz L hL χ hχ Q hQ =
      schwartzScaledCutoff L⁻¹ χ (profileCoreSchwartz Q hQ)
        (profileCoreSchwartz_hasCompactSupport Q hQ) +
      ∑ j ∈ Finset.range N, schwartzPhysicalDilation a ((2 : ℝ) ^ j) (by positivity)
        (cutoffProfileAnnulus a ((2 : ℝ) ^ j) L χ homogeneousAnnulusCutoff
          homogeneousAnnulusCutoff_hasCompactSupport Q hQ) := by
  ext y
  simp only [cutoffProfileSchwartz_apply, add_apply, schwartzScaledCutoff_apply,
    profileCoreSchwartz_apply, sum_apply]
  simp_rw [cutoffProfileAnnulus_physical a ((2 : ℝ) ^ _) L (by positivity) hL]
  rw [← Finset.sum_mul, ← Finset.sum_mul, homogeneousAnnulusCutoff_partial_sum]
  by_cases hy : L ≤ ‖y‖
  · have hz : χ (L⁻¹ • y) = 0 := by
      apply hχzero
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hL)]
      exact (one_le_inv_mul₀ hL).mpr hy
    simp [hz]
  · have hn : ‖((2 : ℝ) ^ N)⁻¹ • y‖ ≤ 1 / 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by positivity))]
      apply (inv_mul_le_iff₀ (by positivity : 0 < (2 : ℝ) ^ N)).mpr
      linarith [lt_of_not_ge hy]
    rw [homogeneousCoreCutoff_one _ hn]
    ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_CompactFamilyIntegral
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Differentiation of a compact physical family before Fourier sampling -/

open Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

/-- A fixed compact support supplies the integrable local derivative bound. -/
theorem hasDerivAt_compactFamily_integral (F Fd : ℝ → E → ℂ)
    (hF : Continuous (Function.uncurry F)) (hFd : Continuous (Function.uncurry Fd))
    (K : Set E) (hK : IsCompact K)
    (hzero : ∀ t x, x ∉ K → F t x = 0)
    (hdzero : ∀ t x, x ∉ K → Fd t x = 0)
    (hd : ∀ t x, HasDerivAt (fun s => F s x) (Fd t x) t) (t : ℝ) :
    HasDerivAt (fun s => ∫ x, F s x) (∫ x, Fd t x) t := by
  have hc (s : ℝ) : Continuous (F s) :=
    hF.comp (continuous_const.prodMk continuous_id)
  have hdc (s : ℝ) : Continuous (Fd s) :=
    hFd.comp (continuous_const.prodMk continuous_id)
  have hsupp (s : ℝ) : HasCompactSupport (F s) := by
    apply hK.of_isClosed_subset isClosed_closure
    apply closure_minimal _ hK.isClosed
    intro x hx
    by_contra hxK
    exact hx (hzero s x hxK)
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn
    (hFd.continuousOn : ContinuousOn (Function.uncurry Fd) (Icc (t - 1) (t + 1) ×ˢ K))
  let C : ℝ := max B 0
  let bound : E → ℝ := K.indicator (fun _ => C)
  have hb : Integrable bound :=
    (integrableOn_const (μ := (volume : Measure E)) hK.measure_lt_top.ne).integrable_indicator
      hK.measurableSet
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := Fd) (bound := bound)
    (Ioo_mem_nhds (by linarith : t - 1 < t) (by linarith : t < t + 1))
    (Eventually.of_forall fun s => (hc s).aestronglyMeasurable)
    ((hc t).integrable_of_hasCompactSupport (hsupp t))
    (hdc t).aestronglyMeasurable
    (Eventually.of_forall fun x => by
      intro s hs
      by_cases hx : x ∈ K
      · rw [show bound x = C by simp [bound, hx]]
        exact (hB (s, x) ⟨⟨hs.1.le, hs.2.le⟩, hx⟩).trans (le_max_left _ _)
      · rw [hdzero s x hx]
        simp [bound, hx])
    hb (Eventually.of_forall fun x => fun s _ => hd s x)).2

/-- The same local argument differentiates the physical Fourier transform. -/
theorem hasDerivAt_compactFamily_fourier (F Fd : ℝ → E → ℂ)
    (hF : Continuous (Function.uncurry F)) (hFd : Continuous (Function.uncurry Fd))
    (K : Set E) (hK : IsCompact K)
    (hzero : ∀ t x, x ∉ K → F t x = 0)
    (hdzero : ∀ t x, x ∉ K → Fd t x = 0)
    (hd : ∀ t x, HasDerivAt (fun s => F s x) (Fd t x) t) (t : ℝ) (ξ : E) :
    HasDerivAt (fun s => radianFourierIntegral (F s) ξ)
      (radianFourierIntegral (Fd t) ξ) t := by
  let e : E → ℂ := fun x => Complex.exp ((-inner ℝ x ξ : ℝ) * Complex.I)
  have he : Continuous e := by fun_prop
  exact hasDerivAt_compactFamily_integral
    (fun s x => e x * F s x) (fun s x => e x * Fd s x)
    ((he.comp continuous_snd).mul hF) ((he.comp continuous_snd).mul hFd)
    K hK (fun s x hx => by rw [hzero s x hx, mul_zero])
    (fun s x hx => by rw [hdzero s x hx, mul_zero])
    (fun s x => (hd s x).const_mul (e x)) t

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousYLocalization
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The actual localization operator into the homogeneous completion

The operator is the Fourier realization of χ(y/L)v(y). Its norm has a bound
independent of L ≥ 1, with the exact manuscript Y and Y_L norms.
-/

open MeasureTheory
open scoped SchwartzMap ENNReal

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem homogeneousLocalization_ae (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L)
    (χ : 𝓢(E, ℂ)) (f : FourierL2) :
    homogeneousLocalization a k L ha ha1 hk hL χ f =ᵐ[homogeneousFourierMeasure a k]
      radianFourierIntegral (expandingPhysicalLocalization a k L χ f) :=
  MemLp.coeFn_toLp _

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingCoordinateMap
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Finite coordinates of localized torus data -/

open scoped SchwartzMap

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem expandingCoordinates_norm_le (a k C : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hC : 0 ≤ C) (χ : 𝓢(E, ℂ))
    (π : HomogeneousY a k →L[ℝ] F)
    (hCb : ∀ (L : ℝ) (hL : 1 ≤ L) (f : FourierL2),
      ‖homogeneousLocalizationCLM a k L ha ha1 hk hL χ f‖ ≤ C * ‖f‖)
    (L : {L : ℝ // 1 ≤ L}) : ‖expandingCoordinates a k ha ha1 hk χ π L‖ ≤ ‖π‖ * C := by
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) hC)
  intro f
  calc
    _ ≤ ‖π‖ * ‖homogeneousLocalizationCLM a k L.1 ha ha1 hk L.2 χ f‖ := π.le_opNorm _
    _ ≤ ‖π‖ * (C * ‖f‖) := mul_le_mul_of_nonneg_left (hCb L.1 L.2 f) (norm_nonneg _)
    _ = _ := (mul_assoc _ _ _).symm

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingDerivativeWeight
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # One physical derivative costs one high-frequency Sobolev order uniformly in radius -/

namespace DefocusingNLS

private theorem derivative_density_bound (a k L x : ℝ) (ha : 0 < a) (ha1 : a < 1)
    (hk : 8 < k) (hL : 1 ≤ L) (hx : 0 ≤ x) :
    ((L ^ (-2 : ℝ) + x ^ 2) ^ (6 - a) + x ^ (2 * k)) * x ^ 2 ≤
      (2 ^ (6 - a) + 1) ^ 2 *
        ((L ^ (-2 : ℝ) + x ^ 2) ^ (6 - a) + x ^ (2 * (k + 1))) := by
  by_cases hz : x = 0
  · subst x
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, mul_zero]
    positivity
  have hxp : 0 < x := lt_of_le_of_ne hx (Ne.symm hz)
  have hp (s : ℝ) : x ^ (2 * s) * x ^ 2 = x ^ (2 * (s + 1)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hxp]
    congr 1
    ring
  let A := (L ^ (-2 : ℝ) + x ^ 2) ^ (6 - a)
  let H := x ^ (2 * (k + 1))
  let C : ℝ := 2 ^ (6 - a) + 1
  have hA : 0 ≤ A := Real.rpow_nonneg (by positivity) _
  have hH : 0 ≤ H := Real.rpow_nonneg hx _
  have hC : 1 ≤ C := le_add_of_nonneg_left (by positivity)
  have hlow : A * x ^ 2 ≤ C * (A + H) - H := by
    by_cases hx1 : x ≤ 1
    · have hx2 : x ^ 2 ≤ 1 := by nlinarith
      have hl := mul_le_mul_of_nonneg_left hx2 hA
      have he : 0 ≤ (C - 1) * (A + H) := mul_nonneg (by linarith) (add_nonneg hA hH)
      nlinarith
    · have hx1' : 1 ≤ x := le_of_lt (lt_of_not_ge hx1)
      have hLpow : L ^ (-2 : ℝ) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hL (by norm_num)
      have hbase : L ^ (-2 : ℝ) + x ^ 2 ≤ 2 * x ^ 2 := by nlinarith
      have hAp : A ≤ 2 ^ (6 - a) * x ^ (2 * (6 - a)) := by
        calc
          A ≤ (2 * x ^ 2) ^ (6 - a) := Real.rpow_le_rpow (by positivity) hbase (by linarith)
          _ = _ := by
            rw [Real.mul_rpow (by norm_num) (sq_nonneg x),
              ← Real.rpow_natCast, ← Real.rpow_mul hx]
            norm_num
      have he : x ^ (2 * (6 - a)) * x ^ 2 ≤ H := by
        rw [hp]
        exact Real.rpow_le_rpow_of_exponent_le hx1' (by linarith)
      have hb : A * x ^ 2 ≤ 2 ^ (6 - a) * H := by
        calc
          _ ≤ (2 ^ (6 - a) * x ^ (2 * (6 - a))) * x ^ 2 :=
            mul_le_mul_of_nonneg_right hAp (sq_nonneg x)
          _ = 2 ^ (6 - a) * (x ^ (2 * (6 - a)) * x ^ 2) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left he (by positivity)
      have hh : 0 ≤ C * A := mul_nonneg (by linarith) hA
      dsimp [C] at *
      nlinarith
  have hCsq : C ≤ C ^ 2 := by nlinarith
  calc
    _ = A * x ^ 2 + H := by rw [add_mul, hp]
    _ ≤ C * (A + H) := by linarith
    _ ≤ C ^ 2 * (A + H) := mul_le_mul_of_nonneg_right hCsq (add_nonneg hA hH)
    _ = _ := rfl

theorem expandingSobolevWeight_derivative_le (a k L : ℝ) (ha : 0 < a) (ha1 : a < 1)
    (hk : 8 < k) (hL : 1 ≤ L) (n : frequencyLattice) :
    expandingSobolevWeight a k L n * (‖n‖ / L) ≤
      (2 ^ (6 - a) + 1) * expandingSobolevWeight a (k + 1) L n := by
  have hLp : 0 < L := by linarith
  have hb := mul_le_mul_of_nonneg_left
    (derivative_density_bound a k L (‖n‖ / L) ha ha1 hk hL (by positivity))
    (show 0 ≤ (2 * Real.pi * L) ^ (12 : ℕ) by positivity)
  have hw (j : ℝ) : expandingSobolevWeight a j L n ^ 2 =
      (2 * Real.pi * L) ^ (12 : ℕ) *
        ((L ^ (-2 : ℝ) + (‖n‖ / L) ^ 2) ^ (6 - a) + (‖n‖ / L) ^ (2 * j)) := by
    rw [expandingSobolevWeight_sq a j L hL, expandingSobolevWeightSq_original a j L hL]
  have hs : (expandingSobolevWeight a k L n * (‖n‖ / L)) ^ 2 ≤
      ((2 ^ (6 - a) + 1) * expandingSobolevWeight a (k + 1) L n) ^ 2 := by
    rw [mul_pow, mul_pow, hw k, hw (k + 1)]
    nlinarith only [hb]
  exact (sq_le_sq₀ (mul_nonneg (expandingSobolevWeight_pos a k L hL n).le (by positivity)) (by
    exact mul_nonneg (by positivity) (expandingSobolevWeight_pos a (k + 1) L hL n).le)).mp hs

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SchwartzPeriodizationFunction
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Actual continuous periodization in twelve dimensions

Schwartz decay gives local normal convergence of lattice translates.  The
resulting function descends to the genuine product torus.
-/

open Set Filter Topology TopologicalSpace
open scoped SchwartzMap

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem frequencyCoordinatesEquiv_apply (n : frequencyLattice) :
    frequencyCoordinatesEquiv n = frequencyCoordinates n := rfl

theorem summable_norm_schwartz_lattice (K : 𝓢(E, ℂ)) (x : E) :
    Summable (fun n : frequencyLattice => ‖K (x + n)‖) := by
  let S : Compacts E := ⟨{x}, isCompact_singleton⟩
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _
    (summable_schwartzLatticeTranslate_restrict K S)
  intro n
  exact ((schwartzLatticeTranslate K n).restrict S).norm_coe_le_norm ⟨x, rfl⟩

theorem schwartzPeriodizedTorus_projection (K : 𝓢(E, ℂ)) (x : E) :
    schwartzPeriodizedTorus K (unitTorusProjection x) = schwartzPeriodization K x := by
  apply schwartzPeriodization_eq_of_projection_eq
  exact Function.rightInverse_surjInv unitTorusProjection_isOpenQuotientMap.surjective _

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SchwartzPeriodizationIntegral
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Integration of the genuine lattice periodization

The fundamental-cell integral of a periodized Schwartz function, twisted by
a periodic unit-modulus character, is its whole-space integral.
-/

open Set MeasureTheory TopologicalSpace
open scoped SchwartzMap

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem frequencyCell_isAddFundamentalDomain :
    IsAddFundamentalDomain frequencyLattice frequencyCell (volume : Measure E) := by
  exact ZSpan.isAddFundamentalDomain (EuclideanSpace.basisFun (Fin 12) ℝ).toBasis volume

theorem frequencyCell_isBounded : Bornology.IsBounded frequencyCell :=
  ZSpan.fundamentalDomain_isBounded _

theorem frequencyCell_volume_lt_top : volume frequencyCell < ⊤ :=
  (measure_mono subset_closure).trans_lt frequencyCell_isBounded.isCompact_closure.measure_lt_top

theorem schwartzPeriodization_twisted_integral (K : 𝓢(E, ℂ)) (e : C(E, ℂ))
    (he : ∀ x, ‖e x‖ = 1)
    (hperiod : ∀ (x : E) (n : frequencyLattice), e (x + n) = e x) :
    (∫ x in frequencyCell, e x * schwartzPeriodization K x) = ∫ x, e x * K x := by
  let S : Compacts E := ⟨closure frequencyCell, frequencyCell_isBounded.isCompact_closure⟩
  have hI (n : frequencyLattice) :
      IntegrableOn (fun x : E => e x * K (x + n)) frequencyCell := by
    have hc : Continuous (fun x : E => e x * K (x + n)) := by fun_prop
    exact (hc.continuousOn.integrableOn_compact S.isCompact).mono_set subset_closure
  have hnorm (n : frequencyLattice) (x : E) : ‖e x * K (x + n)‖ = ‖K (x + n)‖ := by
    rw [norm_mul, he, one_mul]
  have hsum : Summable (fun n : frequencyLattice =>
      ∫ x in frequencyCell, ‖e x * K (x + n)‖) := by
    apply Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _)) _
      ((summable_schwartzLatticeTranslate_restrict K S).mul_right (volume.real frequencyCell))
    intro n
    rw [← Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    apply norm_setIntegral_le_of_norm_le_const frequencyCell_volume_lt_top
    intro x hx
    rw [norm_norm, hnorm]
    exact ((schwartzLatticeTranslate K n).restrict S).norm_coe_le_norm ⟨x, subset_closure hx⟩
  have hwhole : Integrable (fun x : E => e x * K x) := by
    apply K.integrable.bdd_mul e.continuous.aestronglyMeasurable
    filter_upwards [] with x
    exact (he x).le
  calc
    _ = ∫ x in frequencyCell, ∑' n : frequencyLattice, e x * K (x + n) := by
      apply integral_congr_ae
      filter_upwards [] with x
      rw [schwartzPeriodization_apply, tsum_mul_left]
    _ = ∑' n : frequencyLattice, ∫ x in frequencyCell, e x * K (x + n) :=
      (integral_tsum_of_summable_integral_norm hI hsum).symm
    _ = ∑' n : frequencyLattice, ∫ x in frequencyCell, e ((n : E) + x) * K ((n : E) + x) := by
      apply tsum_congr
      intro n
      apply integral_congr_ae
      filter_upwards [] with x
      rw [add_comm (n : E) x, hperiod]
    _ = _ := (frequencyCell_isAddFundamentalDomain.integral_eq_tsum'' _ hwhole).symm

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SchwartzPoissonSummation
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingNonlinearRemainder_zero _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingRealBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.expandingTransferVector_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevRealBilinearProduct_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply _root_.OAI.DefocusingNLS.sobolevTranslation_apply _root_.OAI.DefocusingNLS.sobolevTranslation_zero _root_.OAI.DefocusingNLS.spatialFourierCharacter_norm _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Poisson summation for the actual twelve-dimensional Fourier lattice

The periodic function is the locally normally convergent sum of Schwartz
translates.  Computing its Fourier coefficients on a fundamental cell and
using the existing multivariate Fourier basis identifies its Fourier series.
-/

open Set MeasureTheory
open scoped SchwartzMap FourierTransform RealInnerProductSpace

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

attribute [local instance] OAI.DefocusingNLS.instMeasureSpaceUnitAddCircle_solutions
theorem unitTorus_integral_eq_frequencyCell (f : UnitAddTorus (Fin 12) → ℂ) :
    (∫ x : UnitAddTorus (Fin 12), f x) =
      ∫ x in frequencyCell, f (unitTorusProjection x) := by
  let A : Set (Fin 12 → ℝ) := Set.pi Set.univ (fun _ => Ico (0 : ℝ) 1)
  let B : Set (Fin 12 → ℝ) := Set.pi Set.univ (fun _ => Ioc (0 : ℝ) 1)
  have hB : B = {x : Fin 12 → ℝ | ∀ i, x i ∈ Ioc 0 1} := by
    ext x
    simp [B]
  have hAB : A =ᵐ[volume] B := by
    exact Measure.ae_eq_set_pi (fun _ _ => Ico_ae_eq_Ioc)
  have hcell : (WithLp.ofLp : E → Fin 12 → ℝ) ⁻¹' A = frequencyCell := by
    ext x
    simp only [A, frequencyCell, ZSpan.mem_fundamentalDomain, Set.mem_preimage,
      Set.mem_pi, Set.mem_univ, forall_const,
      OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
  calc
    _ = ∫ x in B, f (fun j => (x j : UnitAddCircle)) := by
      rw [hB]
      simpa only [zero_add] using!
        UnitAddTorus.integral_preimage f (fun _ => 0)
    _ = ∫ x in A, f (fun j => (x j : UnitAddCircle)) := setIntegral_congr_set hAB.symm
    _ = _ := by
      have h := (PiLp.volume_preserving_ofLp (Fin 12)).setIntegral_preimage_emb
        (MeasurableEquiv.toLp 2 (Fin 12 → ℝ)).symm.measurableEmbedding
        (fun x : Fin 12 → ℝ => f (fun j => (x j : UnitAddCircle))) A
      simpa only [hcell, unitTorusProjection] using! h.symm

theorem integerFourierCharacter_norm (n : frequencyLattice) (x : E) :
    ‖integerFourierCharacter n x‖ = 1 := by
  simp [integerFourierCharacter, UnitAddTorus.mFourier, norm_prod, fourier_apply,
    Circle.norm_coe]

theorem unitTorusProjection_add_lattice (x : E) (n : frequencyLattice) :
    unitTorusProjection (x + n) = unitTorusProjection x := by
  funext j
  change ((x j + (n : E) j : ℝ) : UnitAddCircle) = (x j : UnitAddCircle)
  rw [AddCircle.coe_add, add_eq_left]
  apply (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr
  refine ⟨frequencyCoordinates n j, ?_⟩
  simpa only [zsmul_eq_mul, mul_one] using frequencyCoordinates_coe n j

theorem integerFourierCharacter_periodic (m n : frequencyLattice) (x : E) :
    integerFourierCharacter m (x + n) = integerFourierCharacter m x := by
  change UnitAddTorus.mFourier _ (unitTorusProjection (x + n)) = _
  rw [unitTorusProjection_add_lattice]
  rfl

theorem integerFourierCharacter_exp (n : frequencyLattice) (x : E) :
    integerFourierCharacter n x =
      Complex.exp (((2 * Real.pi * ⟪x, (n : E)⟫ : ℝ) : ℂ) * Complex.I) := by
  simp only [integerFourierCharacter, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
    UnitAddTorus.mFourier, unitTorusProjection, fourier_coe_apply]
  rw [← Complex.exp_sum]
  congr 1
  simp only [PiLp.inner_apply, Real.inner_apply, Complex.ofReal_mul,
    Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [← frequencyCoordinates_coe n j]
  push_cast
  ring

theorem schwartzPeriodizedTorus_fourierCoeff (K : 𝓢(E, ℂ)) (n : frequencyLattice) :
    UnitAddTorus.mFourierCoeff (schwartzPeriodizedTorus K) (frequencyCoordinates n) =
      𝓕 (K : E → ℂ) (n : E) := by
  have hneg : -frequencyCoordinates n = frequencyCoordinates (-n) := by
    funext j
    exact (frequencyCoordinates_neg n j).symm
  unfold UnitAddTorus.mFourierCoeff
  rw [unitTorus_integral_eq_frequencyCell]
  simp only [schwartzPeriodizedTorus_projection, smul_eq_mul, hneg]
  change (∫ x in frequencyCell, integerFourierCharacter (-n) x * schwartzPeriodization K x) = _
  rw [schwartzPeriodization_twisted_integral K (integerFourierCharacter (-n))
    (integerFourierCharacter_norm (-n)) (fun x m => integerFourierCharacter_periodic (-n) m x)]
  rw [Real.fourier_eq']
  apply integral_congr_ae
  filter_upwards [] with x
  rw [integerFourierCharacter_exp]
  simp only [Submodule.coe_neg, inner_neg_right, smul_eq_mul]
  congr 2
  push_cast
  ring

theorem schwartz_poisson_summation (K : 𝓢(E, ℂ)) (x : E) :
    (∑' n : frequencyLattice, K (x + n)) =
      ∑' n : frequencyLattice, 𝓕 (K : E → ℂ) (n : E) * integerFourierCharacter n x := by
  have hS : Summable (fun n : frequencyLattice => 𝓕 (K : E → ℂ) (n : E)) := by
    apply Summable.of_norm
    simpa only [zero_add, SchwartzMap.fourier_coe] using!
      summable_norm_schwartz_lattice (𝓕 K) (0 : E)
  have hc : Summable (UnitAddTorus.mFourierCoeff (schwartzPeriodizedTorus K)) := by
    apply frequencyCoordinatesEquiv.toEquiv.summable_iff.mp
    change Summable (fun n : frequencyLattice =>
      UnitAddTorus.mFourierCoeff (schwartzPeriodizedTorus K) (frequencyCoordinates n))
    simpa only [frequencyCoordinatesEquiv_apply, schwartzPeriodizedTorus_fourierCoeff] using hS
  have ht := UnitAddTorus.hasSum_mFourier_series_apply_of_summable hc (unitTorusProjection x)
  have heq := (frequencyCoordinatesEquiv.toEquiv.hasSum_iff).mpr ht
  change HasSum (fun n : frequencyLattice =>
    UnitAddTorus.mFourierCoeff (schwartzPeriodizedTorus K) (frequencyCoordinates n) *
      UnitAddTorus.mFourier (frequencyCoordinates n) (unitTorusProjection x)) _ at heq
  simp only [schwartzPeriodizedTorus_fourierCoeff] at heq
  rw [schwartzPeriodizedTorus_projection, schwartzPeriodization_apply] at heq
  exact heq.tsum_eq.symm

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SchwartzPhysicalSampling
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingNonlinearRemainder_zero _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingRealBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.expandingTransferVector_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.homogeneousSchwartzEmbedding_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply _root_.OAI.DefocusingNLS.radianFourierCLM_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The physical function of the uniformly bounded sampled vector

With the exact radian Fourier normalization, the sampled `Y_L` vector is
the periodization of the original physical Schwartz function at period `2πL`.
-/

open scoped SchwartzMap FourierTransform RealInnerProductSpace

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem periodizationRescale_apply (L : ℝ) (hL : 0 < L) (ψ : 𝓢(E, ℂ)) (x : E) :
    periodizationRescale L hL ψ x = ψ ((2 * Real.pi * L) • x) := by
  simp [periodizationRescale]

theorem fourier_periodizationRescale (L : ℝ) (hL : 0 < L) (ψ : 𝓢(E, ℂ))
    (n : frequencyLattice) :
    𝓕 (periodizationRescale L hL ψ : E → ℂ) (n : E) =
      schwartzLatticeCoefficient L (radianFourierKernel ψ) n := by
  have hp : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hd : 0 < 2 * Real.pi * L := by positivity
  have hstd (f : E → ℂ) : radianFourierIntegral f ((2 * Real.pi) • (n : E)) =
      𝓕 f (n : E) := by
    rw [radianFourierIntegral_eq_fourier, smul_smul, inv_mul_cancel₀ hp, one_smul]
  rw [← hstd]
  have hfun : (periodizationRescale L hL ψ : E → ℂ) =
      fun x => ψ (((2 * Real.pi * L)⁻¹)⁻¹ • x) := by
    funext x
    rw [periodizationRescale_apply, inv_inv]
  rw [hfun, radianFourier_dilation (2 * Real.pi * L)⁻¹ (inv_pos.mpr hd)]
  have harg : (2 * Real.pi * L)⁻¹ • ((2 * Real.pi) • (n : E)) = L⁻¹ • (n : E) := by
    rw [smul_smul]
    congr 1
    field_simp
  rw [harg, inv_pow]
  simp only [schwartzLatticeCoefficient, radianFourierKernel_apply, Complex.real_smul]

theorem integerFourierCharacter_rescale (L : ℝ) (_hL : 0 < L)
    (n : frequencyLattice) (y : E) :
    integerFourierCharacter n ((2 * Real.pi * L)⁻¹ • y) =
      spatialFourierCharacter n (L⁻¹ • y) := by
  rw [integerFourierCharacter_exp]
  unfold spatialFourierCharacter
  simp only [real_inner_smul_left]
  congr 1
  push_cast
  field_simp

theorem schwartz_physical_sampling_series (L : ℝ) (hL : 0 < L)
    (ψ : 𝓢(E, ℂ)) (y : E) :
    (∑' n : frequencyLattice, ψ (y + (2 * Real.pi * L) • (n : E))) =
      ∑' n : frequencyLattice, schwartzLatticeCoefficient L (radianFourierKernel ψ) n *
        spatialFourierCharacter n (L⁻¹ • y) := by
  have h := schwartz_poisson_summation (periodizationRescale L hL ψ)
    ((2 * Real.pi * L)⁻¹ • y)
  have hl (n : frequencyLattice) :
      periodizationRescale L hL ψ ((2 * Real.pi * L)⁻¹ • y + (n : E)) =
        ψ (y + (2 * Real.pi * L) • (n : E)) := by
    rw [periodizationRescale_apply, smul_add, smul_smul,
      mul_inv_cancel₀ (show (2 * Real.pi * L : ℝ) ≠ 0 by positivity), one_smul]
  simpa only [hl, fourier_periodizationRescale, integerFourierCharacter_rescale L hL] using h

theorem schwartzTorusSample_physical (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L)
    (ψ : 𝓢(E, ℂ)) (y : E) :
    expandingTorusFunction a k L
        (schwartzTorusSample a k L ha1 hk hL (radianFourierKernel ψ))
        (euclideanToTorus (L⁻¹ • y)) =
      ∑' n : frequencyLattice, ψ (y + (2 * Real.pi * L) • (n : E)) := by
  rw [schwartzTorusSample_function a k L ha ha1 hk hL]
  simp only [torusCharacter_euclidean]
  exact (schwartz_physical_sampling_series L (by linarith) ψ y).symm

theorem one_le_norm_frequencyLattice {n : frequencyLattice} (hn : n ≠ 0) : 1 ≤ ‖n‖ := by
  classical
  have hex : ∃ j : Fin 12, frequencyCoordinates n j ≠ 0 := by
    by_contra! h
    apply hn
    apply frequencyCoordinatesEquiv.injective
    rw [map_zero]
    funext j
    exact h j
  obtain ⟨j, hj⟩ := hex
  have hz : (1 : ℝ) ≤ |(frequencyCoordinates n j : ℝ)| := by
    exact_mod_cast Int.one_le_abs hj
  nlinarith [frequencyCoordinates_sq_le n j, sq_abs (frequencyCoordinates n j : ℝ),
    norm_nonneg n]

theorem periodization_eq_of_support_ball (L : ℝ) (hL : 0 < L) (ψ : E → ℂ)
    (hψ : ∀ x : E, 2 * L < ‖x‖ → ψ x = 0) (y : E) (hy : ‖y‖ ≤ L) :
    (∑' n : frequencyLattice, ψ (y + (2 * Real.pi * L) • (n : E))) = ψ y := by
  rw [tsum_eq_single (0 : frequencyLattice)]
  · simp
  · intro n hn
    apply hψ
    have hD : 0 < 2 * Real.pi * L := by positivity
    have hscaled : 2 * Real.pi * L ≤ ‖(2 * Real.pi * L) • (n : E)‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hD, Submodule.norm_coe]
      nlinarith [one_le_norm_frequencyLattice hn]
    have ht : ‖(2 * Real.pi * L) • (n : E)‖ ≤
        ‖y + (2 * Real.pi * L) • (n : E)‖ + ‖y‖ := by
      have h := norm_sub_le (y + (2 * Real.pi * L) • (n : E)) y
      simpa only [add_sub_cancel_left] using h
    nlinarith [mul_pos (sub_pos.mpr Real.pi_gt_three) hL]

theorem schwartzTorusSample_eq_on_ball (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L)
    (ψ : 𝓢(E, ℂ)) (hψ : ∀ x : E, 2 * L < ‖x‖ → ψ x = 0)
    (y : E) (hy : ‖y‖ ≤ L) :
    expandingTorusFunction a k L
        (schwartzTorusSample a k L ha1 hk hL (radianFourierKernel ψ))
        (euclideanToTorus (L⁻¹ • y)) = ψ y := by
  rw [schwartzTorusSample_physical a k L ha ha1 hk hL]
  exact periodization_eq_of_support_ball L (by linarith) ψ hψ y hy

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadianFourierInversion
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Inversion with the exact radian Fourier normalization -/

open MeasureTheory
open scoped FourierTransform

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem inverseRadianFourier_radianFourier (f : E → ℂ) (y : E) :
    inverseRadianFourier (radianFourierIntegral f) y = (𝓕⁻ (𝓕 f)) y := by
  have hp : 0 < 2 * Real.pi := by positivity
  have he : radianFourierIntegral f = (fun ξ => 𝓕 f ((2 * Real.pi)⁻¹ • ξ)) :=
    funext (radianFourierIntegral_eq_fourier f)
  unfold inverseRadianFourier
  rw [he, radianFourier_dilation (2 * Real.pi) hp, radianFourierIntegral_eq_fourier]
  simp only [smul_smul, inv_mul_cancel₀ hp.ne', one_smul]
  rw [← Real.fourierInv_eq_fourier_neg (𝓕 f) y]
  change ((((2 * Real.pi) ^ (12 : ℕ))⁻¹ : ℝ) : ℂ) *
    ((((2 * Real.pi) ^ (12 : ℕ) : ℝ) : ℂ) * (𝓕⁻ (𝓕 f)) y) = (𝓕⁻ (𝓕 f)) y
  rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ (pow_ne_zero 12 hp.ne'),
    Complex.ofReal_one, one_mul]

theorem inverseRadianFourier_radianFourier_of_integrable {f : E → ℂ}
    (hc : Continuous f) (hf : Integrable f) (hF : Integrable (radianFourierIntegral f)) (y : E) :
    inverseRadianFourier (radianFourierIntegral f) y = f y := by
  have hF' : Integrable (𝓕 f) := by
    have h := hF.comp_smul (by positivity : 2 * Real.pi ≠ 0)
    convert h using 1
    all_goals try with_reducible_and_instances rfl
    funext ξ
    rw [radianFourierIntegral_eq_fourier]
    simp only [smul_smul, inv_mul_cancel₀ (by positivity : 2 * Real.pi ≠ 0), one_smul]
  rw [inverseRadianFourier_radianFourier]
  exact congrFun (hc.fourierInv_fourier_eq hf hF') y

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousLocalizationPhysical
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Exact physical meaning of the localization operator

The map into the completed homogeneous space represents the actual cutoff
χ(y/L)v(y) at every point, not only almost everywhere in Fourier variables.
-/

open MeasureTheory
open scoped SchwartzMap

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem continuous_expandingPhysicalLocalization (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L)
    (χ : 𝓢(E, ℂ)) (f : FourierL2) : Continuous (expandingPhysicalLocalization a k L χ f) := by
  rw [expandingPhysicalLocalization_eq_series a k L ha ha1 hk hL]
  exact continuous_localizedFourierSeries L χ _
    (summable_norm_expandingFourierCoefficient a k L ha ha1 hk hL f)

/-- The completed-space localization is pointwise the cutoff of the actual torus function. -/
theorem homogeneousLocalization_physical (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L)
    (χ : 𝓢(E, ℂ)) (f : FourierL2) (y : E) :
    homogeneousPhysicalCLM a k ha ha1 hk
      (homogeneousLocalizationCLM a k L ha ha1 hk hL χ f) y =
        expandingPhysicalLocalization a k L χ f y := by
  have hAE := (homogeneousLocalization_ae a k L ha ha1 hk hL χ f).filter_mono
    (volume_absolutelyContinuous_homogeneousFourierMeasure a k ha1 hk).ae_le
  have hF := (integrable_and_integral_norm_of_memLp_homogeneous a k ha ha1 hk
    (memLp_expandingPhysicalLocalization_fourier a k L ha ha1 hk hL χ f)).1
  change inverseRadianFourier (homogeneousLocalization a k L ha ha1 hk hL χ f) y = _
  rw [inverseRadianFourier_congr_ae hAE]
  exact inverseRadianFourier_radianFourier_of_integrable
    (continuous_expandingPhysicalLocalization a k L ha ha1 hk hL χ f)
    (integrable_expandingPhysicalLocalization a k L ha ha1 hk hL χ f) hF y

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousWeakSubsequence
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.instSeparableSpaceSubtypePreLpEuclideanSpaceRealFinOfNatNatMemSubmoduleIntFrequencyLatticeComplexAddSubgroupFourierL2 _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.homogeneousComplexEmbed_apply _root_.OAI.DefocusingNLS.homogeneousComplexImag_apply _root_.OAI.DefocusingNLS.homogeneousComplexImag_embed _root_.OAI.DefocusingNLS.homogeneousComplexReal_apply _root_.OAI.DefocusingNLS.homogeneousComplexReal_embed _root_.OAI.DefocusingNLS.homogeneousComplexificationReal_apply _root_.OAI.DefocusingNLS.homogeneousComplexification_apply _root_.OAI.DefocusingNLS.homogeneousConjugation_involutive _root_.OAI.DefocusingNLS.homogeneousDuhamel_zero _root_.OAI.DefocusingNLS.homogeneousForcedTrajectory_zero _root_.OAI.DefocusingNLS.homogeneousFourierPairing_apply _root_.OAI.DefocusingNLS.homogeneousFreeOperator_neg_cancel _root_.OAI.DefocusingNLS.homogeneousFreeOperator_zero _root_.OAI.DefocusingNLS.homogeneousLinearizedHistory_zero _root_.OAI.DefocusingNLS.homogeneousLinearizedPropagator_apply _root_.OAI.DefocusingNLS.homogeneousLinearizedStep_zero _root_.OAI.DefocusingNLS.homogeneousLocalObservation_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.homogeneousPhysicalCLM_apply _root_.OAI.DefocusingNLS.homogeneousPhysicalFunction_apply _root_.OAI.DefocusingNLS.homogeneousPhysicalL2Product_apply _root_.OAI.DefocusingNLS.homogeneousSchrodingerOperator_norm _root_.OAI.DefocusingNLS.homogeneousTimeWeight_cancel _root_.OAI.DefocusingNLS.homogeneousTopCommutator_apply _root_.OAI.DefocusingNLS.homogeneousTranslationVector_norm _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Weak subsequences in the actual homogeneous Hilbert space

Sequential Banach–Alaoglu and the real Riesz representation theorem apply
to the weighted Fourier L² completion. This prepares the quantitative local
observation form of the compact-error estimates.
-/

open Filter Topology Set
open scoped ENNReal

namespace DefocusingNLS

theorem homogeneousY_weak_subsequence (a k M : ℝ)
    (ha1 : a < 1) (hk : 8 < k) (u : ℕ → HomogeneousY a k)
    (hu : ∀ n, ‖u n‖ ≤ M) :
    ∃ v : HomogeneousY a k, ‖v‖ ≤ M ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ ℓ : HomogeneousY a k →L[ℝ] ℂ,
        Tendsto (fun n => ℓ (u (φ n))) atTop (𝓝 (ℓ v)) := by
  let := homogeneousFourierMeasure_locallyFinite a k ha1 hk
  let : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  let : MeasureTheory.IsSeparable (homogeneousFourierMeasure a k) := inferInstance
  let : SecondCountableTopology (HomogeneousY a k) := inferInstance
  let R := InnerProductSpace.toDual ℝ (HomogeneousY a k)
  let w : ℕ → WeakDual ℝ (HomogeneousY a k) := fun n => (R (u n)).toWeakDual
  have hw (n : ℕ) : w n ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 M := by
    change R (u n) ∈ Metric.closedBall 0 M
    simpa only [Metric.mem_closedBall, dist_zero_right, R.norm_map] using hu n
  obtain ⟨v', hv', φ, hφ, ht⟩ :=
    (WeakDual.isSeqCompact_closedBall ℝ (HomogeneousY a k) 0 M) hw
  let v := R.symm v'.toStrongDual
  have hv : ‖v‖ ≤ M := by
    change ‖R.symm v'.toStrongDual‖ ≤ M
    rw [R.symm.norm_map]
    simpa only [mem_preimage, Metric.mem_closedBall, dist_zero_right] using hv'
  refine ⟨v, hv, φ, hφ, fun ℓ => ?_⟩
  have hreal (L : HomogeneousY a k →L[ℝ] ℝ) :
      Tendsto (fun n => L (u (φ n))) atTop (𝓝 (L v)) := by
    let x := R.symm L
    have hn (n : ℕ) : w (φ n) x = L (u (φ n)) := by
      change inner ℝ (u (φ n)) x = L (u (φ n))
      rw [real_inner_comm]
      exact InnerProductSpace.toDual_symm_apply
    have hvx : v' x = L v := by
      have he : R v = v'.toStrongDual := R.apply_symm_apply _
      change v'.toStrongDual x = L v
      rw [← he]
      change inner ℝ v x = L v
      rw [real_inner_comm]
      exact InnerProductSpace.toDual_symm_apply
    have h := (WeakDual.eval_continuous x).continuousAt.tendsto.comp ht
    simpa only [Function.comp_def, hn, hvx] using h
  have hre := hreal (Complex.reCLM.comp ℓ)
  have him := hreal (Complex.imCLM.comp ℓ)
  have h := (Complex.continuous_ofReal.continuousAt.tendsto.comp hre).add
    ((Complex.continuous_ofReal.continuousAt.tendsto.comp him).mul_const Complex.I)
  simpa only [ContinuousLinearMap.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply,
    Function.comp_apply, Complex.re_add_im] using h

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingSmoothFilter
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Schwartz convolution is the exact smooth Fourier filter on expanding tori -/

open MeasureTheory
open scoped SchwartzMap

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem expandingPhysicalContinuous_apply (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (f : FourierL2) (y : E) :
    expandingPhysicalContinuous a k L ha ha1 hk hL f y =
      expandingTorusFunction a k L f (euclideanToTorus (L⁻¹ • y)) := by
  rw [expandingTorusFunction_apply a k L ha ha1 hk hL]
  simp only [expandingPhysicalContinuous, ContinuousMap.coe_mk, spatialFourierSeries,
    torusCharacter_euclidean]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingFilteredLimit
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Smoothly filtered expanding-torus data converge on physical compact sets -/

open Filter Topology MeasureTheory
open scoped SchwartzMap

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

@[simp] theorem expandingPhysicalBall_apply (a k L R : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L)
    (f : FourierL2) (y : Metric.closedBall (0 : E) R) :
    expandingPhysicalBall a k L R ha ha1 hk hL f y =
      expandingTorusFunction a k L f (euclideanToTorus (L⁻¹ • (y : E))) := by
  change expandingPhysicalContinuous a k L ha ha1 hk hL f ((y : E) - 0) = _
  rw [sub_zero, expandingPhysicalContinuous_apply]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingNearbyTransfer
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingNonlinearRemainder_zero _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalBall_apply _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply _root_.OAI.DefocusingNLS.spatialFourierCharacter_norm _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Uniform transfer between nearby expanding radii -/

open scoped ENNReal

namespace DefocusingNLS

theorem expandingNearbyTransfer_apply (a k : ℝ) (ha : 0 < a) (hk : 8 < k)
    (L M : {R : ℝ // 1 ≤ R}) (f : FourierL2) (n : frequencyLattice) :
    expandingNearbyTransfer a k ha hk L M f n =
      (expandingSobolevWeight a k M.1 n / expandingSobolevWeight a k L.1 n : ℝ) * f n := by
  change (expandingScaleRatio a k 1 M.1 n : ℂ) *
    ((expandingInverseRatio a k L.1 n : ℂ) * f n) = _
  unfold expandingScaleRatio expandingInverseRatio
  push_cast
  have hp := Complex.ofReal_ne_zero.mpr (expandingSobolevWeight_pos a k 1 le_rfl n).ne'
  field_simp

private theorem weight_nearby_bound (a k : ℝ) (ha : 0 < a) (hk : 8 < k)
    (L M : {R : ℝ // 1 ≤ R}) (hML : M.1 ≤ 2 * L.1) (hLM : L.1 ≤ 2 * M.1)
    (n : frequencyLattice) :
    expandingSobolevWeight a k M.1 n ≤
      (2 ^ a + 2 ^ (k - 6)) * expandingSobolevWeight a k L.1 n := by
  have hLp : 0 < L.1 := lt_of_lt_of_le zero_lt_one L.2
  have hMp : 0 < M.1 := lt_of_lt_of_le zero_lt_one M.2
  let C : ℝ := 2 ^ a + 2 ^ (k - 6)
  have hC : 0 ≤ C := by dsimp [C] <;> positivity
  have hlo : M.1 ^ a ≤ C * L.1 ^ a := by
    calc
      _ ≤ (2 * L.1) ^ a := Real.rpow_le_rpow hMp.le hML ha.le
      _ = 2 ^ a * L.1 ^ a := Real.mul_rpow (by norm_num) hLp.le
      _ ≤ C * L.1 ^ a := by dsimp [C] <;> nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (k - 6), Real.rpow_pos_of_pos hLp a]
  have hhi : M.1 ^ (6 - k) ≤ C * L.1 ^ (6 - k) := by
    have hcomp := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < L.1 / 2)
      (show L.1 / 2 ≤ M.1 by linarith) (by linarith : 6 - k ≤ 0)
    have hid : (L.1 / 2) ^ (6 - k) = 2 ^ (k - 6) * L.1 ^ (6 - k) := by
      rw [Real.div_rpow hLp.le (by norm_num), div_eq_inv_mul,
        ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      ring_nf
    calc
      _ ≤ (L.1 / 2) ^ (6 - k) := hcomp
      _ = 2 ^ (k - 6) * L.1 ^ (6 - k) := hid
      _ ≤ C * L.1 ^ (6 - k) := by dsimp [C] <;> nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) a, Real.rpow_pos_of_pos hLp (6 - k)]
  have sqr (R : ℝ) (hR : 0 ≤ R) (s : ℝ) : (R ^ s) ^ 2 = R ^ (2 * s) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hR]
    congr 1
    ring_nf
  have hs : expandingSobolevWeightSq a k M.1 n ≤ C ^ 2 * expandingSobolevWeightSq a k L.1 n := by
    unfold expandingSobolevWeightSq
    have hl := pow_le_pow_left₀ (Real.rpow_nonneg hMp.le a) hlo 2
    have hh := pow_le_pow_left₀ (Real.rpow_nonneg hMp.le (6 - k)) hhi 2
    rw [mul_pow, sqr M.1 hMp.le a, sqr L.1 hLp.le a] at hl
    rw [mul_pow, sqr M.1 hMp.le (6 - k), sqr L.1 hLp.le (6 - k)] at hh
    rw [show 2 * (6 - k) = 12 - 2 * k by ring] at hh
    calc
      _ ≤ C ^ 2 * L.1 ^ (2 * a) * (1 + ‖n‖ ^ 2) ^ (6 - a) +
          C ^ 2 * L.1 ^ (12 - 2 * k) * ‖n‖ ^ (2 * k) :=
        add_le_add (mul_le_mul_of_nonneg_right hl (by positivity))
          (mul_le_mul_of_nonneg_right hh (by positivity))
      _ = _ := by ring
  have hroot := Real.sqrt_le_sqrt hs
  rw [Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq hC] at hroot
  simpa only [expandingSobolevWeight, mul_left_comm, mul_assoc] using
    mul_le_mul_of_nonneg_left hroot (by positivity : 0 ≤ (2 * Real.pi) ^ 6)

theorem expandingNearbyTransfer_norm_le (a k : ℝ) (ha : 0 < a) (hk : 8 < k)
    (L M : {R : ℝ // 1 ≤ R}) (hML : M.1 ≤ 2 * L.1) (hLM : L.1 ≤ 2 * M.1) :
    ‖expandingNearbyTransfer a k ha hk L M‖ ≤ 2 ^ a + 2 ^ (k - 6) := by
  let C : ℝ := 2 ^ a + 2 ^ (k - 6)
  have hC : 0 ≤ C := by dsimp [C] <;> positivity
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro f
  calc
    _ ≤ ‖C • f‖ := by
      apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      intro n
      rw [expandingNearbyTransfer_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg (expandingSobolevWeight_pos a k M.1 M.2 n).le
          (expandingSobolevWeight_pos a k L.1 L.2 n).le)]
      simp only [lp.coeFn_smul, Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hC]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      exact (div_le_iff₀ (expandingSobolevWeight_pos a k L.1 L.2 n)).mpr
        (weight_nearby_bound a k ha hk L M hML hLM n)
    _ = C * ‖f‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hC]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_FourierCoordinateDerivative
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingNonlinearRemainder_zero _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalBall_apply _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingRealBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.expandingTransferVector_apply _root_.OAI.DefocusingNLS.fourierAbsolute_apply _root_.OAI.DefocusingNLS.fourierAbsolute_norm _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierConjugate_apply _root_.OAI.DefocusingNLS.fourierConjugate_involutive _root_.OAI.DefocusingNLS.fourierConjugate_norm _root_.OAI.DefocusingNLS.fourierContraction_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.fourierTranslateVector_apply _root_.OAI.DefocusingNLS.fourierTranslation_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.lowerSobolevGenerator_apply _root_.OAI.DefocusingNLS.lowerSobolevInclusion_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.schrodingerFlow_apply _root_.OAI.DefocusingNLS.schrodingerFlow_zero _root_.OAI.DefocusingNLS.schrodingerMultiplier_norm _root_.OAI.DefocusingNLS.schrodingerMultiplier_zero _root_.OAI.DefocusingNLS.schrodingerUnitary_apply _root_.OAI.DefocusingNLS.sobolevBilinearProduct_apply _root_.OAI.DefocusingNLS.sobolevConjugation_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevProduct_apply _root_.OAI.DefocusingNLS.sobolevRealBilinearProduct_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply _root_.OAI.DefocusingNLS.sobolevTorusEmbedding_apply _root_.OAI.DefocusingNLS.sobolevTranslation_apply _root_.OAI.DefocusingNLS.sobolevTranslation_zero _root_.OAI.DefocusingNLS.spatialFourierCharacter_norm _root_.OAI.DefocusingNLS.torusCharacter_norm _root_.OAI.DefocusingNLS.torusCharacter_norm_apply _root_.OAI.DefocusingNLS.torusCharacter_zero _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Recovering a strong Fourier-space derivative from continuous coordinates

For the Schrödinger application the candidate derivative loses two Sobolev
orders. Once that derivative is a continuous Hilbert-space curve, its
coordinate identities imply the strong derivative by the fundamental
theorem of calculus.
-/

open Set Filter Topology MeasureTheory

namespace DefocusingNLS

theorem hasDerivAt_fourierL2_of_coordinates (u v : ℝ → FourierL2) (a b t : ℝ)
    (hv : ContinuousOn v (Ioo a b))
    (hu : ∀ s ∈ Ioo a b, ∀ n : frequencyLattice,
      HasDerivAt (fun x => u x n) (v s n) s)
    (ht : t ∈ Ioo a b) : HasDerivAt u (v t) t := by
  have hvt : ContinuousAt v t := (hv t ht).continuousAt (isOpen_Ioo.mem_nhds ht)
  have hmeas := hv.stronglyMeasurableAtFilter (μ := volume) isOpen_Ioo t ht
  have hi : IntervalIntegrable v volume t t := by simp
  have hd := (intervalIntegral.integral_hasDerivAt_right hi hmeas hvt).const_add (u t)
  have heq : u =ᶠ[𝓝 t] (fun s => u t + ∫ x in t..s, v x) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    have hseg : uIcc t s ⊆ Ioo a b := by
      intro x hx
      exact ⟨(lt_min ht.1 hs.1).trans_le hx.1,
        hx.2.trans_lt (max_lt ht.2 hs.2)⟩
    have hvi : IntervalIntegrable v volume t s := (hv.mono hseg).intervalIntegrable
    ext n
    let E := lp.evalCLM ℂ (fun _ : frequencyLattice => ℂ) 2 n
    have hvin : IntervalIntegrable (fun x => v x n) volume t s :=
      (E.continuous.comp_continuousOn (hv.mono hseg)).intervalIntegrable
    have hn := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x => u x n) (f' := fun x => v x n)
      (fun x hx => hu x (hseg hx) n) hvin
    have hE : (∫ x in t..s, v x) n = ∫ x in t..s, v x n :=
      (E.intervalIntegral_comp_comm hvi).symm
    change u s n = u t n + (∫ x in t..s, v x) n
    rw [hE, hn]
    abel
  simpa only [zero_add] using hd.congr_of_eventuallyEq heq

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousPhysicalWeakLimit
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Bounded physical convergence determines weak convergence in Y -/

open Set Filter Topology

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem homogeneousY_weak_of_physical_limit (a k M : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (u : ℕ → HomogeneousY a k) (v : HomogeneousY a k)
    (hu : ∀ n, ‖u n‖ ≤ M)
    (hp : ∀ y : E, Tendsto (fun n => homogeneousPhysicalCLM a k ha ha1 hk (u n) y)
      atTop (𝓝 (homogeneousPhysicalCLM a k ha ha1 hk v y)))
    (ℓ : HomogeneousY a k →L[ℝ] ℂ) :
    Tendsto (fun n => ℓ (u n)) atTop (𝓝 (ℓ v)) := by
  apply (isCompact_closedBall (0 : ℂ) (‖ℓ‖ * M)).tendsto_nhds_of_unique_mapClusterPt
  · filter_upwards [] with n
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (ℓ.le_opNorm (u n)).trans (mul_le_mul_of_nonneg_left (hu n) (norm_nonneg ℓ))
  · intro z _ hz
    obtain ⟨σ, hσ, hσz⟩ := hz.tendsto_subseq
    obtain ⟨w, _, φ, hφ, hw⟩ := homogeneousY_weak_subsequence a k M ha1 hk
      (u ∘ σ) (fun n => hu (σ n))
    have he : w = v := by
      apply homogeneousPhysicalCLM_injective a k ha ha1 hk
      ext y
      have h₁ := hw ((homogeneousPointEvaluation a k ha ha1 hk y).restrictScalars ℝ)
      have h₂ := (hp y).comp (hσ.comp hφ).tendsto_atTop
      exact tendsto_nhds_unique h₁ h₂
    have h₁ := hσz.comp hφ.tendsto_atTop
    have h₂ := hw ℓ
    rw [he] at h₂
    exact tendsto_nhds_unique h₁ h₂

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.cubical_sperner_prep
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option backward.isDefEq.respectTransparency false
open OAI

open Classical


/-
The Cubical Sperner's Lemma.
We mostly follow Kuhn 1960 "Some Combinatorial Lemmas in Topology"
-/

variable (SC : SpernerCube)
variable {n1 : ℕ}
variable {hn1 : n1 + 1 = SC.n}


lemma one_of_ABCD (I : Fin (n1 +1) → SC.G) :
    case_A SC I ∨ case_B SC I ∨ case_C SC I ∨ case_D SC I := by {
  by_cases h1 : case_D SC I
  exact Or.inr (Or.inr (Or.inr h1))
  unfold case_D at h1
  push Not at h1
  obtain ⟨j , ⟨ q, h2 ⟩⟩ := h1
  by_cases q0 : q = 0
  {
    apply Or.inl
    use j
    rwa [← q0]
  }
  by_cases qp : q = Fin.last SC.p
  {
    apply Or.inr (Or.inl _)
    use j
    intro k
    rwa [h2 k]
  }
  suffices h3 : case_C SC I by {
    simp only [h3, true_or, or_true]
  }
  use j, q
}


section simplex_properties


lemma monotone_1_of_simplex {m:ℕ } (I : Fin (m+1)→ SC.G) (hs : simplex SC m I) (i1 i2 : Fin (m+1))
    (h1 : i1 ≤ i2) : ∀ j, I i1 j ≤ I i2 j := by {
  intro j
  let f := fun i ↦ I i j
  have h2 := @Fin.monotone_iff_le_succ m _ _ f
  suffices h3 : Monotone f by exact (h3 h1)
  rw [h2]
  clear i1 i2 h1
  intro i1
  have h3 := (hs.2 i1.1 i1.2 j).1
  simp only [Fin.val_fin_le] at h3
  convert h3 <;> ext <;> simp [Fin.ofNat_eq_cast, Nat.mod_eq_of_lt]
}

lemma monotone_2_of_simplex {m:ℕ } (I : Fin (m+1)→ SC.G) (hs : simplex SC m I) (i1 i2 : Fin (m+1)) :
    i1 ≤ i2 ↔ ∀ j, I i1 j ≤ I i2 j := by {
  apply Iff.intro
  {
    intro h1 j
    apply monotone_1_of_simplex _ I hs i1 i2 h1
  }
  {
    intro h1
    by_contra h2
    have h3 : i1 ≠ i2 := ne_of_not_le h2
    apply h3
    apply hs.1
    apply funext
    intro j
    apply le_antisymm (h1 j)
    apply monotone_1_of_simplex _ _ hs i2 i1 (le_of_not_ge h2)
  }
}

lemma last_of_simplex {m: ℕ} I (hs : simplex SC m I) j :
    (I (Fin.last m) j).1 ≤ (I 0 j).1 + 1 := by {
  cases m
  simp only [Fin.last_zero, Fin.isValue, le_add_iff_nonneg_right, zero_le]
  rename_i m
  have h3 : 0 < m + 1 := by omega
  exact (hs.2 0 h3 j).2
}

lemma le_add_one_of_simplex {m: ℕ} I (hs : simplex SC m I) (i1 i2 : Fin (m+1)) j :
    (I i1 j).1 ≤ (I i2 j).1 + 1 := by {
  have h1 := last_of_simplex SC I hs j
  apply le_trans _ (le_trans h1 _)
  apply monotone_1_of_simplex SC I hs _ _ (Fin.le_last i1)
  apply Nat.add_le_add_right
  apply monotone_1_of_simplex SC I hs _ _ (Fin.zero_le i2)
}

end simplex_properties


lemma p_ne_zero_of_cube {hn1 : n1 + 1 = SC.n}: Fin.last SC.p ≠ 0 := by {
  simp only [ne_eq, Fin.last_eq_zero_iff]
  intro h1
  let v : Fin SC.n → Fin (SC.p + 1) := fun _ ↦ 0
  have h3 : NeZero SC.n := by {
    rw [←hn1]
    exact instNeZeroNatHAdd_1
  }
  have h4 : v 0 = 0 := by {rfl}
  have h2 := (SC.rl_proper v).2 0
  simp only [Fin.val_zero, ne_eq, h1, Fin.val_eq_zero_iff, nonpos_iff_eq_zero] at h2
  exact h2.1 h4 (h2.2 h4)
}


section simplex_child


lemma insert_index_ne j a : @insert_index SC n1 hn1 j a ≠ j := by {
  apply Fin.ne_of_val_ne
  unfold insert_index
  by_cases hlt : a.val < j.val
  {
    simp only [hlt, ↓reduceIte]
    omega
  }
  {
    simp only [hlt, ↓reduceIte, ne_eq]
    omega
  }
}

lemma almost_surjective_of_insert_index (j : Fin (SC.n+1)) (a : Fin (SC.n+1)) (h : a ≠ j)
    : ∃ k : Fin (n1 + 1) , a = @insert_index SC n1 hn1 j k := by {
  unfold insert_index
  by_cases hlt : a.1 < j.1
  {
    use (Fin.ofNat _ a.1)
    have h2 : a.1 = (Fin.ofNat (n1 + 1) a.1) := by {
      rw [Fin.ofNat_eq_cast, Fin.val_cast_of_lt]
      rw [hn1]
      apply lt_of_lt_of_le hlt
      exact Fin.is_le j
    }
    simp only [← h2, hlt]
    rfl
  }
  {
    have h2 : j.1 < a.1 := by {
      have := Fin.val_ne_of_ne (id (Ne.symm h))
      omega
    }
    let a1 := a.1 - 1
    have h3 : a1 + 1 = a.1 := by {
      show a.1 - 1 + 1 = a.1
      omega
    }
    let a1f := Fin.ofNat (n1 + 1) a1
    use a1f
    ext
    have h4 : a1 < n1 +1 := by {
      have h5 := a.2
      show a.1 - 1 < n1 + 1
      omega
    }
    have h6 : a1f.1 = a1 := by {
      unfold a1f
      simp only [Fin.ofNat_eq_cast, Fin.val_natCast, Nat.mod_succ_eq_iff_lt, Nat.succ_eq_add_one]
      exact h4
    }
    have h5 : ¬ (a1f < j.1) := by {
      simp only [not_lt, h6]
      show j.1 ≤ a.1 - 1
      omega
    }
    simp only [h5, ↓reduceIte]
    rw [← h3, h6]
  }
}

lemma insert_index_strict_mono j : StrictMono (@insert_index SC n1 hn1 j) := by {
  intro a b h1
  have h2 : a.1 < b.1 := by {exact h1}
  have h21 : a.1 < b.1 + 1 := by omega
  unfold insert_index
  by_cases h3 : a.1 < j.1
  {
    by_cases h4 : b.1 < j.1
    repeat {
      simp only [h3, ↓reduceIte, h4, Fin.mk_lt_mk, Fin.val_fin_lt, gt_iff_lt]
      assumption
    }
  }
  {
    by_cases h4 : b.1 < j.1
    {
      simp only [h3, ↓reduceIte, h4, Fin.mk_lt_mk, gt_iff_lt]
      omega
    }
    {
      simp only [h3, ↓reduceIte, h4, Fin.mk_lt_mk, gt_iff_lt]
      omega
    }
  }
}

lemma insert_index_inj j : Function.Injective (@insert_index SC n1 hn1 j) := by {
  apply StrictMono.injective
  apply insert_index_strict_mono
}


lemma delete_vertex_inj J {hs : simplex SC SC.n J} i1 i2
    (h1 : @delete_vertex SC n1 hn1 i1 J = @delete_vertex SC n1 hn1 i2 J ) : i1 = i2 := by {
  by_contra h2
  obtain ⟨k, h3 ⟩ := @almost_surjective_of_insert_index SC n1 hn1 i2 i1 h2
  apply @insert_index_ne SC n1 hn1 i1 k
  apply hs.1
  nth_rewrite 2 [h3]
  exact (congrFun h1) k
}

lemma delete_vertex_simplex J {hs : simplex SC SC.n J} i :
    simplex SC n1 (@delete_vertex SC n1 hn1 i J) := by {
  apply And.intro
  {
    intro k1 k2 h2
    apply insert_index_inj SC i
    apply hs.1 h2
  }
  {
    intro i2 hi2 j
    unfold delete_vertex
    apply And.intro
    {
      apply monotone_1_of_simplex SC J hs
      rw [StrictMono.le_iff_le]
      {
        simp only [Fin.ofNat_eq_cast]
        apply Fin.natCast_mono hi2
        exact Nat.le_add_right i2 1
      }
      apply insert_index_strict_mono
    }
    apply le_add_one_of_simplex SC J hs
  }
}

lemma delete_vertex_is_face J {hs : simplex SC SC.n J} i :
    is_face SC (@delete_vertex SC n1 hn1 i J) J := by {
  apply And.intro
  {
    apply delete_vertex_simplex
    exact hs
  }
  {
    apply And.intro hs
    intro c hc
    obtain ⟨ i2, hi2 ⟩ := hc
    use @insert_index SC n1 hn1 i i2
    exact hi2
  }
}

lemma is_id_of_strict_mono (m: ℕ ) (f : Fin m → Fin m) (hsm : StrictMono f)
    : ∀ k, f k = k := by {
  suffices h1 : ∀ (a : ℕ), ∀ k, k.1 < a → f k = k by {
    intro k
    exact h1 m k k.2
  }
  intro a
  induction' a with a ha
  {
    intro k h1
    omega
  }
  {
    have h1 : Function.Injective f := by {exact StrictMono.injective hsm}
    have h2 : Function.Surjective f := Finite.surjective_of_injective h1
    intro k hk
    have h3 j : j < k → f j = j := by {
      intro hj
      apply ha
      omega
    }
    by_cases h4 : f k < k
    apply h1 (h3 (f k) h4)
    simp only [not_lt] at h4
    apply le_antisymm _ h4
    obtain ⟨l, h9⟩ := h2 k
    suffices h8 : k ≤ l by {rwa [← hsm.le_iff_le, h9] at h8}
    by_contra! h6
    have h7 := h3 l h6
    rw [h9] at h7
    rw [h7] at h6
    exact (lt_self_iff_false l).mp h6
  }
}

lemma is_insert_index_of_strict_mono f (hsm : StrictMono f)
    : ∃ j, f = @insert_index SC n1 hn1 j := by {
  have h31 : Function.Injective f := by {exact hsm.injective}
  have hns : ∃ j, ∀ i, f i ≠ j := by {
    by_contra! h1
    have h2 : Function.Surjective f := by {exact h1 }
    have h5 : Function.Bijective f :=  And.intro h31 h2
    have h4 := Nat.card_eq_of_bijective f h5
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin, Nat.add_right_cancel_iff] at h4
    rw [h4] at hn1
    simp only [Nat.add_eq_left, one_ne_zero] at hn1
  }
  obtain ⟨ j, hj⟩ := hns
  use j
  have h1 : ∀ k1, ∃ k2, f k1 = @insert_index SC n1 hn1 j k2 := by {
    intro k1
    apply almost_surjective_of_insert_index
    exact hj k1
  }
  obtain ⟨g, hg⟩ := axiomOfChoice h1
  have h2 : StrictMono g := by {
    intro k1 k2
    contrapose!
    intro h4
    rw [←hsm.le_iff_le, hg k1, hg k2]
    have h5 := @insert_index_strict_mono SC n1 hn1 j
    rw [h5.le_iff_le]
    exact h4
  }
  have h3 := is_id_of_strict_mono _ g h2
  ext1 k
  rw [hg k, h3 k]
}

lemma child_simplex_char (I : Fin (n1 +1) → SC.G) J {hs : simplex SC SC.n J}
    : is_face SC I J ↔ ∃ i, I = @delete_vertex SC n1 hn1 i J := by {
  apply Iff.intro
  {
    intro h1
    have h2 : ∃ (f : Fin (n1+1) → Fin (SC.n+1)), ∀ k, I k = J (f k) := by {
      have h2 := h1.2.2
      have h3 : ∀ k, ∃ j, I k = J j := by {
        intro k
        have h4 : I k ∈ Set.range I := by {
          exact Set.mem_range_self k
        }
        have h3 := h2 h4
        obtain ⟨j, hj⟩ := h2 h4
        use j
        exact hj.symm
      }
      apply axiom_of_choice h3
    }
    obtain ⟨f, hf ⟩ := h2
    have h31 : Function.Injective f := by {
      intro k1 k2 h2
      apply h1.1.1
      rw [hf k1, hf k2, h2]
    }
    have h3 : StrictMono f := by {
      apply Monotone.strictMono_of_injective _ h31
      intro k1 k2 h2
      rw [monotone_2_of_simplex SC J hs]
      rw [← hf k1, ← hf k2]
      rwa [←monotone_2_of_simplex SC I h1.1]
    }
    obtain ⟨j, hj⟩ := is_insert_index_of_strict_mono SC f h3
    use j
    ext k
    unfold delete_vertex
    rw [hf k, hj]
  }
  {
    intro h1
    obtain ⟨ i, hi⟩ := h1
    rw [hi]
    apply @delete_vertex_is_face SC _ _ J hs
  }
}

end simplex_child


section cases_ABCD

lemma insert_vertex I (v : SC.G) j :
    ∃ J, I = @delete_vertex SC n1 hn1 j J ∧ J j = v := by {
  have h1 : ∀ j2, ∃ w, (j2 = j → w = v)
      ∧ ∀ i, @insert_index SC n1 hn1 j i = j2 → I i = w := by {
    intro j2
    by_cases h1 : j2 = j
    {
      use v
      simp only [implies_true, true_and]
      intro i
      have h3 : @insert_index SC n1 hn1 j i ≠ j := by {apply insert_index_ne}
      simp only [h1, h3, IsEmpty.forall_iff]
    }
    {
      have h3 : ∃ i, j2 = @insert_index SC n1 hn1 j i := by {
        apply almost_surjective_of_insert_index
        exact h1
      }
      obtain ⟨ i, hi⟩ := h3
      use (I i)
      simp only [h1, IsEmpty.forall_iff, true_and]
      intro i2 h2
      congr!
      apply insert_index_inj SC j
      rw [h2, hi]
    }
  }
  obtain ⟨J, h2⟩ := axiomOfChoice h1
  use J
  apply And.intro
  {
    ext i
    exact (h2 (@insert_index SC n1 hn1 j i)).2 i rfl
  }
  exact (h2 j).1 rfl
}

lemma surround_index (j : Fin (SC.n + 1)) (i : Fin (n1 + 1)) (hij : i.1 + 1 = j.1 )
    (hj1 : j ≠ Fin.last SC.n): ((@insert_index SC n1 hn1 j i).1 + 1 = j.1
    ∧ j.1 + 1 = @insert_index SC n1 hn1 j (i+1)) := by {
  unfold insert_index
  have h2 : i.1 < j.1 := by omega
  have h3 : (i+1).1 = i.1 + 1 := by {
    refine Fin.val_add_one_of_lt ?_
    simp only [Nat.succ_eq_add_one]
    show i.1 < n1
    have h6 := Fin.val_lt_last hj1
    omega
  }
  apply And.intro
  {
    simp only [h2, ↓reduceIte]
    exact hij
  }
  simp only [h3, hij, lt_self_iff_false, ↓reduceIte]
}

lemma parent_injective I (hs : simplex SC n1 I) J j
    (h1 : I = @delete_vertex SC n1 hn1 j J) (h2 : J j ∉ Set.range I)
    : Function.Injective J := by {
  have h5 j3 : j3 ≠ j → ∃ i3, j3 = @insert_index SC n1 hn1 j i3
    := by {apply almost_surjective_of_insert_index}
  intro j1 j2 h4
  have h7 j3 : J j3 = J j → j3 = j := by {
      intro h7
      by_contra h51
      apply h2
      obtain ⟨i3, hi3⟩ := h5 j3 h51
      use i3
      rw [←h7,h1,hi3]
      rfl
  }
  by_cases h8 : j1 = j
  {
    rw [h8, h7 j2]
    rw [←h8,h4]
  }
  by_cases h9 : j2 = j
  {
    rw [h9, h7 j1]
    rw [←h9,h4]
  }
  obtain ⟨i1, hi1⟩ := h5 j1 h8
  obtain ⟨i2, hi2⟩ := h5 j2 h9
  suffices h11 : i1 = i2 by {rw [hi1,hi2,h11] }
  apply hs.1
  rw [h1]
  unfold delete_vertex
  rw [← hi1,← hi2, h4]
}

lemma parent_simplex_case_BC I (hs : simplex SC n1 I) J
    (h1 : I = @delete_vertex SC n1 hn1 0 J) (h2 : J 0 ≠ I 0)
    (h3 : ∀ k, J 0 k ≤ I 0 k ∧ (I (Fin.last n1) k).1 ≤ (J 0 k).1 + 1) : is_face SC I J := by {
  suffices h4 : simplex SC SC.n J by {
    rw [child_simplex_char]
    use 0
    exact h4
  }
  have h4 : J 0 ∉ Set.range I := by {
    intro h5
    obtain ⟨i1, hi1⟩ := h5
    apply h2
    apply funext
    intro k
    apply le_antisymm (h3 k).1
    rw [←hi1]
    apply monotone_1_of_simplex SC I hs _ _ (Fin.zero_le i1)
  }
  apply And.intro ( parent_injective SC I hs J 0 h1 h4)
  have h5 j2 : j2 < n1 + 1 →  J (Fin.ofNat _ (j2+1)) = I (Fin.ofNat _ j2) := by {
    rw [h1]
    unfold delete_vertex insert_index
    congr! with h7
    simp only [Fin.ofNat_eq_cast, Fin.val_zero, not_lt_zero, ↓reduceIte]
    rw [Fin.val_cast_of_lt, Fin.val_cast_of_lt h7]
    omega
  }
  intro j1 hj1 k1
  apply And.intro
  {
    rw [←hn1] at hj1
    rw [h5 j1 hj1]
    cases j1
    {
      simp only [Fin.ofNat_eq_cast, Fin.val_fin_le]
      exact (h3 k1).1
    }
    rename_i j2
    rw [h5 j2]
    apply monotone_1_of_simplex SC I hs
    simp only [Fin.ofNat_eq_cast]
    apply Fin.natCast_mono
    exact Nat.le_of_lt_succ hj1
    exact Nat.le_add_right j2 1
    exact Nat.lt_of_succ_lt hj1
  }
  {
    have h6 := h5 n1 (lt_add_one n1)
    have e1 : (Fin.ofNat (SC.n + 1) (n1 + 1) : Fin (SC.n + 1)) = Fin.last SC.n := by
      rw [← hn1]; simp [Fin.ofNat_eq_cast, Fin.natCast_eq_last]
    have e2 : (Fin.ofNat (n1 + 1) n1 : Fin (n1 + 1)) = Fin.last n1 := by
      simp [Fin.ofNat_eq_cast, Fin.natCast_eq_last]
    rw [e1, e2] at h6
    rw [congrFun h6 k1]
    exact (h3 k1).2
  }
}

lemma parent_simplex_case_AC I (hs : simplex SC n1 I) J j (hj : j = Fin.last SC.n)
    (h1 : I = @delete_vertex SC n1 hn1 j J) (h2 : J j ≠ I (Fin.last n1))
    (h3 : ∀ k, I (Fin.last n1) k ≤ J j k ∧ (J j k).1 ≤ (I 0 k).1 + 1) : is_face SC I J := by {
  suffices h4 : simplex SC SC.n J by {
    rw [child_simplex_char]
    use j
    exact h4
  }
  have h4 : J j ∉ Set.range I := by {
    intro h5
    obtain ⟨i1, hi1⟩ := h5
    apply h2
    apply funext
    intro k
    apply le_antisymm _ (h3 k).1
    rw [←hi1]
    apply monotone_1_of_simplex SC I hs _ _ (Fin.le_last i1)
  }
  have h5 j2 : j2 < SC.n → J (Fin.ofNat _ j2) = I (Fin.ofNat _ j2) := by {
    intro h6
    rw [h1,hj]
    unfold delete_vertex insert_index
    congr!
    have h7 : (Fin.ofNat (n1+1) j2).1 < (Fin.last SC.n).1 := by {
      simp only [Fin.ofNat_eq_cast, Fin.val_last]
      rw [Fin.val_cast_of_lt]
      exact h6
      rwa [←hn1] at h6
    }
    simp only [h7,↓reduceIte]
    simp only [Fin.ofNat_eq_cast]
    rw [Fin.val_cast_of_lt, Fin.val_cast_of_lt]
    rwa [←hn1] at h6
    exact Nat.lt_add_right 1 h6
  }
  apply And.intro ( parent_injective SC I hs J j h1 h4)
  intro j1 hj1 k1
  apply And.intro
  {
    rw [h5 _ hj1]
    by_cases h12 : j1 + 1 < SC.n
    {
      rw [h5 _ h12]
      apply monotone_1_of_simplex SC I hs
      simp only [Fin.ofNat_eq_cast]
      apply Fin.natCast_mono
      apply Nat.le_of_lt_add_one
      rwa [hn1]
      exact Nat.le_add_right j1 1
    }
    have h16 : j1+1 = SC.n := by omega
    have h13 : Fin.ofNat _ j1 = Fin.last n1 := by {
      suffices h15 : j1 = n1 by {
        simp only [h15, Fin.ofNat_eq_cast, Fin.natCast_eq_last]
      }
      omega
    }
    have h14 : Fin.ofNat _ (j1+1) = j := by {
      rw [hj]
      simp only [h16, Fin.ofNat_eq_cast, Fin.natCast_eq_last]
    }
    rw [h13,h14]
    exact (h3 k1).1
  }
  {
    have h7 : J 0 = I 0 := by {
      have h6 := h5 0 (Nat.zero_lt_of_lt hj1)
      simp only [Fin.ofNat_eq_cast] at h6
      exact h6
    }
    rw [h7,←hj]
    exact (h3 k1).2
  }
}

lemma parent_simplex_case_D I (hs : simplex SC n1 I) J j i
    (hij : i.1 + 1 = j.1 ) (h1 : I = @delete_vertex SC n1 hn1 j J) (h2 : J j ∉ Set.range I)
    (h3 : ∀ k, I i k ≤ J j k ∧ J j k ≤ I (i+1) k) : is_face SC I J := by {
  suffices h4 : simplex SC SC.n J by {
    rw [child_simplex_char]
    use j
    exact h4
  }
  have h5 j3 : j3 ≠ j → ∃ i3, j3 = @insert_index SC n1 hn1 j i3 := by {
    apply almost_surjective_of_insert_index
  }
  have h6 j3 : j3 ≠ j → ∃ i3, I i3 = J j3 := by {
    intro h7
    obtain ⟨i3, hi3⟩ := h5 j3 h7
    use i3
    rw [h1, hi3]
    rfl
  }
  apply And.intro (parent_injective SC I hs J j h1 h2)
  intro i2 h4 k2
  have h5 := h3 k2
  apply And.intro
  {
    simp only [Fin.ofNat_eq_cast, Fin.val_fin_le]
    rw [h1] at h5
    unfold delete_vertex at h5
    have h6 : (@insert_index SC n1 hn1 j i).1 + 1 = j := by {
      unfold insert_index
      have h7 : i.1 < j.1 := by omega
      simp only [h7, ↓reduceIte]
      exact hij
    }
    by_cases h8 : i2 = j.1
    {
      convert h5.2
      simp only [h8, Fin.cast_val_eq_self]
      have h11 : j ≠ Fin.last SC.n := by {
        suffices h12 : j.1 ≠ SC.n by exact Ne.symm (Fin.ne_of_val_ne (Ne.symm h12))
        rw [←h8]
        exact Nat.ne_of_lt h4
      }
      have h9 := @surround_index SC n1 hn1 j i hij h11
      rw [h8, h9.2]
      exact Fin.cast_val_eq_self (insert_index SC j (i + 1))
    }
    by_cases h9 : i2 + 1 = j.1
    {
      rw [←h9] at h6
      simp only [Nat.add_right_cancel_iff] at h6
      convert h5.1
      rw [←h6]
      simp only [Fin.cast_val_eq_self]
      rw [h9]
      simp only [Fin.cast_val_eq_self]
    }
    have h11 : ∃ i3, (Fin.ofNat _ i2) = @insert_index SC n1 hn1 j i3 := by {
      apply almost_surjective_of_insert_index
      intro h12
      apply h8
      rw [← h12]
      simp only [Fin.ofNat_eq_cast]
      rw [Fin.val_cast_of_lt]
      apply lt_trans h4 (lt_add_one SC.n)
    }
    have h12 : ∃ i3, (Fin.ofNat _ (i2+1)) = @insert_index SC n1 hn1 j i3 := by {
      apply almost_surjective_of_insert_index
      intro h12
      apply h9
      rw [← h12]
      simp only [Fin.ofNat_eq_cast]
      rw [Fin.val_cast_of_lt]
      omega
    }
    simp only [Fin.ofNat_eq_cast] at h11 h12
    obtain ⟨i3, hi3⟩ := h11
    obtain ⟨i4, hi4⟩ := h12
    rw [hi3, hi4]
    suffices h21 : I i3 k2 ≤ I i4 k2 by {rwa [h1] at h21}
    apply monotone_1_of_simplex SC I hs
    have h21 : StrictMono (@insert_index SC n1 hn1 j) := by {
      apply insert_index_strict_mono
    }
    rw [←h21.le_iff_le]
    rw [←hi3, ← hi4]
    refine (Fin.natCast_le_natCast ?_ h4).mpr ?_
    exact Nat.le_of_succ_le h4
    exact Nat.le_succ i2
  }
  {
    have h11 : (J (Fin.last SC.n) k2).1 ≤ (I (Fin.last n1) k2).1 := by {
      simp only [Fin.val_fin_le]
      by_cases h12 : Fin.last SC.n = j
      {
        rw [h12]
        apply le_trans h5.2
        apply monotone_1_of_simplex SC I hs _ _ (Fin.le_last _)
      }
      obtain ⟨ i3, hi3⟩ := h6 _ h12
      rw [←hi3]
      apply monotone_1_of_simplex SC I hs _ _ (Fin.le_last _)
    }
    have h13 := last_of_simplex SC I hs k2
    apply le_trans h11 (le_trans h13 _)
    simp only [add_le_add_iff_right, Fin.val_fin_le]
    by_cases h14 : 0 = j
    {
      rw [h14]
      apply le_trans _ h5.1
      apply monotone_1_of_simplex SC I hs _ _ (Fin.zero_le _)
    }
    {
      obtain ⟨i3, hi3⟩ := h6 _ h14
      rw [← hi3]
      apply monotone_1_of_simplex SC I hs _ _ (Fin.zero_le _)
    }
  }
}


lemma ccc_add {m} I (hs : simplex SC m I) (i1 i2 i3) (h1 : i1 ≤ i2 ∧ i2 ≤ i3) :
    coord_change_count SC (I i1) (I i3) =
    coord_change_count SC (I i1) (I i2) + coord_change_count SC (I i2) (I i3) := by {
  unfold coord_change_count
  rw [←Finset.card_union_of_disjoint]
  congr
  apply Finset.ext_iff.mpr
  intro k2
  simp only [ne_eq, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
  rw [←Decidable.not_and_iff_not_or_not]
  apply Iff.intro
  {
    intro h3 h4
    apply h3
    rw [h4.1, h4.2]
  }
  {
    intro h2 h3
    apply h2
    have h4 := monotone_1_of_simplex SC I hs i1 i2 h1.1 k2
    have h5 := monotone_1_of_simplex SC I hs i2 i3 h1.2 k2
    rw [h3] at h4 ⊢
    suffices h1 : I i3 k2 = I i2 k2 by exact ⟨h1, Eq.symm h1⟩
    exact Fin.le_antisymm h4 h5
  }
  {
    apply Finset.disjoint_filter.mpr
    intro k1 hk1 h2 h3
    apply h3
    have h4 : ∀ k, I i1 k ≤ I i2 k :=  monotone_1_of_simplex SC I hs i1 i2 h1.1
    have h5 : I i1 k1 < I i2 k1 := lt_of_le_of_ne (h4 k1) h2
    have h6 : (I i3 k1).1 ≤ (I i1 k1).1 + 1 := by {
      apply le_add_one_of_simplex _ _ hs
    }
    apply le_antisymm ( monotone_1_of_simplex SC I hs i2 i3 h1.2 k1)
    apply le_trans h6 h5
  }
}

lemma ccc_pos {m} I (hs : simplex SC m I) i1 i2 (h1 : i1 ≠ i2)
    : 0 < coord_change_count SC (I i1) (I i2) := by {
  unfold coord_change_count
  by_contra! h2
  apply h1
  apply hs.1
  simp only [ne_eq, nonpos_iff_eq_zero, Finset.card_eq_zero] at h2
  apply funext
  intro k
  rw [Finset.filter_eq_empty_iff] at h2
  simp only [Finset.mem_univ, Decidable.not_not, forall_const] at h2
  apply h2
}

lemma ccc_fun_strict_mono {m} I (hs : simplex SC m I) :
    StrictMono (ccc_fun SC I) := by {
  intro i1 i2 h1
  unfold ccc_fun
  simp only [Fin.mk_lt_mk]
  have h3 : 0 ≤ i1 ∧ i1 ≤ i2 := ⟨ (Fin.zero_le i1), (Fin.le_of_lt h1) ⟩
  rw [ccc_add SC I hs 0 i1 i2 h3]
  simp only [lt_add_iff_pos_right, gt_iff_lt]
  apply ccc_pos SC I hs _ _ $ Fin.ne_of_lt h1
}

lemma ccc_fun_is_insert_index I (hs : simplex SC n1 I) :
    ∃ j, ccc_fun SC I = @insert_index SC n1 hn1 j := by {
  apply is_insert_index_of_strict_mono
  apply ccc_fun_strict_mono SC I hs
}



lemma ccc_fun_case_D_iff {m} I (hs : simplex SC m I) :
    case_D SC I ↔ ccc_fun SC I (Fin.last m) = Fin.last SC.n := by {
  have h1 : (ccc_fun SC I (Fin.last m) = Fin.last SC.n) ↔ ∀ k, I 0 k ≠ I (Fin.last m) k  := by {
    unfold ccc_fun coord_change_count
    rw [Fin.mk.inj_iff]
    have h3 : SC.n = Fintype.card (Fin SC.n) := by {exact Eq.symm (Fintype.card_fin SC.n)}
    simp only [ne_eq, Fin.val_last]
    nth_rewrite 7 [h3]
    rw [Finset.card_eq_iff_eq_univ, Finset.eq_univ_iff_forall]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  }
  apply Iff.trans _ h1.symm
  unfold case_D
  apply Iff.intro
  {
    intro h2 k1
    obtain ⟨i2, hi2⟩ := h2 k1 (I 0 k1)
    intro h3
    apply hi2
    apply le_antisymm
    {
      rw [h3]
      apply monotone_1_of_simplex SC I hs _ _ (Fin.le_last i2)
    }
    exact monotone_1_of_simplex SC I hs _ _ (Fin.zero_le i2) k1
  }
  {
    contrapose!
    intro h2
    obtain ⟨k2, ⟨q, hq⟩ ⟩ := h2
    use k2
    rw [hq, hq]
  }
}

lemma last_eq_first_add_one J (hs : simplex SC SC.n J)
    : ∀ k, (J (Fin.last SC.n) k).1 = (J 0 k).1 + 1 := by {
  have h3 : ∀ j3, ccc_fun SC J j3 = j3 := by {
    apply is_id_of_strict_mono
    apply ccc_fun_strict_mono SC J hs
  }
  have h2 := (ccc_fun_case_D_iff SC J hs).mpr (h3 _)
  unfold case_D at h2
  intro k
  apply le_antisymm  (last_of_simplex SC J hs k)
  apply Nat.add_one_le_of_lt
  obtain ⟨j1, hj1⟩ := h2 k (J 0 k)
  have h4 := monotone_1_of_simplex SC J hs _ _ (Fin.le_last j1) k
  apply lt_of_lt_of_le _ h4
  apply lt_of_le_of_ne (monotone_1_of_simplex SC J hs _ _ (Fin.zero_le j1) k) hj1.symm
}

lemma delete_vertex_ccc_fun_match J (hs : simplex SC SC.n J) j1 j2
    ( h1 : ccc_fun SC (@delete_vertex SC n1 hn1 j1 J) = @insert_index SC n1 hn1 j2)
    : (j1 = 0 → j2 = Fin.last SC.n) ∧ (j1 ≠ 0 → j1 = j2) := by {
  let I := @delete_vertex SC n1 hn1 j1 J
  have hsI : simplex SC n1 I := by {
    suffices h2 : is_face SC I J by { exact h2.1}
    rw [@child_simplex_char SC n1 hn1 I J hs]
    use j1
  }
  have scnpos : 0 < SC.n := by omega
  by_cases h4 : j1 = 0
  {
    simp only [h4, forall_const, ne_eq, not_true_eq_false, IsEmpty.forall_iff, and_true]
    have h5 : I 0 = J 1 := by {
      unfold I delete_vertex insert_index
      congr!
      rw [h4]
      simp only [Fin.val_zero, lt_self_iff_false, ↓reduceIte, zero_add]
      simp only [Fin.val_one']
      refine Eq.symm (Nat.mod_eq_of_lt ?_)
      exact Nat.lt_add_of_pos_left scnpos
    }
    symm
    by_contra h6
    obtain ⟨i1, hi1⟩ := @almost_surjective_of_insert_index SC n1 hn1 _ _ h6
    have h8 : (ccc_fun SC I i1).1 = SC.n := by {
      unfold I
      rw [h1, ← hi1]
      simp only [Fin.val_last]
    }
    unfold ccc_fun at h8
    simp only [h5] at h8
    unfold I delete_vertex at h8
    let c2 := coord_change_count SC (J 0) (J 1)
    have c2pos : 0 < c2 := by {
      apply ccc_pos _ _ hs
      simp only [ne_eq, Fin.zero_eq_one_iff, Nat.add_eq_right]
      omega
    }
    let j3 := @insert_index SC n1 hn1 j1 i1
    have h9 : (ccc_fun SC J j3).1 = c2 + SC.n:= by {
      simp only [← h8]
      apply ccc_add SC J hs
      simp only [Fin.zero_le, true_and]
      suffices h9 : j3 ≠ j1 by {
        rw [h4] at h9
        exact Fin.one_le_of_ne_zero h9
      }
      apply insert_index_ne
    }
    have h10 : c2 + SC.n ≤ SC.n := by {
      rw [←h9]
      exact Fin.is_le (ccc_fun SC J j3)
    }
    simp only [add_le_iff_nonpos_left, nonpos_iff_eq_zero] at h10
    omega
  }
  simp only [h4, IsEmpty.forall_iff, ne_eq, not_false_eq_true, forall_const, true_and]
  have h2 : I 0 = J 0 := by {
    unfold I delete_vertex
    congr!
    unfold insert_index
    simpa only [Fin.val_zero, Fin.val_pos_iff, zero_add, Fin.mk_eq_zero,
        ite_eq_left_iff, not_lt,Fin.le_zero_iff, one_ne_zero, imp_false]
  }
  have h3 : ∀ j3, ccc_fun SC J j3 = j3 := by {
    apply is_id_of_strict_mono
    apply ccc_fun_strict_mono SC J hs
  }
  symm
  by_contra h5
  obtain ⟨i1, hi1⟩ := @almost_surjective_of_insert_index SC n1 hn1 _ _ h5
  have h6 : ccc_fun SC I i1 = ccc_fun SC J j2 := by {
    unfold ccc_fun
    simp [h2]
    congr
    rw [hi1]
    rfl
  }
  rw [h1, h3 j2] at h6
  contrapose h6
  apply insert_index_ne
}

lemma case_D_iff_not_end_1 I (hs : simplex SC n1 I) j
    (h1 : ccc_fun SC I = @insert_index SC n1 hn1 j) :
    case_D SC I ↔ j ≠ 0 ∧ j ≠ Fin.last SC.n := by {
  rw [ccc_fun_case_D_iff SC I hs, h1]
  have h2 : j ≠ 0 := by {
    intro h3
    apply @insert_index_ne SC n1 hn1 j 0
    rw [←h1, h3]
    unfold ccc_fun coord_change_count
    simp only [ne_eq, not_true_eq_false, Finset.filter_false, Finset.card_empty, Fin.zero_eta]
  }
  simp only [ne_eq, h2, not_false_eq_true, true_and]
  apply Iff.intro
  {
    intro h3 h4
    apply @insert_index_ne SC n1 hn1 j (Fin.last n1)
    rw [h3,h4]
  }
  {
    intro h3
    have h32 : Fin.last SC.n ≠ j := fun a ↦ h3 (Eq.symm a)
    obtain ⟨i2, hi2⟩  := @almost_surjective_of_insert_index SC n1 hn1 j (Fin.last SC.n) h32
    apply le_antisymm
    exact Fin.le_last (insert_index SC j (Fin.last n1))
    rw [hi2]
    have h4 := @insert_index_strict_mono SC n1 hn1 j
    rw [h4.le_iff_le]
    exact Fin.le_last i2
  }
}

lemma case_D_iff_not_end_2 J (hs : simplex SC SC.n J) j :
    case_D SC (@delete_vertex SC n1 hn1 j J) ↔ j ≠ 0 ∧ j ≠ Fin.last SC.n := by {
  let I := @delete_vertex SC n1 hn1 j J
  have hsI : simplex SC n1 I := by {
    suffices h2 : is_face SC I J by exact h2.1
    rw [@child_simplex_char SC n1 hn1 I J hs]
    use j
  }
  obtain ⟨j2, hj2⟩ := @ccc_fun_is_insert_index SC n1 hn1 I hsI
  have h1 := @delete_vertex_ccc_fun_match SC n1 hn1 J hs j j2 hj2
  by_cases h2 : j = 0
  {
    rw [ccc_fun_case_D_iff SC I hsI]
    simp only [h2, ne_eq, not_true_eq_false, Fin.zero_eq_last_iff, false_and, iff_false]
    rw [←h1.1 h2, hj2]
    apply insert_index_ne
  }
  rw [@case_D_iff_not_end_1 SC n1 hn1 I hsI]
  rw [hj2, ← h1.2 h2]
}

lemma same_delete_index_eq_iff J1 J2 j
    (h1 : @delete_vertex SC n1 hn1 j J1 = @delete_vertex SC n1 hn1 j J2)
    : J1 = J2 ↔ J1 j = J2 j := by {
  apply Iff.intro (fun a ↦ congrFun a j)
  intro h2
  ext j2
  by_cases h3 : j2 = j
  rw [h3,h2]
  obtain ⟨i1, hi1⟩ := @almost_surjective_of_insert_index SC n1 hn1 j j2 h3
  rw [hi1]
  exact congrFun h1 i1
}


lemma case_D_parent_count {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) (h1 : case_D SC I )
    : Finset.card { J : Fin (SC.n + 1) → SC.G | is_face SC I J} = 2 := by {
  obtain ⟨ j1, hj1 ⟩ := @ccc_fun_is_insert_index SC n1 hn1 I hs
  have h2 : j1 ≠ 0 ∧ j1 ≠ Fin.last SC.n := by {
    rw [←case_D_iff_not_end_1 SC I hs j1 hj1]
    exact h1
  }
  have h3 : ∃ (i1: Fin (n1 + 1)), i1.1 + 1 = j1.1 := by {
    obtain ⟨a, ha⟩ := Fin.exists_succ_eq_of_ne_zero h2.1
    rw [← ha]
    simp only [Fin.val_succ, Nat.add_right_cancel_iff]
    use ⟨ a.1, by {rw [hn1]; exact a.2}⟩
  }
  obtain ⟨ i1, hi1⟩ := h3
  have h32 : i1 ≤ i1 + 1 := by {
    refine Fin.le_of_lt ?_
    refine Fin.lt_add_one_iff.mpr ?_
    show i1.1 < n1
    have h3 := Fin.val_lt_last h2.2
    omega
  }
  have h11 := @surround_index SC n1 hn1 j1 i1 hi1 h2.2
  have h12 : @insert_index SC n1 hn1 j1 i1 ≤ j1 ∧ j1 ≤ @insert_index SC n1 hn1 j1 (i1+1) := by {
    rw [Fin.le_def, Fin.le_def, ←h11.2]
    apply And.intro
    rw [←h11.1]
    apply Nat.le_add_right
    apply Nat.le_add_right
  }
  have h3 : coord_change_count SC (I i1) (I (i1+1)) = 2 := by {
    have h3 : (@insert_index SC n1 hn1 j1 i1).1 + 2
        = (@insert_index SC n1 hn1 j1 (i1 +1)).1 := by {
      rw [← h11.2, ←h11.1]
    }
    have h4 : (ccc_fun SC I (i1+1)).1 = (ccc_fun SC I i1).1
        + coord_change_count SC (I i1) (I (i1 + 1)) := by {
      apply ccc_add SC I hs
      simp only [Fin.zero_le, true_and, h32]
    }
    rw [← hj1, h4 ] at h3
    simp only [Nat.add_left_cancel_iff] at h3
    exact h3.symm
  }
  have h4 : ∃ k1, ∃ k2, k1 ≠ k2 ∧ {k | I i1 k ≠ I (i1 +1) k} = {k1, k2} := by {
    unfold coord_change_count at h3
    rw [Finset.card_eq_two] at h3
    convert h3
    simp only [ne_eq]
    rw [←Finset.coe_eq_pair]
    simp only [Finset.coe_filter, Finset.mem_univ, true_and]
  }
  obtain ⟨k1, ⟨k2, h4⟩ ⟩ := h4
  have hk1 : I i1 k1 ≠ I (i1+1) k1 := by {
    have h5 := Set.mem_insert k1 {k2}
    rwa [←h4.2] at h5
  }
  have hk2 : I i1 k2 ≠ I (i1+1) k2 := by {
    have h5 : k2 ∈ ({k1, k2} : Set _) := Set.mem_insert_of_mem k1 rfl
    rwa [←h4.2] at h5
  }
  have h5 k3 : I i1 k3 ≠ I (i1+1) k3 → ∃ J3,
      I = @delete_vertex SC n1 hn1 j1 J3 ∧ is_face SC I J3 ∧ J3 j1 k3 ≠ I i1 k3 := by {
    intro h21
    let ins : SC.G := fun k ↦ if k = k3 then I (i1 + 1) k else I i1 k
    obtain ⟨J3, hJ3⟩ := @insert_vertex SC n1 hn1 I ins j1
    have h6 : ∀ k, I i1 k ≤ ins k ∧ ins k ≤ I (i1+1) k := by {
      intro k
      unfold ins
      have h13 : I i1 k3 ≤ I (i1+1) k3 := monotone_1_of_simplex SC I hs _ _ h32 k3
      by_cases h12 : k = k3
      simp only [h12, ↓reduceIte, le_refl, and_true, ge_iff_le]
      exact monotone_1_of_simplex SC I hs _ _ h32 k3
      simp only [h12, ↓reduceIte, le_refl, true_and, ge_iff_le]
      exact monotone_1_of_simplex SC I hs _ _ h32 k
    }
    have h22 : J3 j1 k3 ≠ I i1 k3 := by {
      rw [hJ3.2]
      unfold ins
      simp only [↓reduceIte, ne_eq]
      exact h21.symm
    }
    have h23 : ∃ k4, k3 ≠ k4 ∧ I i1 k4 ≠ I (i1+1) k4 := by {
      by_cases h24 : k3 = k1
      use k2
      rw [h24]
      apply And.intro h4.1 hk2
      use k1
    }
    have h7 : ins ∉ Set.range I := by {
      intro h9
      obtain ⟨i2,hi2⟩ := h9
      rw [forall_and, ← hi2] at h6
      rw [← monotone_2_of_simplex _ _ hs,← monotone_2_of_simplex _ _ hs] at h6
      have h13 : i2 = i1 ∨ i2 = i1 + 1 := by {
        refine (WCovBy.le_and_le_iff ?_).mp h6
        apply And.intro h32
        intro i3 h33
        simp only [not_lt]
        exact Fin.add_one_le_of_lt h33
      }
      cases' h13 with h13 h13
      apply h22
      rw [hJ3.2, ←hi2, h13]
      obtain ⟨k4, hk4⟩ := h23
      apply hk4.2
      rw [←h13, hi2]
      unfold ins
      simp only [right_eq_ite_iff]
      intro h33
      exact False.elim $ hk4.1 h33.symm
    }
    use J3
    apply And.intro hJ3.1 (And.intro _ h22)
    apply @parent_simplex_case_D SC n1 hn1 I hs J3 _ _ hi1 hJ3.1
    rwa [hJ3.2]
    rwa [hJ3.2]
  }
  obtain ⟨J1, hJ1⟩ := h5 k1 hk1
  obtain ⟨J2, hJ2⟩ := h5 k2 hk2
  have h6 J3 : I = @delete_vertex SC n1 hn1 j1 J3 → is_face SC I J3
    → ∀ k, I i1 k ≤ J3 j1 k ∧ J3 j1 k ≤ I (i1+1) k := by {
    intro h14 h13 k3
    rw [h14]
    apply And.intro
    apply monotone_1_of_simplex SC J3 h13.2.1 _ _ h12.1
    apply monotone_1_of_simplex SC J3 h13.2.1 _ _ h12.2
  }
  have h7 J3 k3 : I = @delete_vertex SC n1 hn1 j1 J3 ∧ is_face SC I J3 ∧ J3 j1 k3 ≠ I i1 k3
      → J3 j1 k3 = I (i1+1) k3 ∧ ∀ k4, k3 ≠ k4 → J3 j1 k4 = I i1 k4 := by {
    intro h9
    have h6 := h6 J3 h9.1 h9.2.1
    have h31 := h3
    rw [h9.1] at h31
    have h21 := ccc_add SC J3 h9.2.1.2.1 _ _ _ h12
    unfold delete_vertex at h31
    rw [h31] at h21
    have h22 c1 c2 : 2 = c1 + c2 → 0 < c2 → c1 ≤ 1 := by omega
    have h23 : coord_change_count SC (I i1) (J3 j1) ≤ 1 := by {
      rw [h9.1]
      apply h22 _ _ h21
      apply ccc_pos SC
      exact h9.2.1.2.1
      symm
      apply insert_index_ne
    }
    apply And.intro
    {
      apply le_antisymm (h6 k3).2
      rw [Fin.le_def]
      have h24 := le_add_one_of_simplex SC I hs (i1+1) i1 k3
      apply le_trans h24
      apply Fin.val_add_one_le_of_lt (lt_of_le_of_ne (h6 k3).1 h9.2.2.symm)
    }
    intro k4 hk4
    contrapose! h23
    refine Finset.one_lt_card_iff.mpr ?_
    use k3, k4
    simp only [ne_eq, Finset.mem_filter, Finset.mem_univ, true_and]
    exact And.intro h9.2.2.symm ( And.intro h23.symm hk4)
  }
  refine Finset.card_eq_two.mpr ?_
  use J1, J2
  apply And.intro
  {
    have h71 := (h7 J1 k1 hJ1).2 k2 h4.1
    intro h9
    apply hJ2.2.2
    rw [←h9, h71]
  }
  apply subset_antisymm
  {
    intro J3
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    intro hJ3
    have h14 := (@child_simplex_char SC n1 hn1 I J3 hJ3.2.1).mp hJ3
    obtain ⟨j2, hj2⟩ := h14
    rw [hj2] at hj1
    have h13 := @delete_vertex_ccc_fun_match SC n1 hn1 J3 hJ3.2.1 j2 j1 hj1
    have h15 := @case_D_iff_not_end_2 SC n1 hn1 J3 hJ3.2.1 j2
    rw [←hj2] at h15
    have h16 : j2 = j1 := h13.2 (h15.mp h1).1
    rw [h16] at hj2
    rw [same_delete_index_eq_iff SC J3 J1 j1, same_delete_index_eq_iff SC J3 J2 j1]
    have h71 := h7 J1 k1 hJ1
    have h72 := h7 J2 k2 hJ2
    have h18 : ∃ k5, J3 j1 k5 ≠ I i1 k5 := by {
      suffices h19 : J3 j1 ≠ I i1 by exact Function.ne_iff.mp h19
      intro h19
      apply @insert_index_ne SC n1 hn1 j1 i1
      apply hJ3.2.1.1
      rw [h19, hj2]
      rfl
    }
    obtain ⟨k5, hk5⟩ := h18
    have h73 := h7 J3 k5 ⟨hj2, ⟨ hJ3, hk5⟩ ⟩
    clear h15 h13
    have h19 : k5 = k1 ∨ k5 = k2 := by {
      have h21 : I i1 k5 ≠ I (i1+1) k5 := by {
        rw [←h73.1]
        exact hk5.symm
      }
      exact h4.2.subset h21
    }
    have h20 (J4 : _ → SC.G) : (J4 j1 k5 = I (i1+1) k5 ∧ ∀ k4, k5 ≠ k4 → J4 j1 k4 = I i1 k4)
        → J3 j1 = J4 j1:= by {
      intro h21
      apply funext
      intro k6
      by_cases h22 : k5 = k6
      rw [←h22,h21.1,h73.1]
      rw [h21.2 k6 h22, h73.2 k6 h22]
    }
    cases h19
    left
    rename_i h21
    apply h20
    rwa [h21]
    right
    rename_i h21
    apply h20
    rwa [h21]
    rw [←hJ2.1, ←hj2]
    any_goals exact hn1
    rw [←hJ1.1, ←hj2]
  }
  {
    refine Finset.insert_subset ?_ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hJ1.2.1
    simp only [Finset.singleton_subset_iff, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hJ2.2.1
  }
}


lemma unique_const_ABC {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) k1 q1
    (h1 : ∀ i, I i k1 = q1): ∀ k2, k1 ≠ k2 → I 0 k2 ≠ I (Fin.last n1) k2 := by {
  intro k2 h3 h2
  let s : Finset (Fin SC.n) := {i | I 0 i ≠ I (Fin.last n1) i}
  have h4 : n1 ≤ s.card := by {
    obtain ⟨j, hj⟩ := @ccc_fun_is_insert_index SC n1 hn1 I hs
    show n1 ≤ (ccc_fun SC I (Fin.last n1)).1
    rw [hj]
    unfold insert_index
    simp only [Fin.val_last]
    by_cases h11 : n1 < j.1
    simp only [h11, ↓reduceIte, le_refl]
    simp only [h11, ↓reduceIte, le_add_iff_nonneg_right, zero_le]
  }
  have h6 : 2 ≤ sᶜ.card := by {
    show 1 < sᶜ.card
    rw [Finset.one_lt_card]
    use k2
    unfold s
    simp only [ne_eq, Finset.compl_filter, Decidable.not_not, Finset.mem_filter,
        Finset.mem_univ,h2, and_self, true_and]
    use k1
    apply And.intro _ h3.symm
    rw [h1,h1]
  }
  have h7 := add_le_add h4 h6
  simp only [Finset.card_add_card_compl, Fintype.card_fin] at h7
  rw [←hn1,add_le_add_iff_left] at h7
  simp only [Nat.not_ofNat_le_one] at h7
}


lemma case_AC_ex_unique I (hs : simplex SC n1 I) k1 q
    (hABC : ∀ i, I i k1 = q) (hAC : q ≠ Fin.last SC.p)
    : ∃! J, I = @delete_vertex SC n1 hn1 (Fin.last SC.n) J ∧ is_face SC I J := by {
  have h1 k2 : I 0 k2 ≠ Fin.last SC.p := by {
    intro h11
    have h12 : k1 ≠ k2 := by {
      intro h13
      apply hAC
      rw [←hABC 0,h13,h11]
    }
    apply @unique_const_ABC SC n1 hn1 I hs k1 q hABC k2 h12
    apply le_antisymm
    apply monotone_1_of_simplex SC I hs
    exact Fin.zero_le (Fin.last n1)
    rw [h11]
    exact Fin.le_last (I (Fin.last n1) k2)
  }
  let ins2 : SC.G := fun k ↦ (I 0 k) + 1
  have h2 k : (ins2 k).1 = (I 0 k).1 + 1 := by {
    apply Fin.val_add_one_of_lt
    rw [Fin.lt_last_iff_ne_last]
    exact h1 k
  }
  obtain ⟨J1, hJ1⟩ := @insert_vertex SC n1 hn1 I ins2 (Fin.last SC.n)
  have h3 : J1 (Fin.last SC.n) ≠ I (Fin.last n1) := by {
    intro h12
    have h11 : I 0 k1 = I 0 k1 + 1 := by {
      show I 0 k1 = ins2 k1
      rw [←hJ1.2, h12,hABC,hABC]
    }
    simp only [left_eq_add, Fin.one_eq_zero_iff, Nat.add_eq_right] at h11
    apply @p_ne_zero_of_cube SC n1 hn1
    simp only [Fin.last_eq_zero_iff, h11]
  }
  have h4 : is_face SC I J1 := by {
    apply parent_simplex_case_AC SC I hs J1 (Fin.last SC.n) rfl hJ1.1 h3
    intro k2
    rw [hJ1.2]
    apply And.intro
    {
      rw [Fin.le_def, h2 k2]
      apply le_add_one_of_simplex SC I hs
    }
    rw [h2 k2]
  }
  use J1
  simp only
  apply And.intro (And.intro hJ1.1 h4)
  intro J2 hJ2
  rw [@same_delete_index_eq_iff SC n1 hn1 _ _ _ (hJ2.1.symm.trans hJ1.1)]
  rw [hJ1.2]
  apply funext
  intro k1
  ext
  have h5 := last_eq_first_add_one SC J2 hJ2.2.2.1 k1
  rw [h5, h2 k1]
  suffices h6 : I 0 = J2 0 by {rw [h6]}
  rw [hJ2.1]
  unfold delete_vertex insert_index
  congr!
  simp only [Fin.val_zero, Fin.val_last, zero_add, ite_eq_left_iff,
    not_lt, nonpos_iff_eq_zero,one_ne_zero, imp_false]
  rw [←hn1]
  omega
}

lemma case_B_not_last I (h1 : case_B SC I) J
    (h2 : I = @delete_vertex SC n1 hn1 (Fin.last SC.n) J ∧ is_face SC I J) : False := by {
  have h3 := last_eq_first_add_one SC J h2.2.2.1
  obtain ⟨k1, hk1⟩ := h1
  have h4 : I 0 = J 0 := by {
    rw [h2.1]
    unfold delete_vertex insert_index
    congr!
    simp only [Fin.val_zero, Fin.val_last, zero_add, ite_eq_left_iff,
        not_lt, nonpos_iff_eq_zero,one_ne_zero, imp_false]
    rw [←hn1]
    omega
  }
  have h5 := (J (Fin.last SC.n) k1).is_le
  rw [h3 k1,←h4,hk1 0] at h5
  contrapose! h5
  exact lt_add_one SC.p
}


lemma case_BC_ex_unique I (hs : simplex SC n1 I) k1 q
    (hABC : ∀ i, I i k1 = q) (hBC : q ≠ 0)
    : ∃! J, I = @delete_vertex SC n1 hn1 0 J ∧ is_face SC I J := by {
  have h1 k2 : I (Fin.last n1) k2 ≠ 0 := by {
    intro h11
    have h12 : k1 ≠ k2 := by {
      intro h13
      apply hBC
      rw [←hABC (Fin.last n1),h13,h11]
    }
    apply @unique_const_ABC SC n1 hn1 I hs k1 q hABC k2 h12
    apply le_antisymm
    apply monotone_1_of_simplex SC I hs
    exact Fin.zero_le (Fin.last n1)
    rw [h11]
    exact Fin.zero_le (I 0 k2)
  }
  let ins2 : SC.G := fun k ↦ (I (Fin.last n1) k) - 1
  have h22 k := Fin.val_sub_one_of_ne_zero (h1 k)
  have h21 k : (ins2 k).1 + 1 = (I (Fin.last n1) k).1  := by {
    rw [h22]
    apply Nat.sub_one_add_one ( Fin.val_ne_zero_iff.mpr (h1 k))
  }
  obtain ⟨J1, hJ1⟩ := @insert_vertex SC n1 hn1 I ins2 0
  have h3 : J1 0 ≠ I 0 := by {
    intro h12
    have h11 : (ins2 k1).1 + 1 = ins2 k1 := by {
      rw [h21 k1, hABC, ←hJ1.2,h12,hABC]
    }
    simp only [Nat.add_eq_left, one_ne_zero] at h11
  }
  have h4 : is_face SC I J1 := by {
    apply parent_simplex_case_BC SC I hs J1 hJ1.1 h3
    intro k2
    rw [hJ1.2]
    apply And.intro
    rw [Fin.le_def, ←add_le_add_iff_right 1, h21 k2]
    exact le_add_one_of_simplex SC I hs (Fin.last n1) 0 k2
    rw [h21 k2]
  }
  use J1
  simp only
  apply And.intro (And.intro hJ1.1 h4)
  intro J2 hJ2
  rw [@same_delete_index_eq_iff SC n1 hn1 _ _ _ (hJ2.1.symm.trans hJ1.1), hJ1.2]
  apply funext
  intro k1
  ext
  have h5 := last_eq_first_add_one SC J2 hJ2.2.2.1 k1
  have h6 : I (Fin.last n1) = J2 (Fin.last SC.n) := by {
    rw [hJ2.1]
    unfold delete_vertex insert_index
    simp only [Fin.val_last, Fin.val_zero, not_lt_zero, ↓reduceIte]
    congr!
  }
  rw [←h6, ←h21 k1] at h5
  omega
}

lemma zero_ne_last {hn1 : n1 + 1 = SC.n} : 0 ≠ Fin.last SC.n := by {
  simp only [ne_eq, Fin.zero_eq_last_iff]
  rw [←hn1]
  omega
}

lemma case_A_not_zero I (h1 : case_A SC I) J
    (h2 : I = @delete_vertex SC n1 hn1 0 J ∧ is_face SC I J) : False := by {
  have h3 := last_eq_first_add_one SC J h2.2.2.1
  obtain ⟨k1, hk1⟩ := h1
  have h4 : I (Fin.last n1) = J (Fin.last SC.n) := by {
    rw [h2.1]
    unfold delete_vertex insert_index
    simp only [Fin.val_last, Fin.val_zero, not_lt_zero, ↓reduceIte]
    congr!
  }
  apply Nat.zero_ne_add_one (J 0 k1).1
  rw [←h3 k1,← h4,hk1]
  rfl
}



lemma case_ABC_count_disj {hn1 : n1 + 1 = SC.n} I k1 q
    (hABC : ∀ i, I i k1 = q) : Finset.card { J | is_face SC I J}
    = Finset.card {J | I = @delete_vertex SC n1 hn1 0 J ∧ is_face SC I J}
    + Finset.card {J | I = @delete_vertex SC n1 hn1 (Fin.last SC.n) J ∧ is_face SC I J} := by {
  have hnd : ¬ case_D SC I := by {
    contrapose! hABC
    exact hABC k1 q
  }
  rw [←Finset.card_union_of_disjoint]
  congr
  ext J
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
  apply Iff.intro
  {
    intro h1
    simp only [h1, and_true]
    rw [child_simplex_char] at h1
    obtain ⟨j1, hj1⟩ := h1
    have h2 := @case_D_iff_not_end_2 SC n1 hn1 J h1.2.1 j1
    rw [hj1,h2] at hnd
    have h3 := Decidable.or_iff_not_not_and_not.mpr hnd
    cases' h3 with h3 h3
    rw [hj1,h3]
    exact Or.inl rfl
    rw [hj1,h3]
    exact Or.inr rfl
    · exact hn1
    · exact h1.2.1
  }
  {
    intro h1
    rw [←or_and_right] at h1
    exact h1.2
  }
  apply Finset.disjoint_filter.mpr
  intro J h1 h2 h3
  apply @zero_ne_last SC n1 hn1
  apply @delete_vertex_inj SC n1 hn1 J h2.2.2.1
  rw [←h2.1,←h3.1]
}


lemma case_C_parent_count {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) (h1 : case_C SC I )
    : Finset.card { J : Fin (SC.n + 1) → SC.G | is_face SC I J} = 2 := by {
  obtain ⟨k1,q, h1⟩  := h1
  have h2 := @case_AC_ex_unique SC n1 hn1 I hs k1 q h1.2 h1.1.2
  have h3 := @case_BC_ex_unique SC n1 hn1 I hs k1 q h1.2 h1.1.1
  rw [Fintype.existsUnique_iff_card_one] at h2 h3
  rw [case_ABC_count_disj SC I k1 q h1.2,h2,h3]
  exact hn1
}

lemma case_B_parent_count {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) (h2 : case_B SC I )
    : Finset.card { J : Fin (SC.n + 1) → SC.G | is_face SC I J} = 1 := by {
  obtain ⟨k1, h1⟩  := id h2
  have h4 : Fin.last SC.p ≠ 0 := @p_ne_zero_of_cube SC n1 hn1
  have h3 := @case_BC_ex_unique SC n1 hn1 I hs k1 _ h1 h4
  rw [Fintype.existsUnique_iff_card_one] at h3
  rw [case_ABC_count_disj SC I k1 (Fin.last SC.p) h1, h3]
  simp only [Nat.add_eq_left]
  apply Finset.card_filter_eq_zero_iff.mpr
  intro J h5
  apply case_B_not_last SC I h2
  exact hn1
}

lemma case_A_parent_count {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) (h2 : case_A SC I )
    : Finset.card { J : Fin (SC.n + 1) → SC.G | is_face SC I J} = 1 := by {
  obtain ⟨k1, h1⟩  := id h2
  have h4 : Fin.last SC.p ≠ 0 := @p_ne_zero_of_cube SC n1 hn1
  have h3 := @case_AC_ex_unique SC n1 hn1 I hs k1 _ h1 h4.symm
  rw [Fintype.existsUnique_iff_card_one] at h3
  rw [case_ABC_count_disj SC I k1 0 h1, h3]
  simp only [Nat.add_eq_right]
  apply Finset.card_filter_eq_zero_iff.mpr
  intro J h5
  apply case_A_not_zero SC I h2
  exact hn1
}

end cases_ABCD

-- used in other file
lemma boundary_is_A_or_B {hn1 : n1 + 1 = SC.n} I (hbf : @is_boundary_face SC n1 I)
    : case_A SC I ∨ case_B SC I := by {
  have hs : simplex SC n1 I := by {
    obtain ⟨J,hJ⟩ := hbf
    exact hJ.1.1
  }
  unfold is_boundary_face at hbf
  rw [Fintype.existsUnique_iff_card_one] at hbf
  have h1 := one_of_ABCD SC I
  rw [←or_assoc] at h1
  cases' h1 with h1 h1
  assumption
  cases' h1 with h1 h1
  rw [@case_C_parent_count SC n1 hn1 I hs h1] at hbf
  simp only [OfNat.ofNat_ne_one] at hbf
  rw [@case_D_parent_count SC n1 hn1 I hs h1] at hbf
  simp only [OfNat.ofNat_ne_one] at hbf
}

-- used in other file
lemma case_B_boundary {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I)
    (h1 : case_B SC I) : is_boundary_face SC I :=
  (Fintype.existsUnique_iff_card_one _).mpr (@case_B_parent_count SC n1 hn1 I hs h1)


-- used in other file
lemma parent_count {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) :
    Finset.card { J : Fin (SC.n + 1) → SC.G | is_face SC I J} ∈ {c | c = 1 ∨ c = 2} := by {
  simp only [Set.mem_setOf_eq]
  have h1 := one_of_ABCD SC I
  rw [←or_assoc] at h1
  cases' h1 with h1 h1
  left
  cases' h1 with h2 h2
  exact @case_A_parent_count SC n1 hn1 I hs h2
  exact @case_B_parent_count SC n1 hn1 I hs h2
  right
  cases' h1 with h2 h2
  exact @case_C_parent_count SC n1 hn1 I hs h2
  exact @case_D_parent_count SC n1 hn1 I hs h2
}
end

section
-- module Solutions.OAIQ533NLS.cubical_sperner
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open OAI


open Classical



section completeness

lemma complete_simplex_iff {SC} m I(hs : simplex SC m I) :
    complete_simplex SC m I ↔ ∀ c, c ≤ m → ∃ i, SC.RL (I i) = c := by {
  apply Iff.intro
  {
    intro h1 c hc
    rwa [← Set.mem_range, h1.2, Set.mem_setOf_eq]
  }
  {
    intro c1
    apply And.intro hs
    refine Set.toFinset_inj.mp ?_
    refine (Finset.eq_iff_card_ge_of_superset ?_).mp ?_
    {
      simp only [Set.toFinset_range, Set.toFinset_subset, Finset.coe_image, Finset.coe_univ,
        Set.image_univ]
      intro c hc
      simp only [Set.mem_range, c1 c hc]
    }
    let f1 := fun (j : ℕ ) ↦ SC.RL (I (Fin.ofNat _ j))
    apply Finset.card_le_card_of_surjOn f1
    intro j h1
    simp only [Set.toFinset_range, Finset.coe_image, Finset.coe_univ, Set.image_univ,
      Set.mem_range] at h1
    obtain ⟨ i, hi⟩ := h1
    use i
    simp only [Set.coe_toFinset, Set.mem_setOf_eq]
    apply And.intro (Fin.is_le i)
    unfold f1
    rw [← hi]
    simp only [Fin.ofNat_eq_cast, Fin.cast_val_eq_self]
  }
}


lemma rl_inj_of_complete {SC} m I (hcs : complete_simplex SC m I):
    ∀ i1 i2, SC.RL (I i1) = SC.RL (I i2) → i1 = i2 := by {
  let f1 : Fin (m+1) → Fin (m+1) := fun j ↦ Fin.ofNat _ (SC.RL (I j))
  suffices h1 : Function.Injective f1 by {
    intro i1 i2 h2
    apply h1
    unfold f1
    rw [h2]
  }
  have h2 := hcs.2
  apply Function.Surjective.injective_of_finite
  rfl
  rw [complete_simplex_iff _ _ hcs.1] at hcs
  intro c
  obtain ⟨a, ha⟩ := hcs c (Fin.is_le c)
  use a
  unfold f1
  rw [ha]
  exact Fin.cast_val_eq_self c
}


lemma char_complete_face {SC n1 hn1} I J (hs : simplex SC SC.n J) :
    complete_simplex SC n1 I ∧ is_face SC I J
    ↔ ∃ i, I = @delete_vertex SC n1 hn1 i J
    ∧ ∀ (c:ℕ ), c ≤ n1 → ∃ i2, i2 ≠ i ∧ SC.RL (J i2) = c := by {
  apply Iff.intro
  {
    rw [child_simplex_char]
    intro h1
    obtain ⟨i, hi1 ⟩ := h1.2
    use i
    apply And.intro hi1
    intro c hc
    have h2 := (complete_simplex_iff n1 I h1.1.1).mp h1.1 c hc
    obtain ⟨j, hj⟩ := h2
    rw [← hj, hi1]
    unfold delete_vertex
    use @insert_index SC n1 hn1 i j
    apply And.intro _ rfl
    apply insert_index_ne
    exact hn1
    exact hs
  }
  {
    intro h1
    obtain ⟨i, hi1 ⟩ := h1
    have hface : is_face SC I J := by {
      rw [child_simplex_char]
      use i
      exact hi1.1
      exact hs
    }
    apply And.intro _ hface
    rw [complete_simplex_iff n1 I hface.1]
    intro c hc
    obtain ⟨i2, hi2⟩ := hi1.2 c hc
    have h3 := @almost_surjective_of_insert_index SC n1 hn1 i i2 hi2.1
    obtain ⟨j, hj⟩ := h3
    use j
    rw [hi1.1, ← hi2.2, hj]
    rfl
  }
}


lemma complete_child_uniq {SC n1} {hn1 : n1 + 1 = SC.n} J (hcs : complete_simplex SC SC.n J) :
    ∃! (I : Fin (n1+1) → SC.G), complete_simplex SC n1 I ∧ is_face SC I J := by {
  have h4 : ∃ i, SC.RL (J i) = SC.n := by {
    rw [← Set.mem_range, hcs.2]
    simp only [Set.mem_setOf_eq, le_refl]
  }
  obtain ⟨ i, hi⟩ := h4
  let I := @delete_vertex SC n1 hn1 i J
  have hs2 : simplex SC n1 I := by {
    apply delete_vertex_simplex
    exact hcs.1
  }
  use I
  have h1 : complete_simplex SC n1 I ∧ is_face SC I J := by
  {
    rw [@char_complete_face SC n1 hn1 _ _ hcs.1]
    use i
    apply And.intro rfl
    rw [complete_simplex_iff] at hcs
    {
      intro c hc
      have h3 : c ≤ SC.n := by omega
      obtain ⟨i2, hi2 ⟩ := hcs c h3
      use i2
      apply And.intro _ hi2
      intro h4
      rw [h4, hi, ← hn1] at hi2
      rw [← hi2] at hc
      revert hc
      simp only [add_le_iff_nonpos_right, nonpos_iff_eq_zero, one_ne_zero, imp_self]
    }
    {
      exact hcs.1
    }
  }
  simp only
  apply And.intro h1
  intro I2 h2
  rw [@char_complete_face SC n1 hn1 _ _ hcs.1] at h2
  obtain ⟨ i2, hi2 ⟩ := h2
  have h2 : SC.RL (J i2) = SC.n := by {
    let c2 := SC.RL (J i2)
    suffices h3 : ¬ (c2 ≤ n1) by {
      apply le_antisymm (SC.rl_proper (J i2)).1
      omega
    }
    intro h2
    obtain ⟨i3, hi3⟩ := hi2.2 c2 h2
    apply hi3.1
    apply rl_inj_of_complete SC.n J hcs
    exact hi3.2
  }
  suffices h3 : i2 = i by {
    rw [hi2.1, h3]
  }
  apply rl_inj_of_complete SC.n J hcs
  rw [h2]
  exact (Eq.symm hi)
}


lemma incomplete_childs {SC n1} {hn1 : n1 + 1 = SC.n} J (hs : simplex SC SC.n J)
    (hnc : ¬ complete_simplex SC SC.n J):
    Even (Finset.card { I : Fin (n1 + 1) → SC.G | complete_simplex SC n1 I ∧ is_face SC I J}) := by {
  let S : Finset _:= { I : Fin (n1 + 1) → SC.G | complete_simplex SC n1 I ∧ is_face SC I J}
  let c := S.card
  suffices h1 : c > 0 → c = 2 by {
    suffices h2 : Even c by {exact h2}
    by_cases h3 : c > 0
    rw [h1 h3]
    exact even_two
    use 0
    omega
  }
  intro cpos
  have h1 : Finset.Nonempty S := by {
    apply Finset.card_ne_zero.mp
    omega
  }
  obtain ⟨I1, h1 ⟩ := h1
  have hI1S := h1
  unfold S at h1
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1
  obtain ⟨i1, hi1 ⟩ := (@char_complete_face SC n1 hn1 I1 J hs).mp h1
  apply Finset.card_eq_two.mpr
  have h2 : SC.RL (J i1) ≤ n1 := by {
    by_contra h3
    apply hnc
    rw [complete_simplex_iff _ _ hs]
    intro c hc
    by_cases h4 : c ≤ n1
    {
      obtain ⟨i2, hi2 ⟩ := hi1.2 c h4
      use i2
      exact hi2.2
    }
    {
      use i1
      have h6 : c = SC.n := le_antisymm hc (le_of_eq_of_le hn1.symm (not_le.mp h4))
      rw [h6]
      apply le_antisymm (SC.rl_proper (J i1)).1
      exact le_of_eq_of_le hn1.symm (not_le.mp h3)
    }
  }
  obtain ⟨i2, hi2⟩ := hi1.2 (SC.RL (J i1)) h2
  let I2 := @delete_vertex SC n1 hn1 i2 J
  have hI2S : I2 ∈ S := by {
    unfold S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [@char_complete_face SC n1 hn1 I2 J hs]
    use i2
    apply And.intro rfl
    intro c hc
    obtain ⟨i3, hi3⟩ := hi1.2 c hc
    by_cases h4 : i3 = i2
    {
      use i1
      rw [← hi3.2,h4, hi2.2]
      exact And.intro hi2.1.symm rfl
    }
    {
      use i3
      exact And.imp_left (fun a ↦ h4) hi3
    }
  }
  use I1, I2
  apply And.intro
  {
    intro h3
    apply hi2.1
    apply @delete_vertex_inj SC n1 hn1 J hs
    rw [← hi1.1, h3]
  }
  ext I3
  simp only [Finset.mem_insert, Finset.mem_singleton]
  apply Iff.intro
  {
    intro h3
    unfold S at h3
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h3
    have h31 := h3
    rw [@char_complete_face SC n1 hn1 I3 J hs] at h3
    obtain ⟨ i3, hi3 ⟩ := h3
    by_contra h4
    simp only [not_or] at h4
    rw [hi1.1] at h4
    have h7 : ∀ i4, ¬ (I3 = @delete_vertex SC n1 hn1 i4 J) → i4 ≠ i3 := by {
      intro i4 h8 h9
      apply h8
      rw [hi3.1, h9]
    }
    have h5 := @almost_surjective_of_insert_index SC n1 hn1 i3
    obtain ⟨ k1, hk1 ⟩ := h5 i1 (h7 i1 h4.1)
    obtain ⟨ k2, hk2 ⟩ := h5 i2 (h7 i2 h4.2)
    apply hi2.1
    suffices h7 : k1 = k2 by {
      rw [hk1, hk2, h7]
    }
    apply rl_inj_of_complete n1 I3 h31.1
    rw [hi3.1]
    unfold delete_vertex
    rw [← hk1, ← hk2]
    exact hi2.2.symm
  }
  {
    intro h5
    cases h5
    rename_i h9
    rwa [h9]
    rename_i h9
    rwa [h9]
  }
}


lemma complete_boundary_face_last {SC n1} {hn1 : n1 + 1 = SC.n} (I : Fin (n1 + 1) → SC.G)
    (hcbf : complete_boundary_face SC I) :
    ∀ i, ∀ j, j.1 + 1 = SC.n →  (I i j).1 = SC.p := by {
  intro i j hj
  revert i
  have h3 := @boundary_is_A_or_B SC n1 hn1 I hcbf.1
  have h1 : j.1 = n1 := by omega
  have h4 : ∀ n2, n2 ≤ n1 → ∃ i, SC.RL (I i) = n2 := by {
    intro n2 hn2
    rw [← Set.mem_range, hcbf.2.2]
    simp only [Set.mem_setOf_eq, hn2]
  }
  have h6 (j2 : Fin SC.n) : j2.1 ≤ n1 := by omega
  cases h3
  {
    rename_i h1
    obtain ⟨ j2, hj2⟩ := h1
    exfalso
    obtain ⟨i, hi⟩ := h4 j2.1 (h6 j2)
    have h5 := ((SC.rl_proper (I i)).2 j2).1 (hj2 i)
    exact h5 hi
  }
  {
    rename_i h1
    obtain ⟨ j2, hj2⟩ := h1
    have hj3 i : (I i j2).1 = SC.p := by {
      rw [hj2 i]
      exact Fin.val_last SC.p
    }
    suffices h3 : j = j2 by {
      intro i
      rw [h3, hj3 i]
    }
    have h3 := SC.rl_proper
    obtain ⟨i, hi⟩ := h4 n1 (Nat.le_refl n1)
    have h5 := ((SC.rl_proper (I i)).2 j2).2 (hj3 i)
    rw [hi] at h5
    ext
    rw [h1]
    exact Nat.le_antisymm h5 (h6 j2)
  }
}

end completeness



section handshake

variable {A B : Type*}
variable [Fintype A] [Fintype B]

lemma handshake_3 (r : A → B → Prop) (c : A → Prop)
    (h1 : ∀ a, c a ↔ Odd (Finset.card {b | r a b}))
    : Odd (Finset.card {a | c a}) ↔ Odd (∑ a, Finset.card {b | r a b}) := by {
  rw [Finset.odd_sum_iff_odd_card_odd]
  rw [iff_eq_eq]
  congr
  ext a
  exact h1 a
}

lemma handshake_2 (r : A → B → Prop)
    (c : A → Prop) (d : B → Prop)
    (h1 : ∀ a, c a ↔ Odd (Finset.card {b | r a b}))
    (h2 : ∀ b, d b ↔ Odd (Finset.card {a | r a b})) :
    Odd (Finset.card {a | c a}) → Odd (Finset.card {b | d b}) := by {
  intro h3
  have h5 : ∑ a, Finset.card {b | r a b} = ∑ b, Finset.card {a | r a b} := by {
    apply Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
  }
  let r2 b a := r a b
  rw [handshake_3 r2 d h2, ←h5]
  rwa [←handshake_3 r c h1]
}

lemma handshake_1 (r : A → B → Prop)
    (c1 c2 c3: A → Prop) (d1 d2: B → Prop)
    (h1 : ∀ b, d1 b → ∃! a, c2 a ∧ r a b)
    (h2 : ∀ b, d2 b → ¬ d1 b → Even (Finset.card { a | c2 a ∧ r a b}))
    (h3 : ∀ a, c3 a → Finset.card { b | r a b} ∈ {c | c = 1 ∨ c = 2})
    (h5 : ∀ a, c1 a ↔ (∃! b, r a b) ∧ c2 a)
    (h6 : ∀ a, c2 a → c3 a) (h7 : ∀ b, ∀ a, r a b → d2 b)
    : Odd (Finset.card {a : A | c1 a}) → Odd (Finset.card {b : B | d1 b}) := by {
  let r2 a b := c2 a ∧ r a b
  apply handshake_2 r2
  {
    intro a
    rw [h5]
    by_cases p1 : c2 a
    unfold r2
    simp only [p1, and_true, true_and]
    rw [Fintype.existsUnique_iff_card_one]
    apply Iff.intro
    {
      intro p2
      use 0
      rwa [mul_zero, zero_add]
    }
    {
      intro p2
      have p3 := h3 a (h6 a p1)
      simp only [Set.mem_setOf_eq] at p3
      cases p3
      rename_i p4
      exact p4
      rename_i p4
      rw [p4] at p2
      exfalso
      revert p2
      simp only [imp_false, Nat.not_odd_iff_even, even_two]
    }
    {
      unfold r2
      simp only [p1, and_false, false_and, Finset.filter_false, Finset.card_empty, Nat.not_odd_zero]
    }
  }
  {
    intro b
    by_cases p1 : d1 b
    {
      simp only [p1, true_iff]
      use 0
      rw [mul_zero, zero_add]
      rw [← Fintype.existsUnique_iff_card_one]
      exact h1 b p1
    }
    {
      simp only [p1, false_iff]
      intro p2
      have p5 : Finset.Nonempty {a | r2 a b} := by {
        have p3 : Odd (Finset.card { a | r2 a b}) := by {
          convert p2
        }
        apply Finset.card_ne_zero.mp
        intro p4
        revert p3
        rw [p4]
        simp only [Nat.not_odd_zero, imp_self]
      }
      have p3 : d2 b := by {
        obtain ⟨a, p6⟩ := p5
        apply h7 b a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at p6
        exact p6.2
      }
      revert p2
      have p4 := h2 b p3 p1
      simp only [imp_false, Nat.not_odd_iff_even]
      convert p4
    }
  }
}

end handshake



lemma odd_of_boundary_faces SC {n1} {hn1 : n1 + 1 = SC.n}:
    Odd (Finset.card { I : Fin (n1 + 1) → SC.G | complete_boundary_face SC I})
    → Odd (Finset.card { I | complete_simplex SC SC.n I}) := by {
  apply handshake_1 (is_face SC)
  apply @complete_child_uniq SC n1 hn1
  apply @incomplete_childs SC n1 hn1
  apply @parent_count SC n1 hn1
  {
    intro I
    rfl
  }
  exact fun _ h1 ↦ h1.1
  exact fun _ _ h1 ↦ h1.2.1
}


section induction_step

variable (SC : SpernerCube)
variable {n1 : ℕ}


lemma child_map_inj {hn1 : n1 + 1 = SC.n }: Function.Injective (@child_map SC n1) := by {
  intro v1 v2 h1
  ext i
  have h0 : NeZero SC.n := by {
    rw [← hn1]
    exact instNeZeroNatHAdd_1
  }
  rw [← child_map_applied SC v1]
  rw [← child_map_applied SC v2]
  rwa [h1]
  exact hn1
}

lemma child_map_surj_on {hn1 : n1 + 1 = SC.n} w
    (h1 : ∀ j, j.1 + 1 = SC.n → w j = SC.p)
    : ∃ v, @child_map SC n1 v = w := by {
  have h0 : NeZero SC.n := by {
    rw [← hn1]
    exact instNeZeroNatHAdd_1
  }
  let v2 : Fin n1 → Fin (SC.p +1) := fun i ↦ w (Fin.ofNat _ i.1)
  use v2
  apply funext
  intro i
  unfold child_map
  cases n1
  {
    simp only
    have h2 := h1 0
    simp only [Fin.val_zero, zero_add] at h2 hn1
    have h3 : i = 0 := by {
      have h4 := i.2
      simp only [← hn1] at h4
      ext
      simp only [Fin.val_zero]
      exact Nat.lt_one_iff.mp h4
    }
    rw [h3]
    exact Fin.eq_of_val_eq (id (Eq.symm (h2 hn1)))
  }
  {
    rename_i n2
    have h2 := h1 i
    by_cases h3 : i.1 +1 = SC.n
    {
      simp only [h3, ↓reduceIte]
      exact Eq.symm (Fin.eq_of_val_eq (h1 i h3))
    }
    simp only [h3, ↓reduceIte, Nat.succ_eq_add_one]
    unfold v2
    congr
    simp only [Fin.ofNat_eq_cast]
    rw [Fin.val_cast_of_lt]
    exact Fin.cast_val_eq_self i
    have h4 := i.2
    simp only [← hn1] at h3 h4
    omega
  }
}


end induction_step


lemma induction_start (SC : SpernerCube) (h0 : 0 = SC.n)
    : Odd (Finset.card { I | complete_simplex SC SC.n I}) := by {
  use 0
  simp only [mul_zero, zero_add]
  rw [←Fintype.existsUnique_iff_card_one]
  let b : SC.G := fun _ ↦ 0
  let a : Fin (SC.n + 1) → SC.G := fun _ ↦ b
  use a
  simp only
  have h1 (x : Fin (SC.n+1)) : x = 0 := by {
    ext
    simp only [Fin.val_zero]
    rw [← Nat.lt_one_iff]
    apply Fin.val_lt_of_le x
    rw [←h0]
  }
  have hf (j : Fin SC.n) : False := by {
    apply Fin.elim0
    rwa [h0]
  }
  apply And.intro
  apply And.intro
  apply And.intro
  {
    intro x1 x2 _
    rw [h1 x1, h1 x2]
  }
  {
    intro i hi j
    exact False.elim ( hf j )
  }
  {
    ext i
    simp only [← h0]
    simp only [Set.mem_range, nonpos_iff_eq_zero, Set.setOf_eq_eq_singleton, Set.mem_singleton_iff]
    have h3 : ∀ c, SC.RL (a c) = 0 := by {
      intro c
      have h2 := (SC.rl_proper (a c)).1
      simp only [← h0] at h2
      omega
    }
    apply Iff.intro
    {
      intro h2
      cases h2
      rename_i c hc
      rw [h3 c] at hc
      exact (Eq.symm hc)
    }
    {
      intro hi0
      use 0
      rw [hi0]
      exact h3 0
    }
  }
  {
    intro a2 h2
    ext i
    apply funext
    intro j
    exact False.elim ( hf j )
  }
}

set_option backward.isDefEq.respectTransparency false in
theorem strong_cubical_sperner (k: ℕ ) : ∀ (SC : SpernerCube), k = SC.n →
    Odd (Finset.card { I | complete_simplex SC SC.n I}) := by {
  induction' k with k hind
  {
    intro SC hk
    exact induction_start SC hk
  }
  {
    intro SC1 hk1
    apply @odd_of_boundary_faces SC1 k hk1
    let SC2 := @child_cube SC1 k hk1
    have hnz : NeZero SC1.n := by {
      rw [← hk1]
      exact instNeZeroNatHAdd_1
    }
    have h2 := hind SC2 rfl
    apply Eq.mpr _ h2
    apply congrArg
    let f1 : SC2.G → SC1.G := child_map SC1
    let f2 : (Fin (k+1)→ SC2.G) → (Fin (k+1)→ SC1.G) := fun a ↦ fun b ↦ f1 (a b)
    have hf1inj : Function.Injective f1 := by {
      apply child_map_inj SC1
      rw [← hk1]
      rfl
    }
    symm
    have hcomp I : complete_boundary_face SC1 (f2 I) ↔ complete_simplex SC2 SC2.n I := by {
      unfold complete_boundary_face complete_simplex
      have h_last j k: j.1 + 1 = SC1.n → f2 I k j = SC1.p := by {
        apply child_map_last
      }
      have h_bf : simplex SC1 k (f2 I) ↔ is_boundary_face SC1 (f2 I) ∧ simplex SC1 k (f2 I):= by {
        simp only [iff_and_self]
        intro hs
        apply @case_B_boundary SC1 k hk1
        exact hs
        use (Fin.ofNat _ k)
        intro i
        ext
        apply h_last
        simp [← hk1]
      }
      rw [← and_assoc, ←h_bf]
      have h3 : SC2.n = k := rfl
      apply and_congr
      apply and_congr
      {
        apply Iff.intro
        {
          intro h4 i1 i2 h5
          exact h4 (congrArg f1 h5)
        }
        {
          intro h4 i1 i2 h5
          apply h4
          apply hf1inj h5
        }
      }
      {
        simp only [h3]
        apply forall₂_congr
        intro i hi1
        apply Iff.intro
        {
          intro h4 j
          have h6 k : (f2 I k (Fin.ofNat _ j.1)) = (I k j) := by {
            unfold f2
            apply child_map_applied
            rw [← hk1]
            rfl
          }
          rw [← h6, ← h6, ←h6, ← h6]
          exact h4 (Fin.ofNat _ j.1)
        }
        {
          intro h4 j
          by_cases h5 : j.1 + 1 = SC1.n
          {
            rw [h_last, h_last, h_last, h_last]
            simp only [le_refl, le_add_iff_nonneg_right, zero_le,
              and_self]
            repeat' exact h5
          }
          {
            have h7 : j.1 < SC2.n := by {
              rw [h3]
              have h6 := j.2
              simp only [← hk1] at h5 h6
              omega
            }
            have hn02 : NeZero SC2.n := by {
              exact NeZero.of_gt hi1
            }
            let j2 : Fin SC2.n := (Fin.ofNat _ j.1)
            have h8 : j = (Fin.ofNat _ j2.1) := by {
              unfold j2
              simp only [Fin.ofNat_eq_cast,]
              rw [Fin.val_cast_of_lt]
              exact Eq.symm (Fin.cast_val_eq_self j)
              exact h7
            }
            have h6 k : (f2 I k j) = (I k j2) := by {
              unfold f2
              rw [h8]
              apply child_map_applied
              exact hk1
            }
            rw [h6, h6, h6, h6]
            exact h4 j2
          }
        }
      }
      exact Eq.congr_right rfl
    }
    apply Finset.card_nbij f2
    {
      intro I hI
      have hI' : complete_simplex SC2 SC2.n I :=
        (Finset.mem_filter.mp (Finset.mem_coe.mp hI)).2
      exact Finset.mem_coe.mpr
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcomp I).mpr hI'⟩)
    }
    {
      intro I1 h41 I2 h42 h5
      ext i
      apply hf1inj
      exact congrFun h5 i
    }
    {
      simp only [Finset.coe_filter, Finset.mem_univ, true_and]
      intro J
      simp only [Set.mem_setOf_eq, Set.mem_image]
      intro h3
      have h4 : ∃ I, f2 I = J := by {
        suffices h6 : ∀ i, ∃ ii, f1 ii = J i by {
          obtain ⟨I, h5⟩  := axiomOfChoice h6
          use I
          ext i
          exact h5 i
        }
        intro i
        have h5 := @child_map_surj_on SC1 k hk1
        apply h5
        exact @complete_boundary_face_last SC1 k hk1 J h3 i
      }
      obtain ⟨I, h4⟩ := h4
      use I
      simp only [h4, and_true]
      exact (hcomp I).mp (h4 ▸ h3)
    }
  }

}

theorem weaker_cubical_sperner SC : ∃ I, complete_simplex SC SC.n I := by {
  have h1 := strong_cubical_sperner SC.n SC rfl
  obtain ⟨k1, hk1⟩ := h1
  have h2 : 0 < 2 * k1 + 1 := by omega
  rw [←hk1, Finset.card_pos] at h2
  obtain ⟨I, hI1⟩ := h2
  use I
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hI1
  exact hI1
}
end

section
-- module Solutions.OAIQ533NLS.apply_cubical_sperner
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open OAI

open Classical

/-
shows the fixed-point theorem for the unit cube
by applying the cubical sperner's lemma
-/


variable {n : ℕ}

lemma reduced_label_props_3 (f : @unit_cube n → @unit_cube n) (x : @unit_cube n) (k : Fin n)
    : (@rl_point n f x = k → (f x).1 k ≤ x.1 k) ∧ (@rl_point n f x > k → (f x).1 k ≥ x.1 k) := by {
  have h1 := (reduced_label_props_1 f x).2 k
  apply And.intro
  {
    intro h2
    cases h1.1 h2
    (expose_names; exact le_of_lt h)
    rename_i h3
    rw [h3]
    exact (f x).2.2 k
  }
  {
    contrapose!
    intro h2
    apply h1.2
    exact Or.inl h2
  }
}

lemma dist_discrete_map p (ppos: 0 < p) (v1 v2 : Fin n → Fin (p+1))
    (h1 : ∀ k, (v1 k).1 ≤ (v2 k).1 + 1 ∧ (v2 k).1 ≤ (v1 k).1 + 1) :
    dist (discrete_map p v1) (discrete_map p v2) ≤ 1 / p := by {
  let x1 := (discrete_map p v1).1
  let x2 := (discrete_map p v2).1
  show dist x1 x2 ≤ 1 / p
  refine (dist_pi_le_iff ?_).mpr ?_
  simp only [one_div, inv_nonneg, Nat.cast_nonneg]
  intro k
  have hx1 : x1 k = (v1 k).1 / p := by {rfl}
  have hx2 : x2 k = (v2 k).1 / p := by {rfl}
  rw [hx1, hx2]
  rw [Real.dist_eq, abs_sub_le_iff]
  have h1k := (h1 k).1
  have h2k := (h1 k).2
  apply And.intro
  repeat {
    rw [sub_le_iff_le_add', ← add_div]
    have ppos2 : 0 < (p : ℝ) := Nat.cast_pos'.mpr ppos
    rwa [div_le_div_iff_of_pos_right ppos2, ←Nat.cast_add_one, Nat.cast_le]
  }
}

lemma nearby_points (f : @unit_cube n → @unit_cube n) (p0:ℕ):
    ∃ x0 : @unit_cube n, ∀ k, (f x0).1 k ≥ x0.1 k ∧
    ∃ xk : @unit_cube n, dist x0 xk ≤ 1 / ↑(p0 +1) ∧ (f xk).1 k ≤ xk.1 k := by {
  let p := p0 + 1
  have ppos : 0 < p := by omega
  let SC := @sperner_cube_of_function n f p ppos
  obtain ⟨I, h3⟩ := weaker_cubical_sperner SC
  have h4 j : j ≤ n → ∃ i, SC.RL (I i) = j := by {
    intro h4
    exact h3.2.symm.subset h4
  }
  obtain ⟨i0, hi0⟩ := h4 n (Nat.le_refl n)
  let x0 := discrete_map SC.p (I i0)
  use x0
  intro k
  apply And.intro
  {
    apply (reduced_label_props_3 f x0 k).2
    have h6 : @rl_point _ f x0 = n := by exact hi0
    rw [h6]
    simp only [gt_iff_lt, Fin.is_lt]
  }
  obtain ⟨ik, hik⟩ := h4 k.1 k.is_le'
  let xk := discrete_map SC.p (I ik)
  use xk
  apply And.intro _ $ (reduced_label_props_3 f xk k).1 hik
  unfold x0 xk
  apply dist_discrete_map p ppos
  have h5 := le_add_one_of_simplex SC I h3.1
  intro k
  exact ⟨h5 i0 ik k, h5 ik i0 k⟩
}


theorem fixed_point_unit_cube (f : C(@unit_cube n, @unit_cube n)) : ∃ x, f x = x := by {
  obtain ⟨x0s, hx0⟩ := axiomOfChoice (nearby_points f)
  have hc1 : ∃ xx : @unit_cube n, ∃ (φ:ℕ → ℕ ), StrictMono φ ∧
      Filter.Tendsto (x0s ∘ φ ) Filter.atTop (nhds xx) := by {
    have hc1 : IsCompact (@unit_cube n) := isCompact_Icc
    let x0 : ℕ → Fin n → ℝ := fun i ↦ (x0s i).1
    have h2 : ∀ i, x0 i ∈ unit_cube := fun i ↦ (x0s i).2
    obtain ⟨a, ⟨ha, ⟨φ,h3⟩ ⟩ ⟩ := hc1.isSeqCompact h2
    use ⟨a, ha⟩
    use φ
    exact And.intro h3.1 $ tendsto_subtype_rng.mpr h3.2
  }
  obtain ⟨xxx, ⟨φ, h2⟩ ⟩ := hc1
  let y0 := x0s ∘ φ
  let g : Fin n → @unit_cube n → ℝ := fun k x ↦ x.1 k
  have hc2 k : Continuous (g k) := by {
    exact (continuous_apply k).comp continuous_subtype_val
  }
  have h3 k : xxx.1 k ≤ (f xxx).1 k := by {
    show g k xxx ≤ g k (f xxx)
    have h6 :=  (hc2 k).seqContinuous h2.2
    have h7 := (hc2 k).seqContinuous $ f.2.seqContinuous h2.2
    apply le_of_tendsto_of_tendsto' h6 h7
    exact fun i ↦ (hx0 (φ i) k).1
  }
  have h4 k : (f xxx).1 k ≤ xxx.1 k := by {
    show g k (f xxx) ≤ g k xxx
    have h5 n:= (hx0 (φ n) k).2
    obtain ⟨yk, h6⟩ := axiomOfChoice h5
    have h4 : Filter.Tendsto yk Filter.atTop (nhds xxx) := by {
      apply tendsto_of_tendsto_of_dist h2.2
      have h7 := @tendsto_one_div_add_atTop_nhds_zero_nat ℝ _ _ _ _
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h7 _
      {
        intro i
        apply le_trans (h6 i).1
        simp only [Nat.cast_add, Nat.cast_one, one_div]
        apply inv_anti₀ (Nat.cast_add_one_pos i)
        simp only [add_le_add_iff_right, Nat.cast_le, h2.1.le_apply]
      }
      exact fun _ ↦ dist_nonneg
    }
    have h7 := (hc2 k).seqContinuous h4
    have h8 := (hc2 k).seqContinuous $ f.2.seqContinuous h4
    apply le_of_tendsto_of_tendsto' h8 h7
    exact fun i ↦ (h6 i).2
  }
  use xxx
  ext k
  apply le_antisymm (h4 k) (h3 k)
}
end

section
-- module Solutions.OAIQ533NLS.convex_homeos
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicCore_normedSpace _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open OAI


/-
some helper lemmas involving homeomorphisms.
-/


lemma homeo_unit_ball {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (s: Set V) (hcvx : Convex ℝ s) (hcmpct : IsCompact s)
    (hni : (interior s).Nonempty):
    Nonempty (s ≃ₜ Metric.closedBall (0: V) 1) := by {
  have h1 := exists_homeomorph_image_interior_closure_frontier_eq_unitBall hcvx hni
  have h2 : Bornology.IsBounded s := IsCompact.isBounded hcmpct
  cases (h1 h2)
  rename_i e he
  have h4 := closure_eq_iff_isClosed.mpr (IsCompact.isClosed hcmpct)
  have e2 := Homeomorph.image e s
  rw [h4] at he
  rw [he.2.1] at e2
  exact Nonempty.intro e2
}


theorem homeo_of_finrank_eq {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (hreq : Module.finrank ℝ V = Module.finrank ℝ W) :
    Nonempty (Metric.closedBall (0: V) 1 ≃ₜ Metric.closedBall (0: W) 1) := by {
  have L := ContinuousLinearEquiv.ofFinrankEq hreq
  let pL := L ⁻¹' (Metric.closedBall (0:W) 1)
  have hpL : pL = L.toHomeomorph ⁻¹' (Metric.closedBall (0:W) 1) := rfl
  have h4 : Convex ℝ pL := Convex.linear_preimage (convex_closedBall 0 1) L.toLinearMap
  have h5 : IsCompact pL := by {
    rw [hpL,Homeomorph.isCompact_preimage]
    exact isCompact_closedBall 0 1
  }
  have h6 : (interior pL).Nonempty := by {
    rw [hpL, ← Homeomorph.preimage_interior]
    refine (Function.Surjective.nonempty_preimage ?_).mpr ?_
    exact Homeomorph.surjective L.toHomeomorph
    use 0
    rw [interior_closedBall]
    {simp only [Metric.mem_ball, dist_self, zero_lt_one]}
    {exact Ne.symm (zero_ne_one' ℝ)}
  }
  have e1 : pL ≃ₜ Metric.closedBall (0:W) 1 := by {
    rw [hpL]
    exact L.toHomeomorph.sets hpL
  }
  have h7 := homeo_unit_ball _ h4 h5 h6
  cases h7
  rename_i e2
  apply Nonempty.intro
  exact e2.symm.trans e1
}


lemma unit_cube_homeo_unit_ball {n}
    : Nonempty (Set.Icc (0 : Fin n → ℝ) 1 ≃ₜ Metric.closedBall (0 : Fin n → ℝ) 1 ) := by
  apply homeo_unit_ball _ (convex_Icc 0 1) isCompact_Icc
  have h1 : Set.Icc (0 : Fin n → ℝ) 1 = Set.univ.pi (fun _ => Set.Icc (0 : ℝ) 1) := by
    ext x; simp [Set.mem_Icc, Pi.le_def]
  rw [h1, interior_pi_set Set.finite_univ]
  exact Set.univ_pi_nonempty_iff.mpr fun _ => by
    rw [interior_Icc]; exact ⟨1/2, by norm_num, by norm_num⟩

lemma homeo_unit_cube_of_convex_compact {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (s: Set V) (hcvx : Convex ℝ s) (hcmpct : IsCompact s) (hne : s.Nonempty)
    : ∃ k, Nonempty (s ≃ₜ Set.Icc (0 : Fin k → ℝ) 1) := by {
  haveI := hne.coe_sort
  let W := affineSpan ℝ s
  obtain ⟨ps, hps⟩ := hne
  let pss : W := ⟨ps, mem_affineSpan ℝ hps⟩
  let g2 := AffineIsometryEquiv.constVSub ℝ pss
  let g1 : W → V := fun x ↦ x.1
  let s2 := g1 ⁻¹' s
  let s3 := g2.symm ⁻¹' s2
  have h32 : Convex ℝ s3 := by {
    exact hcvx.affine_preimage
      ((affineSpan ℝ s).subtype.comp
      (AffineIsometryEquiv.constVSub ℝ pss).symm.toAffineMap)
  }
  have h34 : (interior s3).Nonempty := by {
    refine (Convex.interior_nonempty_iff_affineSpan_eq_top h32).mpr ?_
    unfold s3
    rw [←AffineIsometryEquiv.coe_toAffineEquiv]
    rw [← AffineSubspace.comap_span]
    rw [affineSpan_coe_preimage_eq_top]
    rfl
  }
  let g3 := g1.comp g2.symm
  have h4 : Topology.IsEmbedding g3 := by {
    apply Topology.IsEmbedding.subtypeVal.comp g2.symm.toHomeomorph.isEmbedding
  }
  have h5 : Set.MapsTo g3 s3 s := by {
    intro w h1
    unfold s3 s2 at h1
    rwa [Set.mem_preimage, Set.mem_preimage] at h1
  }
  have h6 : Function.Surjective (Set.MapsTo.restrict g3 s3 s h5) := by {
    refine (Set.MapsTo.restrict_surjective_iff h5).mpr ?_
    refine Set.SurjOn.comp_right ?_ ?_
    exact AffineIsometryEquiv.surjective g2.symm
    intro v h1
    refine (Set.mem_image g1 (g1 ⁻¹' s) v).mpr ?_
    have h11 : v ∈ affineSpan ℝ s := mem_affineSpan ℝ h1
    use ⟨v, h11⟩
    simp only [Set.mem_preimage]
    apply And.intro h1 rfl
  }
  let e1 := (h4.restrict h5).toHomeomorphOfSurjective h6
  have h31 : IsCompact s3 := by {
    have h51 : _ → IsCompact Set.univ := (Homeomorph.isCompact_image e1).mp
    simp only [Set.image_univ, EquivLike.range_eq_univ] at h51
    apply isCompact_iff_isCompact_univ.mpr
    apply h51 $ isCompact_iff_isCompact_univ.mp hcmpct
  }
  obtain ⟨e2⟩ := homeo_unit_ball s3 h32 h31 h34
  let k := Module.finrank ℝ W.direction
  obtain ⟨e3⟩ := @unit_cube_homeo_unit_ball k
  have h2 : k = Module.finrank ℝ (Fin k → ℝ) := (Module.finrank_fin_fun ℝ).symm
  obtain ⟨e4⟩ := homeo_of_finrank_eq h2
  let e5 := (e1.symm.trans e2).trans (e4.trans e3.symm)
  use k
  exact Nonempty.intro e5
}
end

section
-- module Solutions.OAIQ533NLS.brouwer
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open OAI



/- Brouwer fixed-point theorem:
Every continuous function mapping a nonempty compact convex set to itself has a fixed point
(the set should be a subset of a finite dimensional vector space).

https://en.wikipedia.org/wiki/Brouwer_fixed-point_theorem
-/


theorem brouwer_fixed_point {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    : ∀ (s : Set V), Convex ℝ s → IsCompact s → Set.Nonempty s →
    ∀ (f : C(s, s)), ∃ x, f x = x := by {
  intro s hcvx hcmpct hne f
  obtain ⟨k, ⟨e⟩ ⟩ := homeo_unit_cube_of_convex_compact s hcvx hcmpct hne
  let g := (toContinuousMap e).comp (f.comp (toContinuousMap e.symm))
  obtain ⟨y, hy⟩ := @fixed_point_unit_cube k g
  use (toContinuousMap e.symm) y
  have h1 : e.symm (e (f (e.symm y))) = e.symm y := congrArg e.symm hy
  rwa [e.symm_apply_apply] at h1
}
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_ParameterOpenness
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Filling an open neighborhood with physical parameters

The finite-dimensional step used in the proof of Theorem `thm:blowup`.
Brouwer's theorem gives a zero for a continuous perturbation of an invertible
linear parameter map when the boundary error is sufficiently small.
-/

open Metric Set

namespace DefocusingNLS

/-- A continuous perturbation of the identity on a ball covers the smaller ball. -/
theorem continuous_perturbation_covers_ball {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (r δ : ℝ) (hr : 0 ≤ r)
    (f : closedBall (0 : E) r → E) (hf : Continuous f)
    (herror : ∀ x, ‖f x - x.val‖ ≤ δ) :
    closedBall (0 : E) (r - δ) ⊆ Set.range f := by
  intro z hz
  have hz' : ‖z‖ ≤ r - δ := by simpa using hz
  have hmaps (x : closedBall (0 : E) r) :
      z - (f x - x.val) ∈ closedBall (0 : E) r := by
    have hbound := (norm_sub_le z (f x - x.val)).trans (add_le_add hz' (herror x))
    simpa only [mem_closedBall, dist_zero_right, sub_add_cancel] using hbound
  let T : C(closedBall (0 : E) r, closedBall (0 : E) r) :=
    ⟨fun x => ⟨z - (f x - x.val), hmaps x⟩,
      (continuous_const.sub (hf.sub continuous_subtype_val)).subtype_mk _⟩
  obtain ⟨u, hu⟩ := brouwer_fixed_point (closedBall (0 : E) r)
    (convex_closedBall _ _) (isCompact_closedBall _ _)
    ⟨0, mem_closedBall_self hr⟩ T
  have heq := congrArg (fun x : closedBall (0 : E) r => x.val) hu
  change z - (f u - u.val) = u.val at heq
  refine ⟨u, ?_⟩
  calc
    f u = (f u - u.val) + u.val := (sub_add_cancel _ _).symm
    _ = (f u - u.val) + (z - (f u - u.val)) := by rw [heq]
    _ = z := by abel

/-- The zero-existence specialization used after preconditioning by the
invertible physical-parameter matrix. -/
theorem zero_of_small_continuous_error {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (r δ : ℝ) (hr : 0 ≤ r) (hδ : δ ≤ r)
    (f : closedBall (0 : E) r → E) (hf : Continuous f)
    (herror : ∀ x, ‖f x - x.val‖ ≤ δ) :
    ∃ x, f x = 0 := by
  apply continuous_perturbation_covers_ball r δ hr f hf herror
  simpa using (sub_nonneg.mpr hδ : 0 ≤ r - δ)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousProfileDerivative
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Cartesian derivatives of symbol profiles belong to the faithful space -/

open scoped ContDiff Laplacian

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem cartesianDerivative_symbol_decay (a : ℝ) (Q : E → ℂ)
    (hQ : ContDiff ℝ ∞ Q)
    (hsymbol : ∀ n : ℕ, ∃ D : ℝ, ∀ y : E, 1 ≤ ‖y‖ →
      ‖iteratedFDeriv ℝ n Q y‖ ≤ D * ‖y‖ ^ (-2 * a - (n : ℝ))) (v : E) :
    ∀ n : ℕ, ∃ D : ℝ, ∀ y : E, 1 ≤ ‖y‖ →
      ‖iteratedFDeriv ℝ n (cartesianDerivative v Q) y‖ ≤ D * ‖y‖ ^ (-2 * a - (n : ℝ)) := by
  intro n
  obtain ⟨D, hD⟩ := hsymbol (n + 1)
  refine ⟨‖v‖ * max D 0, ?_⟩
  intro y hy
  have hderiv : ‖iteratedFDeriv ℝ n (cartesianDerivative v Q) y‖ ≤
      ‖v‖ * ‖iteratedFDeriv ℝ (n + 1) Q y‖ := by
    exact (norm_iteratedFDeriv_clm_apply_const
      ((contDiff_infty_iff_fderiv.mp hQ).2.contDiffAt) (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)).trans_eq
        (congrArg (‖v‖ * ·) norm_iteratedFDeriv_fderiv)
  have hb : ‖iteratedFDeriv ℝ (n + 1) Q y‖ ≤
      max D 0 * ‖y‖ ^ (-2 * a - ((n + 1 : ℕ) : ℝ)) :=
    (hD y hy).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg (norm_nonneg _) _))
  have hp : ‖y‖ ^ (-2 * a - ((n + 1 : ℕ) : ℝ)) ≤ ‖y‖ ^ (-2 * a - (n : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hy (by push_cast <;> linarith)
  calc
    _ ≤ ‖v‖ * (max D 0 * ‖y‖ ^ (-2 * a - ((n + 1 : ℕ) : ℝ))) :=
      hderiv.trans (mul_le_mul_of_nonneg_left hb (norm_nonneg _))
    _ ≤ ‖v‖ * (max D 0 * ‖y‖ ^ (-2 * a - (n : ℝ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp (le_max_right _ _)) (norm_nonneg _)
    _ = _ := by ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_NormedCurveTaylor
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # A first-order Taylor bound from the norm of the second derivative -/

open Set
namespace DefocusingNLS

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem normedCurve_firstOrder_bound (u v w : ℝ → E) (r B : ℝ)
    (hB : 0 ≤ B)
    (hu : ∀ t ∈ Icc (-r) r, HasDerivAt u (v t) t)
    (hv : ∀ t ∈ Icc (-r) r, HasDerivAt v (w t) t)
    (hw : ∀ t ∈ Icc (-r) r, ‖w t‖ ≤ B)
    (t : ℝ) (ht : |t| ≤ r) :
    ‖u t - u 0 - t • v 0‖ ≤ B * |t| ^ 2 := by
  let s := Icc (-|t|) |t|
  have hsub : s ⊆ Icc (-r) r := by
    intro x hx
    exact ⟨(neg_le_neg ht).trans hx.1, hx.2.trans ht⟩
  have h0 : (0 : ℝ) ∈ s := ⟨neg_nonpos.mpr (abs_nonneg _), abs_nonneg _⟩
  have htt : t ∈ s := ⟨neg_abs_le t, le_abs_self t⟩
  have hdb (x : ℝ) (hx : x ∈ s) : ‖v x - v 0‖ ≤ B * |t| := by
    have hb := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun y hy => (hv y (hsub hy)).hasDerivWithinAt)
      (fun y hy => hw y (hsub hy)) (convex_Icc (-|t|) |t|) h0 hx
    simp only [sub_zero, Real.norm_eq_abs] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left (abs_le.mpr hx) hB)
  let f := fun x => u x - u 0 - x • v 0
  have hd (x : ℝ) (hx : x ∈ s) : HasDerivWithinAt f (v x - v 0) s x := by
    have hh := ((hu x (hsub hx)).sub_const (u 0)).sub
      ((hasDerivAt_id x).smul_const (v 0))
    convert hh.hasDerivWithinAt using 1
    · rfl
    · simp only [one_smul]
  have hb := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    hd hdb (convex_Icc (-|t|) |t|) h0 htt
  simpa only [f, zero_smul, sub_self, sub_zero, Real.norm_eq_abs, pow_two, mul_assoc] using hb

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SchwartzSampleTranslation
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingNonlinearRemainder_zero _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalBall_apply _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Differentiation and Taylor expansion of normalized sampled translations -/

open Set
open scoped SchwartzMap LineDeriv RealInnerProductSpace
namespace DefocusingNLS
local notation "E" => EuclideanSpace ℝ (Fin 12)

private theorem continuous_normalizedTranslation (L : ℝ) (v : E) :
    Continuous (fun t : ℝ => euclideanToTorus ((t / L) • v)) := by
  unfold euclideanToTorus
  apply continuous_pi
  intro j
  exact (AddCircle.continuous_mk' (2 * Real.pi)).comp (by fun_prop)

attribute [local irreducible] sobolevTranslation

/-- Translation by `t*v/L` of the sampled vector differentiates to the sample
of the physical directional derivative. -/
theorem hasDerivAt_translated_schwartzSample (a k L : ℝ) (ha1 : a < 1)
    (hk : 8 < k) (hL : 1 ≤ L) (ψ : 𝓢(E, ℂ)) (v : E) (s : ℝ) :
    HasDerivAt (fun t : ℝ => sobolevTranslation (euclideanToTorus ((t / L) • v))
      (physicalSchwartzTorusSamplingCLM a k L ha1 hk hL ψ))
      (sobolevTranslation (euclideanToTorus ((s / L) • v))
        (physicalSchwartzTorusSamplingCLM a k L ha1 hk hL (∂_{v} ψ))) s := by
  let u := fun t : ℝ => sobolevTranslation (euclideanToTorus ((t / L) • v))
    (physicalSchwartzTorusSamplingCLM a k L ha1 hk hL ψ)
  let d := fun t : ℝ => sobolevTranslation (euclideanToTorus ((t / L) • v))
    (physicalSchwartzTorusSamplingCLM a k L ha1 hk hL (∂_{v} ψ))
  have hc : Continuous d := (continuous_sobolevTranslation _).comp
    (continuous_normalizedTranslation L v)
  apply hasDerivAt_fourierL2_of_coordinates u d (s - 1) (s + 1) s hc.continuousOn _
    (by constructor <;> linarith)
  intro t _ n
  have ht := (((((hasDerivAt_id t).div_const L).mul_const ⟪v, (n : E)⟫).ofReal_comp.mul_const Complex.I).cexp).mul_const
      (physicalSchwartzTorusSamplingCLM a k L ha1 hk hL ψ n)
  simp only [id_eq, one_div] at ht
  refine (ht.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => ?_)).congr_deriv (Eq.symm ?_)
  · beta_reduce
    simp only [u, sobolevTranslation_apply, torusCharacter_euclidean,
      spatialFourierCharacter, real_inner_smul_left]
  · simp only [d, sobolevTranslation_apply, torusCharacter_euclidean,
      spatialFourierCharacter, real_inner_smul_left, physicalSchwartzTorusSamplingCLM_apply]
    change _ * ((expandingSobolevWeight a k L n : ℂ) *
      schwartzLatticeCoefficient L (radianFourierKernel (∂_{v} ψ)) n) = _
    simp only [schwartzLatticeCoefficient, radianFourierKernel_lineDeriv,
      real_inner_smul_left, real_inner_comm (n : E) v, Complex.ofReal_mul]
    change _ = _ * ((expandingSobolevWeight a k L n : ℂ) *
      schwartzLatticeCoefficient L (radianFourierKernel ψ) n)
    simp only [schwartzLatticeCoefficient]
    ring

theorem translated_schwartzSample_taylor (a k L : ℝ) (ha1 : a < 1)
    (hk : 8 < k) (hL : 1 ≤ L) (ψ : 𝓢(E, ℂ)) (v : E) :
    ‖sobolevTranslation (euclideanToTorus ((1 / L) • v))
        (physicalSchwartzTorusSamplingCLM a k L ha1 hk hL ψ) -
      physicalSchwartzTorusSamplingCLM a k L ha1 hk hL ψ -
      physicalSchwartzTorusSamplingCLM a k L ha1 hk hL (∂_{v} ψ)‖ ≤
        ‖physicalSchwartzTorusSamplingCLM a k L ha1 hk hL (∂_{v} (∂_{v} ψ))‖ := by
  have h := normedCurve_firstOrder_bound
    (fun t : ℝ => sobolevTranslation (euclideanToTorus ((t / L) • v))
      (physicalSchwartzTorusSamplingCLM a k L ha1 hk hL ψ))
    (fun t : ℝ => sobolevTranslation (euclideanToTorus ((t / L) • v))
      (physicalSchwartzTorusSamplingCLM a k L ha1 hk hL (∂_{v} ψ)))
    (fun t : ℝ => sobolevTranslation (euclideanToTorus ((t / L) • v))
      (physicalSchwartzTorusSamplingCLM a k L ha1 hk hL (∂_{v} (∂_{v} ψ))))
    1 ‖physicalSchwartzTorusSamplingCLM a k L ha1 hk hL (∂_{v} (∂_{v} ψ))‖
    (norm_nonneg _)
    (fun t _ => hasDerivAt_translated_schwartzSample a k L ha1 hk hL ψ v t)
    (fun t _ => hasDerivAt_translated_schwartzSample a k L ha1 hk hL (∂_{v} ψ) v t)
    (fun t _ => (sobolevTranslation _).norm_map _ |>.le) 1 (by norm_num)
  have hzero : euclideanToTorus ((0 / L) • v) = 0 := by
    ext j
    simp [euclideanToTorus]
  simpa only [hzero, sobolevTranslation_zero, one_smul, abs_one, one_pow, mul_one] using h

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SchwartzSampleDerivativeBound
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingNonlinearRemainder_zero _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalBall_apply _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Uniform sampling estimates for directional derivatives -/

open scoped SchwartzMap LineDeriv RealInnerProductSpace ENNReal
namespace DefocusingNLS
local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem schwartzSample_directional_norm_le (a k L : ℝ) (ha : 0 < a) (ha1 : a < 1)
    (hk : 8 < k) (hL : 1 ≤ L) (ψ : 𝓢(E, ℂ)) (v : E) :
    ‖physicalSchwartzTorusSamplingCLM a k L ha1 hk hL (∂_{v} ψ)‖ ≤
      (2 ^ (6 - a) + 1) * ‖v‖ *
        ‖physicalSchwartzTorusSamplingCLM a (k + 1) L ha1 (by linarith) hL ψ‖ := by
  let C := (2 : ℝ) ^ (6 - a) + 1
  let g := physicalSchwartzTorusSamplingCLM a (k + 1) L ha1 (by linarith) hL ψ
  have hC : 0 ≤ C := by dsimp [C] <;> positivity
  have hbound (n : frequencyLattice) :
      ‖physicalSchwartzTorusSamplingCLM a k L ha1 hk hL (∂_{v} ψ) n‖ ≤
        C * ‖v‖ * ‖g n‖ := by
    have hxi : ‖L⁻¹ • (n : E)‖ = ‖n‖ / L := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith : 0 < L)]
      simp only [Submodule.norm_coe, div_eq_inv_mul]
    have hi : |inner ℝ (L⁻¹ • (n : E)) v| ≤ (‖n‖ / L) * ‖v‖ := by
      simpa only [hxi] using abs_real_inner_le_norm (L⁻¹ • (n : E)) v
    have hf : expandingSobolevWeight a k L n * |inner ℝ (L⁻¹ • (n : E)) v| ≤
        C * ‖v‖ * expandingSobolevWeight a (k + 1) L n := by
      calc
        _ ≤ expandingSobolevWeight a k L n * ((‖n‖ / L) * ‖v‖) :=
          mul_le_mul_of_nonneg_left hi (expandingSobolevWeight_pos a k L hL n).le
        _ = (expandingSobolevWeight a k L n * (‖n‖ / L)) * ‖v‖ := by ring
        _ ≤ (C * expandingSobolevWeight a (k + 1) L n) * ‖v‖ :=
          mul_le_mul_of_nonneg_right (expandingSobolevWeight_derivative_le a k L ha ha1 hk hL n)
            (norm_nonneg v)
        _ = _ := by ring
    simp only [physicalSchwartzTorusSamplingCLM_apply, g]
    change ‖(expandingSobolevWeight a k L n : ℂ) *
      schwartzLatticeCoefficient L (radianFourierKernel (∂_{v} ψ)) n‖ ≤
      C * ‖v‖ * ‖(expandingSobolevWeight a (k + 1) L n : ℂ) *
        schwartzLatticeCoefficient L (radianFourierKernel ψ) n‖
    simp only [schwartzLatticeCoefficient, radianFourierKernel_lineDeriv, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
      abs_of_pos (expandingSobolevWeight_pos a k L hL n),
      abs_of_pos (expandingSobolevWeight_pos a (k + 1) L hL n)]
    have hm := mul_le_mul_of_nonneg_right hf
      (show 0 ≤ |((2 * Real.pi * L) ^ (12 : ℕ))⁻¹| *
        ‖radianFourierKernel ψ (L⁻¹ • (n : E))‖ by positivity)
    nlinarith only [hm]
  calc
    _ ≤ ‖(C * ‖v‖ : ℝ) • g‖ := by
      apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      intro n
      simpa only [lp.coeFn_smul, Pi.smul_apply, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg hC (norm_nonneg v))] using hbound n
    _ = _ := by rw [norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hC (norm_nonneg v))]

theorem schwartzSample_secondDirectional_norm_le (a k L : ℝ) (ha : 0 < a)
    (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (ψ : 𝓢(E, ℂ)) (v : E) :
    ‖physicalSchwartzTorusSamplingCLM a k L ha1 hk hL (∂_{v} (∂_{v} ψ))‖ ≤
      (2 ^ (6 - a) + 1) ^ 2 * ‖v‖ ^ 2 *
        ‖physicalSchwartzTorusSamplingCLM a (k + 2) L ha1 (by linarith) hL ψ‖ := by
  have h1 := schwartzSample_directional_norm_le a k L ha ha1 hk hL (∂_{v} ψ) v
  have h2 := schwartzSample_directional_norm_le a (k + 1) L ha ha1 (by linarith) hL ψ v
  have he : k + 1 + 1 = k + 2 := by ring
  simp only [he] at h2
  calc
    _ ≤ (2 ^ (6 - a) + 1) * ‖v‖ *
        ((2 ^ (6 - a) + 1) * ‖v‖ *
          ‖physicalSchwartzTorusSamplingCLM a (k + 2) L ha1 (by linarith) hL ψ‖) :=
      h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    _ = _ := by ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SchwartzDilationJets
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Physical Schwartz dilation and bounded scale ratios

The annulus immediately outside radius L has radius at most 2L.  Its extra
scale ratio lies in [1,2], where finite weighted jets remain uniformly bounded.
-/

open scoped SchwartzMap ContDiff

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem schwartzPhysicalDilation_comp (a R S : ℝ) (hR : 0 < R) (hS : 0 < S)
    (ψ : 𝓢(E, ℂ)) :
    schwartzPhysicalDilation a R hR (schwartzPhysicalDilation a S hS ψ) =
      schwartzPhysicalDilation a (R * S) (mul_pos hR hS) ψ := by
  ext x
  simp only [schwartzPhysicalDilation_apply]
  have harg : S⁻¹ • (R⁻¹ • x) = (R * S)⁻¹ • x := by
    rw [smul_smul, mul_inv_rev]
  rw [harg, Real.mul_rpow hR.le hS.le, Complex.ofReal_mul]
  ring

theorem schwartzPhysicalDilation_jet_norm (a R : ℝ) (hR : 0 < R)
    (ψ : 𝓢(E, ℂ)) (n : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ n (schwartzPhysicalDilation a R hR ψ) x‖ =
      R ^ (-2 * a) * (R⁻¹) ^ n * ‖iteratedFDeriv ℝ n ψ (R⁻¹ • x)‖ := by
  have hin : ContDiff ℝ ∞ (fun y : E => ψ (R⁻¹ • y)) :=
    ψ.smooth'.comp (contDiff_id.const_smul R⁻¹)
  have hf : (schwartzPhysicalDilation a R hR ψ : E → ℂ) =
      fun y => (R ^ (-2 * a) : ℝ) • ψ (R⁻¹ • y) := by
    funext y
    simp only [schwartzPhysicalDilation_apply, Complex.real_smul]
  have hd : iteratedFDeriv ℝ n (fun y : E => ψ (R⁻¹ • y)) =
      fun y => (R⁻¹) ^ n • iteratedFDeriv ℝ n ψ (R⁻¹ • y) := by
    simpa only using! iteratedFDeriv_comp_const_smul R⁻¹ (ψ.smooth'.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top))
  rw [hf, iteratedFDeriv_const_smul_apply' ((hin.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)).contDiffAt), hd]
  simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hR.le _),
    abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hR.le) n)]
  ring

theorem schwartzPhysicalDilation_boundedRatio_jets (a R D : ℝ)
    (ha : 0 < a) (hR : 1 ≤ R) (hR2 : R ≤ 2) (_hD : 0 ≤ D)
    (ψ : 𝓢(E, ℂ)) (N : ℕ)
    (hjet : ∀ n ≤ N, ∀ x : E, (1 + ‖x‖) ^ N * ‖iteratedFDeriv ℝ n ψ x‖ ≤ D)
    (n : ℕ) (hn : n ≤ N) (x : E) :
    (1 + ‖x‖) ^ N *
      ‖iteratedFDeriv ℝ n (schwartzPhysicalDilation a R (by linarith) ψ) x‖ ≤
        2 ^ N * D := by
  have hRp : 0 < R := by linarith
  have hc : R ^ (-2 * a) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hR (by linarith)
  have hi : (R⁻¹) ^ n ≤ 1 := pow_le_one₀ (by positivity)
    ((inv_le_one₀ hRp).mpr hR)
  have hderiv : ‖iteratedFDeriv ℝ n (schwartzPhysicalDilation a R hRp ψ) x‖ ≤
      ‖iteratedFDeriv ℝ n ψ (R⁻¹ • x)‖ := by
    rw [schwartzPhysicalDilation_jet_norm]
    have hfac : R ^ (-2 * a) * (R⁻¹) ^ n ≤ 1 := by
      exact (mul_le_mul hc hi (by positivity) (by norm_num)).trans_eq (one_mul _)
    exact mul_le_of_le_one_left (norm_nonneg _) hfac
  have hnorm : ‖x‖ = R * ‖R⁻¹ • x‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hRp),
      ← mul_assoc, mul_inv_cancel₀ hRp.ne', one_mul]
  have hweight : (1 + ‖x‖) ^ N ≤ 2 ^ N * (1 + ‖R⁻¹ • x‖) ^ N := by
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    rw [hnorm]
    nlinarith [norm_nonneg (R⁻¹ • x)]
  calc
    _ ≤ (2 ^ N * (1 + ‖R⁻¹ • x‖) ^ N) * ‖iteratedFDeriv ℝ n ψ (R⁻¹ • x)‖ :=
      mul_le_mul hweight hderiv (norm_nonneg _) (by positivity)
    _ = 2 ^ N * ((1 + ‖R⁻¹ • x‖) ^ N * ‖iteratedFDeriv ℝ n ψ (R⁻¹ • x)‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hjet n hn _) (by positivity)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SchwartzOuterAnnulusSampling
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingNonlinearRemainder_zero _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalBall_apply _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The outer annulus in the uniform cutoff estimate

The radius-R annulus with L ≤ R ≤ 2L is reduced to a bounded dilation at
effective period one.  This covers the final annulus in a dyadic decomposition.
-/

open scoped SchwartzMap ContDiff

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem exists_outerSchwartzDilation_sampling_bound (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) :
    ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (ψ : 𝓢(E, ℂ)) (D : ℝ), 0 ≤ D →
      (∀ n ≤ N, ∀ x : E, (1 + ‖x‖) ^ N * ‖iteratedFDeriv ℝ n ψ x‖ ≤ D) →
      ∀ (L R : ℝ) (hL : 1 ≤ L) (hLR : L ≤ R), R ≤ 2 * L →
        ‖schwartzTorusSample a k L ha1 hk hL (radianFourierKernel
          (schwartzPhysicalDilation a R (by linarith) ψ))‖ ≤ C * D * L ^ (-a) := by
  obtain ⟨N, C, hC, hb⟩ := exists_schwartzTorusSample_physicalJet_bound a k ha1 hk
  refine ⟨N, C * 2 ^ N, mul_nonneg hC (by positivity), ?_⟩
  intro ψ D hD hjet L R hL hLR hR2L
  have hLp : 0 < L := by linarith
  have hRp : 0 < R := by linarith
  let σ := R / L
  have hσ : 1 ≤ σ := (le_div_iff₀ hLp).mpr (by simpa using hLR)
  have hσp : 0 < σ := by linarith
  have hσ2 : σ ≤ 2 := (div_le_iff₀ hLp).mpr hR2L
  let φ := schwartzPhysicalDilation a σ hσp ψ
  have hφ : ‖schwartzTorusSample a k 1 ha1 hk le_rfl (radianFourierKernel φ)‖ ≤
      C * (2 ^ N * D) :=
    hb φ (2 ^ N * D) (by positivity)
      (fun n hn x => schwartzPhysicalDilation_boundedRatio_jets a σ D ha hσ hσ2 hD
        ψ N hjet n hn x) 1 le_rfl
  have he : schwartzPhysicalDilation a R hRp ψ =
      schwartzPhysicalDilation a L hLp φ := by
    dsimp only [φ]
    rw [schwartzPhysicalDilation_comp]
    have hRσ : L * σ = R := by dsimp [σ]; field_simp
    simp only [hRσ]
  rw [he, radianFourierKernel_schwartzPhysicalDilation]
  have hs := schwartzTorusSample_homogeneousDilation_norm_le a k L L ha ha1 hk hL le_rfl
    (radianFourierKernel φ)
  simp only [div_self hLp.ne'] at hs
  exact hs.trans ((mul_le_mul_of_nonneg_left hφ (Real.rpow_nonneg hLp.le _)).trans_eq
    (by ring))

theorem cutoffProfileAnnulus_outer_rescale (a R L : ℝ) (χ κ : 𝓢(E, ℂ))
    (hκ : HasCompactSupport (κ : E → ℂ)) (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q) :
    cutoffProfileAnnulus a R L χ κ hκ Q hQ =
      schwartzScaledCutoff (R / (2 * L)) (schwartzDoubleScale χ)
        (homogeneousAnnulusPiece a R κ hκ Q hQ)
        (hκ.mul_right (f' := normalizedPhysicalProfile a R Q)) := by
  ext x
  change homogeneousAnnulusPiece a R κ hκ Q hQ x * χ ((R / L) • x) =
    homogeneousAnnulusPiece a R κ hκ Q hQ x *
      schwartzDoubleScale χ ((R / (2 * L)) • x)
  rw [schwartzDoubleScale_apply, smul_smul]
  have he : (2 : ℝ) * (R / (2 * L)) = R / L := by ring
  rw [he]

theorem exists_outerCutoffAnnulus_sampling_bound (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (χ κ : 𝓢(E, ℂ)) (hκ : HasCompactSupport (κ : E → ℂ))
    (hκann : ∀ x ∈ tsupport (κ : E → ℂ), (1 / 2 : ℝ) ≤ ‖x‖ ∧ ‖x‖ ≤ 2) :
    ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q)
      (D : ℝ), 0 ≤ D →
      (∀ n ≤ N, ∀ y : E, y ≠ 0 →
        ‖iteratedFDeriv ℝ n Q y‖ ≤ D * ‖y‖ ^ (-2 * a - (n : ℝ))) →
      ∀ (L R : ℝ) (hL : 1 ≤ L) (hLR : L ≤ R), R ≤ 2 * L →
        ‖schwartzTorusSample a k L ha1 hk hL (radianFourierKernel
          (schwartzPhysicalDilation a R (by linarith)
            (cutoffProfileAnnulus a R L χ κ hκ Q hQ)))‖ ≤ C * D * L ^ (-a) := by
  obtain ⟨N, C, hC, hb⟩ := exists_outerSchwartzDilation_sampling_bound a k ha ha1 hk
  let B := schwartzCutoffJetConstant (schwartzDoubleScale χ) N
  let A := homogeneousAnnulusJetConstant a κ N
  have hB : 0 ≤ B := schwartzCutoffJetConstant_nonneg _ _
  have hA : 0 ≤ A := homogeneousAnnulusJetConstant_nonneg _ _ _
  refine ⟨N, C * B * A, mul_nonneg (mul_nonneg hC hB) hA, ?_⟩
  intro Q hQ D hD hsymbol L R hL hLR hR2L
  have hLp : 0 < L := by linarith
  have hRp : 0 < R := by linarith
  have hδp : 0 < R / (2 * L) := by positivity
  have hδ1 : R / (2 * L) ≤ 1 := (div_le_one (by positivity)).mpr hR2L
  have hjet : ∀ n ≤ N, ∀ x : E, (1 + ‖x‖) ^ N *
      ‖iteratedFDeriv ℝ n (cutoffProfileAnnulus a R L χ κ hκ Q hQ) x‖ ≤ B * (A * D) := by
    intro n hn x
    rw [cutoffProfileAnnulus_outer_rescale]
    exact schwartzScaledCutoff_jet_bound (R / (2 * L)) (A * D) hδp hδ1
      (mul_nonneg hA hD) (schwartzDoubleScale χ)
      (homogeneousAnnulusPiece a R κ hκ Q hQ)
      (hκ.mul_right (f' := normalizedPhysicalProfile a R Q)) N
      (fun n hn x => homogeneousAnnulusPiece_jet_bound a R D ha hRp hD κ hκ hκann
        Q hQ N hsymbol n hn x) n hn x
  exact (hb (cutoffProfileAnnulus a R L χ κ hκ Q hQ) (B * (A * D))
    (mul_nonneg hB (mul_nonneg hA hD)) hjet L R hL hLR hR2L).trans_eq (by ring)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SchwartzProfileSampling
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingNonlinearRemainder_zero _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalBall_apply _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Uniform expanding-torus bound for the entire cutoff profile

Only finitely many symbol derivatives are required.  The proof includes the
compact core, all inner dyadic annuli, and the final outer annulus.
-/

open scoped SchwartzMap ContDiff

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

private theorem outer_annulus_decay (a L R : ℝ) (ha : 0 < a)
    (hL : 0 < L) (hR : 0 < R) (hR2 : R ≤ 2 * L) :
    L ^ (-a) ≤ 2 ^ a * R ^ (-a) := by
  have hp : (R / L) ^ a ≤ (2 : ℝ) ^ a :=
    Real.rpow_le_rpow (by positivity) ((div_le_iff₀ hL).mpr hR2) ha.le
  have he : (R / L) ^ a * R ^ (-a) = L ^ (-a) := by
    rw [Real.div_rpow hR.le hL.le, Real.rpow_neg hR.le, Real.rpow_neg hL.le]
    field_simp
  calc
    _ = (R / L) ^ a * R ^ (-a) := he.symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hp (Real.rpow_nonneg hR.le _)

theorem exists_cutoffProfile_sampling_bound (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (χ : 𝓢(E, ℂ)) (hχ : HasCompactSupport (χ : E → ℂ))
    (hχzero : ∀ y : E, 1 ≤ ‖y‖ → χ y = 0) :
    ∃ N : ℕ, ∀ (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q) (D : ℝ), 0 ≤ D →
      (∀ n ≤ N, ∀ y : E, y ≠ 0 →
        ‖iteratedFDeriv ℝ n Q y‖ ≤ D * ‖y‖ ^ (-2 * a - (n : ℝ))) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℝ) (hL : 1 ≤ L),
        ‖schwartzTorusSample a k L ha1 hk hL (radianFourierKernel
          (cutoffProfileSchwartz L (by linarith) χ hχ Q hQ))‖ ≤ C := by
  obtain ⟨N₁, C₁, hC₁, hb₁⟩ := exists_cutoffProfileAnnulus_sampling_bound a k ha ha1 hk
    χ homogeneousAnnulusCutoff homogeneousAnnulusCutoff_hasCompactSupport
    homogeneousAnnulusCutoff_support
  obtain ⟨N₂, C₂, hC₂, hb₂⟩ := exists_outerCutoffAnnulus_sampling_bound a k ha ha1 hk
    χ homogeneousAnnulusCutoff homogeneousAnnulusCutoff_hasCompactSupport
    homogeneousAnnulusCutoff_support
  refine ⟨max N₁ N₂, ?_⟩
  intro Q hQ D hD hsymbol
  obtain ⟨C₀, hC₀, hcore⟩ := exists_schwartzCore_sampling_bound a k ha1 hk χ
    (profileCoreSchwartz Q hQ) (profileCoreSchwartz_hasCompactSupport Q hQ)
  let B := max C₁ (2 ^ a * C₂)
  have hB : 0 ≤ B := hC₁.trans (le_max_left _ _)
  have hr : ‖(2 ^ (-a) : ℝ)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hden : 0 < 1 - (2 ^ (-a) : ℝ) := by
    have := lt_of_le_of_lt (le_abs_self (2 ^ (-a) : ℝ))
      (show |(2 ^ (-a) : ℝ)| < 1 by simpa only [Real.norm_eq_abs] using hr)
    linarith
  refine ⟨C₀ + B * D / (1 - 2 ^ (-a)), add_nonneg hC₀ (by positivity), ?_⟩
  intro L hL
  have hLp : 0 < L := by linarith
  let P := physicalSchwartzTorusSamplingLinear a k L ha1 hk hL
  let ψ : ℕ → 𝓢(E, ℂ) := fun j =>
    schwartzPhysicalDilation a ((2 : ℝ) ^ j) (by positivity)
      (cutoffProfileAnnulus a ((2 : ℝ) ^ j) L χ homogeneousAnnulusCutoff
        homogeneousAnnulusCutoff_hasCompactSupport Q hQ)
  have hψ (j : ℕ) : ‖P (ψ j)‖ ≤ (B * D) * (2 ^ (-a) : ℝ) ^ j := by
    have hRp : 0 < (2 : ℝ) ^ j := by positivity
    have hR : 1 ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
    have he : ((2 : ℝ) ^ j) ^ (-a) = (2 ^ (-a) : ℝ) ^ j :=
      (Real.rpow_pow_comm (by norm_num : (0 : ℝ) ≤ 2) _ _).symm
    by_cases hRL : (2 : ℝ) ^ j ≤ L
    · have h := hb₁ Q hQ D hD
        (fun n hn => hsymbol n (hn.trans (le_max_left _ _))) ((2 : ℝ) ^ j) L hR hRL
      change ‖P (ψ j)‖ ≤ C₁ * D * ((2 : ℝ) ^ j) ^ (-a) at h
      exact h.trans (by rw [he]; gcongr; exact le_max_left _ _)
    · by_cases hR2 : (2 : ℝ) ^ j ≤ 2 * L
      · have h := hb₂ Q hQ D hD
          (fun n hn => hsymbol n (hn.trans (le_max_right _ _))) L ((2 : ℝ) ^ j) hL
            (le_of_lt (lt_of_not_ge hRL)) hR2
        change ‖P (ψ j)‖ ≤ C₂ * D * L ^ (-a) at h
        calc
          _ ≤ C₂ * D * L ^ (-a) := h
          _ ≤ C₂ * D * (2 ^ a * ((2 : ℝ) ^ j) ^ (-a)) :=
            mul_le_mul_of_nonneg_left (outer_annulus_decay a L ((2 : ℝ) ^ j) ha hLp hRp hR2)
              (mul_nonneg hC₂ hD)
          _ = (2 ^ a * C₂) * D * ((2 : ℝ) ^ j) ^ (-a) := by ring
          _ ≤ B * D * ((2 : ℝ) ^ j) ^ (-a) := by gcongr; exact le_max_right _ _
          _ = _ := by rw [he]
      · have hz : ψ j = 0 := cutoffProfileAnnulus_zero_of_large_radius a ((2 : ℝ) ^ j) L
          hLp (le_of_lt (lt_of_not_ge hR2)) χ hχzero Q hQ
        rw [hz, map_zero, norm_zero]
        positivity
  obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt (2 * L) (by norm_num : (1 : ℝ) < 2)
  have hs : ‖P (∑ j ∈ Finset.range J, ψ j)‖ ≤ B * D / (1 - 2 ^ (-a)) := by
    rw [map_sum]
    calc
      _ ≤ ∑ j ∈ Finset.range J, ‖P (ψ j)‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range J, (B * D) * (2 ^ (-a) : ℝ) ^ j :=
        Finset.sum_le_sum (fun j _ => hψ j)
      _ ≤ ∑' j : ℕ, (B * D) * (2 ^ (-a) : ℝ) ^ j :=
        ((summable_geometric_of_norm_lt_one hr).mul_left (B * D)).sum_le_tsum _
          (fun j _ => by positivity)
      _ = _ := by rw [((hasSum_geometric_of_norm_lt_one hr).mul_left (B * D)).tsum_eq]; rfl
  rw [cutoffProfileSchwartz_dyadic_assembly a L hLp χ hχ hχzero Q hQ J hJ.le]
  change ‖P (_ + ∑ j ∈ Finset.range J, ψ j)‖ ≤ _
  rw [map_add]
  exact (norm_add_le _ _).trans (add_le_add (hcore L hL) hs)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_CutoffSymbolSampling
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Uniform sampling from the profile's finite symbol bounds -/

open scoped SchwartzMap ContDiff
namespace DefocusingNLS
local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem cutoffProfile_sampling_of_global_symbol (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (χ : 𝓢(E, ℂ)) (hχ : HasCompactSupport (χ : E → ℂ))
    (hχzero : ∀ y : E, 1 ≤ ‖y‖ → χ y = 0)
    (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q)
    (hsymbol : ∀ n : ℕ, ∃ D : ℝ, 0 ≤ D ∧ ∀ y : E, y ≠ 0 →
      ‖iteratedFDeriv ℝ n Q y‖ ≤ D * ‖y‖ ^ (-2 * a - (n : ℝ))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℝ) (hL : 1 ≤ L),
      ‖schwartzTorusSample a k L ha1 hk hL (radianFourierKernel
        (cutoffProfileSchwartz L (lt_of_lt_of_le zero_lt_one hL) χ hχ Q hQ))‖ ≤ C := by
  classical
  obtain ⟨N, hN⟩ := exists_cutoffProfile_sampling_bound a k ha ha1 hk χ hχ hχzero
  choose D hD hb using hsymbol
  let B := ∑ j ∈ Finset.range (N + 1), D j
  have hB : 0 ≤ B := Finset.sum_nonneg (fun j _ => hD j)
  apply hN Q hQ B hB
  intro j hj y hy
  apply (hb j y hy).trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact Finset.single_le_sum (fun i _ => hD i)
    (Finset.mem_range.mpr (by omega))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SchwartzCutoffDerivative
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The derivative of the cutoff contributes only an inverse-radius error -/

open Set Filter Topology
open scoped SchwartzMap LineDeriv ContDiff
namespace DefocusingNLS
local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem schwartzCutoff_lineDeriv_zero (χ : 𝓢(E, ℂ))
    (hχzero : ∀ y : E, 1 ≤ ‖y‖ → χ y = 0) (v : E) :
    ∀ y : E, 1 ≤ ‖y‖ → (∂_{v} χ) y = 0 := by
  have he : EqOn (fun y => (∂_{v} χ) y) (fun _ => 0) (Metric.closedBall (0 : E) 1)ᶜ := by
    intro y hy
    have hn : 1 < ‖y‖ := by simpa only [mem_compl_iff, Metric.mem_closedBall,
      dist_zero_right, not_le] using hy
    have hloc : (χ : E → ℂ) =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [((isOpen_lt continuous_const continuous_norm).mem_nhds hn)] with z hz
      exact hχzero z hz.le
    change fderiv ℝ (χ : E → ℂ) y v = 0
    rw [hloc.fderiv_eq]
    simp
  have hc := he.closure (∂_{v} χ).continuous continuous_const
  rw [closure_compl, interior_closedBall (0 : E) (by norm_num : (1 : ℝ) ≠ 0)] at hc
  intro y hy
  exact hc (by simpa only [mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] using hy)

theorem cutoffProfileSchwartz_lineDeriv (L : ℝ) (hL : 0 < L)
    (χ : 𝓢(E, ℂ)) (hχ : HasCompactSupport (χ : E → ℂ))
    (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q) (v : E) :
    ∂_{v} (cutoffProfileSchwartz L hL χ hχ Q hQ) =
      cutoffProfileSchwartz L hL χ hχ (cartesianDerivative v Q)
        (cartesianDerivative_contDiff Q hQ v) +
      L⁻¹ • cutoffProfileSchwartz L hL (∂_{v} χ)
        (schwartzCutoff_lineDeriv_compact χ hχ v) Q hQ := by
  ext y
  change fderiv ℝ (fun z => χ (L⁻¹ • z) * Q z) y v = _
  have hc : DifferentiableAt ℝ (fun z : E => χ (L⁻¹ • z)) y :=
    χ.differentiableAt.comp y (differentiableAt_id.const_smul L⁻¹)
  rw [fderiv_fun_mul hc (hQ.differentiable (by simp) y)]
  simp only [add_apply, smul_apply, smul_eq_mul,
    cutoffProfileSchwartz_apply,
    SchwartzMap.lineDerivOp_apply_eq_fderiv, cartesianDerivative]
  rw [fderiv_comp_smul]
  simp only [smul_apply, Complex.real_smul]
  ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SchwartzSampleLipschitz
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingNonlinearRemainder_zero _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalBall_apply _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Uniform Lipschitz bound for normalized translations of a cutoff profile -/

open Set
open scoped SchwartzMap LineDeriv ContDiff
namespace DefocusingNLS
local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem translated_schwartzSample_sub_norm_le (a k L : ℝ) (ha1 : a < 1)
    (hk : 8 < k) (hL : 1 ≤ L) (ψ : 𝓢(E, ℂ)) (v : E) :
    ‖sobolevTranslation (euclideanToTorus ((1 / L) • v))
        (physicalSchwartzTorusSamplingCLM a k L ha1 hk hL ψ) -
      physicalSchwartzTorusSamplingCLM a k L ha1 hk hL ψ‖ ≤
        ‖physicalSchwartzTorusSamplingCLM a k L ha1 hk hL (∂_{v} ψ)‖ := by
  let u := fun t : ℝ => sobolevTranslation (euclideanToTorus ((t / L) • v))
    (physicalSchwartzTorusSamplingCLM a k L ha1 hk hL ψ)
  let d := fun t : ℝ => sobolevTranslation (euclideanToTorus ((t / L) • v))
    (physicalSchwartzTorusSamplingCLM a k L ha1 hk hL (∂_{v} ψ))
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t (_ : t ∈ Icc (0 : ℝ) 1) =>
      (hasDerivAt_translated_schwartzSample a k L ha1 hk hL ψ v t).hasDerivWithinAt)
    (fun t (_ : t ∈ Icc (0 : ℝ) 1) => (sobolevTranslation _).norm_map _ |>.le)
    (convex_Icc (0 : ℝ) 1) (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num)
    (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num)
  have hzero : euclideanToTorus ((0 / L) • v) = 0 := by
    ext j
    simp [euclideanToTorus]
  simpa only [hzero, sobolevTranslation_zero, sub_zero, Real.norm_eq_abs,
    abs_one, mul_one] using h

theorem cutoffProfile_translation_lipschitz (a k : ℝ) (ha : 0 < a) (ha1 : a < 1)
    (hk : 8 < k) (χ : 𝓢(E, ℂ)) (hχ : HasCompactSupport (χ : E → ℂ))
    (hχzero : ∀ y : E, 1 ≤ ‖y‖ → χ y = 0)
    (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q)
    (hsymbol : ∀ n : ℕ, ∃ D : ℝ, 0 ≤ D ∧ ∀ y : E, y ≠ 0 →
      ‖iteratedFDeriv ℝ n Q y‖ ≤ D * ‖y‖ ^ (-2 * a - (n : ℝ))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℝ) (hL : 1 ≤ L) (v : E),
      let ψ := cutoffProfileSchwartz L (by linarith) χ hχ Q hQ
      ‖sobolevTranslation (euclideanToTorus ((1 / L) • v))
          (physicalSchwartzTorusSamplingCLM a k L ha1 hk hL ψ) -
        physicalSchwartzTorusSamplingCLM a k L ha1 hk hL ψ‖ ≤ C * ‖v‖ := by
  obtain ⟨B, hB, hb⟩ := cutoffProfile_sampling_of_global_symbol a (k + 1) ha ha1
    (by linarith) χ hχ hχzero Q hQ hsymbol
  refine ⟨(2 ^ (6 - a) + 1) * B, by positivity, ?_⟩
  intro L hL v ψ
  calc
    _ ≤ ‖physicalSchwartzTorusSamplingCLM a k L ha1 hk hL (∂_{v} ψ)‖ :=
      translated_schwartzSample_sub_norm_le a k L ha1 hk hL ψ v
    _ ≤ (2 ^ (6 - a) + 1) * ‖v‖ *
        ‖physicalSchwartzTorusSamplingCLM a (k + 1) L ha1 (by linarith) hL ψ‖ :=
      schwartzSample_directional_norm_le a k L ha ha1 hk hL ψ v
    _ ≤ (2 ^ (6 - a) + 1) * ‖v‖ * B := mul_le_mul_of_nonneg_left (hb L hL) (by positivity)
    _ = _ := by ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_WeakLinearCoordinates
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Linear coordinates of a weak limit -/

open Filter Topology

namespace DefocusingNLS

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem tendsto_finite_coordinates_of_weak [FiniteDimensional ℝ F]
    (A : E →L[ℝ] F) (u : ℕ → E) (v : E)
    (hweak : ∀ ℓ : E →L[ℝ] ℂ, Tendsto (fun n => ℓ (u n)) atTop (𝓝 (ℓ v))) :
    Tendsto (fun n => A (u n)) atTop (𝓝 (A v)) := by
  let e := (Module.finBasis ℝ F).equivFunL
  have hc : Tendsto (fun n => e (A (u n))) atTop (𝓝 (e (A v))) := by
    apply tendsto_pi_nhds.mpr
    intro i
    let d : E →L[ℝ] ℝ := (ContinuousLinearMap.proj i).comp (e.toContinuousLinearMap.comp A)
    have h := (Complex.continuous_re.tendsto _).comp (hweak (Complex.ofRealCLM.comp d))
    change Tendsto (fun n => Complex.re ((Complex.ofRealCLM.comp d) (u n))) atTop
      (𝓝 (Complex.re ((Complex.ofRealCLM.comp d) v))) at h
    simpa only [Function.comp_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
      Complex.ofReal_re, d, ContinuousLinearMap.proj_apply, ContinuousLinearEquiv.coe_coe] using h
  have h := e.symm.continuous.continuousAt.tendsto.comp hc
  change Tendsto (fun n => e.symm (e (A (u n)))) atTop (𝓝 (e.symm (e (A v)))) at h
  simpa only [e.symm_apply_apply] using h

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_CutoffDirectionalError
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Uniform bound for the cutoff's directional derivative term -/

open scoped SchwartzMap LineDeriv ContDiff
namespace DefocusingNLS
local notation "E" => EuclideanSpace ℝ (Fin 12)

private theorem cutoff_directional_sum (L : ℝ) (hL : 0 < L)
    (χ : 𝓢(E, ℂ)) (hχ : HasCompactSupport (χ : E → ℂ))
    (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q) (v : E) :
    cutoffProfileSchwartz L hL (∂_{v} χ) (schwartzCutoff_lineDeriv_compact χ hχ v) Q hQ =
      ∑ j : Fin 12, (v j) • cutoffProfileSchwartz L hL
        (∂_{(EuclideanSpace.basisFun (Fin 12) ℝ) j} χ)
        (schwartzCutoff_lineDeriv_compact χ hχ _) Q hQ := by
  ext y
  have hrep : (∑ j : Fin 12, v j • (EuclideanSpace.basisFun (Fin 12) ℝ) j) = v := by
    simpa only [EuclideanSpace.basisFun_repr] using (EuclideanSpace.basisFun (Fin 12) ℝ).sum_repr v
  have he := congrArg (fderiv ℝ (χ : E → ℂ) (L⁻¹ • y)) hrep
  simp only [map_sum, map_smul] at he
  simp only [cutoffProfileSchwartz_apply, sum_apply, smul_apply,
    SchwartzMap.lineDerivOp_apply_eq_fderiv, Complex.real_smul]
  rw [← he]
  simp only [Finset.sum_mul, Complex.real_smul, mul_assoc]

theorem cutoff_directional_sample_bound (a k : ℝ) (ha : 0 < a) (ha1 : a < 1)
    (hk : 8 < k) (χ : 𝓢(E, ℂ)) (hχ : HasCompactSupport (χ : E → ℂ))
    (hχzero : ∀ y : E, 1 ≤ ‖y‖ → χ y = 0)
    (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q)
    (hsymbol : ∀ n : ℕ, ∃ D : ℝ, 0 ≤ D ∧ ∀ y : E, y ≠ 0 →
      ‖iteratedFDeriv ℝ n Q y‖ ≤ D * ‖y‖ ^ (-2 * a - (n : ℝ))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℝ) (hL : 1 ≤ L) (v : E),
      ‖physicalSchwartzTorusSamplingCLM a k L ha1 hk hL
        (cutoffProfileSchwartz L (by linarith) (∂_{v} χ)
          (schwartzCutoff_lineDeriv_compact χ hχ v) Q hQ)‖ ≤ C * ‖v‖ := by
  classical
  have hb (j : Fin 12) := cutoffProfile_sampling_of_global_symbol a k ha ha1 hk
    (∂_{(EuclideanSpace.basisFun (Fin 12) ℝ) j} χ)
    (schwartzCutoff_lineDeriv_compact χ hχ _)
    (schwartzCutoff_lineDeriv_zero χ hχzero _) Q hQ hsymbol
  choose B hB hbound using hb
  refine ⟨∑ j, B j, Finset.sum_nonneg (fun j _ => hB j), ?_⟩
  intro L hL v
  rw [cutoff_directional_sum L (by linarith) χ hχ Q hQ v, map_sum]
  calc
    _ ≤ ∑ j : Fin 12, ‖physicalSchwartzTorusSamplingCLM a k L ha1 hk hL
        ((v j) • cutoffProfileSchwartz L (by linarith)
          (∂_{(EuclideanSpace.basisFun (Fin 12) ℝ) j} χ)
          (schwartzCutoff_lineDeriv_compact χ hχ _) Q hQ)‖ := norm_sum_le _ _
    _ ≤ ∑ j : Fin 12, ‖v‖ * B j := by
      apply Finset.sum_le_sum
      intro j _
      rw [ContinuousLinearMap.map_smul_of_tower, norm_smul]
      exact mul_le_mul (PiLp.norm_apply_le v j) (hbound j L hL)
        (norm_nonneg _) (norm_nonneg _)
    _ = _ := by rw [← Finset.mul_sum]; ring

theorem cutoff_directional_error_bound (a k : ℝ) (ha : 0 < a) (ha1 : a < 1)
    (hk : 8 < k) (χ : 𝓢(E, ℂ)) (hχ : HasCompactSupport (χ : E → ℂ))
    (hχzero : ∀ y : E, 1 ≤ ‖y‖ → χ y = 0)
    (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q)
    (hsymbol : ∀ n : ℕ, ∃ D : ℝ, 0 ≤ D ∧ ∀ y : E, y ≠ 0 →
      ‖iteratedFDeriv ℝ n Q y‖ ≤ D * ‖y‖ ^ (-2 * a - (n : ℝ))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℝ) (hL : 1 ≤ L) (v : E),
      ‖physicalSchwartzTorusSamplingCLM a k L ha1 hk hL
          (∂_{v} (cutoffProfileSchwartz L (by linarith) χ hχ Q hQ)) -
        physicalSchwartzTorusSamplingCLM a k L ha1 hk hL
          (cutoffProfileSchwartz L (by linarith) χ hχ (cartesianDerivative v Q)
            (cartesianDerivative_contDiff Q hQ v))‖ ≤ C / L * ‖v‖ := by
  obtain ⟨C, hC, hb⟩ := cutoff_directional_sample_bound a k ha ha1 hk χ hχ hχzero Q hQ hsymbol
  refine ⟨C, hC, ?_⟩
  intro L hL v
  rw [cutoffProfileSchwartz_lineDeriv L (by linarith) χ hχ Q hQ v, map_add,
    add_sub_cancel_left, ContinuousLinearMap.map_smul_of_tower, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (by linarith : 0 < L))]
  calc
    _ ≤ L⁻¹ * (C * ‖v‖) := mul_le_mul_of_nonneg_left (hb L hL v) (by positivity)
    _ = _ := by ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_CutoffTranslationTaylor
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # A uniform quadratic translation remainder for cutoff profiles -/

open scoped SchwartzMap LineDeriv ContDiff
namespace DefocusingNLS
local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem cutoffProfile_translation_taylor (a k : ℝ) (ha : 0 < a) (ha1 : a < 1)
    (hk : 8 < k) (χ : 𝓢(E, ℂ)) (hχ : HasCompactSupport (χ : E → ℂ))
    (hχzero : ∀ y : E, 1 ≤ ‖y‖ → χ y = 0)
    (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q)
    (hsymbol : ∀ n : ℕ, ∃ D : ℝ, 0 ≤ D ∧ ∀ y : E, y ≠ 0 →
      ‖iteratedFDeriv ℝ n Q y‖ ≤ D * ‖y‖ ^ (-2 * a - (n : ℝ))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℝ) (hL : 1 ≤ L) (v : E),
      let ψ := cutoffProfileSchwartz L (by linarith) χ hχ Q hQ
      ‖sobolevTranslation (euclideanToTorus ((1 / L) • v))
          (physicalSchwartzTorusSamplingCLM a k L ha1 hk hL ψ) -
        physicalSchwartzTorusSamplingCLM a k L ha1 hk hL ψ -
        physicalSchwartzTorusSamplingCLM a k L ha1 hk hL (∂_{v} ψ)‖ ≤ C * ‖v‖ ^ 2 := by
  obtain ⟨B, hB, hb⟩ := cutoffProfile_sampling_of_global_symbol a (k + 2) ha ha1
    (by linarith) χ hχ hχzero Q hQ hsymbol
  refine ⟨(2 ^ (6 - a) + 1) ^ 2 * B, by positivity, ?_⟩
  intro L hL v ψ
  calc
    _ ≤ ‖physicalSchwartzTorusSamplingCLM a k L ha1 hk hL (∂_{v} (∂_{v} ψ))‖ :=
      translated_schwartzSample_taylor a k L ha1 hk hL ψ v
    _ ≤ (2 ^ (6 - a) + 1) ^ 2 * ‖v‖ ^ 2 *
        ‖physicalSchwartzTorusSamplingCLM a (k + 2) L ha1 (by linarith) hL ψ‖ :=
      schwartzSample_secondDirectional_norm_le a k L ha ha1 hk hL ψ v
    _ ≤ (2 ^ (6 - a) + 1) ^ 2 * ‖v‖ ^ 2 * B :=
      mul_le_mul_of_nonneg_left (hb L hL) (by positivity)
    _ = _ := by ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_CutoffPhysicalTranslation
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Translation expansion with the actual physical profile direction -/

open scoped SchwartzMap LineDeriv ContDiff
namespace DefocusingNLS
local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem cutoffProfile_physical_translation_taylor (a k : ℝ) (ha : 0 < a) (ha1 : a < 1)
    (hk : 8 < k) (χ : 𝓢(E, ℂ)) (hχ : HasCompactSupport (χ : E → ℂ))
    (hχzero : ∀ y : E, 1 ≤ ‖y‖ → χ y = 0)
    (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q)
    (hsymbol : ∀ n : ℕ, ∃ D : ℝ, 0 ≤ D ∧ ∀ y : E, y ≠ 0 →
      ‖iteratedFDeriv ℝ n Q y‖ ≤ D * ‖y‖ ^ (-2 * a - (n : ℝ))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℝ) (hL : 1 ≤ L) (v : E),
      let ψ := cutoffProfileSchwartz L (by linarith) χ hχ Q hQ
      ‖sobolevTranslation (euclideanToTorus ((1 / L) • v))
          (physicalSchwartzTorusSamplingCLM a k L ha1 hk hL ψ) -
        physicalSchwartzTorusSamplingCLM a k L ha1 hk hL ψ -
        physicalSchwartzTorusSamplingCLM a k L ha1 hk hL
          (cutoffProfileSchwartz L (by linarith) χ hχ (cartesianDerivative v Q)
            (cartesianDerivative_contDiff Q hQ v))‖ ≤ C * (‖v‖ ^ 2 + ‖v‖ / L) := by
  obtain ⟨B, hB, hb⟩ := cutoffProfile_translation_taylor a k ha ha1 hk χ hχ hχzero Q hQ hsymbol
  obtain ⟨D, hD, hd⟩ := cutoff_directional_error_bound a k ha ha1 hk χ hχ hχzero Q hQ hsymbol
  refine ⟨B + D, add_nonneg hB hD, ?_⟩
  intro L hL v ψ
  let u := sobolevTranslation (euclideanToTorus ((1 / L) • v))
    (physicalSchwartzTorusSamplingCLM a k L ha1 hk hL ψ) -
      physicalSchwartzTorusSamplingCLM a k L ha1 hk hL ψ
  let d := physicalSchwartzTorusSamplingCLM a k L ha1 hk hL (∂_{v} ψ)
  let f := physicalSchwartzTorusSamplingCLM a k L ha1 hk hL
    (cutoffProfileSchwartz L (by linarith) χ hχ (cartesianDerivative v Q)
      (cartesianDerivative_contDiff Q hQ v))
  change ‖u - f‖ ≤ _
  calc
    _ ≤ ‖u - d‖ + ‖d - f‖ := norm_sub_le_norm_sub_add_norm_sub u d f
    _ ≤ B * ‖v‖ ^ 2 + D / L * ‖v‖ := add_le_add (hb L hL v) (hd L hL v)
    _ ≤ _ := by
      have h1 := mul_nonneg hB (show 0 ≤ ‖v‖ / L by positivity)
      have h2 := mul_nonneg hD (sq_nonneg ‖v‖)
      simp only [div_eq_mul_inv] at *
      nlinarith

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_CutoffProfileModeDerivative
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalBall_apply _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Time derivative of the actual cutoff-profile Fourier coefficients

The physical volume factor disappears after rescaling to the fixed cutoff.
Differentiating then takes place on a fixed compact support.
-/

open MeasureTheory
open scoped SchwartzMap ContDiff

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem cutoffProfile_coefficient_fixed_scale (R : ℝ) (hR : 0 < R)
    (χ : 𝓢(E, ℂ)) (hχ : HasCompactSupport (χ : E → ℂ))
    (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q) (n : frequencyLattice) :
    schwartzLatticeCoefficient R (radianFourierKernel (cutoffProfileSchwartz R hR χ hχ Q hQ)) n =
      schwartzLatticeCoefficient 1 (radianFourierKernel (compactDilationFamily χ hχ Q hQ R)) n := by
  have he : cutoffProfileSchwartz R hR χ hχ Q hQ =
      schwartzPhysicalDilation 0 R hR (compactDilationFamily χ hχ Q hQ R) := by
    ext x
    simp only [cutoffProfileSchwartz_apply, schwartzPhysicalDilation_apply,
      compactDilationFamily_apply, mul_zero, Real.rpow_zero, Complex.ofReal_one,
      one_mul, smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
  rw [he, radianFourierKernel_schwartzPhysicalDilation,
    schwartzLatticeCoefficient_homogeneousDilation 0 R R hR hR]
  simp only [mul_zero, Real.rpow_zero, Complex.ofReal_one,
    one_mul, div_self hR.ne']

private theorem hasDerivAt_radius (L s : ℝ) :
    HasDerivAt (expandingRadius L) (expandingRadius L s / 2) s := by
  change HasDerivAt (fun t : ℝ => L * Real.exp (t / 2)) _ s
  apply (((hasDerivAt_id s).div_const 2).exp.const_mul L).congr_deriv
  dsimp only [expandingRadius, id_eq]
  ring

/-- An exact scalar Fourier-mode derivative at every real time. -/
theorem hasDerivAt_cutoffProfile_coefficient (L s : ℝ) (hL : 0 < L)
    (χ : 𝓢(E, ℂ)) (hχ : HasCompactSupport (χ : E → ℂ))
    (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q) (n : frequencyLattice) :
    HasDerivAt
      (fun t => schwartzLatticeCoefficient (expandingRadius L t)
        (radianFourierKernel (cutoffProfileSchwartz (expandingRadius L t)
          (positive_radius L _ hL) χ hχ Q hQ)) n)
      ((((2 * Real.pi) ^ (12 : ℕ))⁻¹ : ℝ) *
        radianFourierIntegral (fun x => χ x *
          fderiv ℝ Q ((expandingRadius L s) • x) ((expandingRadius L s / 2) • x))
          (n : E)) s := by
  let F : ℝ → E → ℂ := fun t x => χ x * Q ((expandingRadius L t) • x)
  let Fd : ℝ → E → ℂ := fun t x => χ x *
    fderiv ℝ Q ((expandingRadius L t) • x) ((expandingRadius L t / 2) • x)
  have hRc : Continuous (expandingRadius L) := by unfold expandingRadius; fun_prop
  have harg : Continuous (fun p : ℝ × E => (expandingRadius L p.1) • p.2) :=
    (hRc.comp continuous_fst).smul continuous_snd
  have hFc : Continuous (Function.uncurry F) :=
    (χ.continuous.comp continuous_snd).mul (hQ.continuous.comp harg)
  have hFdc : Continuous (Function.uncurry Fd) :=
    (χ.continuous.comp continuous_snd).mul
      (((contDiff_infty_iff_fderiv.mp hQ).2.continuous.comp harg).clm_apply
        (((hRc.comp continuous_fst).div_const 2).smul continuous_snd))
  have hd (t : ℝ) (x : E) : HasDerivAt (fun u => F u x) (Fd t x) t :=
    (((hQ.differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top) _).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_radius L t).smul_const x)).const_mul (χ x))
  have hz (_t : ℝ) (x : E) (hx : x ∉ tsupport (χ : E → ℂ)) : χ x = 0 :=
    image_eq_zero_of_notMem_tsupport hx
  have h := (hasDerivAt_compactFamily_fourier F Fd hFc hFdc
    (tsupport (χ : E → ℂ)) hχ
    (fun t x hx => by dsimp [F]; rw [hz t x hx, zero_mul])
    (fun t x hx => by dsimp [Fd]; rw [hz t x hx, zero_mul]) hd s (n : E)).const_mul
      ((((2 * Real.pi) ^ (12 : ℕ))⁻¹ : ℝ) : ℂ)
  have he (t : ℝ) :
      schwartzLatticeCoefficient (expandingRadius L t)
        (radianFourierKernel (cutoffProfileSchwartz (expandingRadius L t)
          (positive_radius L _ hL) χ hχ Q hQ)) n =
      ((((2 * Real.pi) ^ (12 : ℕ))⁻¹ : ℝ) : ℂ) * radianFourierIntegral (F t) (n : E) := by
    rw [cutoffProfile_coefficient_fixed_scale]
    simp only [schwartzLatticeCoefficient, mul_one, inv_one, one_smul,
      radianFourierKernel_apply, F]
    rfl
  simpa only [he, Fd] using h

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_FixedCutoffProfileDerivative
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Strong differentiation of the cutoff profile in a fixed torus norm -/

open Set Filter Topology
open scoped SchwartzMap ContDiff
namespace DefocusingNLS
local notation "E" => EuclideanSpace ℝ (Fin 12)
local notation "Radius" => {L : ℝ // 1 ≤ L}

theorem fixedCutoffProfile_coordinate (a k : ℝ) (ha : 0 < a)
    (ha1 : a < 1) (hk : 8 < k) (M : Radius)
    (χ : 𝓢(E, ℂ)) (hχ : HasCompactSupport (χ : E → ℂ))
    (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q) (R : ℝ) (n : frequencyLattice) :
    fixedCutoffProfile a k ha ha1 hk M χ hχ Q hQ R n =
      (expandingSobolevWeight a k M.1 n : ℂ) *
        schwartzLatticeCoefficient 1 (radianFourierKernel (compactDilationFamily χ hχ Q hQ R)) n := by
  change (expandingScaleRatio a k 1 M.1 n : ℂ) *
    ((expandingSobolevWeight a k 1 n : ℂ) * _) = _
  unfold expandingScaleRatio
  rw [Complex.ofReal_div, ← mul_assoc, div_mul_cancel₀ _
    (Complex.ofReal_ne_zero.mpr (expandingSobolevWeight_pos a k 1 le_rfl n).ne')]
  rfl

theorem continuous_fixedCutoffProfile (a k : ℝ) (ha : 0 < a)
    (ha1 : a < 1) (hk : 8 < k) (M : Radius)
    (χ : 𝓢(E, ℂ)) (hχ : HasCompactSupport (χ : E → ℂ))
    (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q) :
    Continuous (fixedCutoffProfile a k ha ha1 hk M χ hχ Q hQ) :=
  (expandingScaleTransfer a k 1 M.1 ha hk le_rfl M.2).continuous.comp
    ((physicalSchwartzTorusSamplingCLM a k 1 ha1 hk le_rfl).continuous.comp
      (continuous_compactDilationFamily χ hχ Q hQ))

attribute [local irreducible] fixedCutoffProfile expandingScaleTransfer

theorem hasDerivAt_fixedCutoffProfile_logRadius (a k : ℝ) (ha : 0 < a)
    (ha1 : a < 1) (hk : 8 < k) (M : Radius)
    (χ : 𝓢(E, ℂ)) (hχ : HasCompactSupport (χ : E → ℂ))
    (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q) (L s : ℝ) (hL : 0 < L) :
    HasDerivAt (fun t => fixedCutoffProfile a k ha ha1 hk M χ hχ Q hQ (expandingRadius L t))
      (fixedCutoffProfile a k ha ha1 hk M χ hχ (cartesianTransport Q)
        (cartesianTransport_contDiff Q hQ) (expandingRadius L s)) s := by
  let u := fun t => fixedCutoffProfile a k ha ha1 hk M χ hχ Q hQ (expandingRadius L t)
  let v := fun t => fixedCutoffProfile a k ha ha1 hk M χ hχ (cartesianTransport Q)
    (cartesianTransport_contDiff Q hQ) (expandingRadius L t)
  have hRc : Continuous (expandingRadius L) := by unfold expandingRadius; fun_prop
  have hv : Continuous v := (continuous_fixedCutoffProfile a k ha ha1 hk M χ hχ
    (cartesianTransport Q) (cartesianTransport_contDiff Q hQ)).comp hRc
  apply hasDerivAt_fourierL2_of_coordinates u v (s - 1) (s + 1) s hv.continuousOn _
    (by constructor <;> linarith)
  intro t _ n
  have hc := (hasDerivAt_cutoffProfile_coefficient L t hL χ hχ Q hQ n).const_mul
    (expandingSobolevWeight a k M.1 n : ℂ)
  have he (r : ℝ) : schwartzLatticeCoefficient (expandingRadius L r)
      (radianFourierKernel (cutoffProfileSchwartz (expandingRadius L r)
        (mul_pos hL (Real.exp_pos _)) χ hχ Q hQ)) n =
      schwartzLatticeCoefficient 1 (radianFourierKernel
        (compactDilationFamily χ hχ Q hQ (expandingRadius L r))) n :=
    cutoffProfile_coefficient_fixed_scale _ _ χ hχ Q hQ n
  have hd : (((2 * Real.pi) ^ (12 : ℕ))⁻¹ : ℝ) *
      radianFourierIntegral (fun x => χ x * fderiv ℝ Q (expandingRadius L t • x)
        ((expandingRadius L t / 2) • x)) (n : E) =
      schwartzLatticeCoefficient 1 (radianFourierKernel
        (compactDilationFamily χ hχ (cartesianTransport Q)
          (cartesianTransport_contDiff Q hQ) (expandingRadius L t))) n := by
    have harg (x : E) : (expandingRadius L t / 2) • x =
        (1 / 2 : ℝ) • (expandingRadius L t • x) := by
      rw [smul_smul]
      congr 1
      ring
    simp only [schwartzLatticeCoefficient, mul_one, inv_one, one_smul,
      radianFourierKernel_apply, harg]
    rfl
  simpa only [he, hd, u, v, fixedCutoffProfile_coordinate] using hc

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_FixedCutoffProfileBound
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Uniform cutoff-profile estimates in a nearby fixed radius -/

open scoped SchwartzMap ContDiff
namespace DefocusingNLS
local notation "E" => EuclideanSpace ℝ (Fin 12)
local notation "Radius" => {L : ℝ // 1 ≤ L}

attribute [local irreducible] fixedCutoffProfile expandingNearbyTransfer

theorem fixedCutoffProfile_eq_transfer (a k : ℝ) (ha : 0 < a)
    (ha1 : a < 1) (hk : 8 < k) (M R : Radius)
    (χ : 𝓢(E, ℂ)) (hχ : HasCompactSupport (χ : E → ℂ))
    (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q) :
    fixedCutoffProfile a k ha ha1 hk M χ hχ Q hQ R.1 =
      expandingNearbyTransfer a k ha hk R M
        (schwartzTorusSample a k R.1 ha1 hk R.2
          (radianFourierKernel (cutoffProfileSchwartz R.1
            (lt_of_lt_of_le zero_lt_one R.2) χ hχ Q hQ))) := by
  ext n
  rw [fixedCutoffProfile_coordinate, expandingNearbyTransfer_apply]
  change (expandingSobolevWeight a k M.1 n : ℂ) * _ =
    ((expandingSobolevWeight a k M.1 n / expandingSobolevWeight a k R.1 n : ℝ) : ℂ) *
      ((expandingSobolevWeight a k R.1 n : ℂ) *
        schwartzLatticeCoefficient R.1
          (radianFourierKernel (cutoffProfileSchwartz R.1 _ χ hχ Q hQ)) n)
  rw [cutoffProfile_coefficient_fixed_scale, Complex.ofReal_div, ← mul_assoc,
    div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (expandingSobolevWeight_pos a k R.1 R.2 n).ne')]

theorem fixedCutoffProfile_norm_le (a k : ℝ) (ha : 0 < a)
    (ha1 : a < 1) (hk : 8 < k) (M R : Radius)
    (hMR : M.1 ≤ 2 * R.1) (hRM : R.1 ≤ 2 * M.1)
    (χ : 𝓢(E, ℂ)) (hχ : HasCompactSupport (χ : E → ℂ))
    (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q) (B : ℝ)
    (hB : ‖schwartzTorusSample a k R.1 ha1 hk R.2
      (radianFourierKernel (cutoffProfileSchwartz R.1
        (lt_of_lt_of_le zero_lt_one R.2) χ hχ Q hQ))‖ ≤ B) :
    ‖fixedCutoffProfile a k ha ha1 hk M χ hχ Q hQ R.1‖ ≤
      (2 ^ a + 2 ^ (k - 6)) * B := by
  rw [fixedCutoffProfile_eq_transfer]
  exact ((expandingNearbyTransfer a k ha hk R M).le_opNorm _).trans
    (mul_le_mul (expandingNearbyTransfer_norm_le a k ha hk R M hMR hRM)
      hB (norm_nonneg _) (by positivity))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_FixedCutoffProfileIdentity
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalBall_apply _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The fixed-norm profile agrees with physical sampling at its own radius -/

open scoped SchwartzMap ContDiff
namespace DefocusingNLS
local notation "E" => EuclideanSpace ℝ (Fin 12)
local notation "Radius" => {L : ℝ // 1 ≤ L}

theorem fixedCutoffProfile_self (a k : ℝ) (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (L : Radius) (χ : 𝓢(E, ℂ)) (hχ : HasCompactSupport (χ : E → ℂ))
    (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q) :
    fixedCutoffProfile a k ha ha1 hk L χ hχ Q hQ L.1 =
      physicalSchwartzTorusSamplingCLM a k L.1 ha1 hk L.2
        (cutoffProfileSchwartz L.1 (by linarith [L.2]) χ hχ Q hQ) := by
  rw [fixedCutoffProfile_eq_transfer]
  ext n
  rw [expandingNearbyTransfer_apply, div_self (expandingSobolevWeight_pos a k L.1 L.2 n).ne']
  simp

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_FixedCutoffProfileTaylor
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Uniform logarithmic-radius Taylor expansion of the actual cutoff profile -/

open Set
open scoped SchwartzMap ContDiff
namespace DefocusingNLS
local notation "E" => EuclideanSpace ℝ (Fin 12)
local notation "Radius" => {L : ℝ // 1 ≤ L}

private theorem logarithmicRadius_nearby (L t : ℝ) (hL : 2 ≤ L)
    (ht : |t| ≤ 2 * Real.log 2) :
    1 ≤ expandingRadius L t ∧ L ≤ 2 * expandingRadius L t ∧
      expandingRadius L t ≤ 2 * L := by
  have hlo : (1 / 2 : ℝ) ≤ Real.exp (t / 2) := by
    have h := Real.exp_le_exp.mpr (show -Real.log 2 ≤ t / 2 by linarith [(abs_le.mp ht).1])
    simpa only [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div] using h
  have hhi : Real.exp (t / 2) ≤ 2 := by
    have h := Real.exp_le_exp.mpr (show t / 2 ≤ Real.log 2 by linarith [(abs_le.mp ht).2])
    simpa only [Real.exp_log (by norm_num : (0 : ℝ) < 2)] using h
  dsimp only [expandingRadius]
  constructor
  · nlinarith
  constructor <;> nlinarith

theorem fixedCutoffProfile_logRadius_taylor (a k : ℝ) (ha : 0 < a)
    (ha1 : a < 1) (hk : 8 < k) (L : Radius) (hL : 2 ≤ L.1)
    (χ : 𝓢(E, ℂ)) (hχ : HasCompactSupport (χ : E → ℂ))
    (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q) (B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ R : Radius, ‖schwartzTorusSample a k R.1 ha1 hk R.2
      (radianFourierKernel (cutoffProfileSchwartz R.1
        (lt_of_lt_of_le zero_lt_one R.2) χ hχ
        (cartesianTransport (cartesianTransport Q))
        (cartesianTransport_contDiff _ (cartesianTransport_contDiff Q hQ))))‖ ≤ B)
    (t : ℝ) (ht : |t| ≤ 2 * Real.log 2) :
    ‖fixedCutoffProfile a k ha ha1 hk L χ hχ Q hQ (expandingRadius L.1 t) -
      fixedCutoffProfile a k ha ha1 hk L χ hχ Q hQ L.1 -
      t • fixedCutoffProfile a k ha ha1 hk L χ hχ (cartesianTransport Q)
        (cartesianTransport_contDiff Q hQ) L.1‖ ≤
      ((2 ^ a + 2 ^ (k - 6)) * B) * |t| ^ 2 := by
  let Q₁ := cartesianTransport Q
  let hQ₁ := cartesianTransport_contDiff Q hQ
  let Q₂ := cartesianTransport Q₁
  let hQ₂ := cartesianTransport_contDiff Q₁ hQ₁
  let u := fun s => fixedCutoffProfile a k ha ha1 hk L χ hχ Q hQ (expandingRadius L.1 s)
  let v := fun s => fixedCutoffProfile a k ha ha1 hk L χ hχ Q₁ hQ₁ (expandingRadius L.1 s)
  let w := fun s => fixedCutoffProfile a k ha ha1 hk L χ hχ Q₂ hQ₂ (expandingRadius L.1 s)
  have h := normedCurve_firstOrder_bound u v w (2 * Real.log 2)
    ((2 ^ a + 2 ^ (k - 6)) * B) (by positivity)
    (fun s _ => hasDerivAt_fixedCutoffProfile_logRadius a k ha ha1 hk L χ hχ Q hQ L.1 s (by linarith))
    (fun s _ => hasDerivAt_fixedCutoffProfile_logRadius a k ha ha1 hk L χ hχ Q₁ hQ₁ L.1 s (by linarith))
    (fun s hs => by
      obtain ⟨hR, hLR, hRL⟩ := logarithmicRadius_nearby L.1 s hL (abs_le.mpr hs)
      exact fixedCutoffProfile_norm_le a k ha ha1 hk L ⟨expandingRadius L.1 s, hR⟩
        hLR hRL χ hχ Q₂ hQ₂ B (hb _)) t ht
  simpa only [u, v, expandingRadius, zero_div, Real.exp_zero, mul_one] using h

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_CartesianTransportSymbol
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Dilation transport preserves the finite-order symbol bounds -/

open scoped ContDiff
namespace DefocusingNLS
local notation "E" => EuclideanSpace ℝ (Fin 12)

private theorem halfIdentity_fderiv :
    fderiv ℝ (fun y : E => (1 / 2 : ℝ) • y) =
      fun _ => (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ E := by
  funext x
  exact ((hasFDerivAt_id x).const_smul (1 / 2 : ℝ)).fderiv

private theorem halfIdentity_higher_norm (j : ℕ) (hj : 2 ≤ j) (x : E) :
    ‖iteratedFDeriv ℝ j (fun y : E => (1 / 2 : ℝ) • y) x‖ = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [show 2 + n = (n + 1) + 1 by omega, ← norm_iteratedFDeriv_fderiv,
    halfIdentity_fderiv, iteratedFDeriv_succ_const]
  simp only [Pi.zero_apply, norm_zero]

private theorem halfIdentity_first_norm (x : E) :
    ‖iteratedFDeriv ℝ 1 (fun y : E => (1 / 2 : ℝ) • y) x‖ ≤ 1 := by
  rw [norm_iteratedFDeriv_one, halfIdentity_fderiv, norm_smul]
  norm_num

private theorem halfIdentity_zero_norm (x : E) :
    ‖iteratedFDeriv ℝ 0 (fun y : E => (1 / 2 : ℝ) • y) x‖ ≤ ‖x‖ := by
  rw [norm_iteratedFDeriv_zero, norm_smul]
  norm_num
  linarith [norm_nonneg x]

theorem cartesianTransport_global_symbol (a : ℝ) (Q : E → ℂ)
    (hQ : ContDiff ℝ ∞ Q)
    (hsymbol : ∀ n : ℕ, ∃ D : ℝ, 0 ≤ D ∧ ∀ y : E, y ≠ 0 →
      ‖iteratedFDeriv ℝ n Q y‖ ≤ D * ‖y‖ ^ (-2 * a - (n : ℝ))) :
    ∀ n : ℕ, ∃ D : ℝ, 0 ≤ D ∧ ∀ y : E, y ≠ 0 →
      ‖iteratedFDeriv ℝ n (cartesianTransport Q) y‖ ≤ D * ‖y‖ ^ (-2 * a - (n : ℝ)) := by
  intro n
  obtain ⟨D₀, hD₀, hb₀⟩ := hsymbol n
  obtain ⟨D₁, hD₁, hb₁⟩ := hsymbol (n + 1)
  let D := max D₀ D₁
  let C := ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ)
  refine ⟨C * D, mul_nonneg (Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _))
    (hD₀.trans (le_max_left _ _)), ?_⟩
  intro y hy
  have hyr : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hprod := norm_iteratedFDeriv_clm_apply (contDiff_infty_iff_fderiv.mp hQ).2
    (contDiff_id.const_smul (1 / 2 : ℝ)) y (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top : (n : ℕ∞ω) ≤ ∞)
  simp only [id_eq] at hprod
  change ‖iteratedFDeriv ℝ n (cartesianTransport Q) y‖ ≤ _ at hprod
  apply hprod.trans
  calc
    _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (D * ‖y‖ ^ (-2 * a - (n : ℝ))) := by
      apply Finset.sum_le_sum
      intro i hi
      have hin : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      by_cases h0 : n - i = 0
      · have hi_eq : i = n := by omega
        subst i
        rw [Nat.sub_self]
        have hb : ‖iteratedFDeriv ℝ n (fderiv ℝ Q) y‖ ≤ D * ‖y‖ ^ (-2 * a - ((n + 1 : ℕ) : ℝ)) := by
          rw [norm_iteratedFDeriv_fderiv]
          exact (hb₁ y hy).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
        calc
          _ ≤ (n.choose n : ℝ) * (D * ‖y‖ ^ (-2 * a - ((n + 1 : ℕ) : ℝ))) * ‖y‖ :=
            mul_le_mul (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _))
              (halfIdentity_zero_norm y) (norm_nonneg _) (by positivity)
          _ = _ := by
            have hp : ‖y‖ ^ (-2 * a - ((n + 1 : ℕ) : ℝ)) * ‖y‖ = ‖y‖ ^ (-2 * a - (n : ℝ)) := by
              calc
                _ = ‖y‖ ^ (-2 * a - ((n + 1 : ℕ) : ℝ)) * ‖y‖ ^ (1 : ℝ) := by
                  rw [Real.rpow_one]
                _ = ‖y‖ ^ (-2 * a - ((n + 1 : ℕ) : ℝ) + 1) := (Real.rpow_add hyr _ _).symm
                _ = _ := by congr 1; push_cast <;> ring
            rw [mul_assoc, mul_assoc, hp]
      · by_cases h1 : n - i = 1
        · have hi_eq : i + 1 = n := by omega
          rw [h1]
          have hb : ‖iteratedFDeriv ℝ i (fderiv ℝ Q) y‖ ≤ D * ‖y‖ ^ (-2 * a - (n : ℝ)) := by
            rw [norm_iteratedFDeriv_fderiv, hi_eq]
            exact (hb₀ y hy).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
          calc
            _ ≤ (n.choose i : ℝ) * (D * ‖y‖ ^ (-2 * a - (n : ℝ))) * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _))
                (halfIdentity_first_norm y) (norm_nonneg _) (by positivity)
            _ = _ := mul_one _
        · rw [halfIdentity_higher_norm (n - i) (by omega) y, mul_zero]
          positivity
    _ = C * D * ‖y‖ ^ (-2 * a - (n : ℝ)) := by
      rw [← Finset.sum_mul]
      dsimp only [C]
      ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_CutoffMixedTaylor
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalBall_apply _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Uniform joint time and translation expansion in the physical symmetry directions -/

open scoped SchwartzMap ContDiff
namespace DefocusingNLS
local notation "E" => EuclideanSpace ℝ (Fin 12)
local notation "Radius" => {L : ℝ // 1 ≤ L}

theorem cutoffProfile_mixed_taylor (a k : ℝ) (ha : 0 < a) (ha1 : a < 1)
    (hk : 8 < k) (χ : 𝓢(E, ℂ)) (hχ : HasCompactSupport (χ : E → ℂ))
    (hχzero : ∀ y : E, 1 ≤ ‖y‖ → χ y = 0)
    (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q)
    (hsymbol : ∀ n : ℕ, ∃ D : ℝ, 0 ≤ D ∧ ∀ y : E, y ≠ 0 →
      ‖iteratedFDeriv ℝ n Q y‖ ≤ D * ‖y‖ ^ (-2 * a - (n : ℝ))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : Radius), 2 ≤ L.1 → ∀ (t : ℝ) (v : E),
      |t| ≤ 2 * Real.log 2 →
      ‖sobolevTranslation (euclideanToTorus ((1 / L.1) • v))
          (fixedCutoffProfile a k ha ha1 hk L χ hχ Q hQ (expandingRadius L.1 t)) -
        fixedCutoffProfile a k ha ha1 hk L χ hχ Q hQ L.1 -
        t • fixedCutoffProfile a k ha ha1 hk L χ hχ (cartesianTransport Q)
          (cartesianTransport_contDiff Q hQ) L.1 -
        fixedCutoffProfile a k ha ha1 hk L χ hχ (cartesianDerivative v Q)
          (cartesianDerivative_contDiff Q hQ v) L.1‖ ≤
        C * (|t| ^ 2 + ‖v‖ ^ 2 + ‖v‖ / L.1) := by
  have hT := cartesianTransport_global_symbol a Q hQ hsymbol
  have hTT := cartesianTransport_global_symbol a (cartesianTransport Q)
    (cartesianTransport_contDiff Q hQ) hT
  obtain ⟨B, hB, hb⟩ := cutoffProfile_sampling_of_global_symbol a k ha ha1 hk χ hχ hχzero
    (cartesianTransport (cartesianTransport Q))
    (cartesianTransport_contDiff _ (cartesianTransport_contDiff Q hQ)) hTT
  obtain ⟨A, hA, hspace⟩ := cutoffProfile_physical_translation_taylor a k ha ha1 hk χ hχ
    hχzero Q hQ hsymbol
  obtain ⟨D, hD, hshift⟩ := cutoffProfile_translation_lipschitz a k ha ha1 hk χ hχ hχzero
    (cartesianTransport Q) (cartesianTransport_contDiff Q hQ) hT
  let B' := (2 ^ a + 2 ^ (k - 6)) * B
  have hB' : 0 ≤ B' := by dsimp [B'] <;> positivity
  refine ⟨B' + A + D, by positivity, ?_⟩
  intro L hL t v ht
  let u := fixedCutoffProfile a k ha ha1 hk L χ hχ Q hQ (expandingRadius L.1 t)
  let q := fixedCutoffProfile a k ha ha1 hk L χ hχ Q hQ L.1
  let d := fixedCutoffProfile a k ha ha1 hk L χ hχ (cartesianTransport Q)
    (cartesianTransport_contDiff Q hQ) L.1
  let f := fixedCutoffProfile a k ha ha1 hk L χ hχ (cartesianDerivative v Q)
    (cartesianDerivative_contDiff Q hQ v) L.1
  let S := (sobolevTranslation (euclideanToTorus ((1 / L.1) • v))).toContinuousLinearMap
  have htime : ‖u - q - t • d‖ ≤ B' * |t| ^ 2 :=
    fixedCutoffProfile_logRadius_taylor a k ha ha1 hk L hL χ hχ Q hQ B hB
      (fun R => hb R.1 R.2) t ht
  have htrans : ‖S q - q - f‖ ≤ A * (‖v‖ ^ 2 + ‖v‖ / L.1) := by
    simpa only [S, LinearIsometry.coe_toContinuousLinearMap, q, f, fixedCutoffProfile_self] using hspace L.1 L.2 v
  have htd : ‖S d - d‖ ≤ D * ‖v‖ := by
    simpa only [S, LinearIsometry.coe_toContinuousLinearMap, d, fixedCutoffProfile_self] using hshift L.1 L.2 v
  have he : S u - q - t • d - f =
      S (u - q - t • d) + (S q - q - f) + t • (S d - d) := by
    simp only [map_sub, ContinuousLinearMap.map_smul_of_tower, smul_sub]
    abel
  change ‖S u - q - t • d - f‖ ≤ _
  rw [he]
  calc
    _ ≤ ‖S (u - q - t • d)‖ + ‖S q - q - f‖ + ‖t • (S d - d)‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ = ‖u - q - t • d‖ + ‖S q - q - f‖ + |t| * ‖S d - d‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      simp only [S, LinearIsometry.coe_toContinuousLinearMap, LinearIsometry.norm_map]
    _ ≤ B' * |t| ^ 2 + A * (‖v‖ ^ 2 + ‖v‖ / L.1) + |t| * (D * ‖v‖) :=
      add_le_add (add_le_add htime htrans) (mul_le_mul_of_nonneg_left htd (abs_nonneg _))
    _ ≤ _ := by
      have hm := mul_nonneg hD (sq_nonneg (|t| - ‖v‖))
      have hp : 0 ≤ ‖v‖ / L.1 := by positivity
      have h1 := mul_nonneg hB' (add_nonneg (sq_nonneg ‖v‖) hp)
      have h2 := mul_nonneg hA (sq_nonneg |t|)
      have h3 := mul_nonneg hD hp
      nlinarith

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_CutoffTimeLipschitz
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalBall_apply _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Uniform first-order bounds for the joint time and translation perturbation -/

open scoped SchwartzMap ContDiff
namespace DefocusingNLS
local notation "E" => EuclideanSpace ℝ (Fin 12)
local notation "Radius" => {L : ℝ // 1 ≤ L}

theorem cutoffProfile_time_lipschitz (a k : ℝ) (ha : 0 < a) (ha1 : a < 1)
    (hk : 8 < k) (χ : 𝓢(E, ℂ)) (hχ : HasCompactSupport (χ : E → ℂ))
    (hχzero : ∀ y : E, 1 ≤ ‖y‖ → χ y = 0)
    (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q)
    (hsymbol : ∀ n : ℕ, ∃ D : ℝ, 0 ≤ D ∧ ∀ y : E, y ≠ 0 →
      ‖iteratedFDeriv ℝ n Q y‖ ≤ D * ‖y‖ ^ (-2 * a - (n : ℝ))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : Radius), 2 ≤ L.1 → ∀ t : ℝ,
      |t| ≤ 2 * Real.log 2 → |t| ≤ 1 →
      ‖fixedCutoffProfile a k ha ha1 hk L χ hχ Q hQ (expandingRadius L.1 t) -
        fixedCutoffProfile a k ha ha1 hk L χ hχ Q hQ L.1‖ ≤ C * |t| := by
  have hT := cartesianTransport_global_symbol a Q hQ hsymbol
  have hTT := cartesianTransport_global_symbol a (cartesianTransport Q)
    (cartesianTransport_contDiff Q hQ) hT
  obtain ⟨B, hB, hb⟩ := cutoffProfile_sampling_of_global_symbol a k ha ha1 hk χ hχ hχzero
    (cartesianTransport (cartesianTransport Q))
    (cartesianTransport_contDiff _ (cartesianTransport_contDiff Q hQ)) hTT
  obtain ⟨D, hD, hd⟩ := cutoffProfile_sampling_of_global_symbol a k ha ha1 hk χ hχ hχzero
    (cartesianTransport Q) (cartesianTransport_contDiff Q hQ) hT
  let A := (2 ^ a + 2 ^ (k - 6)) * B
  have hA : 0 ≤ A := by dsimp [A] <;> positivity
  refine ⟨A + D, add_nonneg hA hD, ?_⟩
  intro L hL t ht ht1
  let u := fixedCutoffProfile a k ha ha1 hk L χ hχ Q hQ (expandingRadius L.1 t)
  let q := fixedCutoffProfile a k ha ha1 hk L χ hχ Q hQ L.1
  let d := fixedCutoffProfile a k ha ha1 hk L χ hχ (cartesianTransport Q)
    (cartesianTransport_contDiff Q hQ) L.1
  have htime : ‖u - q - t • d‖ ≤ A * |t| ^ 2 :=
    fixedCutoffProfile_logRadius_taylor a k ha ha1 hk L hL χ hχ Q hQ B hB
      (fun R => hb R.1 R.2) t ht
  have hdn : ‖d‖ ≤ D := by
    simpa only [d, fixedCutoffProfile_self, physicalSchwartzTorusSamplingCLM_apply] using hd L.1 L.2
  have hsq : |t| ^ 2 ≤ |t| := by nlinarith [abs_nonneg t]
  calc
    _ ≤ ‖u - q - t • d‖ + ‖t • d‖ := by
      simpa only [sub_zero] using norm_sub_le_norm_sub_add_norm_sub (u - q) (t • d) 0
    _ ≤ A * |t| ^ 2 + |t| * D := by
      rw [norm_smul, Real.norm_eq_abs]
      exact add_le_add htime (mul_le_mul_of_nonneg_left hdn (abs_nonneg _))
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hsq hA]

theorem cutoffProfile_mixed_first_bound (a k : ℝ) (ha : 0 < a) (ha1 : a < 1)
    (hk : 8 < k) (χ : 𝓢(E, ℂ)) (hχ : HasCompactSupport (χ : E → ℂ))
    (hχzero : ∀ y : E, 1 ≤ ‖y‖ → χ y = 0)
    (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q)
    (hsymbol : ∀ n : ℕ, ∃ D : ℝ, 0 ≤ D ∧ ∀ y : E, y ≠ 0 →
      ‖iteratedFDeriv ℝ n Q y‖ ≤ D * ‖y‖ ^ (-2 * a - (n : ℝ))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : Radius), 2 ≤ L.1 → ∀ (t : ℝ) (v : E),
      |t| ≤ 2 * Real.log 2 → |t| ≤ 1 →
      ‖sobolevTranslation (euclideanToTorus ((1 / L.1) • v))
          (fixedCutoffProfile a k ha ha1 hk L χ hχ Q hQ (expandingRadius L.1 t)) -
        fixedCutoffProfile a k ha ha1 hk L χ hχ Q hQ L.1‖ ≤ C * (|t| + ‖v‖) := by
  obtain ⟨A, hA, ht⟩ := cutoffProfile_time_lipschitz a k ha ha1 hk χ hχ hχzero Q hQ hsymbol
  obtain ⟨B, hB, hs⟩ := cutoffProfile_translation_lipschitz a k ha ha1 hk χ hχ hχzero Q hQ hsymbol
  refine ⟨A + B, add_nonneg hA hB, ?_⟩
  intro L hL t v htlog ht1
  let u := fixedCutoffProfile a k ha ha1 hk L χ hχ Q hQ (expandingRadius L.1 t)
  let q := fixedCutoffProfile a k ha ha1 hk L χ hχ Q hQ L.1
  let S := sobolevTranslation (euclideanToTorus ((1 / L.1) • v))
  have hshift : ‖S q - q‖ ≤ B * ‖v‖ := by
    simpa only [S, q, fixedCutoffProfile_self] using hs L.1 L.2 v
  calc
    _ ≤ ‖S u - S q‖ + ‖S q - q‖ := norm_sub_le_norm_sub_add_norm_sub (S u) (S q) q
    _ = ‖u - q‖ + ‖S q - q‖ := by rw [← map_sub, S.norm_map]
    _ ≤ A * |t| + B * ‖v‖ := add_le_add (ht L hL t htlog ht1) hshift
    _ ≤ _ := by nlinarith [mul_nonneg hA (norm_nonneg v), mul_nonneg hB (abs_nonneg t)]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_ExponentialModulationTaylor
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Multiplying a first-order vector expansion by a complex exponential -/

namespace DefocusingNLS
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

theorem complex_exp_sub_one_bound (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ‖Complex.exp z - 1‖ ≤ 2 * ‖z‖ := by
  calc
    _ ≤ ‖Complex.exp z - 1 - z‖ + ‖z‖ := by
      have h := norm_add_le (Complex.exp z - 1 - z) z
      simpa only [sub_add_cancel] using h
    _ ≤ ‖z‖ ^ 2 + ‖z‖ := add_le_add (Complex.norm_exp_sub_one_sub_id_le hz) le_rfl
    _ ≤ _ := by nlinarith [norm_nonneg z]

theorem exponential_modulation_taylor (z : ℂ) (hz : ‖z‖ ≤ 1) (u q d : V) :
    ‖Complex.exp z • u - q - (z • q + d)‖ ≤
      ‖u - q - d‖ + ‖z‖ ^ 2 * ‖q‖ + 2 * ‖z‖ * ‖u - q‖ := by
  have he : Complex.exp z • u - q - (z • q + d) =
      (u - q - d) + (Complex.exp z - 1 - z) • q +
        (Complex.exp z - 1) • (u - q) := by
    simp only [sub_smul, one_smul, smul_sub]
    abel
  rw [he]
  calc
    _ ≤ ‖u - q - d‖ + ‖(Complex.exp z - 1 - z) • q‖ +
        ‖(Complex.exp z - 1) • (u - q)‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ _ := by
      simp only [norm_smul]
      exact add_le_add (add_le_add le_rfl
        (mul_le_mul_of_nonneg_right (Complex.norm_exp_sub_one_sub_id_le hz) (norm_nonneg q)))
        (mul_le_mul_of_nonneg_right (complex_exp_sub_one_bound z hz) (norm_nonneg _))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_CutoffModulationTaylor
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalBall_apply _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Uniform phase, time and translation Taylor estimate for the cutoff profile -/

open scoped SchwartzMap ContDiff
namespace DefocusingNLS
local notation "E" => EuclideanSpace ℝ (Fin 12)
local notation "Radius" => {L : ℝ // 1 ≤ L}

theorem cutoffProfile_modulation_taylor (a k : ℝ) (ha : 0 < a) (ha1 : a < 1)
    (hk : 8 < k) (χ : 𝓢(E, ℂ)) (hχ : HasCompactSupport (χ : E → ℂ))
    (hχzero : ∀ y : E, 1 ≤ ‖y‖ → χ y = 0)
    (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q)
    (hsymbol : ∀ n : ℕ, ∃ D : ℝ, 0 ≤ D ∧ ∀ y : E, y ≠ 0 →
      ‖iteratedFDeriv ℝ n Q y‖ ≤ D * ‖y‖ ^ (-2 * a - (n : ℝ))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : Radius), 2 ≤ L.1 → ∀ (t : ℝ) (v : E) (z : ℂ),
      |t| ≤ 2 * Real.log 2 → |t| ≤ 1 → ‖z‖ ≤ 1 →
      ‖Complex.exp z • sobolevTranslation (euclideanToTorus ((1 / L.1) • v))
          (fixedCutoffProfile a k ha ha1 hk L χ hχ Q hQ (expandingRadius L.1 t)) -
        fixedCutoffProfile a k ha ha1 hk L χ hχ Q hQ L.1 -
        (z • fixedCutoffProfile a k ha ha1 hk L χ hχ Q hQ L.1 +
          t • fixedCutoffProfile a k ha ha1 hk L χ hχ (cartesianTransport Q)
            (cartesianTransport_contDiff Q hQ) L.1 +
          fixedCutoffProfile a k ha ha1 hk L χ hχ (cartesianDerivative v Q)
            (cartesianDerivative_contDiff Q hQ v) L.1)‖ ≤
        C * (‖z‖ ^ 2 + |t| ^ 2 + ‖v‖ ^ 2 + ‖v‖ / L.1) := by
  obtain ⟨A, hA, htaylor⟩ := cutoffProfile_mixed_taylor a k ha ha1 hk χ hχ hχzero Q hQ hsymbol
  obtain ⟨B, hB, hbase⟩ := cutoffProfile_sampling_of_global_symbol a k ha ha1 hk χ hχ hχzero Q hQ hsymbol
  obtain ⟨D, hD, hfirst⟩ := cutoffProfile_mixed_first_bound a k ha ha1 hk χ hχ hχzero Q hQ hsymbol
  refine ⟨A + B + 2 * D, by positivity, ?_⟩
  intro L hL t v z ht ht1 hz
  let u := sobolevTranslation (euclideanToTorus ((1 / L.1) • v))
    (fixedCutoffProfile a k ha ha1 hk L χ hχ Q hQ (expandingRadius L.1 t))
  let q := fixedCutoffProfile a k ha ha1 hk L χ hχ Q hQ L.1
  let d := t • fixedCutoffProfile a k ha ha1 hk L χ hχ (cartesianTransport Q)
    (cartesianTransport_contDiff Q hQ) L.1 +
      fixedCutoffProfile a k ha ha1 hk L χ hχ (cartesianDerivative v Q)
        (cartesianDerivative_contDiff Q hQ v) L.1
  have hrem : ‖u - q - d‖ ≤ A * (|t| ^ 2 + ‖v‖ ^ 2 + ‖v‖ / L.1) := by
    simpa only [d, sub_add_eq_sub_sub] using htaylor L hL t v ht
  have hq : ‖q‖ ≤ B := by
    simpa only [q, fixedCutoffProfile_self, physicalSchwartzTorusSamplingCLM_apply] using hbase L.1 L.2
  have hu : ‖u - q‖ ≤ D * (|t| + ‖v‖) := hfirst L hL t v ht ht1
  have heq : z • q + t • fixedCutoffProfile a k ha ha1 hk L χ hχ (cartesianTransport Q)
      (cartesianTransport_contDiff Q hQ) L.1 +
      fixedCutoffProfile a k ha ha1 hk L χ hχ (cartesianDerivative v Q)
        (cartesianDerivative_contDiff Q hQ v) L.1 = z • q + d := by
    dsimp only [d]
    abel
  change ‖Complex.exp z • u - q - _‖ ≤ _
  rw [heq]
  calc
    _ ≤ ‖u - q - d‖ + ‖z‖ ^ 2 * ‖q‖ + 2 * ‖z‖ * ‖u - q‖ :=
      exponential_modulation_taylor z hz u q d
    _ ≤ A * (|t| ^ 2 + ‖v‖ ^ 2 + ‖v‖ / L.1) + ‖z‖ ^ 2 * B +
        2 * ‖z‖ * (D * (|t| + ‖v‖)) :=
      add_le_add (add_le_add hrem (mul_le_mul_of_nonneg_left hq (sq_nonneg _)))
        (mul_le_mul_of_nonneg_left hu (by positivity))
    _ ≤ _ := by
      let R := ‖z‖ ^ 2 + |t| ^ 2 + ‖v‖ ^ 2 + ‖v‖ / L.1
      have hvL : 0 ≤ ‖v‖ / L.1 := by positivity
      have hc : ‖z‖ * (|t| + ‖v‖) ≤ R := by
        dsimp only [R]
        nlinarith [sq_nonneg (‖z‖ - |t|), sq_nonneg (‖z‖ - ‖v‖)]
      have h1 : A * (|t| ^ 2 + ‖v‖ ^ 2 + ‖v‖ / L.1) ≤ A * R :=
        mul_le_mul_of_nonneg_left (by dsimp [R] <;> nlinarith [sq_nonneg ‖z‖]) hA
      have h2 : ‖z‖ ^ 2 * B ≤ B * R := by
        have := mul_le_mul_of_nonneg_left
          (show ‖z‖ ^ 2 ≤ R by dsimp [R] <;> nlinarith [sq_nonneg |t|, sq_nonneg ‖v‖]) hB
        nlinarith only [this]
      have h3 := mul_le_mul_of_nonneg_left hc (show 0 ≤ 2 * D by positivity)
      dsimp only [R] at h1 h2 h3
      nlinarith only [h1, h2, h3]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_CutoffProfilePhysicalLimit
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The sampled cutoff coefficient agrees locally with the whole-space profile -/

open Set Filter Topology
open scoped SchwartzMap ContDiff

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem sampledCutoffProfile_physical_eq (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L)
    (χ : 𝓢(E, ℂ)) (hχ : HasCompactSupport (χ : E → ℂ))
    (hχzero : ∀ y : E, 1 ≤ ‖y‖ → χ y = 0)
    (hχone : ∀ y : E, ‖y‖ ≤ 1 / 2 → χ y = 1)
    (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q) (y : E) (hy : 2 * ‖y‖ ≤ L) :
    expandingPhysicalContinuous a k L ha ha1 hk hL
      (schwartzTorusSample a k L ha1 hk hL (radianFourierKernel
        (cutoffProfileSchwartz L (by linarith) χ hχ Q hQ))) y = Q y := by
  have hpos : 0 < L := by linarith
  rw [expandingPhysicalContinuous_apply,
    schwartzTorusSample_eq_on_ball a k L ha ha1 hk hL]
  · rw [cutoffProfileSchwartz_apply, hχone, one_mul]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos)]
    apply (inv_mul_le_iff₀ hpos).mpr
    linarith
  · intro x hx
    rw [cutoffProfileSchwartz_apply, hχzero, zero_mul]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos)]
    apply (le_inv_mul_iff₀ hpos).mpr
    linarith
  · linarith [norm_nonneg y]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_CutoffProfileCoordinateLimit
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Finite coordinates of the actual sampled profile converge to its whole-space coordinates -/

open Filter Topology
open scoped SchwartzMap ContDiff
namespace DefocusingNLS
local notation "E" => EuclideanSpace ℝ (Fin 12)
local notation "Radius" => {L : ℝ // 1 ≤ L}

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem cutoffProfile_finite_coordinate_limit (a k : ℝ) (ha : 0 < a)
    (ha1 : a < 1) (hk : 8 < k) (χ : 𝓢(E, ℂ))
    (hχ : HasCompactSupport (χ : E → ℂ))
    (hχzero : ∀ y : E, 1 ≤ ‖y‖ → χ y = 0)
    (hχone : ∀ y : E, ‖y‖ ≤ 1 / 2 → χ y = 1)
    (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q)
    (q : HomogeneousY a k)
    (hq : ∀ y, homogeneousPhysicalCLM a k ha ha1 hk q y = Q y)
    (B : ℝ) (_hB : 0 ≤ B)
    (hb : ∀ (L : ℝ) (hL : 1 ≤ L),
      ‖physicalSchwartzTorusSamplingCLM a k L ha1 hk hL
        (cutoffProfileSchwartz L (by linarith) χ hχ Q hQ)‖ ≤ B)
    (L : ℕ → Radius) (hLinf : Tendsto (fun n => (L n).1) atTop atTop)
    (π : HomogeneousY a k →L[ℝ] F) :
    Tendsto (fun n => π (homogeneousLocalizationCLM a k (L n).1 ha ha1 hk (L n).2 χ
      (physicalSchwartzTorusSamplingCLM a k (L n).1 ha1 hk (L n).2
        (cutoffProfileSchwartz (L n).1 (by linarith [(L n).2]) χ hχ Q hQ))))
      atTop (𝓝 (π q)) := by
  obtain ⟨D, hD, hd⟩ := exists_homogeneousLocalization_bound a k ha ha1 hk χ
  apply tendsto_finite_coordinates_of_weak π _ q
  apply homogeneousY_weak_of_physical_limit a k (D * B) ha ha1 hk
  · intro n
    exact (hd (L n).1 (L n).2 _).trans (mul_le_mul_of_nonneg_left (hb (L n).1 (L n).2) hD)
  · intro y
    rw [hq]
    apply tendsto_const_nhds.congr'
    filter_upwards [hLinf.eventually (eventually_ge_atTop (2 * ‖y‖))] with n hn
    rw [homogeneousLocalization_physical, expandingPhysicalLocalization]
    have hc : χ ((L n).1⁻¹ • y) = 1 := by
      apply hχone
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by linarith [(L n).2]))]
      exact (inv_mul_le_iff₀ (by linarith [(L n).2] : 0 < (L n).1)).mpr (by linarith)
    rw [hc, one_mul]
    simpa only [expandingPhysicalContinuous_apply, physicalSchwartzTorusSamplingCLM_apply] using
      (sampledCutoffProfile_physical_eq a k (L n).1 ha ha1 hk (L n).2 χ hχ
      hχzero hχone Q hQ y hn).symm

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_FiniteOperatorConvergence
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Pointwise convergence of operators with finite-dimensional domain -/

open Filter Topology

namespace DefocusingNLS

theorem tendsto_finite_domain_operator_of_basis {E F ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [Fintype ι] (b : Module.Basis ι ℝ E)
    (A : ℕ → E →L[ℝ] F) (B : E →L[ℝ] F)
    (h : ∀ i, Tendsto (fun n => A n (b i)) atTop (𝓝 (B (b i)))) :
    Tendsto A atTop (𝓝 B) := by
  classical
  obtain ⟨C, hC, hbound⟩ := b.exists_opNorm_le (F := F)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply (tendsto_order.2 ⟨?_, ?_⟩)
  · intro ε hε
    exact Filter.Eventually.of_forall (fun n => hε.trans_le (norm_nonneg _))
  · intro ε hε
    have he : 0 < ε / (2 * C) := div_pos hε (by positivity)
    have hh : ∀ᶠ n in atTop, ∀ i, ‖A n (b i) - B (b i)‖ < ε / (2 * C) := by
      apply eventually_all.mpr
      intro i
      exact (tendsto_iff_norm_sub_tendsto_zero.mp (h i)).eventually
        (eventually_lt_nhds he)
    filter_upwards [hh] with n hn
    have hb : ‖A n - B‖ ≤ C * (ε / (2 * C)) :=
      hbound he.le (fun i => (hn i).le)
    have hc : C * (ε / (2 * C)) = ε / 2 := by field_simp
    linarith

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_StableGraphReconstruction
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Reconstructing the actual endpoint recurrence from graph coordinates

The frame and coordinate maps are explicit operators.  Their identities
ensure the projected stable recurrence stays in the correct kernel and the
two graph recurrences combine into the original nonlinear endpoint step.
No spectral estimates are assumed by this algebraic supporting lemma.
-/

open Filter Topology
open scoped BoundedContinuousFunction

namespace DefocusingNLS

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem stableFrameProjection_coordinate (ζ : F →L[ℝ] E) (π : E →L[ℝ] F)
    (hπζ : ∀ u, π (ζ u) = u) (x : E) : π (stableFrameProjection ζ π x) = 0 := by
  change π (x - ζ (π x)) = 0
  rw [map_sub, hπζ, sub_self]

theorem stableFrameProjection_decomposition (ζ : F →L[ℝ] E) (π : E →L[ℝ] F) (x : E) :
    stableFrameProjection ζ π x + ζ (π x) = x := sub_add_cancel _ _

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_NormalizedFrameLowerBound
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # A normalized right inverse bounds its coordinate normalization from below -/

namespace DefocusingNLS
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Nontrivial V]

theorem normalized_coordinate_lower_bound (K B : ℝ) (hK : 0 ≤ K)
    (κ : E →L[ℝ] V) (hκ : ‖κ‖ ≤ B) (ζ : V →L[ℝ] E) (hζ : ‖ζ‖ ≤ 1)
    (hinv : ∀ v, (K • κ) (ζ v) = v) : 1 ≤ K * B := by
  have he : (K • κ).comp ζ = ContinuousLinearMap.id ℝ V := by
    ext v
    exact hinv v
  have h := ContinuousLinearMap.opNorm_comp_le (K • κ) ζ
  rw [he, ContinuousLinearMap.norm_id, norm_smul, Real.norm_eq_abs, abs_of_nonneg hK] at h
  calc
    1 ≤ K * ‖κ‖ * ‖ζ‖ := h
    _ ≤ K * B * 1 := mul_le_mul (mul_le_mul_of_nonneg_left hκ hK) hζ
      (norm_nonneg _) (mul_nonneg hK ((norm_nonneg κ).trans hκ))
    _ = _ := mul_one _

theorem normalized_stable_projection_bound (K B : ℝ) (hK : 0 ≤ K)
    (κ : E →L[ℝ] V) (hκ : ‖κ‖ ≤ B) (ζ : V →L[ℝ] E) (hζ : ‖ζ‖ ≤ 1)
    (hinv : ∀ v, (K • κ) (ζ v) = v) (f : E) :
    ‖stableFrameProjection ζ (K • κ) f‖ ≤ 2 * K * B * ‖f‖ := by
  have hlower := normalized_coordinate_lower_bound K B hK κ hκ ζ hζ hinv
  have hπ : ‖K • κ‖ ≤ K * B := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hK]
    exact mul_le_mul_of_nonneg_left hκ hK
  have hb : ‖ζ ((K • κ) f)‖ ≤ K * B * ‖f‖ := by
    calc
      _ ≤ ‖ζ‖ * ‖(K • κ) f‖ := ζ.le_opNorm _
      _ ≤ 1 * ((K * B) * ‖f‖) :=
        mul_le_mul hζ (((K • κ).le_opNorm f).trans
          (mul_le_mul_of_nonneg_right hπ (norm_nonneg _))) (norm_nonneg _)
          (by norm_num)
      _ = _ := one_mul _
  change ‖f - ζ ((K • κ) f)‖ ≤ _
  exact (norm_sub_le _ _).trans (by nlinarith [mul_le_mul_of_nonneg_right hlower (norm_nonneg f)])

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_PhysicalParameterZero
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Brouwer selection when physical parameters and retained coordinates use different norms -/

open Metric
namespace DefocusingNLS
local notation "Params" => ProfileSymmetryParameters

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem physical_parameter_zero_of_coordinate_bound
    (C : Params ≃L[ℝ] V) (r ε B : ℝ) (hr : 0 ≤ r)
    (f g : closedBall (0 : Params) r → FourierL2)
    (π : closedBall (0 : Params) r → FourierL2 →L[ℝ] V)
    (ζ : closedBall (0 : Params) r → V →L[ℝ] FourierL2)
    (hf : Continuous f) (hg : Continuous g)
    (hπ : Continuous (fun q : closedBall (0 : Params) r × FourierL2 => π q.1 q.2))
    (herror : ∀ p, ‖π p (f p) - C p.1‖ ≤ ε)
    (hgbound : ∀ p, ‖π p (g p)‖ ≤ B)
    (hstable : ∀ p, stableFrameProjection (ζ p) (π p) (g p) =
      stableFrameProjection (ζ p) (π p) (f p))
    (hsmall : ‖C.symm.toContinuousLinearMap‖ * (ε + B) ≤ r) :
    ∃ p, f p = g p := by
  let Φ := fun p => C.symm (π p (f p - g p))
  have hc : Continuous Φ := C.symm.continuous.comp
    (hπ.comp (continuous_id.prodMk (hf.sub hg)))
  have he (p : closedBall (0 : Params) r) :
      ‖Φ p - p.1‖ ≤ ‖C.symm.toContinuousLinearMap‖ * (ε + B) := by
    calc
      _ = ‖C.symm ((π p (f p) - C p.1) - π p (g p))‖ := by
        simp only [Φ, map_sub, C.symm_apply_apply]
        congr 1
        abel
      _ ≤ ‖C.symm.toContinuousLinearMap‖ * ‖(π p (f p) - C p.1) - π p (g p)‖ :=
        C.symm.toContinuousLinearMap.le_opNorm _
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((norm_sub_le _ _).trans (add_le_add (herror p) (hgbound p))) (norm_nonneg _)
  obtain ⟨p, hp⟩ := zero_of_small_continuous_error r
    (‖C.symm.toContinuousLinearMap‖ * (ε + B)) hr hsmall Φ hc he
  have hcoord : π p (f p) = π p (g p) := by
    have hzero : π p (f p - g p) = 0 := by
      have h := congrArg C hp
      simpa only [Φ, C.apply_symm_apply, map_zero] using h
    simpa only [map_sub, sub_eq_zero] using hzero
  refine ⟨p, ?_⟩
  calc
    f p = stableFrameProjection (ζ p) (π p) (f p) + ζ p (π p (f p)) :=
      (stableFrameProjection_decomposition _ _ _).symm
    _ = stableFrameProjection (ζ p) (π p) (g p) + ζ p (π p (g p)) := by
      rw [hstable p, hcoord]
    _ = g p := stableFrameProjection_decomposition _ _ _

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_NormalizedStableGraphIntersection
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Selecting parameters using unnormalized coordinates of the flat graph -/

open Set Metric
namespace DefocusingNLS
local notation "Params" => ProfileSymmetryParameters
local notation "Radius" => {L : ℝ // 1 ≤ L}

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem stableFrameProjection_normalize (K : ℝ)
    (ζ : V →L[ℝ] FourierL2) (κ : FourierL2 →L[ℝ] V) :
    stableFrameProjection (K • ζ) κ = stableFrameProjection ζ (K • κ) := by
  ext f
  simp only [stableFrameProjection, sub_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
    smul_apply, map_smul]

theorem normalized_flatStableGraph_intersection
    (C : Params ≃L[ℝ] V) (r ρ L₀ ε ν η W K : ℝ)
    (hr : 0 ≤ r) (hν : 0 ≤ ν) (hK : 0 < K) (hW : W ≤ ρ / 4)
    (κ : Radius → FourierL2 →L[ℝ] V) (ζ : Radius → V →L[ℝ] FourierL2)
    (hκc : Continuous (fun q : Radius × FourierL2 => κ q.1 q.2))
    (hζc : ContinuousOn ζ {L : Radius | L₀ ≤ L.1})
    (hinv : ∀ L : Radius, L₀ ≤ L.1 → ∀ v, (K • κ L) (ζ L v) = v)
    (G : CutoffStableParameter ρ L₀ (fun L => K • κ L) → FourierL2)
    (hGc : Continuous G)
    (hGstable : ∀ q, stableFrameProjection (ζ q.1.1) (K • κ q.1.1) (G q) = q.1.2)
    (hGflat : ∀ q, ‖(K • κ q.1.1) (G q)‖ ≤ ν * (‖q.1.2‖ + 2 * η) + 2 * η)
    (L : closedBall (0 : Params) r → Radius) (hLc : Continuous L)
    (hL : ∀ p, L₀ ≤ (L p).1)
    (f : closedBall (0 : Params) r → FourierL2) (hfc : Continuous f)
    (hwbound : ∀ p, ‖stableFrameProjection (ζ (L p)) (K • κ (L p)) (f p)‖ ≤ W)
    (herror : ∀ p, ‖κ (L p) (f p) - C p.1‖ ≤ ε)
    (hsmall : ‖C.symm.toContinuousLinearMap‖ *
      (ε + (ν * (W + 2 * η) + 2 * η) / K) ≤ r) :
    ∃ p, ∃ q : CutoffStableParameter ρ L₀ (fun L => K • κ L),
      q.1.1 = L p ∧ G q = f p := by
  let w := fun p => stableFrameProjection (ζ (L p)) (K • κ (L p)) (f p)
  have hzc : Continuous (fun p => ζ (L p)) := hζc.comp_continuous hLc hL
  have hpc : Continuous (fun p => (K • κ (L p)) (f p)) :=
    continuous_const.smul (hκc.comp (hLc.prodMk hfc))
  have hwc : Continuous w := hfc.sub (hzc.clm_apply hpc)
  let Q := fun p : closedBall (0 : Params) r =>
    (⟨(L p, w p), hL p, (hwbound p).trans hW,
      stableFrameProjection_coordinate _ _ (hinv (L p) (hL p)) (f p)⟩ :
        CutoffStableParameter ρ L₀ (fun L => K • κ L))
  have hQc : Continuous Q := (hLc.prodMk hwc).subtype_mk _
  have hgb (p : closedBall (0 : Params) r) :
      ‖κ (L p) (G (Q p))‖ ≤ (ν * (W + 2 * η) + 2 * η) / K := by
    apply (le_div_iff₀ hK).mpr
    have hn := hGflat (Q p)
    simp only [smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos hK] at hn
    apply (show ‖κ (L p) (G (Q p))‖ * K = K * ‖κ (L p) (G (Q p))‖ by ring).le.trans
    exact hn.trans (add_le_add (mul_le_mul_of_nonneg_left
      (add_le_add (hwbound p) le_rfl) hν) le_rfl)
  have hgs (p : closedBall (0 : Params) r) :
      stableFrameProjection (K • ζ (L p)) (κ (L p)) (G (Q p)) =
        stableFrameProjection (K • ζ (L p)) (κ (L p)) (f p) := by
    simp only [stableFrameProjection_normalize]
    exact hGstable (Q p)
  obtain ⟨p, hp⟩ := physical_parameter_zero_of_coordinate_bound C r ε
    ((ν * (W + 2 * η) + 2 * η) / K) hr f (fun p => G (Q p))
    (fun p => κ (L p)) (fun p => K • ζ (L p)) hfc (hGc.comp hQc)
    (hκc.comp ((hLc.comp continuous_fst).prodMk continuous_snd)) herror hgb hgs hsmall
  exact ⟨p, Q p, rfl, hp.symm⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_PhysicalStartingData
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Physical initial data in the moving similarity coordinates -/

open scoped SchwartzMap ContDiff

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)
local notation "Radius" => {L : ℝ // 1 ≤ L}

theorem physicalStartingOperator_norm_le (a k : ℝ) (ha : 0 < a) (hk : 8 < k)
    (L : Radius) (θ : ℝ) (x : SchrodingerTorus) :
    ‖physicalStartingOperator a k ha hk L θ x‖ ≤ ‖sobolevToExpanding a k ha hk‖ := by
  have hp : L.1 ^ (-2 * a) * L.1 ^ a ≤ 1 := by
    rw [← Real.rpow_add (lt_of_lt_of_le zero_lt_one L.2)]
    exact Real.rpow_le_one_of_one_le_of_nonpos L.2 (by linarith)
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro f
  change ‖physicalStartingAmplitude a L θ •
    expandingScaleTransfer a k 1 L.1 ha hk le_rfl L.2
      (sobolevToExpanding a k ha hk (sobolevTranslation x f))‖ ≤ _
  rw [norm_smul, physicalStartingAmplitude_norm]
  calc
    _ ≤ L.1 ^ (-2 * a) * (L.1 ^ a *
        (‖sobolevToExpanding a k ha hk‖ * ‖f‖)) := by
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (by linarith [L.2]) _)
      have ht := (expandingScaleTransfer a k 1 L.1 ha hk le_rfl L.2).le_opNorm
        (sobolevToExpanding a k ha hk (sobolevTranslation x f))
      apply ht.trans
      have hb := expandingScaleTransfer_norm_le a k 1 L.1 ha hk le_rfl L.2
      simp only [div_one] at hb
      apply mul_le_mul hb _ (norm_nonneg _) (Real.rpow_nonneg (by linarith [L.2]) _)
      simpa only [(sobolevTranslation x).norm_map] using
        (sobolevToExpanding a k ha hk).le_opNorm (sobolevTranslation x f)
    _ ≤ 1 * (‖sobolevToExpanding a k ha hk‖ * ‖f‖) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hp (by positivity)
    _ = _ := one_mul _

attribute [local irreducible] physicalStartingOperator expandingScaleTransfer sobolevToExpanding
  sobolevTranslation

theorem continuous_physicalStartingOperator_apply (a k : ℝ) (ha : 0 < a) (hk : 8 < k) :
    Continuous (fun p : (Radius × ℝ × SchrodingerTorus) × FourierL2 =>
      physicalStartingOperator a k ha hk p.1.1 p.1.2.1 p.1.2.2 p.2) := by
  unfold physicalStartingOperator
  have hx : Continuous (fun p : (Radius × ℝ × SchrodingerTorus) × FourierL2 =>
      p.1.2.2) := continuous_snd.comp (continuous_snd.comp continuous_fst)
  have ht : Continuous (fun p : (Radius × ℝ × SchrodingerTorus) × FourierL2 =>
      sobolevTranslation p.1.2.2 p.2) :=
    continuous_sobolevTranslation_uncurry.comp (hx.prodMk continuous_snd)
  have hv := (sobolevToExpanding a k ha hk).continuous.comp ht
  have hc := ((continuous_expandingScaleTransfer_from_one a k ha hk).comp
    (continuous_fst.comp continuous_fst)).clm_apply hv
  have hA : Continuous (fun p : (Radius × ℝ × SchrodingerTorus) × FourierL2 =>
      physicalStartingAmplitude a p.1.1 p.1.2.1) := by
    unfold physicalStartingAmplitude
    have hpow : Continuous (fun p : (Radius × ℝ × SchrodingerTorus) × FourierL2 =>
        p.1.1.1 ^ (-2 * a)) :=
      ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).rpow_const
        (fun p => Or.inl (lt_of_lt_of_le zero_lt_one p.1.1.2).ne'))
    exact (Complex.continuous_exp.comp (by fun_prop)).mul
      (Complex.continuous_ofReal.comp hpow)
  exact hA.smul hc

theorem physicalStartingPerturbation_data_bound (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (χ : 𝓢(E, ℂ)) (hχ : HasCompactSupport (χ : E → ℂ))
    (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q)
    (L : Radius) (θ : ℝ) (x : SchrodingerTorus) (f g : FourierL2) :
    ‖physicalStartingPerturbation a k ha ha1 hk χ hχ Q hQ L θ x f -
      physicalStartingPerturbation a k ha ha1 hk χ hχ Q hQ L θ x g‖ ≤
      ‖sobolevToExpanding a k ha hk‖ * ‖f - g‖ := by
  have he : physicalStartingPerturbation a k ha ha1 hk χ hχ Q hQ L θ x f -
      physicalStartingPerturbation a k ha ha1 hk χ hχ Q hQ L θ x g =
      physicalStartingOperator a k ha hk L θ x (f - g) := by
    simp only [physicalStartingPerturbation, map_sub]
    abel
  rw [he]
  exact ((physicalStartingOperator a k ha hk L θ x).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (physicalStartingOperator_norm_le a k ha hk L θ x) (norm_nonneg _))

theorem continuous_physicalStartingPerturbation (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (χ : 𝓢(E, ℂ)) (hχ : HasCompactSupport (χ : E → ℂ))
    (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q) :
    Continuous (fun p : (Radius × ℝ × SchrodingerTorus) × FourierL2 =>
      physicalStartingPerturbation a k ha ha1 hk χ hχ Q hQ p.1.1 p.1.2.1 p.1.2.2 p.2) := by
  unfold physicalStartingPerturbation
  exact (continuous_physicalStartingOperator_apply a k ha hk).sub
    ((continuous_cutoffProfile_sample a k ha ha1 hk χ hχ Q hQ).comp
      (continuous_fst.comp continuous_fst))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_PhysicalModulationBudget
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Choosing the modulation radius before the graph's tail cutoff -/

namespace DefocusingNLS

theorem exists_physical_modulation_budget (A B D E H M : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hH : 0 ≤ H) (_hM : 0 ≤ M) :
    ∃ ν : ℝ, 0 < ν ∧ ∀ ρ K : ℝ, 0 < ρ → 0 < K →
      ∃ r ε η J δ : ℝ, 0 < r ∧ r ≤ 1 / 2 ∧ r ≤ 2 * Real.log 2 ∧
        0 < ε ∧ 0 < η ∧ 2 ≤ J ∧ 0 < δ ∧ D * δ ≤ r ∧
        2 * K * B * (A + 1) * r ≤ ρ / 4 ∧
        H * (E * (r ^ 2 + r / J) + ε * M * r + B * D * δ +
          (ν * (2 * K * B * (A + 1) * r + 2 * η) + 2 * η) / K) ≤ r := by
  obtain ⟨ν, hν, hνsmall⟩ := exists_pos_mul_lt (by norm_num : (0 : ℝ) < 1 / 16)
    (2 * H * B * (A + 1))
  refine ⟨ν, hν, ?_⟩
  intro ρ K hρ hK
  obtain ⟨r₀, hr₀, hr₀small⟩ := exists_pos_mul_lt (div_pos hρ (by norm_num : (0 : ℝ) < 4))
    (2 * K * B * (A + 1))
  obtain ⟨r₁, hr₁, hr₁small⟩ := exists_pos_mul_lt (by norm_num : (0 : ℝ) < 1 / 16) (H * E)
  let r := min r₀ (min r₁ (min (1 / 2) (2 * Real.log 2)))
  have hr : 0 < r := by
    dsimp [r]
    exact lt_min_iff.mpr ⟨hr₀, lt_min_iff.mpr ⟨hr₁, lt_min_iff.mpr ⟨by norm_num,
      mul_pos (by norm_num) (Real.log_pos (by norm_num))⟩⟩⟩
  have hrr₀ : r ≤ r₀ := min_le_left _ _
  have hrr₁ : r ≤ r₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hrhalf : r ≤ 1 / 2 := (min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _))
  have hrlog : r ≤ 2 * Real.log 2 := (min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _))
  have hrsmall : H * E * r ≤ 1 / 16 :=
    (mul_le_mul_of_nonneg_left hrr₁ (mul_nonneg hH hE)).trans hr₁small.le
  have hstable : 2 * K * B * (A + 1) * r ≤ ρ / 4 :=
    (mul_le_mul_of_nonneg_left hrr₀ (by positivity)).trans hr₀small.le
  obtain ⟨ε, hε, hεsmall⟩ := exists_pos_mul_lt (by norm_num : (0 : ℝ) < 1 / 16) (H * M)
  obtain ⟨η, hη, hηsmall⟩ := exists_pos_mul_lt (div_pos hr (by norm_num : (0 : ℝ) < 16))
    (H * (2 * ν + 2) / K)
  let J := 2 + 16 * H * E
  have hJ : 2 ≤ J := by dsimp [J] <;> nlinarith [mul_nonneg hH hE]
  have hJpos : 0 < J := lt_of_lt_of_le (by norm_num) hJ
  have hJsmall : H * E / J ≤ 1 / 16 := by
    apply (div_le_iff₀ hJpos).mpr
    dsimp [J]
    nlinarith
  obtain ⟨δ₀, hδ₀, hδ₀small⟩ := exists_pos_mul_lt hr D
  obtain ⟨δ₁, hδ₁, hδ₁small⟩ := exists_pos_mul_lt
    (div_pos hr (by norm_num : (0 : ℝ) < 16)) (H * B * D)
  let δ := min δ₀ δ₁
  have hδ : 0 < δ := lt_min_iff.mpr ⟨hδ₀, hδ₁⟩
  have hDδ : D * δ ≤ r :=
    (mul_le_mul_of_nonneg_left (min_le_left _ _) hD).trans hδ₀small.le
  have hδsmall : H * B * D * δ ≤ r / 16 :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans hδ₁small.le
  refine ⟨r, ε, η, J, δ, hr, hrhalf, hrlog, hε, hη, hJ, hδ, hDδ, hstable, ?_⟩
  have hquad := mul_le_mul_of_nonneg_right hrsmall hr.le
  have htail := mul_le_mul_of_nonneg_right hJsmall hr.le
  have heps := mul_le_mul_of_nonneg_right hεsmall.le hr.le
  have hflat := mul_le_mul_of_nonneg_right hνsmall.le hr.le
  have hid : H * (E * (r ^ 2 + r / J) + ε * M * r + B * D * δ +
      (ν * (2 * K * B * (A + 1) * r + 2 * η) + 2 * η) / K) =
      (H * E * r) * r + (H * E / J) * r + (H * M * ε) * r + H * B * D * δ +
      (2 * H * B * (A + 1) * ν) * r + (H * (2 * ν + 2) / K) * η := by
    field_simp
    ring
  rw [hid]
  linarith

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialSymbolProducts
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Product estimates for the two polynomial coefficients of the actual linearized potential. -/

open Set
open scoped ContDiff
namespace DefocusingNLS
open ProfileCertificate

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem HasCartesianSymbol.const (c : ℂ) : HasCartesianSymbol 0 (fun _ : E => c) := by
  refine ⟨contDiff_const,?_⟩
  intro k
  cases k with
  | zero => exact ⟨‖c‖,norm_nonneg _,by intro x hx; simp⟩
  | succ k =>
    refine ⟨0,le_rfl,?_⟩
    intro x hx
    simp only [iteratedFDeriv_succ_const,Pi.zero_apply,norm_zero,zero_mul,le_refl]

theorem HasCartesianSymbol.mul {σ τ : ℝ} {f g : E → ℂ}
    (hf : HasCartesianSymbol σ f) (hg : HasCartesianSymbol τ g) :
    HasCartesianSymbol (σ+τ) (fun x => f x*g x) := by
  refine ⟨hf.1.mul hg.1,?_⟩
  intro k
  choose C hC hCf using hf.2
  choose B hB hBg using hg.2
  let D := ∑ i ∈ Finset.range (k+1), (k.choose i : ℝ)*C i*B (k-i)
  have hD : 0 ≤ D := Finset.sum_nonneg (fun i _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hC i)) (hB (k-i)))
  refine ⟨D,hD,?_⟩
  intro x hx
  have hr : 0 < ‖x‖ := by linarith
  apply (norm_iteratedFDeriv_mul_le hf.1 hg.1 x (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top : (k : ℕ∞ω) ≤ ∞)).trans
  calc
    _ ≤ ∑ i ∈ Finset.range (k+1),
        ((k.choose i : ℝ)*C i*B (k-i))*‖x‖^(σ+τ-(k : ℝ)) := by
      apply Finset.sum_le_sum
      intro i hi
      have hik : i ≤ k := by have := Finset.mem_range.mp hi; omega
      have hki : ((k-i : ℕ) : ℝ)=(k : ℝ)-(i : ℝ) := Nat.cast_sub hik
      have hpow : ‖x‖^(σ-(i : ℝ))*‖x‖^(τ-((k-i : ℕ) : ℝ)) =
          ‖x‖^(σ+τ-(k : ℝ)) := by
        rw [← Real.rpow_add hr,hki]
        congr 1
        ring
      have hh := mul_le_mul
        (mul_le_mul_of_nonneg_left (hCf i x hx) (Nat.cast_nonneg (k.choose i)))
        (hBg (k-i) x hx) (norm_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hC i) (Real.rpow_nonneg hr.le _)))
      calc
        _ ≤ ((k.choose i : ℝ)*(C i*‖x‖^(σ-(i : ℝ))))*
            (B (k-i)*‖x‖^(τ-((k-i : ℕ) : ℝ))) := hh
        _ = ((k.choose i : ℝ)*C i*B (k-i))*
            (‖x‖^(σ-(i : ℝ))*‖x‖^(τ-((k-i : ℕ) : ℝ))) := by ring
        _ = _ := by rw [hpow]
    _ = _ := by rw [← Finset.sum_mul]

theorem HasCartesianSymbol.const_mul {σ : ℝ} {f : E → ℂ}
    (hf : HasCartesianSymbol σ f) (c : ℂ) : HasCartesianSymbol σ (fun x => c*f x) := by
  simpa only [zero_add] using (HasCartesianSymbol.const c).mul hf

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_PhysicalFrameSymbols
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Symbol bounds for the fourteen physical profile directions -/

open scoped ContDiff
namespace DefocusingNLS
local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem HasCartesianSymbol.add {σ : ℝ} {f g : E → ℂ}
    (hf : HasCartesianSymbol σ f) (hg : HasCartesianSymbol σ g) :
    HasCartesianSymbol σ (fun x => f x + g x) := by
  refine ⟨hf.1.add hg.1, ?_⟩
  intro n
  obtain ⟨A, hA, ha⟩ := hf.2 n
  obtain ⟨B, hB, hb⟩ := hg.2 n
  refine ⟨A + B, add_nonneg hA hB, ?_⟩
  intro x hx
  change ‖iteratedFDeriv ℝ n (f + g) x‖ ≤ _
  rw [iteratedFDeriv_add_apply (hf.1.contDiffAt.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) (hg.1.contDiffAt.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top))]
  exact (norm_add_le _ _).trans (by nlinarith only [ha x hx, hb x hx])

theorem HasCartesianSymbol.global_profile_bound (a : ℝ) (ha : 0 < a) {Q : E → ℂ}
    (hQ : HasCartesianSymbol (-2 * a) Q) :
    ∀ n : ℕ, ∃ D : ℝ, 0 ≤ D ∧ ∀ y : E, y ≠ 0 →
      ‖iteratedFDeriv ℝ n Q y‖ ≤ D * ‖y‖ ^ (-2 * a - (n : ℝ)) := by
  intro n
  obtain ⟨D, hD, hd⟩ := hQ.2 n
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E) 1).exists_bound_of_continuousOn
    ((hQ.1.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top : (n : ℕ∞ω) ≤ ∞)).continuous_iteratedFDeriv'.continuousOn)
  let B := max (max C 0) D
  have hB : 0 ≤ B := (le_max_right C 0).trans (le_max_left _ _)
  refine ⟨B, hB, ?_⟩
  intro y hy
  by_cases hlarge : 1 ≤ ‖y‖
  · exact (hd y hlarge).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  · have hsmall : ‖y‖ ≤ 1 := (lt_of_not_ge hlarge).le
    have hcore : ‖iteratedFDeriv ℝ n Q y‖ ≤ B :=
      (hC y (by simpa only [Metric.mem_closedBall, dist_zero_right] using hsmall)).trans
        ((le_max_left C 0).trans (le_max_left _ _))
    have hp : 1 ≤ ‖y‖ ^ (-2 * a - (n : ℝ)) := by
      simpa only [Real.one_rpow] using
        Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr hy) hsmall
          (show -2 * a - (n : ℝ) ≤ 0 by have := Nat.cast_nonneg (α := ℝ) n; linarith)
    exact hcore.trans (le_mul_of_one_le_right hB hp)

theorem HasCartesianSymbol.profile_directional (a : ℝ) {Q : E → ℂ}
    (hQ : HasCartesianSymbol (-2 * a) Q) (v : E) :
    HasCartesianSymbol (-2 * a) (cartesianDerivative v Q) := by
  refine ⟨cartesianDerivative_contDiff Q hQ.1 v, ?_⟩
  have hb := cartesianDerivative_symbol_decay a Q hQ.1
    (fun n => let ⟨D, _, hd⟩ := hQ.2 n; ⟨D, hd⟩) v
  intro n
  obtain ⟨D, hd⟩ := hb n
  exact ⟨max D 0, le_max_right _ _, fun y hy => (hd y hy).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))⟩

theorem HasCartesianSymbol.profile_transport (a : ℝ) (ha : 0 < a) {Q : E → ℂ}
    (hQ : HasCartesianSymbol (-2 * a) Q) :
    HasCartesianSymbol (-2 * a) (cartesianTransport Q) := by
  refine ⟨cartesianTransport_contDiff Q hQ.1, ?_⟩
  have hb := cartesianTransport_global_symbol a Q hQ.1 (hQ.global_profile_bound a ha)
  intro n
  obtain ⟨D, hD, hd⟩ := hb n
  exact ⟨D, hD, fun y hy => hd y (norm_ne_zero_iff.mp (ne_of_gt (lt_of_lt_of_le zero_lt_one hy)))⟩

theorem physical_symmetry_frame_symbol (a b : ℝ) (ha : 0 < a) {Q : E → ℂ}
    (hQ : HasCartesianSymbol (-2 * a) Q) (p : ProfileSymmetryParameters) :
    HasCartesianSymbol (-2 * a) (fun y =>
      (p.1 : ℂ) * (Complex.I * Q y) +
      (p.2.2 : ℂ) * (((a : ℂ) - Complex.I * (b : ℂ)) * Q y + cartesianTransport Q y) +
      cartesianDerivative p.2.1 Q y) :=
  (((hQ.const_mul Complex.I).const_mul p.1).add
    (((hQ.const_mul ((a : ℂ) - Complex.I * (b : ℂ))).add
      (hQ.profile_transport a ha)).const_mul p.2.2)).add (hQ.profile_directional a p.2.1)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_SampledPhysicalFrame
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Sampling the actual smooth physical frame and its finite coordinates -/

open Filter Topology
open scoped SchwartzMap ContDiff
namespace DefocusingNLS
local notation "E" => EuclideanSpace ℝ (Fin 12)
local notation "Radius" => {L : ℝ // 1 ≤ L}
local notation "Params" => ProfileSymmetryParameters

attribute [local irreducible] sampledPhysicalFrame physicalFrameCutoff

theorem sampledPhysicalFrame_coordinate_limit {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (a k : ℝ) (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (χ : 𝓢(E, ℂ)) (hχ : HasCompactSupport (χ : E → ℂ))
    (hχzero : ∀ y : E, 1 ≤ ‖y‖ → χ y = 0)
    (hχone : ∀ y : E, ‖y‖ ≤ 1 / 2 → χ y = 1)
    (F : Params →L[ℝ] HomogeneousY a k)
    (hF : ∀ p, ContDiff ℝ ∞ (fun y => homogeneousPhysicalCLM a k ha ha1 hk (F p) y))
    (hb : ∀ p, ∃ B : ℝ, 0 ≤ B ∧ ∀ L : Radius,
      ‖sampledPhysicalFrame a k ha ha1 hk χ hχ F hF L p‖ ≤ B)
    (π : HomogeneousY a k →L[ℝ] V)
    (L : ℕ → Radius) (hLinf : Tendsto (fun n => (L n).1) atTop atTop) :
    Tendsto (fun n => (expandingCoordinates a k ha ha1 hk χ π (L n)).comp
      (sampledPhysicalFrame a k ha ha1 hk χ hχ F hF (L n))) atTop (𝓝 (π.comp F)) := by
  apply tendsto_finite_domain_operator_of_basis (Module.finBasis ℝ Params)
  intro i
  let p := (Module.finBasis ℝ Params) i
  obtain ⟨B, hB, hbound⟩ := hb p
  simpa only [ContinuousLinearMap.comp_apply, expandingCoordinates_apply, sampledPhysicalFrame_apply] using
    cutoffProfile_finite_coordinate_limit a k ha ha1 hk χ hχ hχzero hχone
    (fun y => homogeneousPhysicalCLM a k ha ha1 hk (F p) y) (hF p) (F p)
    (fun _ => rfl) B hB (fun R hR => by simpa only [sampledPhysicalFrame_apply] using hbound ⟨R, hR⟩) L hLinf π

theorem sampledPhysicalFrame_coordinate_approximation {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (a k : ℝ) (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (χ : 𝓢(E, ℂ)) (hχ : HasCompactSupport (χ : E → ℂ))
    (hχzero : ∀ y : E, 1 ≤ ‖y‖ → χ y = 0)
    (hχone : ∀ y : E, ‖y‖ ≤ 1 / 2 → χ y = 1)
    (F : Params →L[ℝ] HomogeneousY a k)
    (hF : ∀ p, ContDiff ℝ ∞ (fun y => homogeneousPhysicalCLM a k ha ha1 hk (F p) y))
    (hb : ∀ p, ∃ B : ℝ, 0 ≤ B ∧ ∀ L : Radius,
      ‖sampledPhysicalFrame a k ha ha1 hk χ hχ F hF L p‖ ≤ B)
    (π : HomogeneousY a k →L[ℝ] V) (ε : ℝ) (hε : 0 < ε) :
    ∃ L₀ : ℝ, ∀ L : Radius, L₀ ≤ L.1 →
      ‖(expandingCoordinates a k ha ha1 hk χ π L).comp
        (sampledPhysicalFrame a k ha ha1 hk χ hχ F hF L) - π.comp F‖ < ε := by
  by_contra! h
  choose L hL hbad using fun n : ℕ => h (n : ℝ)
  have hi : Tendsto (fun n => (L n).1) atTop atTop :=
    tendsto_atTop_mono hL tendsto_natCast_atTop_atTop
  have ht := tendsto_iff_norm_sub_tendsto_zero.mp
    (sampledPhysicalFrame_coordinate_limit a k ha ha1 hk χ hχ hχzero hχone F hF hb π L hi)
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  exact (not_lt_of_ge (hbad n)) hn

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_PhysicalFrameSampling
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The actual physical frame controls the sampled modulation tangent -/

open scoped SchwartzMap ContDiff
namespace DefocusingNLS
local notation "E" => EuclideanSpace ℝ (Fin 12)
local notation "Radius" => {L : ℝ // 1 ≤ L}
local notation "Params" => ProfileSymmetryParameters

variable (a b k : ℝ) (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
  (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q)
  (F : Params →L[ℝ] HomogeneousY a k)
  (hphys : ∀ p y, homogeneousPhysicalCLM a k ha ha1 hk (F p) y =
    (p.1 : ℂ) * (Complex.I * Q y) +
    (p.2.2 : ℂ) * (((a : ℂ) - Complex.I * (b : ℂ)) * Q y + cartesianTransport Q y) +
    cartesianDerivative p.2.1 Q y)

include hphys hQ

theorem physicalFrame_smooth (p : Params) :
    ContDiff ℝ ∞ (fun y => homogeneousPhysicalCLM a k ha ha1 hk (F p) y) := by
  have he : (fun y => homogeneousPhysicalCLM a k ha ha1 hk (F p) y) =
      (fun y => (p.1 : ℂ) * (Complex.I * Q y) +
        (p.2.2 : ℂ) * (((a : ℂ) - Complex.I * (b : ℂ)) * Q y + cartesianTransport Q y) +
        cartesianDerivative p.2.1 Q y) := funext (hphys p)
  rw [he]
  exact ((contDiff_const.mul (contDiff_const.mul hQ)).add
    (contDiff_const.mul ((contDiff_const.mul hQ).add
      (cartesianTransport_contDiff Q hQ)))).add (cartesianDerivative_contDiff Q hQ _)

omit hQ in
theorem physicalFrame_sample_bounded (hS : HasCartesianSymbol (-2 * a) Q)
    (χ : 𝓢(E, ℂ)) (hχ : HasCompactSupport (χ : E → ℂ))
    (hχzero : ∀ y : E, 1 ≤ ‖y‖ → χ y = 0)
    (hF : ∀ p, ContDiff ℝ ∞ (fun y => homogeneousPhysicalCLM a k ha ha1 hk (F p) y)) :
    ∀ p, ∃ B : ℝ, 0 ≤ B ∧ ∀ L : Radius,
      ‖sampledPhysicalFrame a k ha ha1 hk χ hχ F hF L p‖ ≤ B := by
  intro p
  have hs : HasCartesianSymbol (-2 * a)
      (fun y => homogeneousPhysicalCLM a k ha ha1 hk (F p) y) := by
    have he := funext (hphys p)
    rw [he]
    exact physical_symmetry_frame_symbol a b ha hS p
  obtain ⟨B, hB, hb⟩ := cutoffProfile_sampling_of_global_symbol a k ha ha1 hk χ hχ hχzero
    _ (hF p) (hs.global_profile_bound a ha)
  exact ⟨B, hB, fun L => hb L.1 L.2⟩

theorem sampledPhysicalFrame_modulation_tangent
    (χ : 𝓢(E, ℂ)) (hχ : HasCompactSupport (χ : E → ℂ))
    (hF : ∀ p, ContDiff ℝ ∞ (fun y => homogeneousPhysicalCLM a k ha ha1 hk (F p) y))
    (L : Radius) (p : Params) :
    sampledPhysicalFrame a k ha ha1 hk χ hχ F hF L (physicalModulationParameterEquiv b p) =
      ((a * p.2.2 : ℝ) - (p.1 : ℂ) * Complex.I) •
        fixedCutoffProfile a k ha ha1 hk L χ hχ Q hQ L.1 +
      p.2.2 • fixedCutoffProfile a k ha ha1 hk L χ hχ (cartesianTransport Q)
        (cartesianTransport_contDiff Q hQ) L.1 +
      fixedCutoffProfile a k ha ha1 hk L χ hχ (cartesianDerivative p.2.1 Q)
        (cartesianDerivative_contDiff Q hQ p.2.1) L.1 := by
  have he :
      cutoffProfileSchwartz L.1 (by linarith [L.2]) χ hχ
        (fun y => homogeneousPhysicalCLM a k ha ha1 hk (F (physicalModulationParameterEquiv b p)) y)
        (hF _) =
      ((a * p.2.2 : ℝ) - (p.1 : ℂ) * Complex.I) •
        cutoffProfileSchwartz L.1 (by linarith [L.2]) χ hχ Q hQ +
      p.2.2 • cutoffProfileSchwartz L.1 (by linarith [L.2]) χ hχ (cartesianTransport Q)
        (cartesianTransport_contDiff Q hQ) +
      cutoffProfileSchwartz L.1 (by linarith [L.2]) χ hχ (cartesianDerivative p.2.1 Q)
        (cartesianDerivative_contDiff Q hQ p.2.1) := by
    ext y
    simp only [cutoffProfileSchwartz_apply, add_apply, smul_apply, Complex.real_smul,
      hphys, physicalModulationParameterEquiv_apply]
    push_cast
    ring
  have hs := congrArg (physicalSchwartzTorusSamplingCLM a k L.1 ha1 hk L.2) he
  simpa only [sampledPhysicalFrame_apply, map_add, map_smul, RingHom.id_apply,
    ContinuousLinearMap.map_smul_of_tower, fixedCutoffProfile_self] using hs

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_PhysicalModulationTaylor
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The full modulation error is quadratic up to the inverse-radius cutoff term -/

open scoped SchwartzMap ContDiff
namespace DefocusingNLS
local notation "E" => EuclideanSpace ℝ (Fin 12)
local notation "Radius" => {L : ℝ // 1 ≤ L}
local notation "Params" => ProfileSymmetryParameters

theorem modulatedCutoffProfile_taylor (a b k : ℝ) (ha : 0 < a) (ha1 : a < 1)
    (hk : 8 < k) (χ : 𝓢(E, ℂ)) (hχ : HasCompactSupport (χ : E → ℂ))
    (hχzero : ∀ y : E, 1 ≤ ‖y‖ → χ y = 0)
    (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q)
    (hsymbol : ∀ n : ℕ, ∃ D : ℝ, 0 ≤ D ∧ ∀ y : E, y ≠ 0 →
      ‖iteratedFDeriv ℝ n Q y‖ ≤ D * ‖y‖ ^ (-2 * a - (n : ℝ)))
    (F : Params →L[ℝ] HomogeneousY a k)
    (hphys : ∀ p y, homogeneousPhysicalCLM a k ha ha1 hk (F p) y =
      (p.1 : ℂ) * (Complex.I * Q y) +
      (p.2.2 : ℂ) * (((a : ℂ) - Complex.I * (b : ℂ)) * Q y + cartesianTransport Q y) +
      cartesianDerivative p.2.1 Q y)
    (hF : ∀ p, ContDiff ℝ ∞ (fun y => homogeneousPhysicalCLM a k ha ha1 hk (F p) y)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : Radius), 2 ≤ L.1 → ∀ p : Params,
      ‖p‖ ≤ 1 / 2 → ‖p‖ ≤ 2 * Real.log 2 →
      ‖modulatedCutoffProfile a k ha ha1 hk χ hχ Q hQ L p -
        sampledPhysicalFrame a k ha ha1 hk χ hχ F hF L (physicalModulationParameterEquiv b p)‖ ≤
        C * (‖p‖ ^ 2 + ‖p‖ / L.1) := by
  obtain ⟨C, hC, hc⟩ := cutoffProfile_modulation_taylor a k ha ha1 hk χ hχ hχzero Q hQ hsymbol
  refine ⟨6 * C, by positivity, ?_⟩
  intro L hL p hp hplog
  have hθ : |p.1| ≤ ‖p‖ := by simpa only [Real.norm_eq_abs] using norm_fst_le p
  have hv : ‖p.2.1‖ ≤ ‖p‖ := (norm_fst_le p.2).trans (norm_snd_le p)
  have ht : |p.2.2| ≤ ‖p‖ := by
    simpa only [Real.norm_eq_abs] using (norm_snd_le p.2).trans (norm_snd_le p)
  let z : ℂ := (a * p.2.2 : ℝ) - (p.1 : ℂ) * Complex.I
  have hz : ‖z‖ ≤ 2 * ‖p‖ := by
    have hb := norm_sub_le ((a * p.2.2 : ℝ) : ℂ) ((p.1 : ℂ) * Complex.I)
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I,
      mul_one, abs_of_pos ha] at hb
    change ‖z‖ ≤ a * |p.2.2| + |p.1| at hb
    nlinarith [mul_nonneg (show 0 ≤ 1 - a by linarith) (abs_nonneg p.2.2)]
  have h := hc L hL p.2.2 p.2.1 z (ht.trans hplog) (by linarith) (by linarith)
  rw [sampledPhysicalFrame_modulation_tangent a b k ha ha1 hk Q hQ F hphys χ hχ hF L p]
  change ‖Complex.exp z • _ - _ - _‖ ≤ _
  apply h.trans
  have hz2 : ‖z‖ ^ 2 ≤ 4 * ‖p‖ ^ 2 := by nlinarith [norm_nonneg z, norm_nonneg p]
  have ht2 : |p.2.2| ^ 2 ≤ ‖p‖ ^ 2 := by nlinarith [abs_nonneg p.2.2, norm_nonneg p]
  have hv2 : ‖p.2.1‖ ^ 2 ≤ ‖p‖ ^ 2 := by nlinarith [norm_nonneg p.2.1, norm_nonneg p]
  have hdiv : ‖p.2.1‖ / L.1 ≤ ‖p‖ / L.1 := div_le_div_of_nonneg_right hv (by linarith [L.2])
  have hs : ‖z‖ ^ 2 + |p.2.2| ^ 2 + ‖p.2.1‖ ^ 2 + ‖p.2.1‖ / L.1 ≤
      6 * (‖p‖ ^ 2 + ‖p‖ / L.1) := by
    nlinarith [show 0 ≤ ‖p‖ / L.1 by positivity]
  exact (mul_le_mul_of_nonneg_left hs hC).trans_eq (by ring)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_PhysicalModulationBound
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalBall_apply _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # A uniform first-order bound for the actual modulation chart -/

open scoped SchwartzMap ContDiff
namespace DefocusingNLS
local notation "E" => EuclideanSpace ℝ (Fin 12)
local notation "Radius" => {L : ℝ // 1 ≤ L}
local notation "Params" => ProfileSymmetryParameters

theorem modulatedCutoffProfile_bound (a k : ℝ) (ha : 0 < a) (ha1 : a < 1)
    (hk : 8 < k) (χ : 𝓢(E, ℂ)) (hχ : HasCompactSupport (χ : E → ℂ))
    (hχzero : ∀ y : E, 1 ≤ ‖y‖ → χ y = 0)
    (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q)
    (hsymbol : ∀ n : ℕ, ∃ D : ℝ, 0 ≤ D ∧ ∀ y : E, y ≠ 0 →
      ‖iteratedFDeriv ℝ n Q y‖ ≤ D * ‖y‖ ^ (-2 * a - (n : ℝ))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : Radius, 2 ≤ L.1 → ∀ p : Params,
      ‖p‖ ≤ 1 / 2 → ‖p‖ ≤ 2 * Real.log 2 →
      ‖modulatedCutoffProfile a k ha ha1 hk χ hχ Q hQ L p‖ ≤ C * ‖p‖ := by
  obtain ⟨A, hA, hfirst⟩ := cutoffProfile_mixed_first_bound a k ha ha1 hk χ hχ hχzero Q hQ hsymbol
  obtain ⟨B, hB, hsample⟩ := cutoffProfile_sampling_of_global_symbol a k ha ha1 hk χ hχ hχzero Q hQ hsymbol
  refine ⟨6 * A + 4 * B, by positivity, ?_⟩
  intro L hL p hp hplog
  have hθ : |p.1| ≤ ‖p‖ := by simpa only [Real.norm_eq_abs] using norm_fst_le p
  have hv : ‖p.2.1‖ ≤ ‖p‖ := (norm_fst_le p.2).trans (norm_snd_le p)
  have ht : |p.2.2| ≤ ‖p‖ := by
    simpa only [Real.norm_eq_abs] using (norm_snd_le p.2).trans (norm_snd_le p)
  let z : ℂ := (a * p.2.2 : ℝ) - (p.1 : ℂ) * Complex.I
  let u := sobolevTranslation (euclideanToTorus ((1 / L.1) • p.2.1))
    (fixedCutoffProfile a k ha ha1 hk L χ hχ Q hQ (expandingRadius L.1 p.2.2))
  let q := fixedCutoffProfile a k ha ha1 hk L χ hχ Q hQ L.1
  have hz : ‖z‖ ≤ 2 * ‖p‖ := by
    have h := norm_sub_le ((a * p.2.2 : ℝ) : ℂ) ((p.1 : ℂ) * Complex.I)
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I,
      mul_one, abs_of_pos ha] at h
    change ‖z‖ ≤ a * |p.2.2| + |p.1| at h
    nlinarith [mul_nonneg (show 0 ≤ 1 - a by linarith) (abs_nonneg p.2.2)]
  have hexp : ‖Complex.exp z - 1‖ ≤ 4 * ‖p‖ :=
    (complex_exp_sub_one_bound z (by linarith)).trans (by linarith)
  have hnexp : ‖Complex.exp z‖ ≤ 3 := by
    have h := norm_le_norm_sub_add (Complex.exp z) 1
    simp only [norm_one] at h
    linarith
  have hu : ‖u - q‖ ≤ 2 * A * ‖p‖ := by
    apply (hfirst L hL p.2.2 p.2.1 (ht.trans hplog) (by linarith)).trans
    nlinarith
  have hq : ‖q‖ ≤ B := by
    simpa only [q, fixedCutoffProfile_self, physicalSchwartzTorusSamplingCLM_apply] using hsample L.1 L.2
  have he : Complex.exp z • u - q =
      Complex.exp z • (u - q) + (Complex.exp z - 1) • q := by
    rw [smul_sub, sub_smul, one_smul]
    abel
  change ‖Complex.exp z • u - q‖ ≤ _
  rw [he]
  calc
    _ ≤ ‖Complex.exp z • (u - q)‖ + ‖(Complex.exp z - 1) • q‖ := norm_add_le _ _
    _ = ‖Complex.exp z‖ * ‖u - q‖ + ‖Complex.exp z - 1‖ * ‖q‖ := by rw [norm_smul, norm_smul]
    _ ≤ 3 * (2 * A * ‖p‖) + (4 * ‖p‖) * B := add_le_add
      (mul_le_mul hnexp hu (norm_nonneg _) (by norm_num))
      (mul_le_mul hexp hq (norm_nonneg _) (by positivity))
    _ = _ := by ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_PhysicalModulationCoordinates
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalBall_apply _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.homogeneousComplexEmbed_apply _root_.OAI.DefocusingNLS.homogeneousComplexImag_apply _root_.OAI.DefocusingNLS.homogeneousComplexImag_embed _root_.OAI.DefocusingNLS.homogeneousComplexReal_apply _root_.OAI.DefocusingNLS.homogeneousComplexReal_embed _root_.OAI.DefocusingNLS.homogeneousComplexificationReal_apply _root_.OAI.DefocusingNLS.homogeneousComplexification_apply _root_.OAI.DefocusingNLS.homogeneousForcedTrajectory_zero _root_.OAI.DefocusingNLS.homogeneousFourierPairing_apply _root_.OAI.DefocusingNLS.homogeneousLinearizedHistory_zero _root_.OAI.DefocusingNLS.homogeneousLinearizedStep_zero _root_.OAI.DefocusingNLS.homogeneousPhysicalL2Product_apply _root_.OAI.DefocusingNLS.homogeneousTopCommutator_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The modulation map approaches the physical invertible frame in the retained coordinates -/

open Filter Topology
open scoped SchwartzMap ContDiff
namespace DefocusingNLS
local notation "E" => EuclideanSpace ℝ (Fin 12)
local notation "Radius" => {L : ℝ // 1 ≤ L}
local notation "Params" => ProfileSymmetryParameters

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

theorem physical_modulation_coordinate_error (a b k : ℝ) (ha : 0 < a) (ha1 : a < 1)
    (hk : 8 < k) (χ : 𝓢(E, ℂ)) (hχ : HasCompactSupport (χ : E → ℂ))
    (hχzero : ∀ y : E, 1 ≤ ‖y‖ → χ y = 0)
    (hχone : ∀ y : E, ‖y‖ ≤ 1 / 2 → χ y = 1)
    (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q) (hS : HasCartesianSymbol (-2 * a) Q)
    (F : Params →L[ℝ] HomogeneousY a k)
    (hphys : ∀ p y, homogeneousPhysicalCLM a k ha ha1 hk (F p) y =
      (p.1 : ℂ) * (Complex.I * Q y) +
      (p.2.2 : ℂ) * (((a : ℂ) - Complex.I * (b : ℂ)) * Q y + cartesianTransport Q y) +
      cartesianDerivative p.2.1 Q y)
    (hF : ∀ p, ContDiff ℝ ∞ (fun y => homogeneousPhysicalCLM a k ha ha1 hk (F p) y))
    (π : HomogeneousY a k →L[ℝ] V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ∃ L₀ : ℝ, ∀ (L : Radius),
      L₀ ≤ L.1 → 2 ≤ L.1 → ∀ p : Params, ‖p‖ ≤ 1 / 2 → ‖p‖ ≤ 2 * Real.log 2 →
      ‖expandingCoordinates a k ha ha1 hk χ π L
          (modulatedCutoffProfile a k ha ha1 hk χ hχ Q hQ L p) -
        π (F (physicalModulationParameterEquiv b p))‖ ≤
      C * (‖p‖ ^ 2 + ‖p‖ / L.1) + ε * ‖(physicalModulationParameterEquiv b).toContinuousLinearMap‖ * ‖p‖ := by
  obtain ⟨A, hA, haTaylor⟩ := modulatedCutoffProfile_taylor a b k ha ha1 hk χ hχ hχzero
    Q hQ (hS.global_profile_bound a ha) F hphys hF
  obtain ⟨J, hJ, hj⟩ := exists_homogeneousLocalization_bound a k ha ha1 hk χ
  let C := ‖π‖ * J * A
  have hC : 0 ≤ C := by dsimp [C] <;> positivity
  refine ⟨C, hC, ?_⟩
  intro ε hε
  have hb := physicalFrame_sample_bounded a b k ha ha1 hk Q F hphys hS χ hχ hχzero hF
  obtain ⟨L₀, hL₀⟩ := sampledPhysicalFrame_coordinate_approximation a k ha ha1 hk χ hχ
    hχzero hχone F hF hb π ε hε
  refine ⟨L₀, ?_⟩
  intro L hL hL2 p hp hplog
  let κ := expandingCoordinates a k ha ha1 hk χ π L
  let S := sampledPhysicalFrame a k ha ha1 hk χ hχ F hF L
  let M := physicalModulationParameterEquiv b
  let u := modulatedCutoffProfile a k ha ha1 hk χ hχ Q hQ L p
  have hκ : ‖κ‖ ≤ ‖π‖ * J := expandingCoordinates_norm_le a k J ha ha1 hk hJ χ π hj L
  have herr : ‖κ (u - S (M p))‖ ≤ C * (‖p‖ ^ 2 + ‖p‖ / L.1) := by
    calc
      _ ≤ ‖κ‖ * ‖u - S (M p)‖ := κ.le_opNorm _
      _ ≤ (‖π‖ * J) * (A * (‖p‖ ^ 2 + ‖p‖ / L.1)) :=
        mul_le_mul hκ (haTaylor L hL2 p hp hplog) (norm_nonneg _) (by positivity)
      _ = _ := by dsimp [C] <;> ring
  have hlinear : ‖κ (S (M p)) - π (F (M p))‖ ≤ ε * ‖M.toContinuousLinearMap‖ * ‖p‖ := by
    have h := ((κ.comp S) - π.comp F).le_opNorm (M p)
    change ‖κ (S (M p)) - π (F (M p))‖ ≤ _ at h
    calc
      _ ≤ ‖κ.comp S - π.comp F‖ * ‖M p‖ := h
      _ ≤ ε * (‖M.toContinuousLinearMap‖ * ‖p‖) := mul_le_mul (hL₀ L hL).le (M.toContinuousLinearMap.le_opNorm p)
        (norm_nonneg _) hε.le
      _ = _ := by ring
  have he : κ u - π (F (M p)) = κ (u - S (M p)) + (κ (S (M p)) - π (F (M p))) := by
    rw [map_sub]
    abel
  change ‖κ u - π (F (M p))‖ ≤ _
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add herr hlinear)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_PhysicalReferenceModulation
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The modulation chart represents the actual physical reference data -/

open scoped SchwartzMap ContDiff
namespace DefocusingNLS
local notation "E" => EuclideanSpace ℝ (Fin 12)
local notation "Radius" => {L : ℝ // 1 ≤ L}

theorem sobolevToExpanding_translation (a k : ℝ) (ha : 0 < a) (hk : 8 < k)
    (x : SchrodingerTorus) (f : FourierL2) :
    sobolevToExpanding a k ha hk (sobolevTranslation x f) =
      sobolevTranslation x (sobolevToExpanding a k ha hk f) := by
  ext n
  simp only [sobolevToExpanding_apply, sobolevTranslation_apply]
  ring

theorem expandingScaleTransfer_translation (a k : ℝ) (ha : 0 < a) (hk : 8 < k)
    (L M : Radius) (hLM : L.1 ≤ M.1) (x : SchrodingerTorus) (f : FourierL2) :
    expandingScaleTransfer a k L.1 M.1 ha hk L.2 hLM (sobolevTranslation x f) =
      sobolevTranslation x (expandingScaleTransfer a k L.1 M.1 ha hk L.2 hLM f) := by
  ext n
  change (expandingScaleRatio a k L.1 M.1 n : ℂ) *
      (torusCharacter n x * f n) = torusCharacter n x *
      ((expandingScaleRatio a k L.1 M.1 n : ℂ) * f n)
  ring

theorem physicalStartingOperator_reference_modulation (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (χ : 𝓢(E, ℂ)) (hχ : HasCompactSupport (χ : E → ℂ))
    (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q)
    (M R : Radius) (θ : ℝ) (x : SchrodingerTorus) :
    physicalStartingOperator a k ha hk M θ x
        (physicalReferenceData a k ha ha1 hk χ hχ Q hQ R) =
      (physicalStartingAmplitude a M θ * (R.1 ^ (2 * a) : ℝ)) •
        sobolevTranslation x (fixedCutoffProfile a k ha ha1 hk M χ hχ Q hQ R.1) := by
  unfold physicalStartingOperator physicalReferenceData
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap,
    ContinuousLinearMap.map_smul_of_tower, sobolevToExpanding_translation,
    sobolevToExpanding_expandingToSobolev,
    expandingScaleTransfer_translation a k ha hk ⟨1, le_rfl⟩ M M.2]
  rw [fixedCutoffProfile_eq_transfer]
  change physicalStartingAmplitude a M θ •
      ((R.1 ^ (2 * a) : ℝ) • sobolevTranslation x
        (expandingNearbyTransfer a k ha hk R M
          (sampledCutoffProfileAtRadius a k ha1 hk χ hχ Q hQ R))) = _
  rw [← IsScalarTower.algebraMap_smul ℂ (R.1 ^ (2 * a)), smul_smul]
  rfl

theorem physicalStartingAmplitude_expandingRadius (a : ℝ) (M R : Radius)
    (t θ : ℝ) (hR : R.1 = expandingRadius M.1 t) :
    physicalStartingAmplitude a M θ * (R.1 ^ (2 * a) : ℝ) =
      Complex.exp ((a * t : ℝ) - (θ : ℂ) * Complex.I) := by
  have hM : 0 < M.1 := lt_of_lt_of_le zero_lt_one M.2
  have hp : M.1 ^ (-2 * a) * R.1 ^ (2 * a) = Real.exp (a * t) := by
    rw [hR, expandingRadius, Real.mul_rpow hM.le (Real.exp_pos _).le,
      ← mul_assoc, ← Real.rpow_add hM, ← Real.exp_mul]
    simp only [neg_mul, neg_add_cancel, Real.rpow_zero, one_mul]
    congr 1
    ring
  unfold physicalStartingAmplitude
  rw [mul_assoc, ← Complex.ofReal_mul, hp, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem physicalStartingPerturbation_reference_modulation (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (χ : 𝓢(E, ℂ)) (hχ : HasCompactSupport (χ : E → ℂ))
    (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q)
    (M R : Radius) (p : ProfileSymmetryParameters)
    (hR : R.1 = expandingRadius M.1 p.2.2) :
    physicalStartingPerturbation a k ha ha1 hk χ hχ Q hQ M p.1
        (euclideanToTorus ((1 / M.1) • p.2.1))
        (physicalReferenceData a k ha ha1 hk χ hχ Q hQ R) =
      modulatedCutoffProfile a k ha ha1 hk χ hχ Q hQ M p := by
  unfold physicalStartingPerturbation modulatedCutoffProfile
  rw [physicalStartingOperator_reference_modulation,
    physicalStartingAmplitude_expandingRadius a M R p.2.2 p.1 hR, hR,
    fixedCutoffProfile_self]
  rfl

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_PhysicalModulationRadius
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Continuous physical parameters with a positive similarity radius -/

open Metric
open scoped SchwartzMap ContDiff
namespace DefocusingNLS
local notation "E" => EuclideanSpace ℝ (Fin 12)
local notation "Params" => ProfileSymmetryParameters
local notation "Radius" => {L : ℝ // 1 ≤ L}

attribute [local irreducible] physicalStartingPerturbation physicalStartingOperator
  sobolevTranslation

theorem continuous_physicalModulationRadius (R : Radius) :
    Continuous (physicalModulationRadius R) := by
  apply Continuous.subtype_mk
  unfold expandingRadius
  fun_prop

theorem physicalModulationRadius_bounds (R : Radius) (hR : 2 ≤ R.1)
    (p : Params) (hp : ‖p‖ ≤ 2 * Real.log 2) :
    (physicalModulationRadius R p).1 = expandingRadius R.1 (-p.2.2) ∧
      R.1 ≤ 2 * (physicalModulationRadius R p).1 ∧
      (physicalModulationRadius R p).1 ≤ 2 * R.1 := by
  have ht : |p.2.2| ≤ 2 * Real.log 2 :=
    (show |p.2.2| ≤ ‖p‖ by simpa only [Real.norm_eq_abs] using
      (norm_snd_le p.2).trans (norm_snd_le p)).trans hp
  have hlo : (1 / 2 : ℝ) ≤ Real.exp (-p.2.2 / 2) := by
    have h := Real.exp_le_exp.mpr
      (show -Real.log 2 ≤ -p.2.2 / 2 by linarith [(abs_le.mp ht).2])
    simpa only [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div] using h
  have hhi : Real.exp (-p.2.2 / 2) ≤ 2 := by
    have h := Real.exp_le_exp.mpr
      (show -p.2.2 / 2 ≤ Real.log 2 by linarith [(abs_le.mp ht).1])
    simpa only [Real.exp_log (by norm_num : (0 : ℝ) < 2)] using h
  have hlow : 1 ≤ expandingRadius R.1 (-p.2.2) := by
    unfold expandingRadius
    nlinarith
  have he : (physicalModulationRadius R p).1 = expandingRadius R.1 (-p.2.2) :=
    max_eq_right hlow
  refine ⟨he, ?_, ?_⟩ <;> rw [he] <;> unfold expandingRadius <;> nlinarith

theorem physicalModulationRadius_cancel (R : Radius) (hR : 2 ≤ R.1)
    (p : Params) (hp : ‖p‖ ≤ 2 * Real.log 2) :
    R.1 = expandingRadius (physicalModulationRadius R p).1 p.2.2 := by
  rw [(physicalModulationRadius_bounds R hR p hp).1]
  unfold expandingRadius
  rw [mul_assoc, ← Real.exp_add]
  have he : -p.2.2 / 2 + p.2.2 / 2 = 0 := by ring
  rw [he, Real.exp_zero, mul_one]

theorem continuous_euclideanToTorus : Continuous euclideanToTorus := by
  apply continuous_pi
  intro i
  exact continuous_quotient_mk'.comp (by fun_prop)

theorem continuous_physicalModulation_shift (R : Radius) :
    Continuous (fun p : Params =>
      euclideanToTorus ((1 / (physicalModulationRadius R p).1) • p.2.1)) := by
  apply continuous_euclideanToTorus.comp
  have hc : Continuous (fun p : Params => 1 / (physicalModulationRadius R p).1) :=
    continuous_const.div
      (continuous_subtype_val.comp (continuous_physicalModulationRadius R))
      (fun p => ne_of_gt (lt_of_lt_of_le zero_lt_one (physicalModulationRadius R p).2))
  exact hc.smul (continuous_fst.comp continuous_snd)

theorem continuous_physicalModulation_perturbation (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (χ : 𝓢(E, ℂ)) (hχ : HasCompactSupport (χ : E → ℂ))
    (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q) (R : Radius) (f : FourierL2) :
    Continuous (fun p : Params =>
      physicalStartingPerturbation a k ha ha1 hk χ hχ Q hQ
        (physicalModulationRadius R p) p.1
        (euclideanToTorus ((1 / (physicalModulationRadius R p).1) • p.2.1)) f) := by
  exact (continuous_physicalStartingPerturbation a k ha ha1 hk χ hχ Q hQ).comp
    (((continuous_physicalModulationRadius R).prodMk
      (continuous_fst.prodMk (continuous_physicalModulation_shift R))).prodMk continuous_const)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_PhysicalStartingChartBounds
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Uniform chart estimates for nearby physical initial data -/

open scoped SchwartzMap ContDiff
namespace DefocusingNLS
local notation "E" => EuclideanSpace ℝ (Fin 12)
local notation "Radius" => {L : ℝ // 1 ≤ L}
local notation "Params" => ProfileSymmetryParameters

attribute [local irreducible] physicalStartingPerturbation physicalStartingOperator
  modulatedCutoffProfile sampledPhysicalFrame physicalReferenceData

theorem physicalStartingPerturbation_coordinate_data_bound
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (a k : ℝ) (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (χ : 𝓢(E, ℂ)) (hχ : HasCompactSupport (χ : E → ℂ))
    (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q)
    (L : Radius) (θ : ℝ) (x : SchrodingerTorus) (f g : FourierL2)
    (κ : FourierL2 →L[ℝ] V) :
    ‖κ (physicalStartingPerturbation a k ha ha1 hk χ hχ Q hQ L θ x f) -
      κ (physicalStartingPerturbation a k ha ha1 hk χ hχ Q hQ L θ x g)‖ ≤
      ‖κ‖ * ‖sobolevToExpanding a k ha hk‖ * ‖f - g‖ := by
  rw [← map_sub]
  exact (κ.le_opNorm _).trans ((mul_le_mul_of_nonneg_left
    (physicalStartingPerturbation_data_bound a k ha ha1 hk χ hχ Q hQ L θ x f g)
    (norm_nonneg _)).trans_eq (by ring))

theorem physicalStartingPerturbation_modulation_bound (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (χ : 𝓢(E, ℂ)) (hχ : HasCompactSupport (χ : E → ℂ))
    (hχzero : ∀ y : E, 1 ≤ ‖y‖ → χ y = 0)
    (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q) (hS : HasCartesianSymbol (-2 * a) Q) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ M R : Radius, 2 ≤ M.1 → ∀ p : Params,
      ‖p‖ ≤ 1 / 2 → ‖p‖ ≤ 2 * Real.log 2 → R.1 = expandingRadius M.1 p.2.2 →
      ∀ f : FourierL2,
      ‖physicalStartingPerturbation a k ha ha1 hk χ hχ Q hQ M p.1
        (euclideanToTorus ((1 / M.1) • p.2.1)) f‖ ≤ A * ‖p‖ +
        ‖sobolevToExpanding a k ha hk‖ *
          ‖f - physicalReferenceData a k ha ha1 hk χ hχ Q hQ R‖ := by
  obtain ⟨A, hA, hbound⟩ := modulatedCutoffProfile_bound a k ha ha1 hk χ hχ hχzero Q hQ
    (hS.global_profile_bound a ha)
  refine ⟨A, hA, ?_⟩
  intro M R hM p hp hplog hR f
  let f₀ := physicalReferenceData a k ha ha1 hk χ hχ Q hQ R
  let P := fun g => physicalStartingPerturbation a k ha ha1 hk χ hχ Q hQ M p.1
    (euclideanToTorus ((1 / M.1) • p.2.1)) g
  have hzero : P f₀ = modulatedCutoffProfile a k ha ha1 hk χ hχ Q hQ M p :=
    physicalStartingPerturbation_reference_modulation a k ha ha1 hk χ hχ Q hQ M R p hR
  have hnorm : ‖P f₀‖ ≤ A * ‖p‖ := by rw [hzero]; exact hbound M hM p hp hplog
  have hd := physicalStartingPerturbation_data_bound a k ha ha1 hk χ hχ Q hQ M p.1
    (euclideanToTorus ((1 / M.1) • p.2.1)) f f₀
  exact ((norm_le_norm_sub_add (P f) (P f₀)).trans
    (add_le_add hd hnorm)).trans_eq (add_comm _ _)

theorem physicalStartingPerturbation_modulation_coordinates
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (a b k : ℝ) (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (χ : 𝓢(E, ℂ)) (hχ : HasCompactSupport (χ : E → ℂ))
    (hχzero : ∀ y : E, 1 ≤ ‖y‖ → χ y = 0)
    (hχone : ∀ y : E, ‖y‖ ≤ 1 / 2 → χ y = 1)
    (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q) (hS : HasCartesianSymbol (-2 * a) Q)
    (F : Params →L[ℝ] HomogeneousY a k)
    (hphys : ∀ p y, homogeneousPhysicalCLM a k ha ha1 hk (F p) y =
      (p.1 : ℂ) * (Complex.I * Q y) +
      (p.2.2 : ℂ) * (((a : ℂ) - Complex.I * (b : ℂ)) * Q y + cartesianTransport Q y) +
      cartesianDerivative p.2.1 Q y)
    (hF : ∀ p, ContDiff ℝ ∞ (fun y => homogeneousPhysicalCLM a k ha ha1 hk (F p) y))
    (π : HomogeneousY a k →L[ℝ] V) (B : ℝ)
    (hκ : ∀ L : Radius, ‖expandingCoordinates a k ha ha1 hk χ π L‖ ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ∃ L₀ : ℝ, ∀ M R : Radius,
      L₀ ≤ M.1 → 2 ≤ M.1 → ∀ p : Params, ‖p‖ ≤ 1 / 2 → ‖p‖ ≤ 2 * Real.log 2 →
      R.1 = expandingRadius M.1 p.2.2 → ∀ f : FourierL2,
      ‖expandingCoordinates a k ha ha1 hk χ π M
          (physicalStartingPerturbation a k ha ha1 hk χ hχ Q hQ M p.1
            (euclideanToTorus ((1 / M.1) • p.2.1)) f) -
        π (F (physicalModulationParameterEquiv b p))‖ ≤
      C * (‖p‖ ^ 2 + ‖p‖ / M.1) +
        ε * ‖(physicalModulationParameterEquiv b).toContinuousLinearMap‖ * ‖p‖ +
        B * ‖sobolevToExpanding a k ha hk‖ *
          ‖f - physicalReferenceData a k ha ha1 hk χ hχ Q hQ R‖ := by
  obtain ⟨C, hC, hc⟩ := physical_modulation_coordinate_error a b k ha ha1 hk χ hχ hχzero hχone
    Q hQ hS F hphys hF π
  refine ⟨C, hC, ?_⟩
  intro ε hε
  obtain ⟨L₀, hL₀⟩ := hc ε hε
  refine ⟨L₀, ?_⟩
  intro M R hM hM2 p hp hplog hR f
  let f₀ := physicalReferenceData a k ha ha1 hk χ hχ Q hQ R
  let P := fun g => physicalStartingPerturbation a k ha ha1 hk χ hχ Q hQ M p.1
    (euclideanToTorus ((1 / M.1) • p.2.1)) g
  let κ := expandingCoordinates a k ha ha1 hk χ π M
  have hzero : P f₀ = modulatedCutoffProfile a k ha ha1 hk χ hχ Q hQ M p :=
    physicalStartingPerturbation_reference_modulation a k ha ha1 hk χ hχ Q hQ M R p hR
  have hd : ‖κ (P f) - κ (P f₀)‖ ≤ B * ‖sobolevToExpanding a k ha hk‖ * ‖f - f₀‖ :=
    (physicalStartingPerturbation_coordinate_data_bound a k ha ha1 hk χ hχ Q hQ M p.1
      (euclideanToTorus ((1 / M.1) • p.2.1)) f f₀ κ).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hκ M) (norm_nonneg _))
        (norm_nonneg _))
  have he := hL₀ M hM hM2 p hp hplog
  rw [← hzero] at he
  exact (norm_sub_le_norm_sub_add_norm_sub (κ (P f)) (κ (P f₀)) _).trans
    ((add_le_add hd he).trans_eq (by ring))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_PhysicalOpenStableOrbit
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.homogeneousComplexEmbed_apply _root_.OAI.DefocusingNLS.homogeneousComplexImag_apply _root_.OAI.DefocusingNLS.homogeneousComplexImag_embed _root_.OAI.DefocusingNLS.homogeneousComplexReal_apply _root_.OAI.DefocusingNLS.homogeneousComplexReal_embed _root_.OAI.DefocusingNLS.homogeneousComplexificationReal_apply _root_.OAI.DefocusingNLS.homogeneousComplexification_apply _root_.OAI.DefocusingNLS.homogeneousForcedTrajectory_zero _root_.OAI.DefocusingNLS.homogeneousLinearizedHistory_zero _root_.OAI.DefocusingNLS.homogeneousLinearizedStep_zero _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # An open physical family from the actual flat stable graph and symmetry frame -/

open Set Metric Filter Topology
open scoped SchwartzMap ContDiff
namespace DefocusingNLS
local notation "E" => EuclideanSpace ℝ (Fin 12)
local notation "Radius" => {L : ℝ // 1 ≤ L}
local notation "Params" => ProfileSymmetryParameters

attribute [local irreducible] physicalStartingPerturbation physicalStartingOperator
  physicalReferenceData modulatedCutoffProfile sampledPhysicalFrame
  expandingCoordinates expandingPicard expandingNonlinearReaction
  sampledCutoffProfileOrbit

theorem physical_cutoff_orbit_open_of_frame
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (a b k : ℝ) (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (m : ℕ)
    (χ : 𝓢(E, ℂ)) (hχ : HasCompactSupport (χ : E → ℂ))
    (hχzero : ∀ y : E, 1 ≤ ‖y‖ → χ y = 0)
    (hχone : ∀ y : E, ‖y‖ ≤ 1 / 2 → χ y = 1)
    (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q) (hS : HasCartesianSymbol (-2 * a) Q)
    (F : Params →L[ℝ] HomogeneousY a k)
    (hphys : ∀ p y, homogeneousPhysicalCLM a k ha ha1 hk (F p) y =
      (p.1 : ℂ) * (Complex.I * Q y) +
      (p.2.2 : ℂ) * (((a : ℂ) - Complex.I * (b : ℂ)) * Q y + cartesianTransport Q y) +
      cartesianDerivative p.2.1 Q y)
    (π : HomogeneousY a k →L[ℝ] V)
    (C : Params ≃L[ℝ] V)
    (hC : ∀ p, C p = π (F (physicalModulationParameterEquiv b p)))
    (hgraph : HasContinuousCoordinateStableOrbits a b k ha ha1 hk m χ hχ Q hQ
      (expandingCoordinates a k ha ha1 hk χ π)) :
    ∃ U : Set FourierL2, U.Nonempty ∧ IsOpen U ∧
      ∀ f ∈ U, HasPhysicalCutoffOrbit a b k ha ha1 hk m χ hχ Q hQ f := by
  let : Nontrivial V := C.toEquiv.symm.nontrivial
  obtain ⟨Jloc, hJloc, hloc⟩ := exists_homogeneousLocalization_bound a k ha ha1 hk χ
  let B := max 1 (‖π‖ * Jloc)
  have hB : 0 ≤ B := (by norm_num : (0 : ℝ) ≤ 1).trans (le_max_left _ _)
  let κ := expandingCoordinates a k ha ha1 hk χ π
  have hκ (L : Radius) : ‖κ L‖ ≤ B :=
    (expandingCoordinates_norm_le a k Jloc ha ha1 hk hJloc χ π hloc L).trans (le_max_right _ _)
  obtain ⟨A, hA, hnorm⟩ := physicalStartingPerturbation_modulation_bound a k ha ha1 hk
    χ hχ hχzero Q hQ hS
  have hF := physicalFrame_smooth a b k ha ha1 hk Q hQ F hphys
  obtain ⟨E₀, hE₀, hcoord⟩ := physicalStartingPerturbation_modulation_coordinates a b k ha ha1 hk
    χ hχ hχzero hχone Q hQ hS F hphys hF π B hκ
  let D := ‖sobolevToExpanding a k ha hk‖
  let H := ‖C.symm.toContinuousLinearMap‖
  let M := ‖(physicalModulationParameterEquiv b).toContinuousLinearMap‖
  obtain ⟨ν, hν, hbudget⟩ := exists_physical_modulation_budget A B D E₀ H M
    hA hB (norm_nonneg _) hE₀ (norm_nonneg _) (norm_nonneg _)
  obtain ⟨ρ, hρ, Cg, _, K, hK, hg⟩ := hgraph ν hν
  obtain ⟨r, ε, η, J, δ, hr, hrhalf, hrlog, hε, hη, hJ, hδ, hDδ, hW, hsmall⟩ :=
    hbudget ρ K hρ hK
  obtain ⟨L₀, ζ, hζc, hπc, hinv, G, hGc, hG⟩ := hg η hη
  obtain ⟨Lerr, herror⟩ := hcoord ε hε
  let Lbig := max J (max L₀ (max Lerr 2))
  have hJbig : J ≤ Lbig := le_max_left _ _
  have hL₀big : L₀ ≤ Lbig := (le_max_left _ _).trans (le_max_right _ _)
  have hLerrbig : Lerr ≤ Lbig := (le_max_left _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _))
  have h2big : 2 ≤ Lbig := hJ.trans hJbig
  let R : Radius := ⟨2 * Lbig, by linarith⟩
  have hR : 2 ≤ R.1 := by change 2 ≤ 2 * Lbig; linarith
  let f₀ := physicalReferenceData a k ha ha1 hk χ hχ Q hQ R
  refine ⟨ball f₀ δ, ⟨f₀, mem_ball_self hδ⟩, isOpen_ball, ?_⟩
  intro f hf
  have hdist : ‖f - f₀‖ ≤ δ := (mem_ball_iff_norm.mp hf).le
  let L := fun p : closedBall (0 : Params) r => physicalModulationRadius R p.1
  have hLc : Continuous L := (continuous_physicalModulationRadius R).comp continuous_subtype_val
  have hpbound (p : closedBall (0 : Params) r) : ‖p.1‖ ≤ r := by
    simpa only [mem_closedBall, dist_zero_right] using p.2
  have hLp (p : closedBall (0 : Params) r) : Lbig ≤ (L p).1 := by
    have h := (physicalModulationRadius_bounds R hR p.1 ((hpbound p).trans hrlog)).2.1
    change 2 * Lbig ≤ 2 * (L p).1 at h
    linarith
  have hLR (p : closedBall (0 : Params) r) : R.1 = expandingRadius (L p).1 p.1.2.2 :=
    physicalModulationRadius_cancel R hR p.1 ((hpbound p).trans hrlog)
  let P := fun p : closedBall (0 : Params) r =>
    physicalStartingPerturbation a k ha ha1 hk χ hχ Q hQ (L p) p.1.1
      (euclideanToTorus ((1 / (L p).1) • p.1.2.1)) f
  have hPc : Continuous P := (continuous_physicalModulation_perturbation a k ha ha1 hk
    χ hχ Q hQ R f).comp continuous_subtype_val
  have hPn (p : closedBall (0 : Params) r) : ‖P p‖ ≤ (A + 1) * r := by
    have h := hnorm (L p) R (h2big.trans (hLp p)) p.1
      ((hpbound p).trans hrhalf) ((hpbound p).trans hrlog) (hLR p) f
    apply h.trans
    change A * ‖p.1‖ + D * ‖f - f₀‖ ≤ _
    have hd := mul_le_mul_of_nonneg_left hdist (norm_nonneg (sobolevToExpanding a k ha hk))
    have hp := mul_le_mul_of_nonneg_left (hpbound p) hA
    nlinarith
  have hw (p : closedBall (0 : Params) r) :
      ‖stableFrameProjection (ζ (L p)) (K • κ (L p)) (P p)‖ ≤ 2 * K * B * (A + 1) * r := by
    have hi := hinv (L p) (hL₀big.trans (hLp p))
    exact (normalized_stable_projection_bound K B hK.le (κ (L p)) (hκ (L p))
      (ζ (L p)) hi.2.1 hi.1 (P p)).trans
      ((mul_le_mul_of_nonneg_left (hPn p) (by positivity)).trans_eq (by ring))
  let err := E₀ * (r ^ 2 + r / J) + ε * M * r + B * D * δ
  have herr (p : closedBall (0 : Params) r) : ‖κ (L p) (P p) - C p.1‖ ≤ err := by
    have h := herror (L p) R (hLerrbig.trans (hLp p)) (h2big.trans (hLp p)) p.1
      ((hpbound p).trans hrhalf) ((hpbound p).trans hrlog) (hLR p) f
    rw [← hC] at h
    apply h.trans
    have hsq : ‖p.1‖ ^ 2 ≤ r ^ 2 := by nlinarith [norm_nonneg p.1, hpbound p]
    have hdiv : ‖p.1‖ / (L p).1 ≤ r / J :=
      (div_le_div_of_nonneg_right (hpbound p) (by linarith [(L p).2])).trans
        (div_le_div_of_nonneg_left hr.le (by linarith : 0 < J) (hJbig.trans (hLp p)))
    exact add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left (add_le_add hsq hdiv) hE₀)
      (mul_le_mul_of_nonneg_left (hpbound p) (by positivity)))
      (mul_le_mul_of_nonneg_left hdist (by positivity))
  have hκc : Continuous (fun q : Radius × FourierL2 => κ q.1 q.2) := by
    have hc : Continuous (fun q : Radius × FourierL2 => K⁻¹ • (K • κ q.1) q.2) :=
      continuous_const.smul hπc
    simpa only [smul_apply, smul_smul, inv_mul_cancel₀ hK.ne', one_smul] using hc
  obtain ⟨p, q, hqp, hqf⟩ := normalized_flatStableGraph_intersection C r ρ L₀ err ν η
    (2 * K * B * (A + 1) * r) K hr.le hν.le hK hW κ ζ hκc hζc
    (fun L hL => (hinv L hL).1) G hGc (fun q => (hG q).2.2.1)
    (fun q => (hG q).2.2.2.1) L hLc (fun p => hL₀big.trans (hLp p)) P hPc hw herr hsmall
  obtain ⟨u, hu, hu0, hsol, hdecay⟩ := (hG q).2.2.2.2
  refine ⟨q.1.1, p.1.1, euclideanToTorus ((1 / (L p).1) • p.1.2.1), u, hu, ?_, hsol, hdecay⟩
  rw [hu0, hqf]
  have hqzero : sampledCutoffProfileOrbit a k q.1.1.1 ha1 hk q.1.1.2 χ hχ Q hQ 0 =
      sampledCutoffProfileAtRadius a k ha1 hk χ hχ Q hQ q.1.1 := by
    unfold sampledCutoffProfileOrbit
    congr 1
    apply Subtype.ext
    simp [expandingRadius]
  rw [hqzero, hqp]
  unfold P physicalStartingPerturbation
  abel

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_PhysicalCoordinateOpen
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Openness for the retained physical symmetry coordinates -/

open Set
open scoped SchwartzMap ContDiff
namespace DefocusingNLS
local notation "E" => EuclideanSpace ℝ (Fin 12)
local notation "Params" => ProfileSymmetryParameters

attribute [local irreducible] HasPhysicalCoordinateStableOrbits HasPhysicalDiagonalFrame
  HasPhysicalCoordinateFrame HasContinuousDiagonalCoordinateOrbits
  HasContinuousCoordinateStableOrbits diagonalRealCoordinates

theorem physicalCoordinateStableOrbits_open_oai
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (a b k : ℝ) (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (m : ℕ)
    (χ : 𝓢(E, ℂ)) (hχ : HasCompactSupport (χ : E → ℂ))
    (hχzero : ∀ y : E, 1 ≤ ‖y‖ → χ y = 0)
    (hχone : ∀ y : E, ‖y‖ ≤ 1 / 2 → χ y = 1)
    (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q) (hS : HasCartesianSymbol (-2 * a) Q)
    (π : HomogeneousY a k →L[ℝ] V)
    (h : HasPhysicalCoordinateStableOrbits a b k ha ha1 hk m χ hχ Q hQ π) :
    ∃ U : Set FourierL2, U.Nonempty ∧ IsOpen U ∧
      ∀ f ∈ U, HasPhysicalCutoffOrbit a b k ha ha1 hk m χ hχ Q hQ f := by
  unfold HasPhysicalCoordinateStableOrbits at h
  obtain ⟨G, hspan, hspec, F, _, hphys, hframe, hgraph⟩ := h
  unfold HasPhysicalDiagonalFrame HasPhysicalCoordinateFrame at hframe
  obtain ⟨B, hB⟩ := hframe
  let : FiniteDimensional ℝ V := FiniteDimensional.trans ℝ ℂ V
  let c := diagonalRealCoordinates π G hspan hspec
  let C : Params ≃L[ℝ] c.range := (physicalModulationParameterEquiv b).trans B
  have hC (p : Params) : C p = c.rangeRestrict (F (physicalModulationParameterEquiv b p)) := by
    apply Subtype.ext
    exact hB (physicalModulationParameterEquiv b p)
  unfold HasContinuousDiagonalCoordinateOrbits at hgraph
  exact physical_cutoff_orbit_open_of_frame a b k ha ha1 hk m χ hχ hχzero hχone Q hQ hS
    F hphys c.rangeRestrict C hC hgraph

end DefocusingNLS

end OAI
end

theorem solution.{u_1} : type_of% @OAI.DefocusingNLS.physicalCoordinateStableOrbits_open_oai.{u_1} := @OAI.DefocusingNLS.physicalCoordinateStableOrbits_open_oai.{u_1}
