-- Prove2me | solution 1 for OAI.DefocusingNLS.radialMatched_exists_stable_transfer_with_contour
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T06:46:17.257632+00:00
-- url     : https://prove2.me/submissions/4bf7f951-bb1f-44ef-9497-f2444b475c8d

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Algebra.Group.Commute.Units
import Mathlib.Algebra.Module.ZLattice.Summable
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.GeomSum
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
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.Dual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.HahnBanach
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
import Mathlib.Dynamics.FixedPoints.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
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
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Idempotent
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict
import Mathlib.Topology.Algebra.Module.Determinant
import Mathlib.Topology.Algebra.Order.Field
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
import Definitions.hex_d1.hex_a7.Def_OAIQ533NLSB010
import Theorems.hex_fd.hex_4c.Thm_OAI_DefocusingNLS_radialMatched_exists_common_order

section
-- module Solutions.OAIQ533NLS.Compat
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
namespace OAI

/-! Compatibility with the newer Lean core OpenAI's code was written against: lemmas it uses by
names this environment (Lean 4.33.1, Mathlib 0df444a) does not have yet. Each is the
corresponding `if_pos` / `if_neg` / `dif_pos` / `dif_neg`. The `dite` forms are stated as
`dite p a b`, not with the `if hp : p then …` notation: its eta-expanded lambdas form is a higher-order pattern
that `rw` cannot find (DepthThree, PeriodicTiling 2026-10-25). -/
section OAICompat434
/-- Mathlib's newer name for `measurable_pi_lambda` (with `f` implicit). -/
theorem Measurable.of_eval {δ ι : Type*} {π : ι → Type*} [MeasurableSpace δ]
    [∀ i, MeasurableSpace (π i)] {f : δ → ∀ i, π i}
    (h : ∀ i, Measurable fun a => f a i) : Measurable f := measurable_pi_lambda f h
end OAICompat434

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_InteriorDerivativeLipschitz
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Extending the interior derivative estimate to closed time slabs -/

open Set

namespace DefocusingNLS

theorem norm_sub_le_of_interior_derivative
    (F D : ℝ → ℂ) (T C : ℝ) (hT : 0 ≤ T) (hF : Continuous F)
    (hd : ∀ s ∈ Ioo 0 T, HasDerivAt F (D s) s)
    (hbound : ∀ s ∈ Ioo 0 T, ‖D s‖ ≤ C)
    (s t : ℝ) (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    ‖F t - F s‖ ≤ C * |t - s| := by
  rcases hT.eq_or_lt with hT | hT
  · have hs0 : s = 0 := by linarith [hs.1, hs.2]
    have ht0 : t = 0 := by linarith [ht.1, ht.2]
    simp [hs0, ht0]
  have hclosed : IsClosed {p : ℝ × ℝ | ‖F p.2 - F p.1‖ ≤ C * |p.2 - p.1|} :=
    isClosed_le ((hF.comp continuous_snd).sub (hF.comp continuous_fst)).norm
      (continuous_const.mul ((continuous_snd.sub continuous_fst).abs))
  have hin : Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) T ⊆
      {p : ℝ × ℝ | ‖F p.2 - F p.1‖ ≤ C * |p.2 - p.1|} := by
    intro p hp
    have he := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x hx => (hd x hx).hasDerivWithinAt) hbound (convex_Ioo (0 : ℝ) T) hp.1 hp.2
    simpa only [Set.mem_ofPred_eq, Real.norm_eq_abs] using he
  have he := hclosed.closure_subset_iff.mpr hin
  have hmem : (s, t) ∈ closure (Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) T) := by
    rw [closure_prod_eq, closure_Ioo hT.ne]
    exact ⟨hs, ht⟩
  exact he hmem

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
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SchrodingerGenerator
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingNonlinearRemainder_zero _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingRealBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.expandingTransferVector_apply _root_.OAI.DefocusingNLS.fourierAbsolute_apply _root_.OAI.DefocusingNLS.fourierAbsolute_norm _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierConjugate_apply _root_.OAI.DefocusingNLS.fourierConjugate_involutive _root_.OAI.DefocusingNLS.fourierConjugate_norm _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.fourierTranslateVector_apply _root_.OAI.DefocusingNLS.fourierTranslation_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevBilinearProduct_apply _root_.OAI.DefocusingNLS.sobolevConjugation_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevProduct_apply _root_.OAI.DefocusingNLS.sobolevRealBilinearProduct_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply _root_.OAI.DefocusingNLS.sobolevTorusEmbedding_apply _root_.OAI.DefocusingNLS.sobolevTranslation_apply _root_.OAI.DefocusingNLS.sobolevTranslation_zero _root_.OAI.DefocusingNLS.spatialFourierCharacter_norm _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Two-derivative loss for the free Schrödinger evolution

In the common weighted-ℓ² model, the inclusion from `H^k` to `H^(k-2)`
multiplies by `(1+|n|²)⁻¹`. The time derivative is the bounded multiplier
`-i |n|²/(1+|n|²)`. Finite Fourier sums give the derivative of the full
flow by uniform convergence of their derivatives.
-/

open Filter Topology
open scoped ENNReal

namespace DefocusingNLS

/-- The scalar phase has the exact Schrödinger derivative. -/
theorem hasDerivAt_schrodingerMultiplier_mul (n : frequencyLattice) (c : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => schrodingerMultiplier s n * c)
      (schrodingerMultiplier t n * (-Complex.I * ((‖n‖ ^ 2 : ℝ) : ℂ) * c)) t := by
  have h := (((((hasDerivAt_id (t : ℂ)).mul_const ((‖n‖ ^ 2 : ℝ) : ℂ)).const_mul
    (-Complex.I)).cexp).mul_const c).comp_ofReal
  simpa [schrodingerMultiplier, mul_assoc] using h

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SobolevMultiplication
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingNonlinearRemainder_zero _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingRealBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.expandingTransferVector_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierConjugate_apply _root_.OAI.DefocusingNLS.fourierConjugate_involutive _root_.OAI.DefocusingNLS.fourierConjugate_norm _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevConjugation_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevRealBilinearProduct_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply _root_.OAI.DefocusingNLS.sobolevTranslation_apply _root_.OAI.DefocusingNLS.sobolevTranslation_zero _root_.OAI.DefocusingNLS.spatialFourierCharacter_norm _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Sobolev multiplication agrees with pointwise multiplication on the torus -/

namespace DefocusingNLS

theorem frequencyCoordinates_add (m n : frequencyLattice) (j : Fin 12) :
    frequencyCoordinates (m + n) j = frequencyCoordinates m j + frequencyCoordinates n j := by
  apply Int.cast_injective (α := ℝ)
  simp only [Int.cast_add, frequencyCoordinates_coe]
  rfl

theorem torusCharacter_frequency_add (m n : frequencyLattice) (x : SchrodingerTorus) :
    torusCharacter (m + n) x = torusCharacter m x * torusCharacter n x := by
  change (∏ j, fourier (frequencyCoordinates (m + n) j) (x j)) = _
  simp only [frequencyCoordinates_add, fourier_add]
  exact Finset.prod_mul_distrib

/-- Collect an absolutely convergent double series by the sum of its frequencies. -/
theorem tsum_frequency_convolution (a b : frequencyLattice → ℂ)
    (ha : Summable (fun n => ‖a n‖)) (hb : Summable (fun n => ‖b n‖)) :
    (∑' n, a n) * (∑' n, b n) = ∑' n, ∑' m, a m * b (n - m) := by
  let D : frequencyLattice × frequencyLattice → ℂ := fun p => a p.1 * b p.2
  let C : frequencyLattice × frequencyLattice → ℂ := fun p => a p.2 * b (p.1 - p.2)
  have heq : D = C ∘ frequencySumEquiv := by
    funext p
    change a p.1 * b p.2 = a p.1 * b (p.1 + p.2 - p.1)
    rw [add_sub_cancel_left]
  have hD : Summable D := summable_mul_of_summable_norm ha hb
  have hC : Summable C := frequencySumEquiv.summable_iff.mp (heq ▸ hD)
  calc
    _ = ∑' p, D p := tsum_mul_tsum_of_summable_norm ha hb
    _ = ∑' p, C p := by rw [heq]; exact frequencySumEquiv.tsum_eq C
    _ = ∑' n, ∑' m, C (n,m) := hC.tsum_prod

/-- The absolutely convergent Fourier Cauchy product on the actual torus. -/
theorem tsum_fourier_product (a b : frequencyLattice → ℂ)
    (ha : Summable (fun n => ‖a n‖)) (hb : Summable (fun n => ‖b n‖))
    (x : SchrodingerTorus) :
    (∑' n, a n * torusCharacter n x) * (∑' n, b n * torusCharacter n x) =
      ∑' n, (∑' m, a m * b (n - m)) * torusCharacter n x := by
  have ha' : Summable (fun n => ‖a n * torusCharacter n x‖) := by simpa using ha
  have hb' : Summable (fun n => ‖b n * torusCharacter n x‖) := by simpa using hb
  rw [tsum_frequency_convolution _ _ ha' hb']
  apply tsum_congr
  intro n
  rw [← tsum_mul_right]
  apply tsum_congr
  intro m
  have hchar : torusCharacter m x * torusCharacter (n - m) x = torusCharacter n x := by
    rw [← torusCharacter_frequency_add, add_sub_cancel]
  calc
    _ = (a m * b (n - m)) * (torusCharacter m x * torusCharacter (n - m) x) := by ring
    _ = _ := by rw [hchar]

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

theorem torusCharacter_neg (n : frequencyLattice) (x : SchrodingerTorus) :
    torusCharacter (-n) x = conj (torusCharacter n x) := by
  change (∏ j, fourier (frequencyCoordinates (-n) j) (x j)) =
    conj (∏ j, fourier (frequencyCoordinates n j) (x j))
  simp only [frequencyCoordinates_neg, fourier_neg, map_prod]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingTorus
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Uniform point observation for the expanding-torus norm

Torus coordinates are normalized by the expanding scale. The coefficient norm
is exactly the volume-weighted `Y_L` norm, with no change of Fourier weight.
-/

open Filter Topology

namespace DefocusingNLS

theorem expandingTorusFunction_point_bound (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L)
    (f : FourierL2) (x : SchrodingerTorus) :
    ‖expandingTorusFunction a k L f x‖ ≤ expandingEmbeddingBound a k * ‖f‖ :=
  (ContinuousMap.norm_coe_le_norm _ x).trans
    (expandingTorusFunction_norm_le a k L ha ha1 hk hL f)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingMultiplication
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The uniform expanding-torus algebra -/

namespace DefocusingNLS

/-- The uniform algebra product agrees with the product of represented functions. -/
theorem expandingTorusFunction_product (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (f g : FourierL2) :
    expandingTorusFunction a k L (expandingProduct a k L ha ha1 hk hL f g) =
      expandingTorusFunction a k L f * expandingTorusFunction a k L g := by
  ext x
  simp only [ContinuousMap.mul_apply, expandingTorusFunction_apply a k L ha ha1 hk hL,
    expandingProduct_coefficient]
  exact (tsum_fourier_product (expandingFourierCoefficient a k L f)
    (expandingFourierCoefficient a k L g)
    (summable_norm_expandingFourierCoefficient a k L ha ha1 hk hL f)
    (summable_norm_expandingFourierCoefficient a k L ha ha1 hk hL g) x).symm

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingNonlinearity
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingNonlinearRemainder_zero _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.expandingTransferVector_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.schwartzOddPower_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply _root_.OAI.DefocusingNLS.spatialFourierCharacter_norm _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The actual odd-power map on the expanding-torus norm -/

open scoped ComplexConjugate

namespace DefocusingNLS

theorem expandingTorusFunction_conjugate (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L)
    (f : FourierL2) (x : SchrodingerTorus) :
    expandingTorusFunction a k L (fourierConjugate f) x =
      conj (expandingTorusFunction a k L f x) := by
  rw [expandingTorusFunction_apply a k L ha ha1 hk hL,
    expandingTorusFunction_apply a k L ha ha1 hk hL, Complex.conj_tsum,
    ← (Equiv.neg frequencyLattice).tsum_eq
      (fun n => expandingFourierCoefficient a k L (fourierConjugate f) n * torusCharacter n x)]
  simp only [Equiv.neg_apply, expandingFourierCoefficient_conjugate, neg_neg,
    torusCharacter_neg, map_mul]

theorem expandingOddPower_apply (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (m : ℕ)
    (f : FourierL2) (x : SchrodingerTorus) :
    expandingTorusFunction a k L (expandingOddPower a k L ha ha1 hk hL m f) x =
      oddPowerNonlinearity m (expandingTorusFunction a k L f x) := by
  induction m with
  | zero => simp [expandingOddPower, oddPowerNonlinearity]
  | succ m ih =>
    simp only [expandingOddPower, expandingTorusFunction_product a k L ha ha1 hk hL,
      ContinuousMap.mul_apply, expandingTorusFunction_conjugate a k L ha ha1 hk hL, ih]
    simp only [oddPowerNonlinearity, pow_succ, starRingEnd_apply]
    ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingScaleTransfer
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingNonlinearRemainder_zero _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply _root_.OAI.DefocusingNLS.spatialFourierCharacter_norm _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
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

private theorem expandingCoefficient_injective (a k L : ℝ) (hL : 1 ≤ L) :
    Function.Injective (expandingFourierCoefficient a k L) := by
  intro f g h
  ext n
  have hn := congrFun h n
  have he := congrArg (fun z : ℂ => (expandingSobolevWeight a k L n : ℂ) * z) hn
  simpa only [weight_mul_expandingFourierCoefficient a k L hL] using he

@[simp] theorem expandingScaleTransfer_self (a k L : ℝ)
    (ha : 0 < a) (hk : 8 < k) (hL : 1 ≤ L) :
    expandingScaleTransfer a k L L ha hk hL le_rfl = ContinuousLinearMap.id ℂ FourierL2 := by
  apply ContinuousLinearMap.ext
  intro f
  apply expandingCoefficient_injective a k L hL
  funext n
  exact expandingScaleTransfer_coefficient a k L L ha hk hL le_rfl f n

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingFreeStep
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingNonlinearRemainder_zero _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply _root_.OAI.DefocusingNLS.spatialFourierCharacter_norm _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The exact free step on expanding tori

This is the normalized-coordinate form of manuscript (lin:free-flow),
including the amplitude and the change from `Y_L` to `Y_(L exp(s/2))`.
-/

namespace DefocusingNLS

theorem expandingRadius_add (L s t : ℝ) :
    expandingRadius (expandingRadius L s) t = expandingRadius L (s + t) := by
  unfold expandingRadius
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

theorem expandingFreeAmplitude_add (a b s t : ℝ) :
    expandingFreeAmplitude a b (s + t) =
      expandingFreeAmplitude a b s * expandingFreeAmplitude a b t := by
  unfold expandingFreeAmplitude
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem expandingFreeTime_add (L s t : ℝ) (hL : 1 ≤ L) :
    expandingFreeTime L (s + t) =
      expandingFreeTime L s + expandingFreeTime (expandingRadius L s) t := by
  have hR : expandingRadius L s ^ (-2 : ℝ) = L ^ (-2 : ℝ) * Real.exp (-s) := by
    unfold expandingRadius
    rw [Real.mul_rpow (by linarith : 0 ≤ L) (Real.exp_pos _).le, ← Real.exp_mul]
    congr 2
    ring
  unfold expandingFreeTime
  rw [hR, neg_add, Real.exp_add]
  ring

theorem expandingFourierCoefficient_schrodingerFlow (a k L t : ℝ)
    (f : FourierL2) (n : frequencyLattice) :
    expandingFourierCoefficient a k L (schrodingerFlow t f) n =
      schrodingerMultiplier t n * expandingFourierCoefficient a k L f n := by
  simp only [expandingFourierCoefficient, schrodingerFlow_apply]
  ring

/-- The physical coefficients have exactly the phase in the manuscript's free formula. -/
theorem expandingFreeStep_coefficient (a b k L s : ℝ)
    (ha : 0 < a) (hk : 8 < k) (hL : 1 ≤ L) (hs : 0 ≤ s)
    (f : FourierL2) (n : frequencyLattice) :
    expandingFourierCoefficient a k (expandingRadius L s)
        (expandingFreeStep a b k L s ha hk hL hs f) n =
      expandingFreeAmplitude a b s * schrodingerMultiplier (expandingFreeTime L s) n *
        expandingFourierCoefficient a k L f n := by
  rw [expandingFreeStep_apply, expandingFourierCoefficient_smul,
    expandingScaleTransfer_coefficient, expandingFourierCoefficient_schrodingerFlow, mul_assoc]

@[simp] theorem expandingFreeStep_zero (a b k L : ℝ)
    (ha : 0 < a) (hk : 8 < k) (hL : 1 ≤ L) :
    expandingFreeStep a b k L 0 ha hk hL le_rfl = ContinuousLinearMap.id ℂ FourierL2 := by
  ext f n
  simp [expandingFreeStep, expandingFreeAmplitude, expandingFreeTime, expandingRadius]

private theorem freeStep_coefficients_injective (a k L : ℝ) (hL : 1 ≤ L) :
    Function.Injective (expandingFourierCoefficient a k L) := by
  intro f g h
  ext n
  have hn := congrArg (fun z : ℂ => (expandingSobolevWeight a k L n : ℂ) * z)
    (congrFun h n)
  simpa only [weight_mul_expandingFourierCoefficient a k L hL] using hn

/-- The free steps form the forward propagator on the moving family of tori. -/
theorem expandingFreeStep_add (a b k L s t : ℝ)
    (ha : 0 < a) (hk : 8 < k) (hL : 1 ≤ L) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (expandingFreeStep a b k (expandingRadius L s) t ha hk
        (hL.trans (expandingRadius_ge L s hL hs)) ht).comp
      (expandingFreeStep a b k L s ha hk hL hs) =
      expandingFreeStep a b k L (s + t) ha hk hL (add_nonneg hs ht) := by
  apply ContinuousLinearMap.ext
  intro f
  apply freeStep_coefficients_injective a k (expandingRadius L (s + t))
    (hL.trans (expandingRadius_ge L (s + t) hL (add_nonneg hs ht)))
  funext n
  change expandingFourierCoefficient a k (expandingRadius L (s + t))
    (expandingFreeStep a b k (expandingRadius L s) t ha hk
      (hL.trans (expandingRadius_ge L s hL hs)) ht
        (expandingFreeStep a b k L s ha hk hL hs f)) n = _
  calc
    _ = expandingFreeAmplitude a b t *
        schrodingerMultiplier (expandingFreeTime (expandingRadius L s) t) n *
          expandingFourierCoefficient a k (expandingRadius L s)
            (expandingFreeStep a b k L s ha hk hL hs f) n := by
      simpa only [expandingRadius_add] using
        expandingFreeStep_coefficient a b k (expandingRadius L s) t ha hk
          (hL.trans (expandingRadius_ge L s hL hs)) ht
          (expandingFreeStep a b k L s ha hk hL hs f) n
    _ = expandingFreeAmplitude a b (s + t) *
        schrodingerMultiplier (expandingFreeTime L (s + t)) n *
          expandingFourierCoefficient a k L f n := by
      rw [expandingFreeStep_coefficient, expandingFreeAmplitude_add,
        expandingFreeTime_add L s t hL, schrodingerMultiplier_add]
      ring
    _ = _ := (expandingFreeStep_coefficient a b k L (s + t) ha hk hL
      (add_nonneg hs ht) f n).symm

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingDuhamel
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Inhomogeneous propagation in the exact expanding Sobolev norms

The forcing at time `τ` is represented in `Y_(L exp(τ/2))`.  Its free transport
therefore lands in the same final space `Y_(L exp(t/2))` for every `τ ∈ [0,t]`.
The estimate keeps the exact exponential kernel and is uniform in `L ≥ 1`.
-/

open MeasureTheory Set

namespace DefocusingNLS

/-- Every forcing time is transported into the prescribed final expanding torus. -/
theorem expandingDuhamel_destination (L t τ : ℝ) :
    expandingRadius (expandingRadius L τ) (t - τ) = expandingRadius L t := by
  rw [expandingRadius_add]
  congr 1
  ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingDuhamelRestart
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Restarting the inhomogeneous moving-scale evolution

Splitting the Duhamel integral gives the exact restart identity at the
larger radius `L exp(s/2)`.  This permits uniform short slabs to be joined.
-/

open Set MeasureTheory

namespace DefocusingNLS

attribute [local irreducible] expandingFreeStep

theorem expandingDuhamel_eq_intervalIntegral (a b k L t : ℝ)
    (ha : 0 < a) (hk : 8 < k) (hL : 1 ≤ L) (ht : 0 ≤ t) (r : ℝ → FourierL2) :
    expandingDuhamel a b k L ha hk hL t r =
      ∫ τ in 0..t, expandingDuhamelIntegrand a b k L ha hk hL t r τ := by
  rw [expandingDuhamel, intervalIntegral.integral_of_le ht, ← integral_Icc_eq_integral_Ioc]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingModeDuhamel
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Fourier-mode variation of constants on the moving torus

The normalized Hilbert-space Duhamel construction has the exact physical
Fourier integrating factor.  The Fourier modes refer to fixed `y/L_s`, as
in the manuscript's interpretation of the expanding-torus equation.
-/

open Set MeasureTheory

namespace DefocusingNLS

theorem expandingFreeMode_ne_zero (a b L s : ℝ) (n : frequencyLattice) :
    expandingFreeMode a b L s n ≠ 0 :=
  mul_ne_zero (Complex.exp_ne_zero _)
    (Complex.exp_ne_zero _)

theorem expandingFreeMode_add (a b L s t : ℝ) (hL : 1 ≤ L) (n : frequencyLattice) :
    expandingFreeMode a b L (s + t) n =
      expandingFreeMode a b L s n * expandingFreeMode a b (expandingRadius L s) t n := by
  unfold expandingFreeMode
  rw [expandingFreeAmplitude_add, expandingFreeTime_add L s t hL, schrodingerMultiplier_add]
  ring

theorem expandingFreeMode_kernel (a b L s τ : ℝ) (hL : 1 ≤ L) (n : frequencyLattice) :
    expandingFreeMode a b (expandingRadius L τ) (s - τ) n =
      expandingFreeMode a b L s n * (expandingFreeMode a b L τ n)⁻¹ := by
  have h := expandingFreeMode_add a b L τ (s - τ) hL n
  rw [add_sub_cancel] at h
  apply (eq_mul_inv_iff_mul_eq₀ (expandingFreeMode_ne_zero a b L τ n)).2
  rw [mul_comm, ← h]

/-- The physical Fourier coefficient of Duhamel is its scalar variation of constants. -/
theorem expandingDuhamel_coefficient (a b k L t : ℝ)
    (ha : 0 < a) (hk : 8 < k) (hL : 1 ≤ L) (r : ℝ → FourierL2)
    (hr : ContinuousOn r (Icc 0 t)) (n : frequencyLattice) :
    expandingFourierCoefficient a k (expandingRadius L t)
        (expandingDuhamel a b k L ha hk hL t r) n =
      expandingFreeMode a b L t n * ∫ τ in Icc 0 t,
        (expandingFreeMode a b L τ n)⁻¹ *
          expandingFourierCoefficient a k (expandingRadius L τ) (r τ) n := by
  let E := expandingCoefficientCLM a k (expandingRadius L t) n
  have hI := integrableOn_expandingDuhamelIntegrand a b k L ha hk hL t r hr
  calc
    _ = ∫ τ in Icc 0 t, E (expandingDuhamelIntegrand a b k L ha hk hL t r τ) :=
      (E.integral_comp_comm hI).symm
    _ = ∫ τ in Icc 0 t, expandingFreeMode a b L t n *
        ((expandingFreeMode a b L τ n)⁻¹ *
          expandingFourierCoefficient a k (expandingRadius L τ) (r τ) n) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
      change expandingFourierCoefficient a k (expandingRadius L t)
        (expandingDuhamelIntegrand a b k L ha hk hL t r τ) n = _
      rw [expandingDuhamelIntegrand_of_mem _ _ _ _ _ _ _ _ _ _ hτ]
      have h := expandingFreeStep_coefficient a b k (expandingRadius L τ) (t - τ)
        ha hk (hL.trans (expandingRadius_ge L τ hL hτ.1)) (sub_nonneg.mpr hτ.2) (r τ) n
      rw [expandingDuhamel_destination] at h
      rw [h]
      change expandingFreeMode a b (expandingRadius L τ) (t - τ) n * _ = _
      rw [expandingFreeMode_kernel a b L t τ hL n, mul_assoc]
    _ = _ := integral_const_mul _ _

/-- Every continuous mild trajectory satisfies the exact modewise integral equation. -/
theorem expandingMild_coefficient (a b k L t : ℝ)
    (ha : 0 < a) (hk : 8 < k) (hL : 1 ≤ L) (ht : 0 ≤ t)
    (r : ℝ → FourierL2) (hr : ContinuousOn r (Icc 0 t))
    (u₀ : FourierL2) (n : frequencyLattice) :
    expandingFourierCoefficient a k (expandingRadius L t)
      (expandingFreeStep a b k L t ha hk hL ht u₀ +
        expandingDuhamel a b k L ha hk hL t r) n =
      expandingFreeMode a b L t n *
        (expandingFourierCoefficient a k L u₀ n + ∫ τ in Icc 0 t,
          (expandingFreeMode a b L τ n)⁻¹ *
            expandingFourierCoefficient a k (expandingRadius L τ) (r τ) n) := by
  rw [← expandingCoefficientCLM_apply, map_add, expandingCoefficientCLM_apply,
    expandingCoefficientCLM_apply, expandingDuhamel_coefficient a b k L t ha hk hL r hr n,
    expandingFreeStep_coefficient a b k L t ha hk hL ht u₀ n]
  change expandingFreeMode a b L t n * _ + expandingFreeMode a b L t n * _ = _
  exact (mul_add _ _ _).symm

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingLinearization
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFreeStep_zero _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingScaleTransfer_self _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.expandingTransferVector_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.schwartzOddPower_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply _root_.OAI.DefocusingNLS.spatialFourierCharacter_norm _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Pointwise meaning of the uniform expanding-torus linearization -/

namespace DefocusingNLS

/-- At each torus point, the Sobolev derivative is the scalar real derivative. -/
theorem expandingOddPower_fderiv_pointwise (a k L : ℝ) (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (m : ℕ)
    (q v : FourierL2) (x : SchrodingerTorus) :
    expandingTorusFunction a k L (fderiv ℝ (expandingOddPower a k L ha ha1 hk hL m) q v) x =
      oddPowerDerivative m (expandingTorusFunction a k L q x) (expandingTorusFunction a k L v x) := by
  let E := (expandingPointEvaluation a k L ha ha1 hk hL x).restrictScalars ℝ
  have hE (f : FourierL2) : E f = expandingTorusFunction a k L f x :=
    (expandingTorusFunction_eq_evaluation a k L ha ha1 hk hL x f).symm
  have hN := ((contDiff_expandingOddPower a k L ha ha1 hk hL m).differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top) q).hasFDerivAt
  have hleft := E.hasFDerivAt.comp q hN
  have hright := (hasFDerivAt_oddPowerNonlinearity m (E q)).comp q E.hasFDerivAt
  have heq : (fun f : FourierL2 => E (expandingOddPower a k L ha ha1 hk hL m f)) =
      (fun f : FourierL2 => oddPowerNonlinearity m (E f)) := by
    funext f
    simpa only [hE] using expandingOddPower_apply a k L ha ha1 hk hL m f x
  have hderiv : E.comp (fderiv ℝ (expandingOddPower a k L ha ha1 hk hL m) q) =
      (oddPowerDerivative m (E q)).comp E := by
    apply hleft.unique
    simpa only [Function.comp_def, ← heq] using hright
  have h := congrArg (fun L : FourierL2 →L[ℝ] ℂ => L v) hderiv
  simpa only [ContinuousLinearMap.comp_apply, hE] using h

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingModeEquation
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply _root_.OAI.DefocusingNLS.spatialFourierCharacter_norm _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The actual Fourier-mode equation on an expanding torus

At fixed normalized torus position, each physical coefficient solves the
Schrödinger equation with the expected frequency factor `L_s⁻² |n|²`.
-/

open Set Filter Topology MeasureTheory

namespace DefocusingNLS

theorem hasDerivAt_expandingFreeTime (L s : ℝ) :
    HasDerivAt (expandingFreeTime L) (L ^ (-2 : ℝ) * Real.exp (-s)) s := by
  have h := ((hasDerivAt_const s (1 : ℝ)).sub
    (((hasDerivAt_id s).neg).exp)).const_mul (L ^ (-2 : ℝ))
  refine h.congr_deriv (Eq.symm ?_)
  · dsimp
    ring

theorem hasDerivAt_expandingFreeAmplitude (a b s : ℝ) :
    HasDerivAt (expandingFreeAmplitude a b)
      ((-(a : ℂ) + Complex.I * b) * expandingFreeAmplitude a b s) s := by
  let C : ℂ := -(a : ℂ) + Complex.I * b
  have h : HasDerivAt (fun t : ℝ => Complex.exp (C * (t : ℂ)))
      (Complex.exp (C * (s : ℂ)) * C) s := by
    simpa only [id_eq, mul_one] using
      (((hasDerivAt_id (s : ℂ)).const_mul C).cexp).comp_ofReal
  have heq : (fun t : ℝ => Complex.exp (C * (t : ℂ))) = expandingFreeAmplitude a b := by
    funext t
    unfold expandingFreeAmplitude
    congr 1
    dsimp [C]
    push_cast
    ring
  rw [heq] at h
  apply h.congr_deriv
  have hs : Complex.exp (C * (s : ℂ)) = expandingFreeAmplitude a b s := congrFun heq s
  rw [hs]
  exact mul_comm _ _

theorem hasDerivAt_expandingFreeMode (a b L s : ℝ) (n : frequencyLattice) :
    HasDerivAt (fun t => expandingFreeMode a b L t n)
      (expandingModeRate a b L s n * expandingFreeMode a b L s n) s := by
  have hp := (hasDerivAt_schrodingerMultiplier_mul n 1 (expandingFreeTime L s)).scomp s
    (hasDerivAt_expandingFreeTime L s)
  simp only [mul_one] at hp
  have h := (hasDerivAt_expandingFreeAmplitude a b s).mul hp
  refine h.congr_deriv (Eq.symm ?_)
  · unfold expandingModeRate expandingFreeMode
    simp only [Complex.real_smul, Function.comp_def]
    push_cast
    ring

theorem continuous_expandingFreeMode (a b L : ℝ) (n : frequencyLattice) :
    Continuous (fun t => expandingFreeMode a b L t n) :=
  continuous_iff_continuousAt.mpr (fun t =>
    (hasDerivAt_expandingFreeMode a b L t n).continuousAt)

/-- Physical coefficient evaluation is jointly continuous in the radius and vector. -/
theorem continuous_expandingFourierCoefficient (a k : ℝ) (n : frequencyLattice) :
    Continuous (fun p : {L : ℝ // 1 ≤ L} × FourierL2 =>
      expandingFourierCoefficient a k p.1.1 p.2 n) := by
  have hL : Continuous (fun p : {L : ℝ // 1 ≤ L} × FourierL2 => p.1.1) :=
    continuous_subtype_val.comp continuous_fst
  have hl : Continuous (fun p : {L : ℝ // 1 ≤ L} × FourierL2 => p.1.1 ^ (2 * a)) :=
    hL.rpow_const (fun p => Or.inl (ne_of_gt (lt_of_lt_of_le zero_lt_one p.1.2)))
  have hh : Continuous (fun p : {L : ℝ // 1 ≤ L} × FourierL2 => p.1.1 ^ (12 - 2 * k)) :=
    hL.rpow_const (fun p => Or.inl (ne_of_gt (lt_of_lt_of_le zero_lt_one p.1.2)))
  have hw : Continuous (fun p : {L : ℝ // 1 ≤ L} × FourierL2 =>
      expandingSobolevWeight a k p.1.1 n) := by
    unfold expandingSobolevWeight expandingSobolevWeightSq
    exact continuous_const.mul (Real.continuous_sqrt.comp
      ((hl.mul continuous_const).add (hh.mul continuous_const)))
  exact (Complex.continuous_ofReal.comp
    (hw.inv₀ (fun p => (expandingSobolevWeight_pos a k p.1.1 p.1.2 n).ne'))).mul
    ((lp.evalCLM ℂ (fun _ : frequencyLattice => ℂ) 2 n).continuous.comp continuous_snd)

theorem continuousOn_expandingPhysicalCoefficient (a k L T : ℝ) (hL : 1 ≤ L)
    (r : ℝ → FourierL2) (hr : ContinuousOn r (Icc 0 T)) (n : frequencyLattice) :
    ContinuousOn (fun t => expandingFourierCoefficient a k (expandingRadius L t) (r t) n)
      (Icc 0 T) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact (continuous_expandingFourierCoefficient a k n).comp
    ((expandingRadiusCurve L T hL).continuous.prodMk hr.domRestrict)

/-- Differentiating the exact mild formula gives the actual moving Fourier equation. -/
theorem hasDerivAt_expandingMild_coefficient (a b k L T : ℝ)
    (ha : 0 < a) (hk : 8 < k) (hL : 1 ≤ L)
    (u r : ℝ → FourierL2) (u₀ : FourierL2) (hr : ContinuousOn r (Icc 0 T))
    (hu : ∀ (s : ℝ) (hs : s ∈ Icc 0 T), u s = expandingFreeStep a b k L s ha hk hL hs.1 u₀ +
      expandingDuhamel a b k L ha hk hL s r)
    (t : ℝ) (ht : t ∈ Ioo 0 T) (n : frequencyLattice) :
    HasDerivAt (fun s => expandingFourierCoefficient a k (expandingRadius L s) (u s) n)
      (expandingModeRate a b L t n *
        expandingFourierCoefficient a k (expandingRadius L t) (u t) n +
        expandingFourierCoefficient a k (expandingRadius L t) (r t) n) t := by
  let c := expandingFourierCoefficient a k L u₀ n
  let f := fun s => (expandingFreeMode a b L s n)⁻¹ *
    expandingFourierCoefficient a k (expandingRadius L s) (r s) n
  have hf : ContinuousOn f (Icc 0 T) :=
    ((continuous_expandingFreeMode a b L n).inv₀
      (expandingFreeMode_ne_zero a b L · n)).continuousOn.mul
        (continuousOn_expandingPhysicalCoefficient a k L T hL r hr n)
  have hI := intervalIntegral.integral_hasDerivAt_right
    ((hf.mono (Icc_subset_Icc le_rfl ht.2.le)).intervalIntegrable_of_Icc ht.1.le)
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hf.mono Ioo_subset_Icc_self) t ht)
    (hf.continuousAt (Icc_mem_nhds ht.1 ht.2))
  have hd := (hasDerivAt_expandingFreeMode a b L t n).mul
    ((hasDerivAt_const t c).add hI)
  have heq : (fun s => expandingFreeMode a b L s n * (c + ∫ τ in 0..s, f τ)) =ᶠ[𝓝 t]
      (fun s => expandingFourierCoefficient a k (expandingRadius L s) (u s) n) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    rw [hu s ⟨hs.1.le, hs.2.le⟩,
      expandingMild_coefficient a b k L s ha hk hL hs.1.le r
        (hr.mono (Icc_subset_Icc le_rfl hs.2.le)) u₀ n]
    congr 2
    rw [intervalIntegral.integral_of_le hs.1.le, ← integral_Icc_eq_integral_Ioc]
  have heqt := heq.eq_of_nhds
  apply (hd.congr_of_eventuallyEq heq.symm).congr_deriv
  rw [← heqt]
  dsimp [f]
  have hc : expandingFreeMode a b L t n *
      ((expandingFreeMode a b L t n)⁻¹ *
        expandingFourierCoefficient a k (expandingRadius L t) (r t) n) =
      expandingFourierCoefficient a k (expandingRadius L t) (r t) n := by
    rw [← mul_assoc, mul_inv_cancel₀ (expandingFreeMode_ne_zero a b L t n), one_mul]
  rw [zero_add, hc]
  ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadianFourierSeries
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.instBorelSpaceSubtypePreLpEuclideanSpaceRealFinOfNatNatMemSubmoduleIntFrequencyLatticeComplexAddSubgroupFourierL2 _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.instIsProbabilityMeasureForallSubtypeEuclideanSpaceRealFinOfNatNatMemSubmoduleIntFrequencyLatticeComplexFourierGaussianLaw _root_.OAI.DefocusingNLS.instMeasurableSpaceSubtypePreLpEuclideanSpaceRealFinOfNatNatMemSubmoduleIntFrequencyLatticeComplexAddSubgroupFourierL2 _root_.OAI.DefocusingNLS.instSeparableSpaceSubtypePreLpEuclideanSpaceRealFinOfNatNatMemSubmoduleIntFrequencyLatticeComplexAddSubgroupFourierL2 _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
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
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFreeStep_zero _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingNonlinearRemainder_zero _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingRealBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingScaleTransfer_self _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.expandingTransferVector_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevRealBilinearProduct_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply _root_.OAI.DefocusingNLS.sobolevTranslation_apply _root_.OAI.DefocusingNLS.sobolevTranslation_zero _root_.OAI.DefocusingNLS.spatialFourierCharacter_norm _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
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
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SchwartzTorusSampling
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFreeStep_zero _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingNonlinearRemainder_zero _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingRealBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingScaleTransfer_self _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.expandingTransferVector_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply _root_.OAI.DefocusingNLS.spatialFourierCharacter_norm _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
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
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SchwartzPhysicalSampling
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFreeStep_zero _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingNonlinearRemainder_zero _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingRealBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingScaleTransfer_self _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.expandingTransferVector_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.homogeneousSchwartzEmbedding_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply _root_.OAI.DefocusingNLS.radianFourierCLM_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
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
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousSchrodingerMultiplier
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The ordinary Schrödinger multiplier in the faithful homogeneous space -/

open MeasureTheory
open scoped SchwartzMap ENNReal ZeroAtInfty

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem homogeneousSchrodingerPhase_temperate (t : ℝ) :
    (homogeneousSchrodingerPhase t).HasTemperateGrowth :=
  Function.HasTemperateGrowth.comp (g := fun t : ℝ => Complex.exp (t * Complex.I)) OAI.hasTemperateGrowth_exp_mul_I
    ((Function.HasTemperateGrowth.const (-t)).mul (Function.hasTemperateGrowth_norm_sq E))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousFreePhysical
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The whole-space free group has the manuscript's physical-space formula -/

open MeasureTheory
open scoped SchwartzMap ZeroAtInfty

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem homogeneousFreePhase_scaled (s : ℝ) (ξ : E) :
    homogeneousFreePhase s ξ =
      homogeneousSchrodingerPhase (1 - Real.exp (-s)) (Real.exp (s / 2) • ξ) := by
  unfold homogeneousFreePhase homogeneousSchrodingerPhase
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_pow,
    ← Real.exp_nat_mul]
  simp only [Nat.cast_ofNat]
  rw [show (2 : ℝ) * (s / 2) = s by ring_nf]
  have he : Real.exp (-s) * Real.exp s = 1 := by rw [← Real.exp_add]; simp
  have hreal : -(Real.exp s - 1) * ‖ξ‖ ^ 2 =
      -(1 - Real.exp (-s)) * (Real.exp s * ‖ξ‖ ^ 2) := by nlinarith
  exact congrArg (fun r : ℝ => Complex.exp ((r : ℂ) * Complex.I)) hreal

theorem homogeneousFreeAmplitude_dilation (a b s : ℝ) :
    homogeneousFreeAmplitude a b s *
      (((Real.exp (s / 2))⁻¹ ^ (12 : ℕ) : ℝ) : ℂ) =
        homogeneousPhysicalAmplitude a b s := by
  have he : ((Real.exp (s / 2))⁻¹) ^ (12 : ℕ) = Real.exp (-6 * s) := by
    rw [← Real.exp_neg, ← Real.exp_nat_mul]
    congr 1
    norm_num
    ring_nf
  rw [he, homogeneousFreeAmplitude, homogeneousPhysicalAmplitude, Complex.ofReal_exp,
    ← Complex.exp_add]
  congr 1
  push_cast
  ring_nf

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousConvolutionBound
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The continuous convolution bound in the exact homogeneous norm -/

open MeasureTheory
open scoped SchwartzMap

namespace DefocusingNLS

theorem homogeneousAlgebraConstant_nonneg (a k : ℝ) :
    0 ≤ homogeneousAlgebraConstant a k := by
  unfold homogeneousAlgebraConstant
  positivity

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousYConvolution
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Continuous convolution on the faithful homogeneous completion -/

open scoped SchwartzMap

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem homogeneousConvolutionPartial_norm_le (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (ψ : 𝓢(E, ℂ)) :
    ‖homogeneousConvolutionPartial a k ha ha1 hk ψ‖ ≤
      homogeneousAlgebraConstant a k * ‖homogeneousFrequencyEmbedding a k ha ha1 hk ψ‖ := by
  apply LinearMap.opNorm_extendOfNorm_le (homogeneousFrequencyEmbedding_dense a k ha ha1 hk)
    (mul_nonneg (homogeneousAlgebraConstant_nonneg a k) (norm_nonneg _))
  exact homogeneousSchwartzConvolution_norm_le a k ha ha1 hk ψ

theorem homogeneousYConvolution_on_Schwartz (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (ψ φ : 𝓢(E, ℂ)) :
    homogeneousYConvolution a k ha ha1 hk
      (homogeneousFrequencyEmbedding a k ha ha1 hk ψ)
      (homogeneousFrequencyEmbedding a k ha ha1 hk φ) =
      homogeneousFrequencyEmbedding a k ha ha1 hk (homogeneousSchwartzConvolution ψ φ) := by
  have h := LinearMap.extendOfNorm_eq
    (f := homogeneousConvolutionPartialLinear a k ha ha1 hk)
    (e := (homogeneousFrequencyEmbedding a k ha ha1 hk).toLinearMap)
    (homogeneousFrequencyEmbedding_dense a k ha ha1 hk)
    ⟨homogeneousAlgebraConstant a k, homogeneousConvolutionPartial_norm_le a k ha ha1 hk⟩ ψ
  change ((homogeneousConvolutionPartialLinear a k ha ha1 hk).extendOfNorm
    (homogeneousFrequencyEmbedding a k ha ha1 hk).toLinearMap
      (homogeneousFrequencyEmbedding a k ha ha1 hk ψ)) _ = _
  exact (congrArg (fun T : HomogeneousY a k →L[ℂ] HomogeneousY a k =>
    T (homogeneousFrequencyEmbedding a k ha ha1 hk φ)) h).trans
      (homogeneousConvolutionPartial_on_Schwartz a k ha ha1 hk ψ φ)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousYProduct
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The homogeneous algebra is the actual pointwise physical product -/

open MeasureTheory
open scoped SchwartzMap Convolution FourierTransform ZeroAtInfty

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem radianFourierIntegral_schwartzConvolution (ψ φ : 𝓢(E, ℂ)) (ξ : E) :
    radianFourierIntegral (homogeneousSchwartzConvolution ψ φ) ξ =
      radianFourierIntegral ψ ξ * radianFourierIntegral φ ξ := by
  simp only [radianFourierIntegral_eq_fourier]
  have he : (homogeneousSchwartzConvolution ψ φ : E → ℂ) =
      (ψ : E → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ] (φ : E → ℂ) := by
    funext y
    exact SchwartzMap.convolution_apply _ ψ φ y
  rw [he]
  exact Real.fourier_mul_convolution_eq ψ.integrable φ.integrable _

theorem inverseRadianFourier_normalizedConvolution (ψ φ : 𝓢(E, ℂ)) (y : E) :
    inverseRadianFourier
      (((((2 * Real.pi) ^ (12 : ℕ))⁻¹ : ℝ) : ℂ) •
        (homogeneousSchwartzConvolution ψ φ : E → ℂ)) y =
      inverseRadianFourier ψ y * inverseRadianFourier φ y := by
  rw [inverseRadianFourier_smul]
  simp only [Pi.smul_apply, smul_eq_mul, inverseRadianFourier,
    radianFourierIntegral_schwartzConvolution]
  ring

theorem homogeneousYProduct_on_Schwartz (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (ψ φ : 𝓢(E, ℂ)) :
    homogeneousYProduct a k ha ha1 hk
      (homogeneousFrequencyEmbedding a k ha ha1 hk ψ)
      (homogeneousFrequencyEmbedding a k ha ha1 hk φ) =
      homogeneousFrequencyEmbedding a k ha ha1 hk
        (((((2 * Real.pi) ^ (12 : ℕ))⁻¹ : ℝ) : ℂ) •
          homogeneousSchwartzConvolution ψ φ) := by
  simp only [homogeneousYProduct, smul_apply,
    homogeneousYConvolution_on_Schwartz, map_smul]

/-- Multiplication on Y agrees everywhere with multiplication of the represented functions. -/
theorem homogeneousYProduct_physical (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (f g : HomogeneousY a k) (y : E) :
    homogeneousPhysicalCLM a k ha ha1 hk (homogeneousYProduct a k ha ha1 hk f g) y =
      homogeneousPhysicalCLM a k ha ha1 hk f y * homogeneousPhysicalCLM a k ha ha1 hk g y := by
  let P := homogeneousPhysicalCLM a k ha ha1 hk
  let B := homogeneousYProduct a k ha ha1 hk
  have hev : Continuous (fun h : C₀(E, ℂ) => h y) :=
    (BoundedContinuousFunction.evalCLM ℂ y).continuous.comp
      ZeroAtInftyContinuousMap.isometry_toBCF.continuous
  have hleft : Continuous (fun p : HomogeneousY a k × HomogeneousY a k => P (B p.1 p.2) y) :=
    (hev.comp P.continuous).comp ((B.continuous.comp continuous_fst).clm_apply continuous_snd)
  have hright : Continuous (fun p : HomogeneousY a k × HomogeneousY a k => P p.1 y * P p.2 y) :=
    ((hev.comp P.continuous).comp continuous_fst).mul
      ((hev.comp P.continuous).comp continuous_snd)
  have he := ((homogeneousFrequencyEmbedding_dense a k ha ha1 hk).prodMap
    (homogeneousFrequencyEmbedding_dense a k ha ha1 hk)).equalizer hleft hright (by
      funext p
      rcases p with ⟨ψ, φ⟩
      change homogeneousPhysicalCLM a k ha ha1 hk
        (homogeneousYProduct a k ha ha1 hk
          (homogeneousFrequencyEmbedding a k ha ha1 hk ψ)
          (homogeneousFrequencyEmbedding a k ha ha1 hk φ)) y =
        homogeneousPhysicalCLM a k ha ha1 hk (homogeneousFrequencyEmbedding a k ha ha1 hk ψ) y *
          homogeneousPhysicalCLM a k ha ha1 hk (homogeneousFrequencyEmbedding a k ha ha1 hk φ) y
      rw [homogeneousYProduct_on_Schwartz, homogeneousPhysicalCLM_rawSchwartz,
        homogeneousPhysicalCLM_rawSchwartz, homogeneousPhysicalCLM_rawSchwartz]
      exact inverseRadianFourier_normalizedConvolution ψ φ y)
  exact congrFun he (f, g)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousConjugation
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.homogeneousComplexEmbed_apply _root_.OAI.DefocusingNLS.homogeneousComplexImag_apply _root_.OAI.DefocusingNLS.homogeneousComplexImag_embed _root_.OAI.DefocusingNLS.homogeneousComplexReal_apply _root_.OAI.DefocusingNLS.homogeneousComplexReal_embed _root_.OAI.DefocusingNLS.homogeneousComplexificationReal_apply _root_.OAI.DefocusingNLS.homogeneousComplexification_apply _root_.OAI.DefocusingNLS.homogeneousDuhamel_zero _root_.OAI.DefocusingNLS.homogeneousForcedTrajectory_zero _root_.OAI.DefocusingNLS.homogeneousFourierPairing_apply _root_.OAI.DefocusingNLS.homogeneousLinearizedHistory_zero _root_.OAI.DefocusingNLS.homogeneousLinearizedPropagator_apply _root_.OAI.DefocusingNLS.homogeneousLinearizedStep_zero _root_.OAI.DefocusingNLS.homogeneousLocalObservation_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.homogeneousPhysicalL2Product_apply _root_.OAI.DefocusingNLS.homogeneousTimeWeight_cancel _root_.OAI.DefocusingNLS.homogeneousTopCommutator_apply _root_.OAI.DefocusingNLS.homogeneousTranslationVector_norm _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Complex conjugation on the faithful homogeneous space -/

open MeasureTheory
open scoped SchwartzMap ComplexConjugate ZeroAtInfty

namespace DefocusingNLS

theorem homogeneousConjugation_norm_le (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (f : HomogeneousY a k) :
    ‖homogeneousConjugation a k ha ha1 hk f‖ ≤ ‖f‖ := by
  have h := LinearMap.norm_extendOfNorm_apply_le
    (f := (((homogeneousFrequencyEmbedding a k ha ha1 hk).restrictScalars ℝ).comp
      homogeneousSchwartzConjugation).toLinearMap)
    (e := ((homogeneousFrequencyEmbedding a k ha ha1 hk).restrictScalars ℝ).toLinearMap)
    (homogeneousFrequencyEmbedding_dense a k ha ha1 hk) 1
    (fun χ => by
      change ‖homogeneousFrequencyEmbedding a k ha ha1 hk (homogeneousSchwartzConjugation χ)‖ ≤
        1 * ‖homogeneousFrequencyEmbedding a k ha ha1 hk χ‖
      rw [one_mul]
      exact (homogeneousSchwartzConjugation_norm a k ha ha1 hk χ).le) f
  simpa only [homogeneousConjugation, one_mul] using h

@[simp] theorem homogeneousConjugation_norm (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (f : HomogeneousY a k) :
    ‖homogeneousConjugation a k ha ha1 hk f‖ = ‖f‖ := by
  apply le_antisymm (homogeneousConjugation_norm_le a k ha ha1 hk f)
  simpa only [homogeneousConjugation_involutive] using
    homogeneousConjugation_norm_le a k ha ha1 hk (homogeneousConjugation a k ha ha1 hk f)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousNonlinearity
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.homogeneousComplexEmbed_apply _root_.OAI.DefocusingNLS.homogeneousComplexImag_apply _root_.OAI.DefocusingNLS.homogeneousComplexImag_embed _root_.OAI.DefocusingNLS.homogeneousComplexReal_apply _root_.OAI.DefocusingNLS.homogeneousComplexReal_embed _root_.OAI.DefocusingNLS.homogeneousComplexificationReal_apply _root_.OAI.DefocusingNLS.homogeneousComplexification_apply _root_.OAI.DefocusingNLS.homogeneousDuhamel_zero _root_.OAI.DefocusingNLS.homogeneousForcedTrajectory_zero _root_.OAI.DefocusingNLS.homogeneousFourierPairing_apply _root_.OAI.DefocusingNLS.homogeneousLinearizedHistory_zero _root_.OAI.DefocusingNLS.homogeneousLinearizedPropagator_apply _root_.OAI.DefocusingNLS.homogeneousLinearizedStep_zero _root_.OAI.DefocusingNLS.homogeneousLocalObservation_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.homogeneousPhysicalL2Product_apply _root_.OAI.DefocusingNLS.homogeneousTimeWeight_cancel _root_.OAI.DefocusingNLS.homogeneousTopCommutator_apply _root_.OAI.DefocusingNLS.homogeneousTranslationVector_norm _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.schwartzOddPower_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The actual odd-power nonlinearity on the whole-space homogeneous algebra -/

open scoped ComplexConjugate ZeroAtInfty

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem homogeneousOddPower_physical (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (m : ℕ) (f : HomogeneousY a k) (y : E) :
    homogeneousPhysicalCLM a k ha ha1 hk (homogeneousOddPower a k ha ha1 hk m f) y =
      oddPowerNonlinearity m (homogeneousPhysicalCLM a k ha ha1 hk f y) := by
  induction m with
  | zero => simp [homogeneousOddPower, oddPowerNonlinearity]
  | succ m ih =>
    simp only [homogeneousOddPower, homogeneousYProduct_physical,
      homogeneousConjugation_physical, ih, oddPowerNonlinearity, pow_succ, starRingEnd_apply]
    ring

theorem contDiff_homogeneousOddPower (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (m : ℕ) :
    ContDiff ℝ ⊤ (homogeneousOddPower a k ha ha1 hk m) := by
  induction m with
  | zero => exact contDiff_id
  | succ m ih =>
    exact ((homogeneousRealProduct a k ha ha1 hk).contDiff.comp
      (((homogeneousRealProduct a k ha ha1 hk).contDiff.comp ih).clm_apply
        (homogeneousConjugation a k ha ha1 hk).contDiff)).clm_apply contDiff_id

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousLinearization
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.homogeneousComplexEmbed_apply _root_.OAI.DefocusingNLS.homogeneousComplexImag_apply _root_.OAI.DefocusingNLS.homogeneousComplexImag_embed _root_.OAI.DefocusingNLS.homogeneousComplexReal_apply _root_.OAI.DefocusingNLS.homogeneousComplexReal_embed _root_.OAI.DefocusingNLS.homogeneousComplexificationReal_apply _root_.OAI.DefocusingNLS.homogeneousComplexification_apply _root_.OAI.DefocusingNLS.homogeneousDuhamel_zero _root_.OAI.DefocusingNLS.homogeneousForcedTrajectory_zero _root_.OAI.DefocusingNLS.homogeneousFourierPairing_apply _root_.OAI.DefocusingNLS.homogeneousLinearizedHistory_zero _root_.OAI.DefocusingNLS.homogeneousLinearizedPropagator_apply _root_.OAI.DefocusingNLS.homogeneousLinearizedStep_zero _root_.OAI.DefocusingNLS.homogeneousLocalObservation_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.homogeneousPhysicalL2Product_apply _root_.OAI.DefocusingNLS.homogeneousTopCommutator_apply _root_.OAI.DefocusingNLS.homogeneousTranslationVector_norm _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.schwartzOddPower_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Actual pointwise linearized potential on the homogeneous space -/

open Set
open scoped ZeroAtInfty

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem homogeneousOddPower_fderiv_physical (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (m : ℕ)
    (q v : HomogeneousY a k) (y : E) :
    homogeneousPhysicalCLM a k ha ha1 hk (fderiv ℝ (homogeneousOddPower a k ha ha1 hk m) q v) y =
      oddPowerDerivative m (homogeneousPhysicalCLM a k ha ha1 hk q y)
        (homogeneousPhysicalCLM a k ha ha1 hk v y) := by
  let L := (homogeneousPointEvaluation a k ha ha1 hk y).restrictScalars ℝ
  have hL (f : HomogeneousY a k) : L f = homogeneousPhysicalCLM a k ha ha1 hk f y := rfl
  have hN := ((contDiff_homogeneousOddPower a k ha ha1 hk m).differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top) q).hasFDerivAt
  have hleft := L.hasFDerivAt.comp q hN
  have hright := (hasFDerivAt_oddPowerNonlinearity m (L q)).comp q L.hasFDerivAt
  have heq : (fun f : HomogeneousY a k => L (homogeneousOddPower a k ha ha1 hk m f)) =
      (fun f : HomogeneousY a k => oddPowerNonlinearity m (L f)) := by
    funext f
    simpa only [hL] using homogeneousOddPower_physical a k ha ha1 hk m f y
  have hderiv : L.comp (fderiv ℝ (homogeneousOddPower a k ha ha1 hk m) q) =
      (oddPowerDerivative m (L q)).comp L := by
    apply hleft.unique
    simpa only [Function.comp_def, ← heq] using hright
  have h := congrArg (fun T : HomogeneousY a k →L[ℝ] ℂ => T v) hderiv
  simpa only [ContinuousLinearMap.comp_apply, hL] using h

theorem homogeneousLinearizedPotential_physical (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (m : ℕ)
    (q v : HomogeneousY a k) (y : E) :
    homogeneousPhysicalCLM a k ha ha1 hk (homogeneousLinearizedPotential a k ha ha1 hk m q v) y =
      -Complex.I * oddPowerDerivative m (homogeneousPhysicalCLM a k ha ha1 hk q y)
        (homogeneousPhysicalCLM a k ha ha1 hk v y) := by
  simp only [homogeneousLinearizedPotential, smul_apply, map_smul,
    ZeroAtInftyContinuousMap.smul_apply, smul_eq_mul, homogeneousOddPower_fderiv_physical]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingEnergyComponents
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingNonlinearRemainder_zero _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply _root_.OAI.DefocusingNLS.spatialFourierCharacter_norm _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The two exact energy components on an expanding torus

The normalized Fourier space has a fixed Hilbert norm.  These two bounded
observations recover the low and high terms of the radius-dependent norm.
-/

open scoped ENNReal

namespace DefocusingNLS

theorem fourierEnergyComponent_norm_sq (w : frequencyLattice → ℝ)
    (hw : ∀ n, 0 ≤ w n ∧ w n ≤ 1) (f : FourierL2) :
    ‖fourierEnergyComponent w hw f‖ ^ 2 = ∑' n, w n * ‖f n‖ ^ 2 := by
  have he := lp.norm_rpow_eq_tsum (p := 2) (by norm_num)
    (fourierEnergyComponent w hw f)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at he
  rw [he]
  apply tsum_congr
  intro n
  rw [fourierEnergyComponent_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (hw n).1]

theorem summable_fourierEnergyComponent (w : frequencyLattice → ℝ)
    (hw : ∀ n, 0 ≤ w n ∧ w n ≤ 1) (f : FourierL2) :
    Summable (fun n => w n * ‖f n‖ ^ 2) := by
  have h := lp.hasSum_norm (p := 2) (by norm_num) (fourierEnergyComponent w hw f)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
  convert h.summable using 1
  all_goals try with_reducible_and_instances rfl
  funext n
  rw [fourierEnergyComponent_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (hw n).1]

theorem expandingEnergy_norm_sq (a k L : ℝ) (hL : 1 ≤ L) (f : FourierL2) :
    ‖f‖ ^ 2 = ‖expandingLowEnergy a k L hL f‖ ^ 2 +
      ‖expandingHighEnergy a k L hL f‖ ^ 2 := by
  have hl := summable_fourierEnergyComponent (expandingLowFraction a k L)
    (expandingLowFraction_bounds a k L hL) f
  have hh := summable_fourierEnergyComponent (fun n => 1 - expandingLowFraction a k L n)
    (fun n => ⟨sub_nonneg.mpr (expandingLowFraction_bounds a k L hL n).2,
      sub_le_self _ (expandingLowFraction_bounds a k L hL n).1⟩) f
  rw [expandingLowEnergy, expandingHighEnergy, fourierEnergyComponent_norm_sq,
    fourierEnergyComponent_norm_sq, ← hl.tsum_add hh]
  have he := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) f
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at he
  rw [he]
  apply tsum_congr
  intro n
  ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingEnergyScaling
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingNonlinearRemainder_zero _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply _root_.OAI.DefocusingNLS.spatialFourierCharacter_norm _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Exact transport of the two expanding-torus energies -/

namespace DefocusingNLS

theorem expandingRadius_rpow (L s p : ℝ) (hL : 1 ≤ L) :
    expandingRadius L s ^ p = Real.exp (p * s / 2) * L ^ p := by
  unfold expandingRadius
  rw [Real.mul_rpow (by linarith : 0 ≤ L) (Real.exp_pos _).le, ← Real.exp_mul]
  rw [mul_comm (L ^ p)]
  congr 2
  ring

theorem expandingScaleRatio_sq (a k L M : ℝ) (hL : 1 ≤ L) (hM : 1 ≤ M)
    (n : frequencyLattice) :
    expandingScaleRatio a k L M n ^ 2 =
      expandingSobolevWeightSq a k M n / expandingSobolevWeightSq a k L n := by
  rw [expandingScaleRatio, div_pow, expandingSobolevWeight_sq a k M hM,
    expandingSobolevWeight_sq a k L hL]
  have hC : (2 * Real.pi) ^ 12 ≠ 0 := by positivity
  field_simp

theorem expandingLowFraction_transport (a k L s : ℝ) (hL : 1 ≤ L)
    (hs : 0 ≤ s) (n : frequencyLattice) :
    expandingLowFraction a k (expandingRadius L s) n *
        expandingScaleRatio a k L (expandingRadius L s) n ^ 2 =
      Real.exp (a * s) * expandingLowFraction a k L n := by
  have hM := hL.trans (expandingRadius_ge L s hL hs)
  rw [expandingScaleRatio_sq a k L _ hL hM]
  unfold expandingLowFraction
  rw [expandingRadius_rpow L s (2 * a) hL,
    show 2 * a * s / 2 = a * s by ring]
  have hW := (expandingSobolevWeightSq_pos a k L hL n).ne'
  have hV := (expandingSobolevWeightSq_pos a k _ hM n).ne'
  field_simp

theorem expandingHighFraction_transport (a k L s : ℝ) (hL : 1 ≤ L)
    (hs : 0 ≤ s) (n : frequencyLattice) :
    (1 - expandingLowFraction a k (expandingRadius L s) n) *
        expandingScaleRatio a k L (expandingRadius L s) n ^ 2 =
      Real.exp ((6 - k) * s) * (1 - expandingLowFraction a k L n) := by
  have hM := hL.trans (expandingRadius_ge L s hL hs)
  rw [expandingScaleRatio_sq a k L _ hL hM,
    expandingHighFraction_eq a k _ hM, expandingHighFraction_eq a k L hL,
    expandingRadius_rpow L s (12 - 2 * k) hL,
    show (12 - 2 * k) * s / 2 = (6 - k) * s by ring]
  have hW := (expandingSobolevWeightSq_pos a k L hL n).ne'
  have hV := (expandingSobolevWeightSq_pos a k _ hM n).ne'
  field_simp

theorem expandingFreeStep_mode_norm_sq (a b k L s : ℝ)
    (ha : 0 < a) (hk : 8 < k) (hL : 1 ≤ L) (hs : 0 ≤ s)
    (f : FourierL2) (n : frequencyLattice) :
    ‖expandingFreeStep a b k L s ha hk hL hs f n‖ ^ 2 =
      Real.exp (-2 * a * s) * expandingScaleRatio a k L (expandingRadius L s) n ^ 2 *
        ‖f n‖ ^ 2 := by
  change ‖expandingFreeAmplitude a b s *
    ((expandingScaleRatio a k L (expandingRadius L s) n : ℂ) *
      (schrodingerMultiplier (expandingFreeTime L s) n * f n))‖ ^ 2 = _
  rw [norm_mul, norm_mul, norm_mul, expandingFreeAmplitude_norm,
    schrodingerMultiplier_norm, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (expandingScaleRatio_nonneg a k L _ hL (expandingRadius_ge L s hL hs) n),
    mul_pow, mul_pow, ← Real.exp_nat_mul]
  norm_num only [Nat.cast_ofNat]
  rw [show (2 : ℝ) * (-a * s) = -2 * a * s by ring]
  ring

theorem expandingLowEnergy_free (a b k L s : ℝ)
    (ha : 0 < a) (hk : 8 < k) (hL : 1 ≤ L) (hs : 0 ≤ s) (f : FourierL2) :
    ‖expandingLowEnergy a k (expandingRadius L s)
        (hL.trans (expandingRadius_ge L s hL hs))
        (expandingFreeStep a b k L s ha hk hL hs f)‖ ^ 2 =
      Real.exp (-a * s) * ‖expandingLowEnergy a k L hL f‖ ^ 2 := by
  simp only [expandingLowEnergy, fourierEnergyComponent_norm_sq]
  rw [← tsum_mul_left]
  apply tsum_congr
  intro n
  rw [expandingFreeStep_mode_norm_sq]
  calc
    _ = (Real.exp (-2 * a * s) *
      (expandingLowFraction a k (expandingRadius L s) n *
        expandingScaleRatio a k L (expandingRadius L s) n ^ 2)) * ‖f n‖ ^ 2 := by ring
    _ = _ := by
      rw [expandingLowFraction_transport a k L s hL hs, ← mul_assoc, ← Real.exp_add,
        show -2 * a * s + a * s = -a * s by ring]
      ring

theorem expandingHighEnergy_free (a b k L s : ℝ)
    (ha : 0 < a) (hk : 8 < k) (hL : 1 ≤ L) (hs : 0 ≤ s) (f : FourierL2) :
    ‖expandingHighEnergy a k (expandingRadius L s)
        (hL.trans (expandingRadius_ge L s hL hs))
        (expandingFreeStep a b k L s ha hk hL hs f)‖ ^ 2 =
      Real.exp ((6 - 2 * a - k) * s) * ‖expandingHighEnergy a k L hL f‖ ^ 2 := by
  simp only [expandingHighEnergy, fourierEnergyComponent_norm_sq]
  rw [← tsum_mul_left]
  apply tsum_congr
  intro n
  rw [expandingFreeStep_mode_norm_sq]
  calc
    _ = (Real.exp (-2 * a * s) *
      ((1 - expandingLowFraction a k (expandingRadius L s) n) *
        expandingScaleRatio a k L (expandingRadius L s) n ^ 2)) * ‖f n‖ ^ 2 := by ring
    _ = _ := by
      rw [expandingHighFraction_transport a k L s hL hs, ← mul_assoc, ← Real.exp_add,
        show -2 * a * s + (6 - k) * s = (6 - 2 * a - k) * s by ring]
      ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingEnergyInner
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Polarization of the exact expanding-torus energy identities -/

namespace DefocusingNLS

theorem expandingEnergy_inner (a k L : ℝ) (hL : 1 ≤ L) (f g : FourierL2) :
    inner ℝ f g = inner ℝ (expandingLowEnergy a k L hL f) (expandingLowEnergy a k L hL g) +
      inner ℝ (expandingHighEnergy a k L hL f) (expandingHighEnergy a k L hL g) := by
  have h := expandingEnergy_norm_sq a k L hL (f + g)
  simp only [map_add] at h
  rw [norm_add_sq_real, norm_add_sq_real, norm_add_sq_real,
    expandingEnergy_norm_sq a k L hL f, expandingEnergy_norm_sq a k L hL g] at h
  linarith

theorem expandingLowEnergy_free_inner (a b k L s : ℝ)
    (ha : 0 < a) (hk : 8 < k) (hL : 1 ≤ L) (hs : 0 ≤ s) (f g : FourierL2) :
    inner ℝ (expandingLowEnergy a k (expandingRadius L s)
        (hL.trans (expandingRadius_ge L s hL hs)) (expandingFreeStep a b k L s ha hk hL hs f))
      (expandingLowEnergy a k (expandingRadius L s)
        (hL.trans (expandingRadius_ge L s hL hs)) (expandingFreeStep a b k L s ha hk hL hs g)) =
      Real.exp (-a * s) * inner ℝ (expandingLowEnergy a k L hL f) (expandingLowEnergy a k L hL g) := by
  have h := expandingLowEnergy_free a b k L s ha hk hL hs (f + g)
  simp only [map_add] at h
  rw [norm_add_sq_real, norm_add_sq_real,
    expandingLowEnergy_free a b k L s ha hk hL hs f,
    expandingLowEnergy_free a b k L s ha hk hL hs g] at h
  nlinarith [h]

theorem expandingHighEnergy_free_inner (a b k L s : ℝ)
    (ha : 0 < a) (hk : 8 < k) (hL : 1 ≤ L) (hs : 0 ≤ s) (f g : FourierL2) :
    inner ℝ (expandingHighEnergy a k (expandingRadius L s)
        (hL.trans (expandingRadius_ge L s hL hs)) (expandingFreeStep a b k L s ha hk hL hs f))
      (expandingHighEnergy a k (expandingRadius L s)
        (hL.trans (expandingRadius_ge L s hL hs)) (expandingFreeStep a b k L s ha hk hL hs g)) =
      Real.exp ((6 - 2 * a - k) * s) *
        inner ℝ (expandingHighEnergy a k L hL f) (expandingHighEnergy a k L hL g) := by
  have h := expandingHighEnergy_free a b k L s ha hk hL hs (f + g)
  simp only [map_add] at h
  rw [norm_add_sq_real, norm_add_sq_real,
    expandingHighEnergy_free a b k L s ha hk hL hs f,
    expandingHighEnergy_free a b k L s ha hk hL hs g] at h
  nlinarith [h]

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
attribute [-simp] _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.homogeneousComplexEmbed_apply _root_.OAI.DefocusingNLS.homogeneousComplexImag_apply _root_.OAI.DefocusingNLS.homogeneousComplexImag_embed _root_.OAI.DefocusingNLS.homogeneousComplexReal_apply _root_.OAI.DefocusingNLS.homogeneousComplexReal_embed _root_.OAI.DefocusingNLS.homogeneousComplexificationReal_apply _root_.OAI.DefocusingNLS.homogeneousComplexification_apply _root_.OAI.DefocusingNLS.homogeneousConjugation_involutive _root_.OAI.DefocusingNLS.homogeneousConjugation_norm _root_.OAI.DefocusingNLS.homogeneousDuhamel_zero _root_.OAI.DefocusingNLS.homogeneousForcedTrajectory_zero _root_.OAI.DefocusingNLS.homogeneousFourierPairing_apply _root_.OAI.DefocusingNLS.homogeneousFreeOperator_neg_cancel _root_.OAI.DefocusingNLS.homogeneousFreeOperator_zero _root_.OAI.DefocusingNLS.homogeneousLinearizedHistory_zero _root_.OAI.DefocusingNLS.homogeneousLinearizedPropagator_apply _root_.OAI.DefocusingNLS.homogeneousLinearizedStep_zero _root_.OAI.DefocusingNLS.homogeneousLocalObservation_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.homogeneousPhysicalCLM_apply _root_.OAI.DefocusingNLS.homogeneousPhysicalFunction_apply _root_.OAI.DefocusingNLS.homogeneousPhysicalL2Product_apply _root_.OAI.DefocusingNLS.homogeneousSchrodingerOperator_norm _root_.OAI.DefocusingNLS.homogeneousTimeWeight_cancel _root_.OAI.DefocusingNLS.homogeneousTopCommutator_apply _root_.OAI.DefocusingNLS.homogeneousTranslationVector_norm _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply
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
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingLocalConvergence
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Local uniform convergence of the actual expanding-torus functions

Once the radii diverge, a cutoff that equals one near the origin disappears
from every fixed physical ball.  The weak localization limit then gives
uniform convergence of the original torus functions on that ball.
-/

open Filter Topology Set
open scoped SchwartzMap

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem eventually_expandingCutoff_one (L : ℕ → ℝ) (hL : ∀ n, 1 ≤ L n)
    (hLinf : Tendsto L atTop atTop) (χ : 𝓢(E, ℂ)) (ρ R : ℝ) (hρ : 0 < ρ)
    (hχ : ∀ y : E, ‖y‖ ≤ ρ → χ y = 1) :
    ∀ᶠ n in atTop, ∀ y : E, ‖y‖ ≤ R → χ ((L n)⁻¹ • y) = 1 := by
  filter_upwards [hLinf.eventually (eventually_ge_atTop (R / ρ))] with n hn y hy
  apply hχ
  have hLp : 0 < L n := by linarith [hL n]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hLp)]
  calc
    (L n)⁻¹ * ‖y‖ ≤ (L n)⁻¹ * R := mul_le_mul_of_nonneg_left hy (inv_nonneg.mpr hLp.le)
    _ = R / L n := by ring
    _ ≤ ρ := (div_le_iff₀ hLp).mpr (by
      have hb := (div_le_iff₀ hρ).mp hn
      nlinarith)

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

theorem expandingPhysicalContinuous_norm_le (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (f : FourierL2) (y : E) :
    ‖expandingPhysicalContinuous a k L ha ha1 hk hL f y‖ ≤ expandingEmbeddingBound a k * ‖f‖ := by
  rw [expandingPhysicalContinuous_apply]
  exact expandingTorusFunction_point_bound a k L ha ha1 hk hL f _

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SchwartzFrequencyCutoff
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # A smooth frequency cutoff and its exact radian inverse Fourier kernel -/

open scoped SchwartzMap FourierTransform

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem radianFourierKernel_inverseKernel (ψ : 𝓢(E, ℂ)) :
    radianFourierKernel (radianInverseKernel ψ) = ψ := by
  ext ξ
  change (𝓕 (radianInverseKernel ψ)) ((2 * Real.pi)⁻¹ • ξ) = ψ ξ
  rw [radianInverseKernel, FourierTransform.fourier_fourierInv_eq]
  change ψ ((2 * Real.pi) • ((2 * Real.pi)⁻¹ • ξ)) = ψ ξ
  rw [smul_smul, mul_inv_cancel₀ (show (2 * Real.pi : ℝ) ≠ 0 by positivity), one_smul]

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
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingContinuousRealization
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Joint continuity of the actual physical ball observation -/

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)
local notation "Radius" => {L : ℝ // 1 ≤ L}

theorem continuous_expandingPhysicalBall (a k R : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) :
    Continuous (fun p : Radius × FourierL2 =>
      expandingPhysicalBall a k p.1.1 R ha ha1 hk p.1.2 p.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry _
  have hm : Continuous (fun p : (Radius × FourierL2) × Metric.closedBall (0 : E) R =>
      (p.1, (p.2 : E))) :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have h := (continuous_expandingPhysical_observation a k ha ha1 hk).comp hm
  simpa only [Function.uncurry_def, Function.comp_def, expandingPhysicalBall_apply] using h

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_PeriodicSchwartzPairing
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.instBorelSpaceSubtypePreLpEuclideanSpaceRealFinOfNatNatMemSubmoduleIntFrequencyLatticeComplexAddSubgroupFourierL2 _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.instIsProbabilityMeasureForallSubtypeEuclideanSpaceRealFinOfNatNatMemSubmoduleIntFrequencyLatticeComplexFourierGaussianLaw _root_.OAI.DefocusingNLS.instMeasurableSpaceSubtypePreLpEuclideanSpaceRealFinOfNatNatMemSubmoduleIntFrequencyLatticeComplexAddSubgroupFourierL2 _root_.OAI.DefocusingNLS.instSeparableSpaceSubtypePreLpEuclideanSpaceRealFinOfNatNatMemSubmoduleIntFrequencyLatticeComplexAddSubgroupFourierL2 _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Schwartz testing of absolutely convergent periodic Fourier series -/

open MeasureTheory
open scoped SchwartzMap RealInnerProductSpace

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem hasSum_periodicSchwartzPairing (L : ℝ) (ψ : 𝓢(E, ℂ))
    (c : frequencyLattice → ℂ) (hc : Summable (fun n => ‖c n‖)) :
    HasSum (fun n => c n * radianFourierKernel ψ (-(L⁻¹ • (n : E))))
      (∫ y : E, ψ y * spatialFourierSeries c (L⁻¹ • y)) := by
  let G := fun (n : frequencyLattice) (y : E) =>
    ψ y * (c n * spatialFourierCharacter n (L⁻¹ • y))
  have hn (n : frequencyLattice) (y : E) : ‖G n y‖ = ‖ψ y‖ * ‖c n‖ := by
    simp only [G, norm_mul, spatialFourierCharacter_norm, mul_one]
  have hi (n : frequencyLattice) : Integrable (G n) := by
    apply (ψ.integrable.norm.mul_const ‖c n‖).mono'
    · exact (ψ.continuous.mul (continuous_const.mul
        ((continuous_spatialFourierCharacter n).comp (continuous_const_smul L⁻¹)))).aestronglyMeasurable
    · exact ae_of_all _ (fun y => (hn n y).le)
  have hs : Summable (fun n => ∫ y : E, ‖G n y‖) := by
    simp_rw [hn, integral_mul_const]
    exact hc.mul_left _
  have h := hasSum_integral_of_summable_integral_norm hi hs
  have he (n : frequencyLattice) : (∫ y : E, G n y) =
      c n * radianFourierKernel ψ (-(L⁻¹ • (n : E))) := by
    rw [radianFourierKernel_apply, radianFourierIntegral, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with y
    dsimp only [G, spatialFourierCharacter]
    rw [inner_neg_right, neg_neg, real_inner_smul_left, real_inner_smul_right]
    ring
  simpa only [he, G, spatialFourierSeries, tsum_mul_left] using h

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingFourierTest
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Bounded Schwartz frequency tests on the expanding Fourier space -/

open scoped SchwartzMap

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem expandingFourierTest_norm_le (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (φ : 𝓢(E, ℂ)) :
    ‖expandingFourierTest a k L ha ha1 hk hL φ‖ ≤
      expandingEmbeddingBound a k * SchwartzMap.seminorm ℂ 0 0 φ := by
  unfold expandingFourierTest
  apply LinearMap.mkContinuous_norm_le
  unfold expandingEmbeddingBound
  positivity

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingPhysicalCharacter
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The exact motion of a Fourier character at a fixed physical point -/

open scoped RealInnerProductSpace

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem expandingRadius_inv (L t : ℝ) :
    (expandingRadius L t)⁻¹ = L⁻¹ * Real.exp (-t / 2) := by
  unfold expandingRadius
  rw [mul_inv_rev, ← Real.exp_neg]
  rw [mul_comm]
  congr 1
  ring_nf

theorem hasDerivAt_expandingRadius_inv (L t : ℝ) :
    HasDerivAt (fun s => (expandingRadius L s)⁻¹) (-((expandingRadius L t)⁻¹) / 2) t := by
  simp_rw [expandingRadius_inv]
  have h := ((((hasDerivAt_id t).neg).div_const 2).exp).const_mul L⁻¹
  apply h.congr_deriv
  dsimp
  ring

theorem hasDerivAt_expandingPhysicalCharacter (L t : ℝ) (n : frequencyLattice) (y : E) :
    HasDerivAt (fun s => spatialFourierCharacter n ((expandingRadius L s)⁻¹ • y))
      (((-((expandingRadius L t)⁻¹) / 2 * ⟪y, (n : E)⟫ : ℝ) : ℂ) * Complex.I *
        spatialFourierCharacter n ((expandingRadius L t)⁻¹ • y)) t := by
  have h := (((hasDerivAt_expandingRadius_inv L t).mul_const ⟪y, (n : E)⟫).ofReal_comp.mul_const Complex.I).cexp
  unfold spatialFourierCharacter
  simp only [real_inner_smul_left]
  convert h using 1
  all_goals try with_reducible_and_instances rfl
  ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousFourierPairing
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Bounded Fourier test functionals on the actual homogeneous space

The inverse weight makes every Y vector an integrable Fourier function.
Consequently Schwartz tests act continuously on Y, with their ordinary
Lebesgue pairing, rather than an unspecified distributional realization.
-/

open MeasureTheory
open scoped SchwartzMap ENNReal

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

section

variable (a k : ℝ) (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)

include ha ha1 hk

theorem homogeneousFourierPairing_Schwartz (φ ψ : 𝓢(E, ℂ)) :
    homogeneousFourierPairing a k ha ha1 hk φ
      (homogeneousFrequencyEmbedding a k ha ha1 hk ψ) = ∫ ξ : E, ψ ξ * φ ξ := by
  let := homogeneousFourierMeasure_temperate a k ha ha1 hk
  apply integral_congr_ae
  filter_upwards [(SchwartzMap.coeFn_toLp ψ 2 (homogeneousFourierMeasure a k)).filter_mono
    (volume_absolutelyContinuous_homogeneousFourierMeasure a k ha1 hk).ae_le] with ξ hξ
  exact congrArg (fun z : ℂ => z * φ ξ) hξ

end

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousFreeDuality
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Exact Fourier-test action of the free similarity group

Changing variables moves the dilation onto the test function. This
identity holds on the whole homogeneous space by its dense Schwartz
realization and provides the distributional generator calculation.
-/

open MeasureTheory
open scoped SchwartzMap

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem homogeneousFreeDualTest_apply (a b t : ℝ) (φ : 𝓢(E, ℂ)) (ξ : E) :
    homogeneousFreeDualTest a b t φ ξ = homogeneousPhysicalAmplitude a b t *
      homogeneousSchrodingerPhase (1 - Real.exp (-t)) ξ *
        φ (Real.exp (-t / 2) • ξ) := by
  simp only [homogeneousFreeDualTest, smul_apply,
    SchwartzMap.smulLeftCLM_apply_apply
      (homogeneousSchrodingerPhase_temperate (1 - Real.exp (-t))),
    SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
    ContinuousLinearEquiv.smul_apply, ContinuousLinearEquiv.refl_apply,
    Units.val_mk0, smul_eq_mul]
  ring

theorem integral_homogeneousFreeFourier_dual (a b t : ℝ) (φ ψ : 𝓢(E, ℂ)) :
    (∫ ξ : E, homogeneousFreeFourier a b t ψ ξ * φ ξ) =
      ∫ ξ : E, ψ ξ * homogeneousFreeDualTest a b t φ ξ := by
  let R := Real.exp (t / 2)
  let g : E → ℂ := fun ξ =>
    ψ ξ * homogeneousSchrodingerPhase (1 - Real.exp (-t)) ξ * φ (R⁻¹ • ξ)
  have hR : 0 < R := Real.exp_pos _
  have hRinv : R⁻¹ = Real.exp (-t / 2) := by
    dsimp only [R]
    rw [← Real.exp_neg]
    congr 1
    ring
  have he (ξ : E) : homogeneousFreeFourier a b t ψ ξ * φ ξ =
      homogeneousFreeAmplitude a b t * g (R • ξ) := by
    rw [homogeneousFreeFourier_apply, homogeneousFreePhase_scaled]
    dsimp only [g, R]
    rw [smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
    ring
  calc
    (∫ ξ : E, homogeneousFreeFourier a b t ψ ξ * φ ξ) =
        homogeneousFreeAmplitude a b t * ∫ ξ : E, g (R • ξ) := by
      simp_rw [he]
      rw [integral_const_mul]
    _ = homogeneousFreeAmplitude a b t *
        (((R ^ (12 : ℕ))⁻¹ : ℝ) • ∫ ξ : E, g ξ) := by
      rw [Measure.integral_comp_smul_of_nonneg volume g R (hR := hR.le),
        finrank_euclideanSpace_fin]
    _ = homogeneousPhysicalAmplitude a b t * ∫ ξ : E, g ξ := by
      rw [Complex.real_smul, ← mul_assoc, ← inv_pow]
      rw [show homogeneousFreeAmplitude a b t * (((R⁻¹) ^ (12 : ℕ) : ℝ) : ℂ) =
        homogeneousPhysicalAmplitude a b t from homogeneousFreeAmplitude_dilation a b t]
    _ = ∫ ξ : E, ψ ξ * homogeneousFreeDualTest a b t φ ξ := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact ae_of_all _ (fun ξ => by
        dsimp only
        rw [homogeneousFreeDualTest_apply, ← hRinv]
        dsimp only [g]
        ring)

theorem homogeneousFreeOperator_fourier_duality (a b k t : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (φ : 𝓢(E, ℂ)) (u : HomogeneousY a k) :
    homogeneousFourierPairing a k ha ha1 hk φ
      (homogeneousFreeOperator a b k t ha ha1 hk u) =
      homogeneousFourierPairing a k ha ha1 hk (homogeneousFreeDualTest a b t φ) u := by
  have he := (homogeneousFrequencyEmbedding_dense a k ha ha1 hk).equalizer
    (((homogeneousFourierPairing a k ha ha1 hk φ).comp
      (homogeneousFreeOperator a b k t ha ha1 hk)).continuous)
    (homogeneousFourierPairing a k ha ha1 hk (homogeneousFreeDualTest a b t φ)).continuous
    (by
      funext ψ
      simp only [Function.comp_apply, ContinuousLinearMap.comp_apply,
        homogeneousFreeOperator_on_Schwartz, homogeneousFourierPairing_Schwartz]
      exact integral_homogeneousFreeFourier_dual a b t φ ψ)
  exact congrFun he u

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingFreeDuality
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The expanding-torus free step has the same Schwartz dual action as the whole-space group -/

open scoped SchwartzMap

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem expandingFreeTime_phase (L t : ℝ) (hL : 0 < L) (n : frequencyLattice) :
    schrodingerMultiplier (expandingFreeTime L t) n =
      homogeneousSchrodingerPhase (1 - Real.exp (-t)) (L⁻¹ • (n : E)) := by
  have hpow : L ^ (-2 : ℝ) = (L⁻¹) ^ 2 := by
    rw [show (-2 : ℝ) = -(2 : ℝ) by ring, Real.rpow_neg hL.le,
      Real.rpow_two, inv_pow]
  unfold schrodingerMultiplier homogeneousSchrodingerPhase expandingFreeTime
  rw [hpow, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hL)]
  congr 1
  change -Complex.I * (((L⁻¹) ^ 2 * (1 - Real.exp (-t)) * ‖n‖ ^ 2 : ℝ) : ℂ) =
    (((-(1 - Real.exp (-t)) * (L⁻¹ * ‖n‖) ^ 2 : ℝ)) : ℂ) * Complex.I
  push_cast
  ring

theorem expandingFreeStep_fourier_duality (a b k L t : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (ht : 0 ≤ t)
    (φ : 𝓢(E, ℂ)) (f : FourierL2) :
    expandingFourierTest a k (expandingRadius L t) ha ha1 hk
        (hL.trans (expandingRadius_ge L t hL ht)) φ
        (expandingFreeStep a b k L t ha hk hL ht f) =
      expandingFourierTest a k L ha ha1 hk hL (homogeneousFreeDualTest a b t φ) f := by
  simp only [expandingFourierTest_apply]
  apply tsum_congr
  intro n
  rw [expandingFreeStep_coefficient, homogeneousFreeDualTest_apply,
    ← expandingFreeTime_phase L t (lt_of_lt_of_le zero_lt_one hL) n]
  have he : Real.exp (-t / 2) • (L⁻¹ • (n : E)) =
      (expandingRadius L t)⁻¹ • (n : E) := by
    rw [smul_smul, expandingRadius_inv, mul_comm]
  rw [he]
  change expandingFreeAmplitude a b t * _ * _ * _ =
    _ * (expandingFreeAmplitude a b t * _ * _)
  ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingDuhamelDuality
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The exact Schwartz-tested variation-of-constants formula -/

open Set MeasureTheory
open scoped SchwartzMap

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem expandingDuhamel_fourier_duality (a b k L t : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (ht : 0 ≤ t)
    (φ : 𝓢(E, ℂ)) (r : ℝ → FourierL2) (hr : ContinuousOn r (Icc 0 t)) :
    expandingFourierTest a k (expandingRadius L t) ha ha1 hk
        (hL.trans (expandingRadius_ge L t hL ht)) φ
        (expandingDuhamel a b k L ha hk hL t r) =
      ∫ τ in Icc 0 t, expandingDualDuhamelIntegrand a b k L t ha ha1 hk hL φ r τ := by
  let F := expandingFourierTest a k (expandingRadius L t) ha ha1 hk
    (hL.trans (expandingRadius_ge L t hL ht)) φ
  have hI := integrableOn_expandingDuhamelIntegrand a b k L ha hk hL t r hr
  calc
    _ = ∫ τ in Icc 0 t, F (expandingDuhamelIntegrand a b k L ha hk hL t r τ) :=
      (F.integral_comp_comm hI).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
      simp only [expandingDuhamelIntegrand_of_mem _ _ _ _ _ _ _ _ _ _ hτ,
        expandingDualDuhamelIntegrand, dite_eq_left hτ]
      have h := expandingFreeStep_fourier_duality a b k (expandingRadius L τ) (t - τ)
        ha ha1 hk (hL.trans (expandingRadius_ge L τ hL hτ.1))
        (sub_nonneg.mpr hτ.2) φ (r τ)
      simpa only [expandingDuhamel_destination, F] using h

theorem expandingMild_fourier_duality (a b k L t : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (ht : 0 ≤ t)
    (φ : 𝓢(E, ℂ)) (f u : FourierL2) (r : ℝ → FourierL2)
    (hr : ContinuousOn r (Icc 0 t))
    (hu : u = expandingFreeStep a b k L t ha hk hL ht f +
      expandingDuhamel a b k L ha hk hL t r) :
    expandingFourierTest a k (expandingRadius L t) ha ha1 hk
        (hL.trans (expandingRadius_ge L t hL ht)) φ u =
      expandingFourierTest a k L ha ha1 hk hL (homogeneousFreeDualTest a b t φ) f +
        ∫ τ in Icc 0 t, expandingDualDuhamelIntegrand a b k L t ha ha1 hk hL φ r τ := by
  rw [hu, map_add, expandingFreeStep_fourier_duality,
    expandingDuhamel_fourier_duality a b k L t ha ha1 hk hL ht φ r hr]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingDualForcingBound
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Uniform domination for the actual dual Duhamel integrand -/

open Set MeasureTheory
open scoped SchwartzMap

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem expandingDualDuhamelIntegrand_eq (a b k L t : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (ht : 0 ≤ t)
    (φ : 𝓢(E, ℂ)) (r : ℝ → FourierL2) (s : ℝ) :
    expandingDualDuhamelIntegrand a b k L t ha ha1 hk hL φ r s =
      expandingFourierTest a k (expandingRadius L t) ha ha1 hk
        (hL.trans (expandingRadius_ge L t hL ht)) φ
        (expandingDuhamelIntegrand a b k L ha hk hL t r s) := by
  by_cases hs : s ∈ Icc 0 t
  · simp only [expandingDualDuhamelIntegrand, dite_eq_left hs,
      expandingDuhamelIntegrand_of_mem _ _ _ _ _ _ _ _ _ _ hs]
    have h := expandingFreeStep_fourier_duality a b k (expandingRadius L s) (t - s)
      ha ha1 hk (hL.trans (expandingRadius_ge L s hL hs.1)) (sub_nonneg.mpr hs.2) φ (r s)
    simpa only [expandingDuhamel_destination] using h.symm
  · simp only [expandingDualDuhamelIntegrand, expandingDuhamelIntegrand,
      dite_eq_right hs, map_zero]

theorem integrableOn_expandingDualDuhamelIntegrand (a b k L t : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (ht : 0 ≤ t)
    (φ : 𝓢(E, ℂ)) (r : ℝ → FourierL2) (hr : ContinuousOn r (Icc 0 t)) :
    IntegrableOn (expandingDualDuhamelIntegrand a b k L t ha ha1 hk hL φ r) (Icc 0 t) := by
  have he : expandingDualDuhamelIntegrand a b k L t ha ha1 hk hL φ r =
      fun s => expandingFourierTest a k (expandingRadius L t) ha ha1 hk
        (hL.trans (expandingRadius_ge L t hL ht)) φ
        (expandingDuhamelIntegrand a b k L ha hk hL t r s) :=
    funext (expandingDualDuhamelIntegrand_eq a b k L t ha ha1 hk hL ht φ r)
  rw [he]
  exact (expandingFourierTest a k (expandingRadius L t) ha ha1 hk
    (hL.trans (expandingRadius_ge L t hL ht)) φ).integrable_comp
      (integrableOn_expandingDuhamelIntegrand a b k L ha hk hL t r hr)

theorem expandingDualDuhamelIntegrand_bound (a b k L t M : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (ht : 0 ≤ t)
    (φ : 𝓢(E, ℂ)) (r : ℝ → FourierL2) (s : ℝ) (hs : s ∈ Icc 0 t)
    (hr : ‖r s‖ ≤ M) :
    ‖expandingDualDuhamelIntegrand a b k L t ha ha1 hk hL φ r s‖ ≤
      (expandingEmbeddingBound a k * SchwartzMap.seminorm ℂ 0 0 φ) * M := by
  rw [expandingDualDuhamelIntegrand_eq a b k L t ha ha1 hk hL ht,
    expandingDuhamelIntegrand_of_mem _ _ _ _ _ _ _ _ _ _ hs]
  let F := expandingFourierTest a k (expandingRadius L t) ha ha1 hk
    (hL.trans (expandingRadius_ge L t hL ht)) φ
  have hf := expandingFreeStep_norm_bound a b k (expandingRadius L s) (t - s) ha hk
    (hL.trans (expandingRadius_ge L s hL hs.1)) (sub_nonneg.mpr hs.2) (r s)
  have he : Real.exp (-a * (t - s) / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hs.2])
  have hstep : ‖expandingFreeStep a b k (expandingRadius L s) (t - s) ha hk
      (hL.trans (expandingRadius_ge L s hL hs.1)) (sub_nonneg.mpr hs.2) (r s)‖ ≤ M :=
    hf.trans ((mul_le_of_le_one_left (norm_nonneg _) he).trans hr)
  exact (F.le_opNorm _).trans
    (mul_le_mul (expandingFourierTest_norm_le a k _ ha ha1 hk _ φ) hstep
      (norm_nonneg _) (by unfold expandingEmbeddingBound; positivity))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingFreeInverse
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingNonlinearRemainder_zero _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalBall_apply _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply _root_.OAI.DefocusingNLS.spatialFourierCharacter_norm _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The bounded inverse of each finite-time expanding free step

This inverse is only used on finite slabs, to remove the free evolution
before differentiating a continuous forced solution in its energy norm.
-/

open Set Filter Topology

namespace DefocusingNLS

theorem expandingFreeInverse_coefficient (a b k L t : ℝ)
    (ha : 0 < a) (hk : 8 < k) (hL : 1 ≤ L) (ht : 0 ≤ t)
    (f : FourierL2) (n : frequencyLattice) :
    expandingFreeInverse a b k L t ha hk hL ht f n =
      (expandingFreeAmplitude a b t)⁻¹ * schrodingerMultiplier (-expandingFreeTime L t) n *
        ((expandingSobolevWeight a k L n / expandingSobolevWeight a k (expandingRadius L t) n : ℝ) : ℂ) * f n := by
  change (expandingFreeAmplitude a b t)⁻¹ *
    (schrodingerMultiplier (-expandingFreeTime L t) n *
      ((expandingScaleRatio a k 1 L n : ℂ) *
        ((expandingInverseRatio a k (expandingRadius L t) n : ℂ) * f n))) = _
  unfold expandingScaleRatio expandingInverseRatio
  push_cast
  have h1 := Complex.ofReal_ne_zero.mpr (expandingSobolevWeight_pos a k 1 le_rfl n).ne'
  field_simp

private theorem expandingFree_phase_inverse (t : ℝ) (n : frequencyLattice) :
    schrodingerMultiplier (-t) n * schrodingerMultiplier t n = 1 := by
  rw [← schrodingerMultiplier_add, neg_add_cancel, schrodingerMultiplier_zero]

theorem expandingFreeInverse_left (a b k L t : ℝ)
    (ha : 0 < a) (hk : 8 < k) (hL : 1 ≤ L) (ht : 0 ≤ t) (f : FourierL2) :
    expandingFreeInverse a b k L t ha hk hL ht
      (expandingFreeStep a b k L t ha hk hL ht f) = f := by
  ext n
  rw [expandingFreeInverse_coefficient]
  change (expandingFreeAmplitude a b t)⁻¹ * _ * _ *
    (expandingFreeAmplitude a b t *
      ((expandingScaleRatio a k L (expandingRadius L t) n : ℂ) *
        (schrodingerMultiplier (expandingFreeTime L t) n * f n))) = f n
  unfold expandingScaleRatio
  push_cast
  have hA : expandingFreeAmplitude a b t ≠ 0 := Complex.exp_ne_zero _
  have hW := Complex.ofReal_ne_zero.mpr (expandingSobolevWeight_pos a k L hL n).ne'
  have hV := Complex.ofReal_ne_zero.mpr (expandingSobolevWeight_pos a k _
    (hL.trans (expandingRadius_ge L t hL ht)) n).ne'
  have hphase := expandingFree_phase_inverse (expandingFreeTime L t) n
  calc
    _ = (schrodingerMultiplier (-expandingFreeTime L t) n *
      schrodingerMultiplier (expandingFreeTime L t) n) * f n := by field_simp
    _ = _ := by rw [hphase, one_mul]

theorem expandingFreeInverse_right (a b k L t : ℝ)
    (ha : 0 < a) (hk : 8 < k) (hL : 1 ≤ L) (ht : 0 ≤ t) (f : FourierL2) :
    expandingFreeStep a b k L t ha hk hL ht
      (expandingFreeInverse a b k L t ha hk hL ht f) = f := by
  have hleft : Function.LeftInverse
      (expandingFreeInverse a b k L t ha hk hL ht)
      (expandingFreeStep a b k L t ha hk hL ht) :=
    expandingFreeInverse_left a b k L t ha hk hL ht
  have hinj : Function.Injective (expandingFreeInverse a b k L t ha hk hL ht) := by
    intro u v huv
    ext n
    have hn := congrArg (fun g : FourierL2 => g n) huv
    rw [expandingFreeInverse_coefficient, expandingFreeInverse_coefficient] at hn
    apply mul_left_cancel₀ _ hn
    have hW := Complex.ofReal_ne_zero.mpr (expandingSobolevWeight_pos a k L hL n).ne'
    have hV := Complex.ofReal_ne_zero.mpr (expandingSobolevWeight_pos a k _
      (hL.trans (expandingRadius_ge L t hL ht)) n).ne'
    have hA : expandingFreeAmplitude a b t ≠ 0 := Complex.exp_ne_zero _
    have hP : schrodingerMultiplier (-expandingFreeTime L t) n ≠ 0 := Complex.exp_ne_zero _
    simpa only [Complex.ofReal_div] using
      mul_ne_zero (mul_ne_zero (inv_ne_zero hA) hP) (div_ne_zero hW hV)
  apply hinj
  exact hleft _

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingInversePath
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Continuous free pullback on a finite expanding slab -/

open Set

namespace DefocusingNLS

attribute [local irreducible] expandingFreeInverse expandingInverseTransfer
  expandingScaleTransfer

theorem expandingInversePath_return (a b k L T : ℝ)
    (ha : 0 < a) (hk : 8 < k) (hL : 1 ≤ L)
    (u : C(Icc (0 : ℝ) T, FourierL2)) (t : Icc (0 : ℝ) T) :
    expandingFreeStep a b k L t ha hk hL t.2.1
      (expandingInversePath a b k L T ha hk hL u t) = u t := by
  rw [expandingInversePath_apply, expandingFreeInverse_right]

theorem expandingFreeInverse_after_kernel (a b k L t τ : ℝ)
    (ha : 0 < a) (hk : 8 < k) (hL : 1 ≤ L) (hτ : τ ∈ Icc 0 t) (f : FourierL2) :
    expandingFreeInverse a b k L t ha hk hL (hτ.1.trans hτ.2)
      (expandingFreeStep a b k (expandingRadius L τ) (t - τ) ha hk
        (hL.trans (expandingRadius_ge L τ hL hτ.1)) (sub_nonneg.mpr hτ.2) f) =
      expandingFreeInverse a b k L τ ha hk hL hτ.1 f := by
  let v := expandingFreeInverse a b k L τ ha hk hL hτ.1 f
  have hv : expandingFreeStep a b k L τ ha hk hL hτ.1 v = f :=
    expandingFreeInverse_right a b k L τ ha hk hL hτ.1 f
  have hadd := congrArg (fun A : FourierL2 →L[ℂ] FourierL2 => A v)
    (expandingFreeStep_add a b k L τ (t - τ) ha hk hL hτ.1 (sub_nonneg.mpr hτ.2))
  simp only [ContinuousLinearMap.comp_apply, add_sub_cancel, hv] at hadd
  rw [hadd, expandingFreeInverse_left]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingInteractionPicture
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalBall_apply _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply _root_.OAI.DefocusingNLS.spatialFourierCharacter_norm _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The forced expanding-torus evolution in the interaction picture

The exact free inverse turns a mild solution with continuous forcing into
an ordinary Banach-valued primitive, without any extra spatial derivatives.
-/

open Set Filter Topology MeasureTheory

namespace DefocusingNLS

attribute [local irreducible] expandingFreeInverse expandingInversePath expandingFreeStep
  expandingDuhamel

theorem expandingDuhamel_pullback (a b k L T : ℝ)
    (ha : 0 < a) (hk : 8 < k) (hL : 1 ≤ L) (hT : 0 ≤ T)
    (r : ℝ → FourierL2) (hr : Continuous r) (s : Icc (0 : ℝ) T) :
    let rC : C(Icc (0 : ℝ) T, FourierL2) := ⟨fun t => r t, hr.comp continuous_subtype_val⟩
    let R := expandingInversePath a b k L T ha hk hL rC
    expandingFreeInverse a b k L s ha hk hL s.2.1
      (expandingDuhamel a b k L ha hk hL s r) =
        ∫ τ in (0 : ℝ)..(s : ℝ), R (projIcc 0 T hT τ) := by
  intro rC R
  rw [expandingDuhamel_eq_intervalIntegral a b k L s ha hk hL s.2.1 r,
    ← (expandingFreeInverse a b k L s ha hk hL s.2.1).intervalIntegral_comp_comm
      ((continuousOn_expandingDuhamelIntegrand a b k L ha hk hL s r hr.continuousOn).intervalIntegrable_of_Icc s.2.1)]
  apply intervalIntegral.integral_congr
  intro τ hτ
  rw [uIcc_of_le s.2.1] at hτ
  dsimp only
  rw [expandingDuhamelIntegrand_of_mem a b k L ha hk hL s r τ hτ,
    expandingFreeInverse_after_kernel a b k L s τ ha hk hL hτ]
  have hτT : τ ∈ Icc (0 : ℝ) T := ⟨hτ.1, hτ.2.trans s.2.2⟩
  rw [projIcc_of_mem hT hτT]
  simp only [R, expandingInversePath_apply]
  rfl

theorem expandingMild_pullback (a b k L T : ℝ)
    (ha : 0 < a) (hk : 8 < k) (hL : 1 ≤ L) (hT : 0 ≤ T)
    (u : C(Icc (0 : ℝ) T, FourierL2)) (r : ℝ → FourierL2) (hr : Continuous r)
    (f : FourierL2)
    (hu : ∀ s : Icc (0 : ℝ) T, u s =
      expandingFreeStep a b k L s ha hk hL s.2.1 f +
        expandingDuhamel a b k L ha hk hL s r)
    (s : Icc (0 : ℝ) T) :
    let rC : C(Icc (0 : ℝ) T, FourierL2) := ⟨fun t => r t, hr.comp continuous_subtype_val⟩
    let R := expandingInversePath a b k L T ha hk hL rC
    expandingInversePath a b k L T ha hk hL u s =
      f + ∫ τ in (0 : ℝ)..(s : ℝ), R (projIcc 0 T hT τ) := by
  intro rC R
  rw [expandingInversePath_apply]
  rw [hu, map_add, expandingFreeInverse_left]
  exact congrArg (f + ·) (expandingDuhamel_pullback a b k L T ha hk hL hT r hr s)

theorem hasDerivAt_expandingMild_pullback (a b k L T : ℝ)
    (ha : 0 < a) (hk : 8 < k) (hL : 1 ≤ L) (hT : 0 ≤ T)
    (u : C(Icc (0 : ℝ) T, FourierL2)) (r : ℝ → FourierL2) (hr : Continuous r)
    (f : FourierL2)
    (hu : ∀ s : Icc (0 : ℝ) T, u s =
      expandingFreeStep a b k L s ha hk hL s.2.1 f +
        expandingDuhamel a b k L ha hk hL s r)
    (t : ℝ) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun s => expandingInversePath a b k L T ha hk hL u (projIcc 0 T hT s))
      (expandingFreeInverse a b k L t ha hk hL ht.1.le (r t)) t := by
  let rC : C(Icc (0 : ℝ) T, FourierL2) := ⟨fun t => r t, hr.comp continuous_subtype_val⟩
  let R := expandingInversePath a b k L T ha hk hL rC
  let Rext := fun τ => R (projIcc 0 T hT τ)
  have hR : Continuous Rext := R.continuous.comp continuous_projIcc
  have hd := (intervalIntegral.integral_hasDerivAt_right (hR.intervalIntegrable 0 t)
    hR.aestronglyMeasurable.stronglyMeasurableAtFilter (hR.continuousAt (x := t))).const_add f
  have he : (fun s => f + ∫ τ in (0 : ℝ)..s, Rext τ) =ᶠ[𝓝 t]
      (fun s => expandingInversePath a b k L T ha hk hL u (projIcc 0 T hT s)) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    have hsT : s ∈ Icc (0 : ℝ) T := ⟨hs.1.le, hs.2.le⟩
    rw [projIcc_of_mem hT hsT]
    exact (expandingMild_pullback a b k L T ha hk hL hT u r hr f hu ⟨s, hsT⟩).symm
  apply (hd.congr_of_eventuallyEq he.symm).congr_deriv
  dsimp [Rext]
  rw [projIcc_of_mem hT ⟨ht.1.le, ht.2.le⟩]
  simp only [R, expandingInversePath_apply]
  rfl

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingMildEnergy
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalBall_apply _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply _root_.OAI.DefocusingNLS.spatialFourierCharacter_norm _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Energy differentiation for the actual expanding mild equation

The proof takes place in the free interaction picture.  The solution and
forcing need only be continuous in the exact moving Sobolev norm.
-/

open Set Filter Topology

namespace DefocusingNLS

attribute [local irreducible] expandingLowEnergy expandingHighEnergy expandingFreeStep
  expandingFreeInverse expandingInversePath expandingDuhamel

private theorem expanding_component_derivative (a b k L T c : ℝ)
    (ha : 0 < a) (hk : 8 < k) (hL : 1 ≤ L) (hT : 0 ≤ T)
    (J₀ : FourierL2 →L[ℝ] FourierL2)
    (J : Icc (0 : ℝ) T → FourierL2 →L[ℝ] FourierL2)
    (hnorm : ∀ s g, ‖J s (expandingFreeStep a b k L s ha hk hL s.2.1 g)‖ ^ 2 =
      Real.exp (c * s) * ‖J₀ g‖ ^ 2)
    (hinner : ∀ s g h,
      inner ℝ (J s (expandingFreeStep a b k L s ha hk hL s.2.1 g))
        (J s (expandingFreeStep a b k L s ha hk hL s.2.1 h)) =
      Real.exp (c * s) * inner ℝ (J₀ g) (J₀ h))
    (u : C(Icc (0 : ℝ) T, FourierL2)) (r : ℝ → FourierL2) (hr : Continuous r)
    (f : FourierL2)
    (hu : ∀ s : Icc (0 : ℝ) T, u s =
      expandingFreeStep a b k L s ha hk hL s.2.1 f +
        expandingDuhamel a b k L ha hk hL s r)
    (t : ℝ) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun τ => ‖J (projIcc 0 T hT τ) (u (projIcc 0 T hT τ))‖ ^ 2)
      (c * ‖J (projIcc 0 T hT t) (u (projIcc 0 T hT t))‖ ^ 2 +
        2 * inner ℝ (J (projIcc 0 T hT t) (u (projIcc 0 T hT t)))
          (J (projIcc 0 T hT t) (r t))) t := by
  let v := expandingInversePath a b k L T ha hk hL u
  let p := fun τ => projIcc 0 T hT τ
  have hreturn (s : Icc (0 : ℝ) T) :
      expandingFreeStep a b k L s ha hk hL s.2.1 (v s) = u s :=
    expandingInversePath_return a b k L T ha hk hL u s
  have he (s : Icc (0 : ℝ) T) : ‖J s (u s)‖ ^ 2 =
      Real.exp (c * s) * ‖J₀ (v s)‖ ^ 2 := by
    simpa only [hreturn] using hnorm s (v s)
  have hv := hasDerivAt_expandingMild_pullback a b k L T ha hk hL hT u r hr f hu t ht
  have hJ := J₀.hasFDerivAt.comp_hasDerivAt t hv
  have hd := (((hasDerivAt_id t).const_mul c).exp).mul hJ.norm_sq
  have hsame : (fun τ => Real.exp (c * τ) * ‖J₀ (v (p τ))‖ ^ 2) =ᶠ[𝓝 t]
      (fun τ => ‖J (p τ) (u (p τ))‖ ^ 2) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with τ hτ
    have hp : p τ = ⟨τ, hτ.1.le, hτ.2.le⟩ := projIcc_of_mem hT ⟨hτ.1.le, hτ.2.le⟩
    rw [hp]
    exact (he ⟨τ, hτ.1.le, hτ.2.le⟩).symm
  have hi : inner ℝ (J (p t) (u (p t))) (J (p t) (r t)) =
      Real.exp (c * t) * inner ℝ (J₀ (v (p t)))
        (J₀ (expandingFreeInverse a b k L t ha hk hL ht.1.le (r t))) := by
    have hi := hinner ⟨t, ht.1.le, ht.2.le⟩ (v ⟨t, ht.1.le, ht.2.le⟩)
      (expandingFreeInverse a b k L t ha hk hL ht.1.le (r t))
    rw [hreturn, expandingFreeInverse_right] at hi
    simpa only [p, projIcc_of_mem hT ⟨ht.1.le, ht.2.le⟩] using hi
  apply (hd.congr_of_eventuallyEq hsame.symm).congr_deriv
  change (Real.exp (c * t) * (c * 1)) * ‖J₀ (v (p t))‖ ^ 2 +
    Real.exp (c * t) * (2 * inner ℝ (J₀ (v (p t)))
      (J₀ (expandingFreeInverse a b k L t ha hk hL ht.1.le (r t)))) = _
  rw [he, hi]
  dsimp [p]
  rw [projIcc_of_mem hT ⟨ht.1.le, ht.2.le⟩]
  ring

theorem hasDerivAt_expandingMildEnergy (a b k L T : ℝ)
    (ha : 0 < a) (hk : 8 < k) (hL : 1 ≤ L) (hT : 0 ≤ T)
    (u : C(Icc (0 : ℝ) T, FourierL2)) (r : ℝ → FourierL2) (hr : Continuous r)
    (f : FourierL2)
    (hu : ∀ s : Icc (0 : ℝ) T, u s =
      expandingFreeStep a b k L s ha hk hL s.2.1 f +
        expandingDuhamel a b k L ha hk hL s r)
    (t : ℝ) (ht : t ∈ Ioo 0 T) :
    let s := projIcc 0 T hT t
    let hR := hL.trans (expandingRadius_ge L s hL s.2.1)
    HasDerivAt (fun τ => ‖u (projIcc 0 T hT τ)‖ ^ 2)
      (-a * ‖expandingLowEnergy a k (expandingRadius L s) hR (u s)‖ ^ 2 +
        (6 - 2 * a - k) * ‖expandingHighEnergy a k (expandingRadius L s) hR (u s)‖ ^ 2 +
        2 * inner ℝ (u s) (r t)) t := by
  dsimp only
  have hlo := expanding_component_derivative a b k L T (-a) ha hk hL hT
    ((expandingLowEnergy a k L hL).restrictScalars ℝ)
    (fun s => (expandingLowEnergy a k (expandingRadius L s)
      (hL.trans (expandingRadius_ge L s hL s.2.1))).restrictScalars ℝ)
    (fun s g => expandingLowEnergy_free a b k L s ha hk hL s.2.1 g)
    (fun s g h => expandingLowEnergy_free_inner a b k L s ha hk hL s.2.1 g h)
    u r hr f hu t ht
  have hhi := expanding_component_derivative a b k L T (6 - 2 * a - k) ha hk hL hT
    ((expandingHighEnergy a k L hL).restrictScalars ℝ)
    (fun s => (expandingHighEnergy a k (expandingRadius L s)
      (hL.trans (expandingRadius_ge L s hL s.2.1))).restrictScalars ℝ)
    (fun s g => expandingHighEnergy_free a b k L s ha hk hL s.2.1 g)
    (fun s g h => expandingHighEnergy_free_inner a b k L s ha hk hL s.2.1 g h)
    u r hr f hu t ht
  simp only [ContinuousLinearMap.coe_restrictScalars'] at hlo hhi
  refine ((hlo.add hhi).congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ => ?_)).congr_deriv (Eq.symm ?_)
  · beta_reduce
    exact expandingEnergy_norm_sq a k _
      (hL.trans (expandingRadius_ge L _ hL (projIcc 0 T hT τ).2.1)) _
  · rw [expandingEnergy_inner a k _
      (hL.trans (expandingRadius_ge L _ hL (projIcc 0 T hT t).2.1))]
    ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingMildEnergyBalance
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Integrated energy balance on a finite expanding torus slab -/

open Set MeasureTheory

namespace DefocusingNLS

attribute [local irreducible] expandingLowEnergy expandingHighEnergy expandingFreeStep
  expandingFreeInverse expandingInversePath

theorem continuous_expandingLowEnergy_sq (a b k L T : ℝ)
    (ha : 0 < a) (hk : 8 < k) (hL : 1 ≤ L)
    (u : C(Icc (0 : ℝ) T, FourierL2)) :
    Continuous (fun s : Icc (0 : ℝ) T =>
      ‖expandingLowEnergy a k (expandingRadius L s)
        (hL.trans (expandingRadius_ge L s hL s.2.1)) (u s)‖ ^ 2) := by
  let v := expandingInversePath a b k L T ha hk hL u
  have he (s : Icc (0 : ℝ) T) :
      ‖expandingLowEnergy a k (expandingRadius L s)
        (hL.trans (expandingRadius_ge L s hL s.2.1)) (u s)‖ ^ 2 =
        Real.exp (-a * s) * ‖expandingLowEnergy a k L hL (v s)‖ ^ 2 := by
    have hret : expandingFreeStep a b k L s ha hk hL s.2.1 (v s) = u s :=
      expandingInversePath_return a b k L T ha hk hL u s
    simpa only [hret] using expandingLowEnergy_free a b k L s ha hk hL s.2.1 (v s)
  simp_rw [he]
  exact (Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val)).mul
    (((expandingLowEnergy a k L hL).continuous.comp v.continuous).norm.pow 2)

theorem continuous_expandingHighEnergy_sq (a b k L T : ℝ)
    (ha : 0 < a) (hk : 8 < k) (hL : 1 ≤ L)
    (u : C(Icc (0 : ℝ) T, FourierL2)) :
    Continuous (fun s : Icc (0 : ℝ) T =>
      ‖expandingHighEnergy a k (expandingRadius L s)
        (hL.trans (expandingRadius_ge L s hL s.2.1)) (u s)‖ ^ 2) := by
  let v := expandingInversePath a b k L T ha hk hL u
  have he (s : Icc (0 : ℝ) T) :
      ‖expandingHighEnergy a k (expandingRadius L s)
        (hL.trans (expandingRadius_ge L s hL s.2.1)) (u s)‖ ^ 2 =
        Real.exp ((6 - 2 * a - k) * s) * ‖expandingHighEnergy a k L hL (v s)‖ ^ 2 := by
    have hret : expandingFreeStep a b k L s ha hk hL s.2.1 (v s) = u s :=
      expandingInversePath_return a b k L T ha hk hL u s
    simpa only [hret] using expandingHighEnergy_free a b k L s ha hk hL s.2.1 (v s)
  simp_rw [he]
  exact (Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val)).mul
    (((expandingHighEnergy a k L hL).continuous.comp v.continuous).norm.pow 2)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_WeightedEnergyEstimate
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The integrating factor estimate for a continuously forced energy -/

open Set MeasureTheory

namespace DefocusingNLS

theorem weighted_energy_estimate (F D H : ℝ → ℝ) (c t : ℝ) (ht : 0 ≤ t)
    (hF : Continuous F) (hD : Continuous D) (hH : Continuous H)
    (hd : ∀ s ∈ Ioo 0 t, HasDerivAt F (D s) s)
    (hbound : ∀ s ∈ Icc 0 t, D s ≤ -c * F s + H s) :
    Real.exp (c * t) * F t ≤ F 0 + ∫ s in (0 : ℝ)..t, Real.exp (c * s) * H s := by
  let G := fun s => Real.exp (c * s) * F s
  let Gd := fun s => Real.exp (c * s) * (c * F s + D s)
  have hG : Continuous G := (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hF
  have hGd : Continuous Gd :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul ((continuous_const.mul hF).add hD)
  have hGderiv (s : ℝ) (hs : s ∈ Ioo 0 t) : HasDerivAt G (Gd s) s := by
    have he := ((hasDerivAt_id s).const_mul c).exp.mul (hd s hs)
    refine he.congr_deriv (Eq.symm ?_)
    · dsimp [Gd]
      ring
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hG.continuousOn hGderiv
    (hGd.intervalIntegrable 0 t)
  have hmaj : Continuous (fun s => Real.exp (c * s) * H s) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hH
  have hb : (∫ s in (0 : ℝ)..t, Gd s) ≤ ∫ s in (0 : ℝ)..t, Real.exp (c * s) * H s := by
    apply intervalIntegral.integral_mono_on ht (hGd.intervalIntegrable 0 t) (hmaj.intervalIntegrable 0 t)
    intro s hs
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    linarith [hbound s hs]
  dsimp only [G] at hi
  simp only [mul_zero, Real.exp_zero, one_mul] at hi
  linarith

theorem energy_decay_estimate (F D H : ℝ → ℝ) (c t : ℝ) (ht : 0 ≤ t)
    (hF : Continuous F) (hD : Continuous D) (hH : Continuous H)
    (hd : ∀ s ∈ Ioo 0 t, HasDerivAt F (D s) s)
    (hbound : ∀ s ∈ Icc 0 t, D s ≤ -c * F s + H s) :
    F t ≤ Real.exp (-c * t) * F 0 +
      ∫ s in (0 : ℝ)..t, Real.exp (-c * (t - s)) * H s := by
  have hw := mul_le_mul_of_nonneg_left
    (weighted_energy_estimate F D H c t ht hF hD hH hd hbound) (Real.exp_pos (-c * t)).le
  have hcancel : Real.exp (-c * t) * Real.exp (c * t) = 1 := by
    rw [← Real.exp_add]
    have he : -c * t + c * t = 0 := by ring
    rw [he, Real.exp_zero]
  rw [← mul_assoc, hcancel, one_mul, mul_add, ← intervalIntegral.integral_const_mul] at hw
  convert hw using 1
  all_goals try with_reducible_and_instances rfl
  congr 1
  apply intervalIntegral.integral_congr
  intro s _
  dsimp only
  rw [← mul_assoc, ← Real.exp_add]
  congr 2
  ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingProfileObservation
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The actual torus propagator obeys the compact-observation energy estimate -/

open Set

namespace DefocusingNLS

theorem expandingProfileTrajectory_observation_estimate (a b k L T : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (hT : 0 ≤ T)
    (m : ℕ) (Q : ℝ) (hQ : 0 ≤ Q)
    (q : C(Icc (0 : ℝ) T, FourierL2)) (hq : ∀ s, ‖q s‖ ≤ Q)
    (c C R : ℝ)
    (henergy : ∀ (s : Icc (0 : ℝ) T) (v : FourierL2),
      let l := expandingRadiusCurve L T hL s;
      -a * ‖expandingLowEnergy a k l.1 l.2 v‖ ^ 2 +
        (6 - 2 * a - k) * ‖expandingHighEnergy a k l.1 l.2 v‖ ^ 2 +
        2 * inner ℝ v (expandingLinearizedPotential a k l.1 ha ha1 hk l.2 m (q s) v) ≤
      -c * ‖v‖ ^ 2 + C * ‖expandingPhysicalBall a k l.1 R ha ha1 hk l.2 v‖ ^ 2)
    (f : FourierL2) (t : Icc (0 : ℝ) T) :
    let S := expandingProfileTrajectory a b k L T ha ha1 hk hL hT m Q hQ q hq f
    let l := expandingRadiusCurve L T hL
    ‖S t‖ ^ 2 ≤ Real.exp (-c * t) * ‖f‖ ^ 2 +
      ∫ τ in (0 : ℝ)..(t : ℝ),
        (let s := projIcc 0 T hT τ;
        Real.exp (-c * ((t : ℝ) - τ)) *
          (C * ‖expandingPhysicalBall a k (l s).1 R ha ha1 hk (l s).2 (S s)‖ ^ 2)) := by
  intro S l
  let p := fun τ => projIcc 0 T hT τ
  let F := fun τ => ‖S (p τ)‖ ^ 2
  let r := expandingReactionHistory T hT (expandingProfileReaction a k T ha ha1 hk m l q 0) S
  let D := fun τ =>
    -a * ‖expandingLowEnergy a k (l (p τ)).1 (l (p τ)).2 (S (p τ))‖ ^ 2 +
      (6 - 2 * a - k) * ‖expandingHighEnergy a k (l (p τ)).1 (l (p τ)).2 (S (p τ))‖ ^ 2 +
      2 * inner ℝ (S (p τ)) (r τ)
  let H := fun τ => C * ‖expandingPhysicalBall a k (l (p τ)).1 R ha ha1 hk (l (p τ)).2 (S (p τ))‖ ^ 2
  have hF : Continuous F := (S.continuous.comp continuous_projIcc).norm.pow 2
  have hr : Continuous r := continuous_expandingReactionHistory T hT _ S
  have hforce (τ : ℝ) : r τ =
      expandingLinearizedPotential a k (l (p τ)).1 ha ha1 hk (l (p τ)).2 m (q (p τ)) (S (p τ)) := by
    change (-Complex.I) • _ + (0 : FourierL2) = _
    exact add_zero _
  have hD : Continuous D :=
    ((continuous_const.mul ((continuous_expandingLowEnergy_sq a b k L T ha hk hL S).comp
      continuous_projIcc)).add
      (continuous_const.mul ((continuous_expandingHighEnergy_sq a b k L T ha hk hL S).comp
        continuous_projIcc))).add
        (continuous_const.mul ((S.continuous.comp continuous_projIcc).inner hr))
  have hH : Continuous H := continuous_const.mul
    (((continuous_expandingPhysicalBall a k R ha ha1 hk).comp
      ((l.continuous.comp continuous_projIcc).prodMk
        (S.continuous.comp continuous_projIcc))).norm.pow 2)
  have hd (τ : ℝ) (hτ : τ ∈ Ioo 0 (t : ℝ)) : HasDerivAt F (D τ) τ :=
    hasDerivAt_expandingMildEnergy a b k L T ha hk hL hT S r hr f
      (fun s => expandingProfileTrajectory_eq a b k L T ha ha1 hk hL hT m Q hQ q hq f s)
      τ ⟨hτ.1, hτ.2.trans_le t.2.2⟩
  have hb (τ : ℝ) (_hτ : τ ∈ Icc 0 (t : ℝ)) : D τ ≤ -c * F τ + H τ := by
    dsimp only [D]
    rw [hforce]
    exact henergy (p τ) (S (p τ))
  have h := energy_decay_estimate F D H c t t.2.1 hF hD hH hd hb
  have hpt : p t = t := projIcc_of_mem hT t.2
  have hp0 : p 0 = ⟨0, le_rfl, hT⟩ := projIcc_of_mem hT ⟨le_rfl, hT⟩
  have hS0 : S ⟨0, le_rfl, hT⟩ = f := by
    have he := expandingProfileTrajectory_eq a b k L T ha ha1 hk hL hT m Q hQ q hq f ⟨0, le_rfl, hT⟩
    simpa [expandingFreeStep_zero, expandingDuhamel] using he
  simpa only [F, H, hpt, hp0, hS0] using h

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingQuadraticMultiplier
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingNonlinearRemainder_zero _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalBall_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # A uniformly bounded multiplier representing two physical derivatives -/

open scoped ENNReal

namespace DefocusingNLS

theorem expandingQuadraticVector_norm (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (f : FourierL2) :
    ‖expandingQuadraticVector a k L ha ha1 hk hL f‖ ≤ Real.sqrt (2 ^ (6 - a) + 1) * ‖f‖ := by
  calc
    _ ≤ ‖(Real.sqrt (2 ^ (6 - a) + 1) : ℝ) • f‖ := by
      apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      intro n
      change ‖(expandingQuadraticRatio a k L n : ℂ) * f n‖ ≤
        ‖Real.sqrt (2 ^ (6 - a) + 1) • f n‖
      simp only [norm_mul, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (expandingQuadraticRatio_bounds a k L ha ha1 hk hL n).1,
        abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_mul_of_nonneg_right (expandingQuadraticRatio_bounds a k L ha ha1 hk hL n).2
        (norm_nonneg _)
    _ = _ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]

theorem expandingQuadraticVector_coefficient (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (f : FourierL2) (n : frequencyLattice) :
    expandingFourierCoefficient a k L (expandingQuadraticVector a k L ha ha1 hk hL f) n =
      ((‖n‖ / L) ^ 2 : ℝ) * expandingFourierCoefficient a (k + 2) L f n := by
  change (((expandingSobolevWeight a k L n)⁻¹ : ℝ) : ℂ) *
    (((expandingQuadraticRatio a k L n : ℝ) : ℂ) * f n) = _
  unfold expandingQuadraticRatio expandingFourierCoefficient
  push_cast
  have hw : (expandingSobolevWeight a k L n : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (expandingSobolevWeight_pos a k L hL n).ne'
  field_simp

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingFourierMomentBound
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Uniform second Fourier moment in physical coordinates -/

namespace DefocusingNLS

theorem summable_expandingFourier_secondMoment (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (f : FourierL2) :
    Summable (fun n => (‖n‖ / L) ^ 2 * ‖expandingFourierCoefficient a (k + 2) L f n‖) := by
  have h := summable_norm_expandingFourierCoefficient a k L ha ha1 hk hL
    (expandingQuadraticVector a k L ha ha1 hk hL f)
  simpa only [expandingQuadraticVector_coefficient, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_pow, sq_abs] using h

theorem tsum_expandingFourier_secondMoment_le (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (f : FourierL2) :
    (∑' n, (‖n‖ / L) ^ 2 * ‖expandingFourierCoefficient a (k + 2) L f n‖) ≤
      expandingEmbeddingBound a k * Real.sqrt (2 ^ (6 - a) + 1) * ‖f‖ := by
  have h := tsum_norm_expandingFourierCoefficient_le a k L ha ha1 hk hL
    (expandingQuadraticVector a k L ha ha1 hk hL f)
  have hn (n : frequencyLattice) :
      ‖expandingFourierCoefficient a k L (expandingQuadraticVector a k L ha ha1 hk hL f) n‖ =
      (‖n‖ / L) ^ 2 * ‖expandingFourierCoefficient a (k + 2) L f n‖ := by
    rw [expandingQuadraticVector_coefficient, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg _)]
  simp only [hn] at h
  exact h.trans (by
    have hmul := mul_le_mul_of_nonneg_left (expandingQuadraticVector_norm a k L ha ha1 hk hL f)
      (show 0 ≤ expandingEmbeddingBound a k by unfold expandingEmbeddingBound; positivity)
    nlinarith)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingFourierJetBound
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingNonlinearRemainder_zero _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalBall_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Uniform bounds for the physical Fourier jet through order two -/

namespace DefocusingNLS

theorem summable_expandingFourier_jet (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (f : FourierL2) :
    Summable (fun n => (1 + (‖n‖ / L) ^ 2) * ‖expandingFourierCoefficient a (k + 2) L f n‖) := by
  simpa only [add_mul, one_mul] using
    (summable_norm_expandingFourierCoefficient a (k + 2) L ha ha1 (by linarith) hL f).add
      (summable_expandingFourier_secondMoment a k L ha ha1 hk hL f)

theorem tsum_expandingFourier_jet_le (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (f : FourierL2) :
    (∑' n, (1 + (‖n‖ / L) ^ 2) * ‖expandingFourierCoefficient a (k + 2) L f n‖) ≤
      expandingJetBound a k * ‖f‖ := by
  simp_rw [add_mul, one_mul]
  rw [Summable.tsum_add
    (summable_norm_expandingFourierCoefficient a (k + 2) L ha ha1 (by linarith) hL f)
    (summable_expandingFourier_secondMoment a k L ha ha1 hk hL f)]
  have h0 := tsum_norm_expandingFourierCoefficient_le a (k + 2) L ha ha1 (by linarith) hL f
  have h2 := tsum_expandingFourier_secondMoment_le a k L ha ha1 hk hL f
  dsimp [expandingJetBound]
  calc
    _ ≤ expandingEmbeddingBound a (k + 2) * ‖f‖ +
        expandingEmbeddingBound a k * Real.sqrt (2 ^ (6 - a) + 1) * ‖f‖ := add_le_add h0 h2
    _ = _ := by ring

theorem sum_expandingFourier_jet_le (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (f : FourierL2)
    (S : Finset frequencyLattice) :
    (∑ n ∈ S, (1 + (‖n‖ / L) ^ 2) * ‖expandingFourierCoefficient a (k + 2) L f n‖) ≤
      expandingJetBound a k * ‖f‖ :=
  ((summable_expandingFourier_jet a k L ha ha1 hk hL f).sum_le_tsum S
    (fun n _ => by positivity)).trans (tsum_expandingFourier_jet_le a k L ha ha1 hk hL f)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_PhysicalCharacterLipschitz
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Spatial differences of the physical Fourier characters -/

open scoped RealInnerProductSpace

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem complex_phase_lipschitz (s t : ℝ) :
    ‖Complex.exp ((t : ℂ) * Complex.I) - Complex.exp ((s : ℂ) * Complex.I)‖ ≤ |t - s| := by
  have hd (x : ℝ) : HasDerivAt (fun x : ℝ => Complex.exp ((x : ℂ) * Complex.I))
      (Complex.exp ((x : ℂ) * Complex.I) * Complex.I) x := by
    simpa only [id_eq, Complex.ofReal_one, one_mul] using
      (((hasDerivAt_id x).ofReal_comp.mul_const Complex.I).cexp)
  have hb (x : ℝ) : ‖Complex.exp ((x : ℂ) * Complex.I) * Complex.I‖ ≤ (1 : ℝ) := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_I, one_mul]
  have he := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x (_ : x ∈ (Set.univ : Set ℝ)) => (hd x).hasDerivWithinAt)
    (fun x _ => hb x) (convex_univ : Convex ℝ (Set.univ : Set ℝ))
    (Set.mem_univ s) (Set.mem_univ t)
  simpa only [one_mul, Real.norm_eq_abs] using he

theorem spatialFourierCharacter_lipschitz (n : frequencyLattice) (x y : E) :
    ‖spatialFourierCharacter n x - spatialFourierCharacter n y‖ ≤ ‖n‖ * ‖x - y‖ := by
  have h := complex_phase_lipschitz ⟪y, (n : E)⟫ ⟪x, (n : E)⟫
  rw [← inner_sub_left] at h
  exact h.trans ((abs_real_inner_le_norm (x - y) (n : E)).trans_eq (mul_comm _ _))

theorem scaledFourierCharacter_lipschitz (L : ℝ) (hL : 0 < L) (n : frequencyLattice) (x y : E) :
    ‖spatialFourierCharacter n (L⁻¹ • x) - spatialFourierCharacter n (L⁻¹ • y)‖ ≤
      (‖n‖ / L) * ‖x - y‖ := by
  have h := spatialFourierCharacter_lipschitz n (L⁻¹ • x) (L⁻¹ • y)
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hL)] at h
  convert h using 1
  all_goals try with_reducible_and_instances rfl
  ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingPhysicalSpaceBound
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalBall_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # A radius-uniform spatial modulus for the actual Fourier realization -/

open Filter Topology

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem hasSum_expandingPhysical (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (f : FourierL2) (y : E) :
    HasSum (fun n => expandingFourierCoefficient a k L f n * spatialFourierCharacter n (L⁻¹ • y))
      (expandingTorusFunction a k L f (euclideanToTorus (L⁻¹ • y))) := by
  have h := (summable_expandingTorusTerm a k L ha ha1 hk hL f).hasSum.mapL
    (ContinuousMap.evalCLM (R := ℂ) (euclideanToTorus (L⁻¹ • y)))
  simpa [expandingTorusTerm, expandingTorusFunction, torusCharacter_euclidean] using h

theorem expandingPhysical_space_bound (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (f : FourierL2) (x y : E) :
    ‖expandingTorusFunction a (k + 2) L f (euclideanToTorus (L⁻¹ • x)) -
      expandingTorusFunction a (k + 2) L f (euclideanToTorus (L⁻¹ • y))‖ ≤
      expandingJetBound a k * ‖f‖ * ‖x - y‖ := by
  have hx := hasSum_expandingPhysical a (k + 2) L ha ha1 (by linarith) hL f x
  have hy := hasSum_expandingPhysical a (k + 2) L ha ha1 (by linarith) hL f y
  have hterm (n : frequencyLattice) :
      ‖expandingFourierCoefficient a (k + 2) L f n * spatialFourierCharacter n (L⁻¹ • x) -
        expandingFourierCoefficient a (k + 2) L f n * spatialFourierCharacter n (L⁻¹ • y)‖ ≤
      ((1 + (‖n‖ / L) ^ 2) * ‖expandingFourierCoefficient a (k + 2) L f n‖) * ‖x - y‖ := by
    rw [← mul_sub, norm_mul]
    have h := scaledFourierCharacter_lipschitz L (by linarith) n x y
    have hr : ‖n‖ / L ≤ 1 + (‖n‖ / L) ^ 2 := by nlinarith [sq_nonneg (‖n‖ / L - 1)]
    calc
      _ ≤ ‖expandingFourierCoefficient a (k + 2) L f n‖ * ((‖n‖ / L) * ‖x - y‖) :=
        mul_le_mul_of_nonneg_left h (norm_nonneg _)
      _ ≤ ‖expandingFourierCoefficient a (k + 2) L f n‖ * ((1 + (‖n‖ / L) ^ 2) * ‖x - y‖) := by gcongr
      _ = _ := by ring
  apply le_of_tendsto (hx.sub hy).norm
  filter_upwards [] with S
  calc
    _ ≤ ∑ n ∈ S, ‖expandingFourierCoefficient a (k + 2) L f n * spatialFourierCharacter n (L⁻¹ • x) -
        expandingFourierCoefficient a (k + 2) L f n * spatialFourierCharacter n (L⁻¹ • y)‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ S, ((1 + (‖n‖ / L) ^ 2) * ‖expandingFourierCoefficient a (k + 2) L f n‖) * ‖x - y‖ :=
      Finset.sum_le_sum (fun n _ => hterm n)
    _ = (∑ n ∈ S, (1 + (‖n‖ / L) ^ 2) * ‖expandingFourierCoefficient a (k + 2) L f n‖) * ‖x - y‖ :=
      (Finset.sum_mul ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (sum_expandingFourier_jet_le a k L ha ha1 hk hL f S) (norm_nonneg _)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingPhysicalTermDerivative
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Time derivative of one actual Fourier term at a fixed physical point -/

open scoped RealInnerProductSpace

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem hasDerivAt_expandingPhysicalTerm (a k L t : ℝ) (n : frequencyLattice) (y : E)
    (u : ℝ → FourierL2) (d : ℂ)
    (hu : HasDerivAt (fun s => expandingFourierCoefficient a k (expandingRadius L s) (u s) n) d t) :
    HasDerivAt (fun s => expandingFourierCoefficient a k (expandingRadius L s) (u s) n *
      spatialFourierCharacter n ((expandingRadius L s)⁻¹ • y))
      ((d + ((-((expandingRadius L t)⁻¹) / 2 * ⟪y, (n : E)⟫ : ℝ) : ℂ) * Complex.I *
        expandingFourierCoefficient a k (expandingRadius L t) (u t) n) *
          spatialFourierCharacter n ((expandingRadius L t)⁻¹ • y)) t := by
  convert hu.mul (hasDerivAt_expandingPhysicalCharacter L t n y) using 1
  all_goals try with_reducible_and_instances rfl
  ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_PhysicalModeRateBound
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalBall_apply _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # A physical-space bound for the transport and Schrödinger mode rate -/

open scoped RealInnerProductSpace

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem physicalModeRate_norm_le (a b R : ℝ) (hR : 0 < R) (n : frequencyLattice) (y : E) :
    ‖physicalModeRate a b R n y‖ ≤
      (|a| + |b| + 1 + ‖y‖ / 2) * (1 + (‖n‖ / R) ^ 2) := by
  let r := ‖n‖ / R
  have hr : 0 ≤ r := div_nonneg (norm_nonneg _) hR.le
  have hinner : |⟪y, (n : E)⟫| ≤ ‖y‖ * ‖n‖ := abs_real_inner_le_norm _ _
  have hdrift : ‖((-R⁻¹ / 2 * ⟪y, (n : E)⟫ : ℝ) : ℂ) * Complex.I‖ ≤ (‖y‖ / 2) * r := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_mul, abs_div, abs_neg, abs_inv, abs_of_pos hR]
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hm := mul_le_mul_of_nonneg_left hinner (show 0 ≤ R⁻¹ / 2 by positivity)
    calc
      _ ≤ (R⁻¹ / 2) * (‖y‖ * ‖n‖) := hm
      _ = _ := by dsimp [r] <;> ring
  have hbase : ‖(-(a : ℂ) + Complex.I * b) - Complex.I * (((‖n‖ / R) ^ 2 : ℝ) : ℂ)‖ ≤
      |a| + |b| + r ^ 2 := by
    calc
      _ ≤ ‖-(a : ℂ) + Complex.I * b‖ + ‖Complex.I * (((‖n‖ / R) ^ 2 : ℝ) : ℂ)‖ := norm_sub_le _ _
      _ ≤ (‖-(a : ℂ)‖ + ‖Complex.I * b‖) + ‖Complex.I * (((‖n‖ / R) ^ 2 : ℝ) : ℂ)‖ := by gcongr; exact norm_add_le _ _
      _ = _ := by simp only [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_I, one_mul, abs_of_nonneg (sq_nonneg (‖n‖ / R))]; rfl
  have htotal := (norm_add_le
    ((-(a : ℂ) + Complex.I * b) - Complex.I * (((‖n‖ / R) ^ 2 : ℝ) : ℂ))
    (((-R⁻¹ / 2 * ⟪y, (n : E)⟫ : ℝ) : ℂ) * Complex.I)).trans (add_le_add hbase hdrift)
  have hr1 : r ≤ 1 + r ^ 2 := by nlinarith [sq_nonneg (r - 1)]
  have hm := mul_le_mul_of_nonneg_left hr1 (show 0 ≤ ‖y‖ / 2 by positivity)
  have hp := mul_nonneg (show 0 ≤ |a| + |b| by positivity) (sq_nonneg r)
  change ‖physicalModeRate a b R n y‖ ≤ _ at htotal
  change ‖physicalModeRate a b R n y‖ ≤ (|a| + |b| + 1 + ‖y‖ / 2) * (1 + r ^ 2)
  nlinarith

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingPhysicalModeRate
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalBall_apply _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The moving Fourier equation at a fixed Euclidean point -/

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem expandingModeRate_physical (a b L t : ℝ) (hL : 1 ≤ L) (n : frequencyLattice) :
    expandingModeRate a b L t n =
      (-(a : ℂ) + Complex.I * b) - Complex.I * (((‖n‖ / expandingRadius L t) ^ 2 : ℝ) : ℂ) := by
  have hp := expandingRadius_rpow L t (-2) hL
  have he : -(2 : ℝ) * t / 2 = -t := by ring
  rw [he] at hp
  have hi : (expandingRadius L t ^ 2)⁻¹ = L ^ (-2 : ℝ) * Real.exp (-t) := by
    rw [show (-2 : ℝ) = -(2 : ℝ) by norm_num,
      Real.rpow_neg (show 0 ≤ expandingRadius L t by unfold expandingRadius; positivity), Real.rpow_two] at hp
    simpa only [mul_comm] using hp
  have hq : (‖n‖ / expandingRadius L t) ^ 2 = L ^ (-2 : ℝ) * Real.exp (-t) * ‖n‖ ^ 2 := by
    rw [div_pow, div_eq_mul_inv, hi]
    ring
  rw [hq]
  rfl

theorem hasDerivAt_expandingPhysicalMode (a b k L t : ℝ) (hL : 1 ≤ L)
    (n : frequencyLattice) (y : E) (u : ℝ → FourierL2) (g : ℂ)
    (hu : HasDerivAt (fun s => expandingFourierCoefficient a k (expandingRadius L s) (u s) n)
      (expandingModeRate a b L t n * expandingFourierCoefficient a k (expandingRadius L t) (u t) n + g) t) :
    HasDerivAt (fun s => expandingFourierCoefficient a k (expandingRadius L s) (u s) n *
      spatialFourierCharacter n ((expandingRadius L s)⁻¹ • y))
      ((physicalModeRate a b (expandingRadius L t) n y *
        expandingFourierCoefficient a k (expandingRadius L t) (u t) n + g) *
        spatialFourierCharacter n ((expandingRadius L t)⁻¹ • y)) t := by
  apply (hasDerivAt_expandingPhysicalTerm a k L t n y u _ hu).congr_deriv
  rw [expandingModeRate_physical a b L t hL]
  unfold physicalModeRate
  ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingPhysicalDerivativeBound
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalBall_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Radius-uniform bounds for finite physical Fourier time derivatives -/

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem expandingPhysicalDerivative_sum_bound (a b k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L)
    (f g : FourierL2) (y : E) (S : Finset frequencyLattice) :
    (∑ n ∈ S, ‖(physicalModeRate a b L n y * expandingFourierCoefficient a (k + 2) L f n +
      expandingFourierCoefficient a (k + 2) L g n) * spatialFourierCharacter n (L⁻¹ • y)‖) ≤
      (|a| + |b| + 1 + ‖y‖ / 2) * expandingJetBound a k * ‖f‖ +
        expandingEmbeddingBound a (k + 2) * ‖g‖ := by
  let K := |a| + |b| + 1 + ‖y‖ / 2
  have hK : 0 ≤ K := by dsimp [K] <;> positivity
  have ht (n : frequencyLattice) :
      ‖(physicalModeRate a b L n y * expandingFourierCoefficient a (k + 2) L f n +
        expandingFourierCoefficient a (k + 2) L g n) * spatialFourierCharacter n (L⁻¹ • y)‖ ≤
      K * ((1 + (‖n‖ / L) ^ 2) * ‖expandingFourierCoefficient a (k + 2) L f n‖) +
        ‖expandingFourierCoefficient a (k + 2) L g n‖ := by
    rw [norm_mul, spatialFourierCharacter_norm, mul_one]
    calc
      _ ≤ ‖physicalModeRate a b L n y * expandingFourierCoefficient a (k + 2) L f n‖ +
          ‖expandingFourierCoefficient a (k + 2) L g n‖ := norm_add_le _ _
      _ ≤ _ := by
        rw [norm_mul]
        have h := mul_le_mul_of_nonneg_right
          (physicalModeRate_norm_le a b L (by linarith) n y)
          (norm_nonneg (expandingFourierCoefficient a (k + 2) L f n))
        dsimp only [K]
        nlinarith
  calc
    _ ≤ ∑ n ∈ S, (K * ((1 + (‖n‖ / L) ^ 2) * ‖expandingFourierCoefficient a (k + 2) L f n‖) +
        ‖expandingFourierCoefficient a (k + 2) L g n‖) := Finset.sum_le_sum (fun n _ => ht n)
    _ = K * (∑ n ∈ S, (1 + (‖n‖ / L) ^ 2) * ‖expandingFourierCoefficient a (k + 2) L f n‖) +
        ∑ n ∈ S, ‖expandingFourierCoefficient a (k + 2) L g n‖ := by
      rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ K * (expandingJetBound a k * ‖f‖) + expandingEmbeddingBound a (k + 2) * ‖g‖ := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left (sum_expandingFourier_jet_le a k L ha ha1 hk hL f S) hK
      · exact ((summable_norm_expandingFourierCoefficient a (k + 2) L ha ha1 (by linarith) hL g).sum_le_tsum
          S (fun n _ => norm_nonneg _)).trans
          (tsum_norm_expandingFourierCoefficient_le a (k + 2) L ha ha1 (by linarith) hL g)
    _ = _ := by ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingPhysicalPolynomial
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Finite physical Fourier sums along a continuous expanding trajectory -/

open Set Filter Topology

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem continuous_expandingPhysicalPolynomial (a k L T : ℝ) (hL : 1 ≤ L) (hT : 0 ≤ T)
    (u : C(Icc (0 : ℝ) T, FourierL2)) (S : Finset frequencyLattice) (y : E) :
    Continuous (expandingPhysicalPolynomial a k L T hT u S y) := by
  apply continuous_finsetSum
  intro n _
  have hc : Continuous (fun τ : ℝ =>
      expandingFourierCoefficient a k (expandingRadius L (projIcc 0 T hT τ))
        (u (projIcc 0 T hT τ)) n) := (continuous_expandingFourierCoefficient a k n).comp
    (((expandingRadiusCurve L T hL).continuous.comp continuous_projIcc).prodMk
      (u.continuous.comp continuous_projIcc))
  have hi : Continuous (fun τ : ℝ => (expandingRadius L τ)⁻¹) :=
    continuous_iff_continuousAt.mpr (fun τ => (hasDerivAt_expandingRadius_inv L τ).continuousAt)
  have hy : Continuous (fun τ : ℝ => spatialFourierCharacter n
      ((expandingRadius L (projIcc 0 T hT τ))⁻¹ • y)) :=
    (continuous_spatialFourierCharacter n).comp
    ((hi.comp (continuous_subtype_val.comp continuous_projIcc)).smul continuous_const)
  exact hc.mul hy

theorem hasDerivAt_expandingPhysicalPolynomial (a b k L T : ℝ) (hL : 1 ≤ L) (hT : 0 ≤ T)
    (u : C(Icc (0 : ℝ) T, FourierL2)) (g : ℝ → FourierL2)
    (S : Finset frequencyLattice) (y : E) (t : ℝ) (ht : t ∈ Ioo 0 T)
    (hmode : ∀ n : frequencyLattice,
      HasDerivAt (fun τ => expandingFourierCoefficient a k (expandingRadius L τ) (u (projIcc 0 T hT τ)) n)
        (expandingModeRate a b L t n * expandingFourierCoefficient a k (expandingRadius L t)
          (u (projIcc 0 T hT t)) n + expandingFourierCoefficient a k (expandingRadius L t) (g t) n) t) :
    HasDerivAt (expandingPhysicalPolynomial a k L T hT u S y)
      (∑ n ∈ S, (physicalModeRate a b (expandingRadius L t) n y *
        expandingFourierCoefficient a k (expandingRadius L t) (u (projIcc 0 T hT t)) n +
          expandingFourierCoefficient a k (expandingRadius L t) (g t) n) *
            spatialFourierCharacter n ((expandingRadius L t)⁻¹ • y)) t := by
  have hd := HasDerivAt.sum (u := S) (fun n _ =>
    hasDerivAt_expandingPhysicalMode a b k L t hL n y
      (fun τ => u (projIcc 0 T hT τ)) _ (hmode n))
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with τ hτ
  simp only [expandingPhysicalPolynomial, Finset.sum_apply, projIcc_of_mem hT ⟨hτ.1.le, hτ.2.le⟩]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingPolynomialLimit
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalBall_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Finite physical Fourier sums converge to the actual torus function -/

open Set Filter Topology

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem tendsto_expandingPhysicalPolynomial (a k L T : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (hT : 0 ≤ T)
    (u : C(Icc (0 : ℝ) T, FourierL2)) (y : E) (t : Icc (0 : ℝ) T) :
    Tendsto (fun S : Finset frequencyLattice => expandingPhysicalPolynomial a k L T hT u S y t)
      atTop (𝓝 (expandingTorusFunction a k (expandingRadius L t) (u t)
        (euclideanToTorus ((expandingRadius L t)⁻¹ • y)))) := by
  have hR : 1 ≤ expandingRadius L t := hL.trans (expandingRadius_ge L t hL t.2.1)
  have h := (summable_expandingTorusTerm a k (expandingRadius L t) ha ha1 hk hR (u t)).hasSum.mapL
    (ContinuousMap.evalCLM (R := ℂ) (euclideanToTorus ((expandingRadius L t)⁻¹ • y)))
  change Tendsto _ atTop _ at h
  simpa [expandingPhysicalPolynomial, projIcc_of_mem hT t.2,
    expandingTorusTerm, ContinuousMap.smul_apply, smul_eq_mul,
    torusCharacter_euclidean, expandingTorusFunction] using h

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingPolynomialTimeBound
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # A uniform time modulus for finite physical Fourier sums -/

open Set

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem expandingPhysicalPolynomial_time_bound (a b k L T M G : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (hT : 0 ≤ T)
    (u : C(Icc (0 : ℝ) T, FourierL2)) (g : ℝ → FourierL2)
    (hu : ∀ s, ‖u s‖ ≤ M) (hg : ∀ s ∈ Icc 0 T, ‖g s‖ ≤ G)
    (hmode : ∀ t ∈ Ioo 0 T, ∀ n : frequencyLattice,
      HasDerivAt (fun τ => expandingFourierCoefficient a (k + 2) (expandingRadius L τ) (u (projIcc 0 T hT τ)) n)
        (expandingModeRate a b L t n * expandingFourierCoefficient a (k + 2) (expandingRadius L t)
          (u (projIcc 0 T hT t)) n + expandingFourierCoefficient a (k + 2) (expandingRadius L t) (g t) n) t)
    (S : Finset frequencyLattice) (y : E) (s t : ℝ) (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    ‖expandingPhysicalPolynomial a (k + 2) L T hT u S y t -
        expandingPhysicalPolynomial a (k + 2) L T hT u S y s‖ ≤
      ((|a| + |b| + 1 + ‖y‖ / 2) * expandingJetBound a k * M +
        expandingEmbeddingBound a (k + 2) * G) * |t - s| := by
  let D := fun τ => ∑ n ∈ S,
    (physicalModeRate a b (expandingRadius L τ) n y *
      expandingFourierCoefficient a (k + 2) (expandingRadius L τ) (u (projIcc 0 T hT τ)) n +
      expandingFourierCoefficient a (k + 2) (expandingRadius L τ) (g τ) n) *
        spatialFourierCharacter n ((expandingRadius L τ)⁻¹ • y)
  apply norm_sub_le_of_interior_derivative _ D T _ hT
    (continuous_expandingPhysicalPolynomial a (k + 2) L T hL hT u S y)
    (fun τ hτ => hasDerivAt_expandingPhysicalPolynomial a b (k + 2) L T hL hT u g S y τ hτ (hmode τ hτ))
    ?_ s t hs ht
  intro τ hτ
  have hR : 1 ≤ expandingRadius L τ := hL.trans (expandingRadius_ge L τ hL hτ.1.le)
  have he := expandingPhysicalDerivative_sum_bound a b k (expandingRadius L τ) ha ha1 hk hR
    (u (projIcc 0 T hT τ)) (g τ) y S
  have hb := (norm_sum_le S _).trans he
  dsimp only [D]
  apply hb.trans
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left (hu _) (by unfold expandingJetBound expandingEmbeddingBound; positivity)
  · exact mul_le_mul_of_nonneg_left (hg τ ⟨hτ.1.le, hτ.2.le⟩) (by unfold expandingEmbeddingBound; positivity)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingPhysicalTimeBound
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Uniform physical time control for the actual infinite Fourier series -/

open Set Filter Topology

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem expandingPhysical_time_bound (a b k L T M G : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (hT : 0 ≤ T)
    (u : C(Icc (0 : ℝ) T, FourierL2)) (g : ℝ → FourierL2)
    (hu : ∀ s, ‖u s‖ ≤ M) (hg : ∀ s ∈ Icc 0 T, ‖g s‖ ≤ G)
    (hmode : ∀ t ∈ Ioo 0 T, ∀ n : frequencyLattice,
      HasDerivAt (fun τ => expandingFourierCoefficient a (k + 2) (expandingRadius L τ) (u (projIcc 0 T hT τ)) n)
        (expandingModeRate a b L t n * expandingFourierCoefficient a (k + 2) (expandingRadius L t)
          (u (projIcc 0 T hT t)) n + expandingFourierCoefficient a (k + 2) (expandingRadius L t) (g t) n) t)
    (y : E) (s t : Icc (0 : ℝ) T) :
    ‖expandingTorusFunction a (k + 2) (expandingRadius L t) (u t)
        (euclideanToTorus ((expandingRadius L t)⁻¹ • y)) -
      expandingTorusFunction a (k + 2) (expandingRadius L s) (u s)
        (euclideanToTorus ((expandingRadius L s)⁻¹ • y))‖ ≤
      ((|a| + |b| + 1 + ‖y‖ / 2) * expandingJetBound a k * M +
        expandingEmbeddingBound a (k + 2) * G) * |(t : ℝ) - s| := by
  have ht := tendsto_expandingPhysicalPolynomial a (k + 2) L T ha ha1 (by linarith) hL hT u y t
  have hs := tendsto_expandingPhysicalPolynomial a (k + 2) L T ha ha1 (by linarith) hL hT u y s
  exact le_of_tendsto (ht.sub hs).norm (Filter.Eventually.of_forall (fun S =>
    expandingPhysicalPolynomial_time_bound a b k L T M G ha ha1 hk hL hT u g hu hg hmode S y s t s.2 t.2))

theorem expandingMild_physical_time_bound (a b k L T M G : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (hT : 0 ≤ T)
    (u : C(Icc (0 : ℝ) T, FourierL2)) (g : ℝ → FourierL2) (f : FourierL2)
    (hgcont : ContinuousOn g (Icc 0 T))
    (hsol : ∀ s : Icc (0 : ℝ) T,
      u s = expandingFreeStep a b (k + 2) L s ha (by linarith) hL s.2.1 f +
        expandingDuhamel a b (k + 2) L ha (by linarith) hL s g)
    (hu : ∀ s, ‖u s‖ ≤ M) (hg : ∀ s ∈ Icc 0 T, ‖g s‖ ≤ G)
    (y : E) (s t : Icc (0 : ℝ) T) :
    ‖expandingTorusFunction a (k + 2) (expandingRadius L t) (u t)
        (euclideanToTorus ((expandingRadius L t)⁻¹ • y)) -
      expandingTorusFunction a (k + 2) (expandingRadius L s) (u s)
        (euclideanToTorus ((expandingRadius L s)⁻¹ • y))‖ ≤
      ((|a| + |b| + 1 + ‖y‖ / 2) * expandingJetBound a k * M +
        expandingEmbeddingBound a (k + 2) * G) * |(t : ℝ) - s| := by
  apply expandingPhysical_time_bound a b k L T M G ha ha1 hk hL hT u g hu hg
  intro τ hτ n
  apply hasDerivAt_expandingMild_coefficient a b (k + 2) L T ha (by linarith) hL
    (fun τ => u (projIcc 0 T hT τ)) g f hgcont
  · intro σ hσ
    rw [projIcc_of_mem hT hσ]
    exact hsol ⟨σ, hσ⟩
  · exact hτ

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingSpacetimeObservation
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Physical space-time realization of a moving Fourier path -/

open Set

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

attribute [local irreducible] expandingTorusFunction

theorem expandingSpacetimePath_norm_le (a k L T M : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L)
    (u : C(Icc (0 : ℝ) T, FourierL2)) (hu : ∀ t, ‖u t‖ ≤ M)
    (p : Icc (0 : ℝ) T × E) :
    ‖expandingSpacetimePath a k L T ha ha1 hk hL u p‖ ≤ expandingEmbeddingBound a k * M := by
  exact ((expandingTorusFunction a k (expandingRadius L p.1) (u p.1)).norm_coe_le_norm _).trans
    ((expandingTorusFunction_norm_le a k _ ha ha1 hk
      (hL.trans (expandingRadius_ge L p.1 hL p.1.2.1)) _).trans
      (mul_le_mul_of_nonneg_left (hu p.1) (by dsimp [expandingEmbeddingBound] <;> positivity)))

theorem expandingSpacetimePath_space_bound (a k L T M : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L)
    (u : C(Icc (0 : ℝ) T, FourierL2)) (hu : ∀ t, ‖u t‖ ≤ M)
    (t : Icc (0 : ℝ) T) (x y : E) :
    ‖expandingSpacetimePath a (k + 2) L T ha ha1 (by linarith) hL u (t, x) -
      expandingSpacetimePath a (k + 2) L T ha ha1 (by linarith) hL u (t, y)‖ ≤
      expandingJetBound a k * M * ‖x - y‖ := by
  apply (expandingPhysical_space_bound a k (expandingRadius L t) ha ha1 hk
    (hL.trans (expandingRadius_ge L t hL t.2.1)) (u t) x y).trans
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hu t) (by
      dsimp [expandingJetBound, expandingEmbeddingBound] <;> positivity)) (norm_nonneg _)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SpacetimeBallObservation
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Continuous compact-ball observations of a local space-time limit -/

open Set Filter Topology

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem continuous_spacetimeBallPath (T R : ℝ) : Continuous (spacetimeBallPath T R) := by
  exact ContinuousMap.continuous_curry.comp (ContinuousMap.continuous_precomp
    (⟨fun p => (p.1, (p.2 : E)),
      continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)⟩ :
      C(Icc (0 : ℝ) T × Metric.closedBall (0 : E) R, Icc (0 : ℝ) T × E)))

theorem spacetimeBallPath_norm_le (T R B : ℝ) (hB : 0 ≤ B)
    (v : C(Icc (0 : ℝ) T × E, ℂ)) (hv : ∀ t y, ‖v (t, y)‖ ≤ B)
    (t : Icc (0 : ℝ) T) : ‖spacetimeBallPath T R v t‖ ≤ B :=
  (ContinuousMap.norm_le _ hB).mpr (fun y => hv t y)

theorem spacetimeBallPath_expanding (a k L T R : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L)
    (u : C(Icc (0 : ℝ) T, FourierL2)) (t : Icc (0 : ℝ) T) :
    spacetimeBallPath T R (expandingSpacetimePath a k L T ha ha1 hk hL u) t =
      expandingPhysicalBall a k (expandingRadius L t) R ha ha1 hk
        (hL.trans (expandingRadius_ge L t hL t.2.1)) (u t) := by
  ext y
  simp only [spacetimeBallPath_apply, expandingSpacetimePath_apply, expandingPhysicalBall_apply]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SpacetimeObservationIntegral
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Passage to the limit in the compact-observation energy integral -/

open Set MeasureTheory Filter Topology

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem tendsto_spacetime_observation_integral (T R B c C : ℝ)
    (hT : 0 ≤ T) (hB : 0 ≤ B) (hc : 0 ≤ c) (hC : 0 ≤ C)
    (u : ℕ → C(Icc (0 : ℝ) T × E, ℂ)) (v : C(Icc (0 : ℝ) T × E, ℂ))
    (hu : ∀ n t y, ‖u n (t, y)‖ ≤ B) (hv : Tendsto u atTop (𝓝 v)) :
    Tendsto (fun n => ∫ s in (0 : ℝ)..T, Real.exp (-c * (T - s)) *
      (C * ‖spacetimeBallPath T R (u n) (projIcc 0 T hT s)‖ ^ 2)) atTop
      (𝓝 (∫ s in (0 : ℝ)..T, Real.exp (-c * (T - s)) *
        (C * ‖spacetimeBallPath T R v (projIcc 0 T hT s)‖ ^ 2))) := by
  let p := projIcc 0 T hT
  have hpath := (continuous_spacetimeBallPath T R).continuousAt.tendsto.comp hv
  have hs (s : ℝ) : Tendsto (fun n => spacetimeBallPath T R (u n) (p s)) atTop
      (𝓝 (spacetimeBallPath T R v (p s))) :=
    (continuous_eval_const (p s)).continuousAt.tendsto.comp hpath
  have h := tendsto_integral_of_dominated_convergence (μ := volume.restrict (Icc 0 T))
    (fun _ => C * B ^ 2)
    (fun n => (show Continuous (fun s => Real.exp (-c * (T - s)) *
      (C * ‖spacetimeBallPath T R (u n) (p s)‖ ^ 2)) by
        exact (by fun_prop : Continuous (fun s : ℝ => Real.exp (-c * (T - s)))).mul
          (continuous_const.mul (((spacetimeBallPath T R (u n)).continuous.comp
            continuous_projIcc).norm.pow 2))).aestronglyMeasurable)
    (integrableOn_const isCompact_Icc.measure_ne_top)
    (fun n => by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      have hb := spacetimeBallPath_norm_le T R B hB (u n) (hu n) (p s)
      have he : Real.exp (-c * (T - s)) ≤ 1 := Real.exp_le_one_iff.mpr
        (by nlinarith [mul_nonneg hc (sub_nonneg.mpr hs.2)])
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      calc
        _ ≤ 1 * (C * ‖spacetimeBallPath T R (u n) (p s)‖ ^ 2) :=
          mul_le_mul_of_nonneg_right he (by positivity)
        _ ≤ C * B ^ 2 := by simpa only [one_mul] using
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hb 2) hC)
    (ae_of_all _ (fun s => tendsto_const_nhds.mul (tendsto_const_nhds.mul ((hs s).norm.pow 2))))
  simpa only [intervalIntegral.integral_of_le hT, ← integral_Icc_eq_integral_Ioc, p] using h

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingEscapedEnergy
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The full initial energy survives passage to a local physical limit -/

open Set Filter Topology

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

attribute [local irreducible] expandingProfileTrajectory expandingSpacetimePath

theorem expandingProfile_escaped_energy (a b k T Q M c C R : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hT : 0 ≤ T)
    (hQ : 0 ≤ Q) (hM : 0 ≤ M) (hc : 0 ≤ c) (hC : 0 ≤ C) (m : ℕ)
    (L : ℕ → ℝ) (hL : ∀ n, 1 ≤ L n)
    (q : ℕ → C(Icc (0 : ℝ) T, FourierL2)) (hq : ∀ n s, ‖q n s‖ ≤ Q)
    (f : ℕ → FourierL2) (hf : ∀ n, ‖f n‖ ≤ M)
    (henergy : ∀ n (s : Icc (0 : ℝ) T) (w : FourierL2),
      let l := expandingRadiusCurve (L n) T (hL n) s;
      -a * ‖expandingLowEnergy a k l.1 l.2 w‖ ^ 2 +
        (6 - 2 * a - k) * ‖expandingHighEnergy a k l.1 l.2 w‖ ^ 2 +
        2 * inner ℝ w (expandingLinearizedPotential a k l.1 ha ha1 hk l.2 m (q n s) w) ≤
      -c * ‖w‖ ^ 2 + C * ‖expandingPhysicalBall a k l.1 R ha ha1 hk l.2 w‖ ^ 2)
    (v : C(Icc (0 : ℝ) T × E, ℂ))
    (hv : Tendsto (fun n => expandingSpacetimePath a k (L n) T ha ha1 hk (hL n)
      (expandingProfileTrajectory a b k (L n) T ha ha1 hk (hL n) hT m Q hQ (q n) (hq n) (f n)))
      atTop (𝓝 v)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      ‖expandingProfileTrajectory a b k (L n) T ha ha1 hk (hL n) hT m Q hQ (q n) (hq n)
        (f n) ⟨T, hT, le_rfl⟩‖ ^ 2 ≤ Real.exp (-c * T) * M ^ 2 +
        (∫ s in (0 : ℝ)..T, Real.exp (-c * (T - s)) *
          (C * ‖spacetimeBallPath T R v (projIcc 0 T hT s)‖ ^ 2)) + ε := by
  let S := fun n => expandingProfileTrajectory a b k (L n) T ha ha1 hk (hL n) hT
    m Q hQ (q n) (hq n) (f n)
  let F := fun n => expandingSpacetimePath a k (L n) T ha ha1 hk (hL n) (S n)
  obtain ⟨K, hK, hKb⟩ := exists_expandingProfileTrajectory_bound a b k ha ha1 hk m Q hQ
  let A := (K + 1) * Real.exp ((K + 1) * T) * M
  let B := expandingEmbeddingBound a k * A
  have hA : 0 ≤ A := by dsimp [A] <;> positivity
  have hB : 0 ≤ B := by dsimp [B, expandingEmbeddingBound] <;> positivity
  have hSb (n : ℕ) (s : Icc (0 : ℝ) T) : ‖S n s‖ ≤ A :=
    ((ContinuousMap.norm_coe_le_norm (S n) s).trans
      (hKb (L n) T (hL n) hT (q n) (hq n) (f n))).trans
      (mul_le_mul_of_nonneg_left (hf n) (by positivity))
  have hI := tendsto_spacetime_observation_integral T R B c C hT hB hc hC F v
    (fun n s y => expandingSpacetimePath_norm_le a k (L n) T A ha ha1 hk (hL n) (S n)
      (hSb n) (s, y)) hv
  intro ε hε
  have hnear := (tendsto_order.mp hI).2 _ (lt_add_of_pos_right _ hε)
  filter_upwards [hnear] with n hn
  have he := expandingProfileTrajectory_observation_estimate a b k (L n) T ha ha1 hk
    (hL n) hT m Q hQ (q n) (hq n) c C R (henergy n) (f n) ⟨T, hT, le_rfl⟩
  have hi : (∫ s in (0 : ℝ)..T, Real.exp (-c * (T - s)) *
      (C * ‖spacetimeBallPath T R (F n) (projIcc 0 T hT s)‖ ^ 2)) =
      (∫ s in (0 : ℝ)..T, let p := projIcc 0 T hT s;
        Real.exp (-c * (T - s)) * (C * ‖expandingPhysicalBall a k
          (expandingRadius (L n) p) R ha ha1 hk
          ((hL n).trans (expandingRadius_ge (L n) p (hL n) p.2.1)) (S n p)‖ ^ 2)) := by
    simp only [F, spacetimeBallPath_expanding]
  rw [hi] at hn
  change ‖S n ⟨T, hT, le_rfl⟩‖ ^ 2 ≤ Real.exp (-c * T) * ‖f n‖ ^ 2 +
    (∫ s in (0 : ℝ)..T, let p := projIcc 0 T hT s;
      Real.exp (-c * (T - s)) * (C * ‖expandingPhysicalBall a k
        (expandingRadius (L n) p) R ha ha1 hk
        ((hL n).trans (expandingRadius_ge (L n) p (hL n) p.2.1)) (S n p)‖ ^ 2)) at he
  calc
    _ ≤ Real.exp (-c * T) * ‖f n‖ ^ 2 + _ := he
    _ ≤ Real.exp (-c * T) * M ^ 2 + _ := by
      gcongr
      exact hf n
    _ ≤ _ := by linarith

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SchwartzPairingLimit
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Passing bounded physical convergence through a Schwartz test -/

open MeasureTheory Filter Topology
open scoped SchwartzMap

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem tendsto_schwartzPairing_of_bounded_pointwise (ψ : 𝓢(E, ℂ))
    (f : ℕ → C(E, ℂ)) (v : C(E, ℂ)) (B : ℝ)
    (hb : ∀ n y, ‖f n y‖ ≤ B) (hv : ∀ y, Tendsto (fun n => f n y) atTop (𝓝 (v y))) :
    Tendsto (fun n => ∫ y : E, ψ y * f n y) atTop (𝓝 (∫ y : E, ψ y * v y)) := by
  apply tendsto_integral_of_dominated_convergence (fun y => ‖ψ y‖ * B)
  · intro n
    exact (ψ.continuous.mul (f n).continuous).aestronglyMeasurable
  · exact ψ.integrable.norm.mul_const B
  · intro n
    exact ae_of_all _ (fun y => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hb n y) (norm_nonneg _))
  · exact ae_of_all _ (fun y => tendsto_const_nhds.mul (hv y))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousPhysicalDuality
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Exact Fourier normalization for physical Schwartz tests -/

open MeasureTheory
open scoped SchwartzMap RealInnerProductSpace

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem integral_inverseRadianFourier_test (f : E → ℂ) (hf : Integrable f)
    (ψ : 𝓢(E, ℂ)) :
    (∫ y : E, ψ y * inverseRadianFourier f y) =
      (((2 * Real.pi) ^ (12 : ℕ))⁻¹ : ℂ) *
        ∫ ξ : E, f ξ * radianFourierKernel ψ (-ξ) := by
  let c : ℂ := (((2 * Real.pi) ^ (12 : ℕ))⁻¹ : ℝ)
  let G := fun (y ξ : E) => ψ y * (Complex.exp ((⟪ξ, y⟫ : ℝ) * Complex.I) * f ξ)
  have hG : Integrable (Function.uncurry G) (volume.prod volume) := by
    apply (ψ.integrable.norm.mul_prod hf.norm).mono'
    · have hp : Continuous (fun p : E × E => Complex.exp ((⟪p.2, p.1⟫ : ℝ) * Complex.I)) := by
        fun_prop
      exact ψ.continuous.aestronglyMeasurable.comp_fst.mul
        (hp.aestronglyMeasurable.mul hf.aestronglyMeasurable.comp_snd)
    · filter_upwards [] with p
      simp only [Function.uncurry, G, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, le_refl]
  have he (y : E) : ψ y * inverseRadianFourier f y = c * ∫ ξ : E, G y ξ := by
    unfold inverseRadianFourier radianFourierIntegral
    simp only [inner_neg_right, neg_neg]
    change ψ y * (c * ∫ ξ : E, Complex.exp ((⟪ξ, y⟫ : ℝ) * Complex.I) * f ξ) =
      c * ∫ ξ : E, ψ y * (Complex.exp ((⟪ξ, y⟫ : ℝ) * Complex.I) * f ξ)
    rw [integral_const_mul]
    ring
  have ht (ξ : E) : (∫ y : E, G y ξ) = f ξ * radianFourierKernel ψ (-ξ) := by
    rw [radianFourierKernel_apply, radianFourierIntegral, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with y
    simp only [G, inner_neg_right, neg_neg]
    rw [real_inner_comm ξ y]
    ring
  calc
    _ = ∫ y : E, c * ∫ ξ : E, G y ξ := integral_congr_ae (ae_of_all _ he)
    _ = c * ∫ y : E, ∫ ξ : E, G y ξ := integral_const_mul _ _
    _ = c * ∫ ξ : E, ∫ y : E, G y ξ := congrArg (c * ·) (integral_integral_swap hG)
    _ = c * ∫ ξ : E, f ξ * radianFourierKernel ψ (-ξ) := by simp only [ht]
    _ = _ := by simp only [c, Complex.ofReal_inv, Complex.ofReal_pow,
      Complex.ofReal_mul, Complex.ofReal_ofNat]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_PhysicalFourierTest
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # A physical Schwartz test for every Fourier Schwartz test -/

open MeasureTheory
open scoped SchwartzMap

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

@[simp] theorem physicalFourierTest_kernel (φ : 𝓢(E, ℂ)) (ξ : E) :
    radianFourierKernel (physicalFourierTest φ) (-ξ) = φ ξ := by
  rw [physicalFourierTest, radianFourierKernel_inverseKernel]
  change φ (- -ξ) = φ ξ
  rw [neg_neg]

theorem homogeneousFourierPairing_physical (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (φ : 𝓢(E, ℂ)) (v : HomogeneousY a k) :
    (∫ y : E, physicalFourierTest φ y * homogeneousPhysicalCLM a k ha ha1 hk v y) =
      (((2 * Real.pi) ^ (12 : ℕ))⁻¹ : ℂ) * homogeneousFourierPairing a k ha ha1 hk φ v := by
  change (∫ y : E, physicalFourierTest φ y * inverseRadianFourier v y) = _
  rw [integral_inverseRadianFourier_test v
    (integrable_and_integral_norm_of_memLp_homogeneous a k ha ha1 hk (Lp.memLp v)).1]
  simp only [physicalFourierTest_kernel, homogeneousFourierPairing_apply]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingFourierTestLimit
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Physical local limits determine all expanding Fourier test limits -/

open MeasureTheory Filter Topology
open scoped SchwartzMap

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem expandingFourierTest_physical (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L)
    (φ : 𝓢(E, ℂ)) (f : FourierL2) :
    expandingFourierTest a k L ha ha1 hk hL φ f =
      ∫ y : E, physicalFourierTest φ y * expandingPhysicalContinuous a k L ha ha1 hk hL f y := by
  have h := hasSum_periodicSchwartzPairing L (physicalFourierTest φ)
    (expandingFourierCoefficient a k L f)
    (summable_norm_expandingFourierCoefficient a k L ha ha1 hk hL f)
  change (∑' n, expandingFourierCoefficient a k L f n * φ (L⁻¹ • (n : E))) =
    ∫ y : E, physicalFourierTest φ y *
      spatialFourierSeries (expandingFourierCoefficient a k L f) (L⁻¹ • y)
  simpa only [physicalFourierTest_kernel] using h.tsum_eq

theorem expandingFourierTest_tendsto_of_physical (a k M : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (L : ℕ → ℝ) (hL : ∀ n, 1 ≤ L n)
    (f : ℕ → FourierL2) (hf : ∀ n, ‖f n‖ ≤ M) (v : HomogeneousY a k)
    (hp : ∀ y : E, Tendsto (fun n => expandingPhysicalContinuous a k (L n)
      ha ha1 hk (hL n) (f n) y) atTop (𝓝 (homogeneousPhysicalCLM a k ha ha1 hk v y)))
    (φ : 𝓢(E, ℂ)) :
    Tendsto (fun n => expandingFourierTest a k (L n) ha ha1 hk (hL n) φ (f n)) atTop
      (𝓝 ((((2 * Real.pi) ^ (12 : ℕ))⁻¹ : ℂ) * homogeneousFourierPairing a k ha ha1 hk φ v)) := by
  have h := tendsto_schwartzPairing_of_bounded_pointwise (physicalFourierTest φ)
    (fun n => expandingPhysicalContinuous a k (L n) ha ha1 hk (hL n) (f n))
    (homogeneousPhysicalCLM a k ha ha1 hk v).toContinuousMap
    (expandingEmbeddingBound a k * M)
    (fun n y => (expandingPhysicalContinuous_norm_le a k (L n) ha ha1 hk (hL n) (f n) y).trans
      (mul_le_mul_of_nonneg_left (hf n) (by unfold expandingEmbeddingBound; positivity))) hp
  have he : (∫ y : E, physicalFourierTest φ y *
      (homogeneousPhysicalCLM a k ha ha1 hk v).toContinuousMap y) =
      (((2 * Real.pi) ^ (12 : ℕ))⁻¹ : ℂ) * homogeneousFourierPairing a k ha ha1 hk φ v :=
    homogeneousFourierPairing_physical a k ha ha1 hk φ v
  rw [he] at h
  simpa only [← expandingFourierTest_physical] using h

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingNonprincipalEnergy
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The actual nonprincipal quadratic form and its uniform bounds -/

open MeasureTheory

namespace DefocusingNLS

noncomputable local instance nonprincipalEnergyMeasure_rf0e87a_1 : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance nonprincipalEnergyProbability_rf0e87a_1 : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
theorem exists_expandingLinearized_norm_bound (a k Q : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hQ : 0 ≤ Q) (m : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (L : ℝ) (hL : 1 ≤ L) (q : FourierL2), ‖q‖ ≤ Q →
      ‖expandingLinearizedPotential a k L ha ha1 hk hL m q‖ ≤ D := by
  obtain ⟨D, hD, hb⟩ := exists_expandingOddPower_two_jet_bound a k ha ha1 hk m Q hQ
  refine ⟨D, hD, fun L hL q hq => ?_⟩
  have he := hb L hL q hq 1 (by norm_num)
  simpa only [norm_iteratedFDeriv_one, expandingLinearizedPotential, norm_smul,
    norm_neg, Complex.norm_I, one_mul] using he

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingProfileTimeEquicontinuity
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Uniform time equicontinuity of actual torus propagators on physical balls -/

open Set

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem exists_expandingProfile_time_bound (a b k Q M T R : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hQ : 0 ≤ Q) (hM : 0 ≤ M)
    (hT : 0 ≤ T) (hR : 0 ≤ R) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℝ) (hL : 1 ≤ L)
      (q : C(Icc (0 : ℝ) T, FourierL2)) (hq : ∀ t, ‖q t‖ ≤ Q)
      (f : FourierL2), ‖f‖ ≤ M → ∀ (s t : Icc (0 : ℝ) T) (y : E), ‖y‖ ≤ R →
      let S := expandingProfileTrajectory a b (k + 2) L T ha ha1 (by linarith) hL hT m Q hQ q hq f;
      ‖expandingTorusFunction a (k + 2) (expandingRadius L t) (S t)
          (euclideanToTorus ((expandingRadius L t)⁻¹ • y)) -
        expandingTorusFunction a (k + 2) (expandingRadius L s) (S s)
          (euclideanToTorus ((expandingRadius L s)⁻¹ • y))‖ ≤ C * |(t : ℝ) - s| := by
  obtain ⟨K, hK, hKb⟩ := exists_expandingProfileTrajectory_bound a b (k + 2) ha ha1 (by linarith) m Q hQ
  obtain ⟨D, hD, hDb⟩ := exists_expandingLinearized_norm_bound a (k + 2) Q ha ha1 (by linarith) hQ m
  let A := (K + 1) * Real.exp ((K + 1) * T) * M
  have hA : 0 ≤ A := by dsimp [A] <;> positivity
  let C := (|a| + |b| + 1 + R / 2) * expandingJetBound a k * A + expandingEmbeddingBound a (k + 2) * (D * A)
  have hC : 0 ≤ C := by dsimp [C, expandingJetBound, expandingEmbeddingBound] <;> positivity
  refine ⟨C, hC, ?_⟩
  intro L hL q hq f hf s t y hy S
  let l := expandingRadiusCurve L T hL
  let g := expandingReactionHistory T hT (expandingProfileReaction a (k + 2) T ha ha1 (by linarith) m l q 0) S
  have hgcont : Continuous g := continuous_expandingReactionHistory T hT _ S
  have hSb (s : Icc (0 : ℝ) T) : ‖S s‖ ≤ A :=
    ((ContinuousMap.norm_coe_le_norm S s).trans (hKb L T hL hT q hq f)).trans
      (mul_le_mul_of_nonneg_left hf (by positivity))
  have hgb (τ : ℝ) (_hτ : τ ∈ Icc 0 T) : ‖g τ‖ ≤ D * A := by
    let v := projIcc 0 T hT τ
    have he : g τ = expandingLinearizedPotential a (k + 2) (l v).1 ha ha1 (by linarith) (l v).2 m (q v) (S v) := by
      change (-Complex.I) • _ + (0 : FourierL2) = _
      exact add_zero _
    rw [he]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      ((mul_le_mul_of_nonneg_right (hDb (l v).1 (l v).2 (q v) (hq v)) (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (hSb v) hD))
  have hb := expandingMild_physical_time_bound a b k L T A (D * A) ha ha1 hk hL hT S g f hgcont.continuousOn
    (fun v => expandingProfileTrajectory_eq a b (k + 2) L T ha ha1 (by linarith) hL hT m Q hQ q hq f v)
    hSb hgb y s t
  apply hb.trans
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  dsimp only [C]
  gcongr
  dsimp [expandingJetBound, expandingEmbeddingBound]
  positivity

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_LocalUniformSubsequence
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Subsequence extraction for locally equicontinuous complex functions -/

open Set Filter Topology

namespace DefocusingNLS

theorem exists_localUniform_subsequence {X : Type*} [TopologicalSpace X]
    [WeaklyLocallyCompactSpace X] [SigmaCompactSpace X]
    (F : ℕ → C(X, ℂ)) (heq : Equicontinuous (fun n => (F n : X → ℂ)))
    (hb : ∀ x : X, ∃ M : ℝ, ∀ n, ‖F n x‖ ≤ M) :
    ∃ v : C(X, ℂ), ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (F ∘ φ) atTop (𝓝 v) := by
  let : T2Space (UniformOnFun X ℂ {K | IsCompact K}) :=
    UniformOnFun.t2Space_of_covering (eq_univ_iff_forall.mpr (fun x =>
      mem_sUnion_of_mem (mem_singleton x) isCompact_singleton))
  have hemb : IsClosedEmbedding (ContinuousMap.toUniformOnFunIsCompact :
      C(X, ℂ) → UniformOnFun X ℂ {K | IsCompact K}) :=
    ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isClosedEmbedding
  have hc : IsCompact (closure (range F)) := by
    apply ArzelaAscoli.isCompact_closure_of_isClosedEmbedding
      (F := fun f : C(X, ℂ) => (f : X → ℂ)) (fun K hK => hK) hemb
    · intro K _
      apply Equicontinuous.equicontinuousOn
      intro x U hU
      filter_upwards [heq x U hU] with y hy
      rintro ⟨f, n, rfl⟩
      exact hy n
    · intro K _ x _
      obtain ⟨M, hM⟩ := hb x
      refine ⟨Metric.closedBall (0 : ℂ) M, isCompact_closedBall _ _, ?_⟩
      rintro f ⟨n, rfl⟩
      simpa only [Metric.mem_closedBall, dist_zero_right] using hM n
  obtain ⟨v, _, φ, hφ, hv⟩ := hc.tendsto_subseq
    (fun n => subset_closure (mem_range_self n))
  exact ⟨v, φ, hφ, hv⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingProfileCompactness
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Local space-time compactness of the actual expanding-torus flow -/

open Set Filter Topology

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

attribute [local irreducible] expandingProfileTrajectory expandingTorusFunction expandingSpacetimePath

theorem exists_expandingProfile_localUniform_limit (a b k Q M T : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hQ : 0 ≤ Q) (hM : 0 ≤ M)
    (hT : 0 ≤ T) (m : ℕ) (L : ℕ → ℝ) (hL : ∀ n, 1 ≤ L n)
    (q : ℕ → C(Icc (0 : ℝ) T, FourierL2)) (hq : ∀ n t, ‖q n t‖ ≤ Q)
    (f : ℕ → FourierL2) (hf : ∀ n, ‖f n‖ ≤ M) :
    ∃ v : C(Icc (0 : ℝ) T × E, ℂ), ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => expandingProfilePhysicalPath a b (k + 2) (L (φ n)) T
        ha ha1 (by linarith) (hL (φ n)) hT m Q hQ (q (φ n)) (hq (φ n)) (f (φ n)))
        atTop (𝓝 v) := by
  let F := fun n => expandingProfilePhysicalPath a b (k + 2) (L n) T
    ha ha1 (by linarith) (hL n) hT m Q hQ (q n) (hq n) (f n)
  let U := fun n => expandingProfileTrajectory a b (k + 2) (L n) T
    ha ha1 (by linarith) (hL n) hT m Q hQ (q n) (hq n) (f n)
  obtain ⟨K, hK, hKb⟩ := exists_expandingProfileTrajectory_bound a b (k + 2)
    ha ha1 (by linarith) m Q hQ
  let A := (K + 1) * Real.exp ((K + 1) * T) * M
  have hA : 0 ≤ A := by dsimp [A] <;> positivity
  have hU (n : ℕ) (t : Icc (0 : ℝ) T) : ‖U n t‖ ≤ A := by
    apply (ContinuousMap.norm_coe_le_norm (U n) t).trans
    exact (hKb (L n) T (hL n) hT (q n) (hq n) (f n)).trans
      (mul_le_mul_of_nonneg_left (hf n) (by positivity))
  have hspace (n : ℕ) (t : Icc (0 : ℝ) T) (x y : E) :
      ‖F n (t, x) - F n (t, y)‖ ≤ expandingJetBound a k * A * ‖x - y‖ :=
    expandingSpacetimePath_space_bound a k (L n) T A ha ha1 hk (hL n) (U n) (hU n) t x y
  have hJA : 0 ≤ expandingJetBound a k * A :=
    mul_nonneg (by dsimp [expandingJetBound, expandingEmbeddingBound] <;> positivity) hA
  have heq : Equicontinuous (fun n => (F n : Icc (0 : ℝ) T × E → ℂ)) := by
    intro p
    obtain ⟨C, hC, hCb⟩ := exists_expandingProfile_time_bound a b k Q M T ‖p.2‖
      ha ha1 hk hQ hM hT (norm_nonneg _) m
    apply Metric.equicontinuousAt_of_continuity_modulus
      (fun z => (C + expandingJetBound a k * A) * dist p z)
      (by
        have hc : Continuous (fun z : Icc (0 : ℝ) T × E =>
            (C + expandingJetBound a k * A) * dist p z) :=
          continuous_const.mul (continuous_const.dist continuous_id)
        simpa only [dist_self, mul_zero] using hc.tendsto p)
    filter_upwards [] with z n
    rw [dist_eq_norm]
    have ht : ‖F n p - F n (z.1, p.2)‖ ≤ C * |(p.1 : ℝ) - z.1| := by
      simpa only [F, expandingProfilePhysicalPath, expandingSpacetimePath_apply] using
        hCb (L n) (hL n) (q n) (hq n) (f n) (hf n) z.1 p.1 p.2 le_rfl
    have hd₁ : |(p.1 : ℝ) - z.1| ≤ dist p z :=
      le_max_left _ _
    have hd₂ : ‖p.2 - z.2‖ ≤ dist p z := by
      change dist p.2 z.2 ≤ max (dist p.1 z.1) (dist p.2 z.2)
      exact le_max_right _ _
    calc
      _ ≤ ‖F n p - F n (z.1, p.2)‖ + ‖F n (z.1, p.2) - F n z‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ C * |(p.1 : ℝ) - z.1| + expandingJetBound a k * A * ‖p.2 - z.2‖ :=
        add_le_add ht (hspace n z.1 p.2 z.2)
      _ ≤ C * dist p z + expandingJetBound a k * A * dist p z :=
        add_le_add (mul_le_mul_of_nonneg_left hd₁ hC)
          (mul_le_mul_of_nonneg_left hd₂ hJA)
      _ = _ := (add_mul _ _ _).symm
  apply exists_localUniform_subsequence F heq
  intro p
  exact ⟨expandingEmbeddingBound a (k + 2) * A, fun n =>
    expandingSpacetimePath_norm_le a (k + 2) (L n) T A ha ha1 (by linarith)
      (hL n) (U n) (hU n) p⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingLinearizedPhysicalLimit
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The actual linearized reaction passes to the physical limit -/

open Filter Topology

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem expandingLinearizedPotential_physical (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L)
    (m : ℕ) (q v : FourierL2) (y : E) :
    expandingPhysicalContinuous a k L ha ha1 hk hL
      (expandingLinearizedPotential a k L ha ha1 hk hL m q v) y =
      -Complex.I * oddPowerDerivative m
        (expandingPhysicalContinuous a k L ha ha1 hk hL q y)
        (expandingPhysicalContinuous a k L ha ha1 hk hL v y) := by
  simp only [expandingPhysicalContinuous_apply, expandingLinearizedPotential,
    smul_apply]
  rw [expandingTorusFunction_eq_evaluation a k L ha ha1 hk hL, map_smul]
  simp only [← expandingTorusFunction_eq_evaluation a k L ha ha1 hk hL,
    smul_eq_mul, expandingOddPower_fderiv_pointwise]

theorem tendsto_expandingLinearizedPotential_physical (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (m : ℕ)
    (L : ℕ → ℝ) (hL : ∀ n, 1 ≤ L n) (q v : ℕ → FourierL2)
    (Q V : HomogeneousY a k) (y : E)
    (hq : Tendsto (fun n => expandingPhysicalContinuous a k (L n) ha ha1 hk (hL n) (q n) y)
      atTop (𝓝 (homogeneousPhysicalCLM a k ha ha1 hk Q y)))
    (hv : Tendsto (fun n => expandingPhysicalContinuous a k (L n) ha ha1 hk (hL n) (v n) y)
      atTop (𝓝 (homogeneousPhysicalCLM a k ha ha1 hk V y))) :
    Tendsto (fun n => expandingPhysicalContinuous a k (L n) ha ha1 hk (hL n)
      (expandingLinearizedPotential a k (L n) ha ha1 hk (hL n) m (q n) (v n)) y)
      atTop (𝓝 (homogeneousPhysicalCLM a k ha ha1 hk
        (homogeneousLinearizedPotential a k ha ha1 hk m Q V) y)) := by
  have hc : Continuous (fun p : ℂ × ℂ => -Complex.I * oddPowerDerivative m p.1 p.2) := by
    simp only [oddPowerDerivative, add_apply,
      smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearEquiv.coe_coe, starL'_apply, smul_eq_mul]
    fun_prop
  have h := hc.continuousAt.tendsto.comp (hq.prodMk_nhds hv)
  simpa only [Function.comp_def, expandingLinearizedPotential_physical,
    homogeneousLinearizedPotential_physical] using h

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

theorem homogeneousY_exists_of_physical_limit (a k M : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (u : ℕ → HomogeneousY a k) (w : E → ℂ)
    (hu : ∀ n, ‖u n‖ ≤ M)
    (hp : ∀ y : E, Tendsto (fun n => homogeneousPhysicalCLM a k ha ha1 hk (u n) y)
      atTop (𝓝 (w y))) :
    ∃ v : HomogeneousY a k, ‖v‖ ≤ M ∧
      (∀ y, homogeneousPhysicalCLM a k ha ha1 hk v y = w y) ∧
      ∀ ℓ : HomogeneousY a k →L[ℝ] ℂ,
        Tendsto (fun n => ℓ (u n)) atTop (𝓝 (ℓ v)) := by
  obtain ⟨v, hv, φ, hφ, hw⟩ := homogeneousY_weak_subsequence a k M ha1 hk u hu
  have he (y : E) : homogeneousPhysicalCLM a k ha ha1 hk v y = w y :=
    tendsto_nhds_unique
      (hw ((homogeneousPointEvaluation a k ha ha1 hk y).restrictScalars ℝ))
      ((hp y).comp hφ.tendsto_atTop)
  refine ⟨v, hv, he, ?_⟩
  intro ℓ
  apply homogeneousY_weak_of_physical_limit a k M ha ha1 hk u v hu (ℓ := ℓ)
  intro y
  rw [he y]
  exact hp y

theorem continuous_functional_of_physical {X : Type*} [TopologicalSpace X]
    [SequentialSpace X] (a k M : ℝ) (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (u : X → HomogeneousY a k) (hu : ∀ x, ‖u x‖ ≤ M)
    (hp : ∀ y : E, Continuous (fun x => homogeneousPhysicalCLM a k ha ha1 hk (u x) y))
    (ℓ : HomogeneousY a k →L[ℝ] ℂ) : Continuous (fun x => ℓ (u x)) := by
  apply continuous_iff_seqContinuous.mpr
  intro x v hv
  apply homogeneousY_weak_of_physical_limit a k M ha ha1 hk (u ∘ x) (u v)
    (fun n => hu (x n)) (ℓ := ℓ)
  intro y
  exact ((hp y).tendsto v).comp hv

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousPhysicalMeasurable
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.homogeneousComplexEmbed_apply _root_.OAI.DefocusingNLS.homogeneousComplexImag_apply _root_.OAI.DefocusingNLS.homogeneousComplexImag_embed _root_.OAI.DefocusingNLS.homogeneousComplexReal_apply _root_.OAI.DefocusingNLS.homogeneousComplexReal_embed _root_.OAI.DefocusingNLS.homogeneousComplexificationReal_apply _root_.OAI.DefocusingNLS.homogeneousComplexification_apply _root_.OAI.DefocusingNLS.homogeneousDuhamel_zero _root_.OAI.DefocusingNLS.homogeneousForcedTrajectory_zero _root_.OAI.DefocusingNLS.homogeneousFourierPairing_apply _root_.OAI.DefocusingNLS.homogeneousLinearizedHistory_zero _root_.OAI.DefocusingNLS.homogeneousLinearizedPropagator_apply _root_.OAI.DefocusingNLS.homogeneousLinearizedStep_zero _root_.OAI.DefocusingNLS.homogeneousLocalObservation_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.homogeneousPhysicalL2Product_apply _root_.OAI.DefocusingNLS.homogeneousTopCommutator_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Physical point observations detect strong measurability in Y -/

open MeasureTheory TopologicalSpace
open scoped ENNReal

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem stronglyMeasurable_of_homogeneousPhysical {X : Type*} [MeasurableSpace X]
    (a k : ℝ) (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (u : X → HomogeneousY a k)
    (hu : ∀ y : E, Measurable (fun x => homogeneousPhysicalCLM a k ha ha1 hk (u x) y)) :
    StronglyMeasurable u := by
  let := homogeneousFourierMeasure_locallyFinite a k ha1 hk
  let : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  let : MeasureTheory.IsSeparable (homogeneousFourierMeasure a k) := inferInstance
  let : SecondCountableTopology (HomogeneousY a k) := inferInstance
  let : MeasurableSpace (HomogeneousY a k) := borel (HomogeneousY a k)
  let : BorelSpace (HomogeneousY a k) := ⟨rfl⟩
  let J : HomogeneousY a k → ℕ → ℂ := fun f n =>
    homogeneousPhysicalCLM a k ha ha1 hk f (denseSeq E n)
  have hJ : Continuous J := continuous_pi (fun n =>
    (homogeneousPointEvaluation a k ha ha1 hk (denseSeq E n)).continuous)
  have hi : Function.Injective J := by
    intro f g h
    apply homogeneousPhysicalCLM_injective a k ha ha1 hk
    apply DFunLike.coe_injective
    apply (denseRange_denseSeq E).equalizer
      (homogeneousPhysicalCLM a k ha ha1 hk f).continuous
      (homogeneousPhysicalCLM a k ha ha1 hk g).continuous
    exact h
  have hm : Measurable u := (hJ.measurableEmbedding hi).measurable_comp_iff.mp
    (Measurable.of_eval (fun n => hu (denseSeq E n)))
  exact hm.stronglyMeasurable

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousPhysicalIntegrable
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Bochner integrability of bounded physical limits on finite time slabs -/

open Set MeasureTheory

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem stronglyMeasurable_homogeneous_clamped (a k T : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hT : 0 ≤ T)
    (u : Icc (0 : ℝ) T → HomogeneousY a k)
    (hp : ∀ y : E, Continuous (fun t => homogeneousPhysicalCLM a k ha ha1 hk (u t) y)) :
    StronglyMeasurable (fun t : ℝ => u (projIcc 0 T hT t)) := by
  apply stronglyMeasurable_of_homogeneousPhysical a k ha ha1 hk
  intro y
  exact ((hp y).comp continuous_projIcc).measurable

theorem integrableOn_homogeneous_clamped (a k T M : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hT : 0 ≤ T)
    (u : Icc (0 : ℝ) T → HomogeneousY a k) (hu : ∀ t, ‖u t‖ ≤ M)
    (hp : ∀ y : E, Continuous (fun t => homogeneousPhysicalCLM a k ha ha1 hk (u t) y)) :
    IntegrableOn (fun t : ℝ => u (projIcc 0 T hT t)) (Icc 0 T) := by
  have hb : IntegrableOn (fun _ : ℝ => M) (Icc 0 T) :=
    continuousOn_const.integrableOn_compact isCompact_Icc
  exact hb.mono' (stronglyMeasurable_homogeneous_clamped a k T ha ha1 hk hT u hp).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun t => hu (projIcc 0 T hT t)))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousMeasurableDuhamel
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The free Duhamel integral for measurable, integrable forcing -/

open MeasureTheory Set

namespace DefocusingNLS

attribute [local irreducible] homogeneousFreeOperator

theorem stronglyMeasurable_homogeneousDuhamelIntegrand (a b k t : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (r : ℝ → HomogeneousY a k) (hr : StronglyMeasurable r) :
    StronglyMeasurable (fun s => homogeneousFreeOperator a b k (t - s) ha ha1 hk (r s)) :=
  (continuous_homogeneousFreeOperator_uncurry a b k ha ha1 hk).comp_stronglyMeasurable
    ((continuous_const.sub continuous_id).stronglyMeasurable.prodMk hr)

theorem integrableOn_homogeneousDuhamelIntegrand (a b k t : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (r : ℝ → HomogeneousY a k) (hr : StronglyMeasurable r)
    (hir : IntegrableOn r (Icc 0 t)) :
    IntegrableOn (fun s => homogeneousFreeOperator a b k (t - s) ha ha1 hk (r s)) (Icc 0 t) := by
  apply hir.norm.mono'
    (stronglyMeasurable_homogeneousDuhamelIntegrand a b k t ha ha1 hk r hr).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  have hts : 0 ≤ t - s := sub_nonneg.mpr hs.2
  have he : Real.exp (-a * (t - s) / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  exact (homogeneousFreeOperator_forward_bound a b k (t - s) ha ha1 hk hts (r s)).trans
    (mul_le_of_le_one_left (norm_nonneg _) he)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousDuhamelDuality
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Schwartz testing commutes with the measurable whole-space Duhamel integral -/

open Set MeasureTheory
open scoped SchwartzMap

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem homogeneousDuhamel_fourier_duality (a b k t : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (ht : 0 ≤ t)
    (φ : 𝓢(E, ℂ)) (r : ℝ → HomogeneousY a k)
    (hr : StronglyMeasurable r) (hir : IntegrableOn r (Icc 0 t)) :
    homogeneousFourierPairing a k ha ha1 hk φ (homogeneousDuhamel a b k ha ha1 hk t r) =
      ∫ s in Icc 0 t, homogeneousFourierPairing a k ha ha1 hk
        (homogeneousFreeDualTest a b (t - s) φ) (r s) := by
  rw [homogeneousDuhamel, intervalIntegral.integral_of_le ht, ← integral_Icc_eq_integral_Ioc]
  rw [← (homogeneousFourierPairing a k ha ha1 hk φ).integral_comp_comm
    (integrableOn_homogeneousDuhamelIntegrand a b k t ha ha1 hk r hr hir)]
  simp only [homogeneousFreeOperator_fourier_duality]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousFourierTestExt
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Schwartz Fourier tests separate the homogeneous space -/

open MeasureTheory
open scoped SchwartzMap ContDiff

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem homogeneousFourierPairing_ext (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (u v : HomogeneousY a k)
    (h : ∀ φ : 𝓢(E, ℂ), homogeneousFourierPairing a k ha ha1 hk φ u =
      homogeneousFourierPairing a k ha ha1 hk φ v) : u = v := by
  let w := u - v
  have hw : ∀ φ : 𝓢(E, ℂ), homogeneousFourierPairing a k ha ha1 hk φ w = 0 := by
    intro φ
    simp only [w, map_sub, h φ, sub_self]
  have hi := (integrable_and_integral_norm_of_memLp_homogeneous a k ha ha1 hk (Lp.memLp w)).1
  have hz : (w : E → ℂ) =ᵐ[volume] 0 := by
    apply ae_eq_zero_of_integral_contDiff_smul_eq_zero hi.locallyIntegrable
    intro g hg hgc
    have hc : HasCompactSupport (Complex.ofRealCLM ∘ g) := hgc.comp_left rfl
    have hs : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
    let ψ : 𝓢(E, ℂ) := hc.toSchwartzMap hs
    change (∫ ξ : E, (g ξ : ℂ) * w ξ) = 0
    calc
      _ = ∫ ξ : E, w ξ * ψ ξ := by
        apply integral_congr_ae
        exact ae_of_all _ fun ξ => mul_comm _ _
      _ = 0 := hw ψ
  have hw0 : w = 0 := Lp.eq_zero_iff_ae_eq_zero.mpr
    (hz.filter_mono (withDensity_absolutelyContinuous volume _).ae_le)
  exact sub_eq_zero.mp hw0

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingMildLimit
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Physical limits of bounded expanding mild solutions are whole-space mild solutions -/

open Set MeasureTheory Filter Topology
open scoped SchwartzMap

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem expandingMild_physical_limit (a b k t M U G : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (ht : 0 ≤ t)
    (L : ℕ → ℝ) (hL : ∀ n, 1 ≤ L n)
    (f u : ℕ → FourierL2) (r : ℕ → ℝ → FourierL2)
    (hf : ∀ n, ‖f n‖ ≤ M) (hu : ∀ n, ‖u n‖ ≤ U)
    (hr : ∀ n s, s ∈ Icc 0 t → ‖r n s‖ ≤ G)
    (hrc : ∀ n, ContinuousOn (r n) (Icc 0 t))
    (hmild : ∀ n, u n = expandingFreeStep a b k (L n) t ha hk (hL n) ht (f n) +
      expandingDuhamel a b k (L n) ha hk (hL n) t (r n))
    (v₀ v : HomogeneousY a k) (g : ℝ → HomogeneousY a k)
    (hg : StronglyMeasurable g) (hgi : IntegrableOn g (Icc 0 t))
    (hp₀ : ∀ y : E, Tendsto (fun n => expandingPhysicalContinuous a k (L n)
      ha ha1 hk (hL n) (f n) y) atTop (𝓝 (homogeneousPhysicalCLM a k ha ha1 hk v₀ y)))
    (hp : ∀ y : E, Tendsto (fun n => expandingPhysicalContinuous a k (expandingRadius (L n) t)
      ha ha1 hk ((hL n).trans (expandingRadius_ge (L n) t (hL n) ht)) (u n) y)
      atTop (𝓝 (homogeneousPhysicalCLM a k ha ha1 hk v y)))
    (hpg : ∀ s (hs : s ∈ Icc 0 t) (y : E),
      Tendsto (fun n => expandingPhysicalContinuous a k (expandingRadius (L n) s)
        ha ha1 hk ((hL n).trans (expandingRadius_ge (L n) s (hL n) hs.1)) (r n s) y)
        atTop (𝓝 (homogeneousPhysicalCLM a k ha ha1 hk (g s) y))) :
    v = homogeneousFreeOperator a b k t ha ha1 hk v₀ +
      homogeneousDuhamel a b k ha ha1 hk t g := by
  apply homogeneousFourierPairing_ext a k ha ha1 hk
  intro φ
  let c : ℂ := ((2 * Real.pi) ^ (12 : ℕ))⁻¹
  let D := fun s => homogeneousFourierPairing a k ha ha1 hk
    (homogeneousFreeDualTest a b (t - s) φ) (g s)
  let F := fun n => expandingDualDuhamelIntegrand a b k (L n) t ha ha1 hk (hL n) φ (r n)
  have h₀ := expandingFourierTest_tendsto_of_physical a k M ha ha1 hk L hL f hf v₀ hp₀
    (homogeneousFreeDualTest a b t φ)
  have hv := expandingFourierTest_tendsto_of_physical a k U ha ha1 hk
    (fun n => expandingRadius (L n) t)
    (fun n => (hL n).trans (expandingRadius_ge (L n) t (hL n) ht)) u hu v hp φ
  have hd (s : ℝ) (hs : s ∈ Icc 0 t) :
      Tendsto (fun n => F n s) atTop (𝓝 (c * D s)) := by
    have h := expandingFourierTest_tendsto_of_physical a k G ha ha1 hk
      (fun n => expandingRadius (L n) s)
      (fun n => (hL n).trans (expandingRadius_ge (L n) s (hL n) hs.1))
      (fun n => r n s) (fun n => hr n s hs) (g s) (hpg s hs)
      (homogeneousFreeDualTest a b (t - s) φ)
    simpa only [F, D, c, expandingDualDuhamelIntegrand, dite_eq_left hs] using h
  have hI : Tendsto (fun n => ∫ s in Icc 0 t, F n s) atTop
      (𝓝 (c * ∫ s in Icc 0 t, D s)) := by
    have h := tendsto_integral_of_dominated_convergence
      (μ := volume.restrict (Icc 0 t))
      (fun _ => (expandingEmbeddingBound a k * SchwartzMap.seminorm ℂ 0 0 φ) * G)
      (fun n => (integrableOn_expandingDualDuhamelIntegrand a b k (L n) t
        ha ha1 hk (hL n) ht φ (r n) (hrc n)).aestronglyMeasurable)
      (integrableOn_const isCompact_Icc.measure_ne_top)
      (fun n => by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        exact expandingDualDuhamelIntegrand_bound a b k (L n) t G
          ha ha1 hk (hL n) ht φ (r n) s hs (hr n s hs))
      (by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        exact hd s hs)
    simpa only [integral_const_mul] using h
  have hsum := h₀.add hI
  have hsame : Tendsto (fun n => expandingFourierTest a k (expandingRadius (L n) t)
      ha ha1 hk ((hL n).trans (expandingRadius_ge (L n) t (hL n) ht)) φ (u n)) atTop
      (𝓝 (c * homogeneousFourierPairing a k ha ha1 hk
        (homogeneousFreeDualTest a b t φ) v₀ + c * ∫ s in Icc 0 t, D s)) := by
    convert hsum using 1
    all_goals try with_reducible_and_instances rfl
    funext n
    exact expandingMild_fourier_duality a b k (L n) t ha ha1 hk (hL n) ht φ
      (f n) (u n) (r n) (hrc n) (hmild n)
  have he := tendsto_nhds_unique hv hsame
  rw [map_add, homogeneousFreeOperator_fourier_duality,
    homogeneousDuhamel_fourier_duality a b k t ha ha1 hk ht φ g hg hgi]
  have hc : c ≠ 0 := by
    have hp : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
    exact inv_ne_zero (pow_ne_zero _ hp)
  apply mul_left_cancel₀ hc
  simpa only [mul_add, c, D] using he

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingProfileInitial
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalBall_apply _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply _root_.OAI.DefocusingNLS.spatialFourierCharacter_norm _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Initial value of the constructed expanding-torus propagator -/

open Set

namespace DefocusingNLS

attribute [local irreducible] expandingProfileTrajectory

theorem expandingProfileTrajectory_initial (a b k L T : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (hT : 0 ≤ T)
    (m : ℕ) (Q : ℝ) (hQ : 0 ≤ Q) (q : C(Icc (0 : ℝ) T, FourierL2))
    (hq : ∀ t, ‖q t‖ ≤ Q) (f : FourierL2) :
    expandingProfileTrajectory a b k L T ha ha1 hk hL hT m Q hQ q hq f ⟨0, le_rfl, hT⟩ = f := by
  rw [expandingProfileTrajectory_eq]
  simp [expandingDuhamel]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousMeasurableMildContinuity
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Strong continuity of the Duhamel integral with merely integrable forcing -/

open Set MeasureTheory

namespace DefocusingNLS

attribute [local irreducible] homogeneousFreeOperator

theorem integrableOn_homogeneous_backward_forcing (a b k T : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (r : ℝ → HomogeneousY a k) (hr : StronglyMeasurable r)
    (hir : IntegrableOn r (Icc 0 T)) :
    IntegrableOn (fun s => homogeneousFreeOperator a b k (-s) ha ha1 hk (r s)) (Icc 0 T) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) T)).exists_bound_of_continuousOn
    (((continuous_homogeneousFreeBound a k).comp continuous_neg).continuousOn)
  have hm : StronglyMeasurable (fun s => homogeneousFreeOperator a b k (-s) ha ha1 hk (r s)) :=
    (continuous_homogeneousFreeOperator_uncurry a b k ha ha1 hk).comp_stronglyMeasurable
      (continuous_neg.stronglyMeasurable.prodMk hr)
  apply (hir.norm.mul_const C).mono' hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  have hc : homogeneousFreeBound a k (-s) ≤ C :=
    (le_abs_self _).trans (by simpa only [Function.comp_def, Real.norm_eq_abs] using hC s hs)
  exact (homogeneousFreeOperator_norm_le a b k (-s) ha ha1 hk (r s)).trans
    ((mul_le_mul_of_nonneg_right hc (norm_nonneg _)).trans_eq (mul_comm _ _))

theorem homogeneousDuhamel_factor_free (a b k T t : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (ht : t ∈ Icc 0 T)
    (r : ℝ → HomogeneousY a k) (hr : StronglyMeasurable r)
    (hir : IntegrableOn r (Icc 0 T)) :
    homogeneousDuhamel a b k ha ha1 hk t r =
      homogeneousFreeOperator a b k t ha ha1 hk
        (∫ s in Icc 0 t, homogeneousFreeOperator a b k (-s) ha ha1 hk (r s)) := by
  have hi := (integrableOn_homogeneous_backward_forcing a b k T ha ha1 hk r hr hir).mono_set
    (show Icc (0 : ℝ) t ⊆ Icc (0 : ℝ) T from fun s hs => ⟨hs.1, hs.2.trans ht.2⟩)
  rw [homogeneousDuhamel, intervalIntegral.integral_of_le ht.1, ← integral_Icc_eq_integral_Ioc,
    ← (homogeneousFreeOperator a b k t ha ha1 hk).integral_comp_comm hi]
  apply integral_congr_ae
  filter_upwards [] with s
  rw [← homogeneousFreeOperator_add, sub_eq_add_neg]

theorem continuousOn_homogeneousDuhamel_measurable (a b k T : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (r : ℝ → HomogeneousY a k) (hr : StronglyMeasurable r)
    (hir : IntegrableOn r (Icc 0 T)) :
    ContinuousOn (fun t => homogeneousDuhamel a b k ha ha1 hk t r) (Icc 0 T) := by
  have hi := integrableOn_homogeneous_backward_forcing a b k T ha ha1 hk r hr hir
  have hp := intervalIntegral.continuousOn_primitive_Icc hi
  have hc := (continuous_homogeneousFreeOperator_uncurry a b k ha ha1 hk).comp_continuousOn
    (continuousOn_id.prodMk hp)
  apply hc.congr
  intro t ht
  exact homogeneousDuhamel_factor_free a b k T t ha ha1 hk ht r hr hir

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousWeakMildIdentification
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Identification of bounded weakly continuous mild limits -/

open Set MeasureTheory

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem homogeneousLinearizedTrajectory_eq_of_bounded_mild (a b k T C : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hT : 0 ≤ T)
    (m : ℕ) (q u₀ : HomogeneousY a k) (v : Icc (0 : ℝ) T → HomogeneousY a k)
    (hv : ∀ t, ‖v t‖ ≤ C)
    (hp : ∀ y : E, Continuous (fun t => homogeneousPhysicalCLM a k ha ha1 hk (v t) y))
    (heq : ∀ t : Icc (0 : ℝ) T,
      v t = homogeneousFreeOperator a b k t ha ha1 hk u₀ +
        homogeneousDuhamel a b k ha ha1 hk t
          (fun s => homogeneousLinearizedPotential a k ha ha1 hk m q (v (projIcc 0 T hT s)))) :
    v = fun t => homogeneousLinearizedTrajectory a b k T ha ha1 hk hT m q u₀ t := by
  let B := homogeneousLinearizedPotential a k ha ha1 hk m q
  let r := fun s => B (v (projIcc 0 T hT s))
  have hr : StronglyMeasurable r := B.continuous.comp_stronglyMeasurable
    (stronglyMeasurable_homogeneous_clamped a k T ha ha1 hk hT v hp)
  have hir : IntegrableOn r (Icc 0 T) := B.integrable_comp
    (integrableOn_homogeneous_clamped a k T C ha ha1 hk hT v hv hp)
  have hd : Continuous (fun t : Icc (0 : ℝ) T => homogeneousDuhamel a b k ha ha1 hk t r) :=
    (continuousOn_homogeneousDuhamel_measurable a b k T ha ha1 hk r hr hir).domRestrict
  have hc : Continuous v := by
    have h := ((continuous_homogeneousFreeOperator a b k ha ha1 hk u₀).comp
      continuous_subtype_val).add hd
    exact h.congr (fun t => (heq t).symm)
  let w : C(Icc (0 : ℝ) T, HomogeneousY a k) := ⟨v, hc⟩
  have hw := homogeneousLinearizedTrajectory_unique a b k T ha ha1 hk hT m q u₀ w heq
  exact congrArg (fun z : C(Icc (0 : ℝ) T, HomogeneousY a k) => (z : Icc (0 : ℝ) T → HomogeneousY a k)) hw

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingProfileLimitEquation
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The actual profile-trajectory limit satisfies the whole-space linearized mild equation -/

open Set MeasureTheory Filter Topology

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

attribute [local irreducible] expandingProfileTrajectory expandingTorusFunction

theorem expandingProfile_limit_equation (a b k T Q M C : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hT : 0 ≤ T)
    (m : ℕ) (hQ : 0 ≤ Q) (L : ℕ → ℝ) (hL : ∀ n, 1 ≤ L n)
    (q : ℕ → C(Icc (0 : ℝ) T, FourierL2)) (hq : ∀ n s, ‖q n s‖ ≤ Q)
    (f : ℕ → FourierL2) (hf : ∀ n, ‖f n‖ ≤ M)
    (Q₀ : HomogeneousY a k) (v : Icc (0 : ℝ) T → HomogeneousY a k)
    (hv : ∀ s, ‖v s‖ ≤ C)
    (hvc : ∀ y : E, Continuous (fun s => homogeneousPhysicalCLM a k ha ha1 hk (v s) y))
    (hqp : ∀ (s : Icc (0 : ℝ) T) (y : E),
      Tendsto (fun n => expandingPhysicalContinuous a k (expandingRadius (L n) s)
        ha ha1 hk ((hL n).trans (expandingRadius_ge (L n) s (hL n) s.2.1)) (q n s) y)
        atTop (𝓝 (homogeneousPhysicalCLM a k ha ha1 hk Q₀ y)))
    (hvp : ∀ (s : Icc (0 : ℝ) T) (y : E),
      Tendsto (fun n => expandingPhysicalContinuous a k (expandingRadius (L n) s)
        ha ha1 hk ((hL n).trans (expandingRadius_ge (L n) s (hL n) s.2.1))
        (expandingProfileTrajectory a b k (L n) T ha ha1 hk (hL n) hT m Q hQ (q n) (hq n) (f n) s) y)
        atTop (𝓝 (homogeneousPhysicalCLM a k ha ha1 hk (v s) y)))
    (t : Icc (0 : ℝ) T) :
    v t = homogeneousFreeOperator a b k t ha ha1 hk (v ⟨0, le_rfl, hT⟩) +
      homogeneousDuhamel a b k ha ha1 hk t
        (fun s => homogeneousLinearizedPotential a k ha ha1 hk m Q₀ (v (projIcc 0 T hT s))) := by
  let S := fun n => expandingProfileTrajectory a b k (L n) T ha ha1 hk (hL n) hT
    m Q hQ (q n) (hq n) (f n)
  let r := fun n => expandingReactionHistory T hT
    (expandingProfileReaction a k T ha ha1 hk m (expandingRadiusCurve (L n) T (hL n)) (q n) 0) (S n)
  let B := homogeneousLinearizedPotential a k ha ha1 hk m Q₀
  obtain ⟨K, hK, hKb⟩ := exists_expandingProfileTrajectory_bound a b k ha ha1 hk m Q hQ
  obtain ⟨D, hD, hDb⟩ := exists_expandingLinearized_norm_bound a k Q ha ha1 hk hQ m
  let A := (K + 1) * Real.exp ((K + 1) * T) * M
  have hSb (n : ℕ) (s : Icc (0 : ℝ) T) : ‖S n s‖ ≤ A :=
    ((ContinuousMap.norm_coe_le_norm (S n) s).trans
      (hKb (L n) T (hL n) hT (q n) (hq n) (f n))).trans
      (mul_le_mul_of_nonneg_left (hf n) (by positivity))
  have hrcont (n : ℕ) : Continuous (r n) := continuous_expandingReactionHistory T hT _ (S n)
  have hre (n : ℕ) (s : ℝ) : r n s =
      expandingLinearizedPotential a k (expandingRadius (L n) (projIcc 0 T hT s)) ha ha1 hk
        ((hL n).trans (expandingRadius_ge (L n) _ (hL n) (projIcc 0 T hT s).2.1)) m
        (q n (projIcc 0 T hT s)) (S n (projIcc 0 T hT s)) := by
    change (-Complex.I) • (_ : FourierL2) + (0 : FourierL2) = _
    exact add_zero _
  have hrb (n : ℕ) (s : ℝ) : ‖r n s‖ ≤ D * A := by
    rw [hre]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      ((mul_le_mul_of_nonneg_right (hDb _ _ _ (hq n _)) (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (hSb n _) hD))
  have hsub : Icc (0 : ℝ) t ⊆ Icc (0 : ℝ) T := fun s hs => ⟨hs.1, hs.2.trans t.2.2⟩
  have hgiT : IntegrableOn (fun s => B (v (projIcc 0 T hT s))) (Icc 0 T) :=
    B.integrable_comp (integrableOn_homogeneous_clamped a k T C ha ha1 hk hT v hv hvc)
  have hgi : IntegrableOn (fun s => B (v (projIcc 0 T hT s))) (Icc 0 t) :=
    hgiT.mono_set hsub
  apply expandingMild_physical_limit a b k t M A (D * A) ha ha1 hk t.2.1 L hL f
    (fun n => S n t) r hf (fun n => hSb n t) (fun n s _ => hrb n s)
    (fun n => (hrcont n).continuousOn)
    (fun n => expandingProfileTrajectory_eq a b k (L n) T ha ha1 hk (hL n) hT
      m Q hQ (q n) (hq n) (f n) t)
    (v ⟨0, le_rfl, hT⟩) (v t) (fun s => B (v (projIcc 0 T hT s)))
    (B.continuous.comp_stronglyMeasurable
      (stronglyMeasurable_homogeneous_clamped a k T ha ha1 hk hT v hvc)) hgi
  · intro y
    have h := hvp ⟨0, le_rfl, hT⟩ y
    simpa only [expandingProfileTrajectory_initial, expandingRadius, zero_div,
      Real.exp_zero, mul_one] using h
  · exact hvp t
  · intro s hs y
    have he : projIcc 0 T hT s = ⟨s, hsub hs⟩ := projIcc_of_mem _ (hsub hs)
    have h := tendsto_expandingLinearizedPotential_physical a k ha ha1 hk m
      (fun n => expandingRadius (L n) s)
      (fun n => (hL n).trans (expandingRadius_ge (L n) s (hL n) hs.1))
      (fun n => q n ⟨s, hsub hs⟩) (fun n => S n ⟨s, hsub hs⟩)
      Q₀ (v ⟨s, hsub hs⟩) y (hqp ⟨s, hsub hs⟩ y) (hvp ⟨s, hsub hs⟩ y)
    simpa only [hre, he, B] using h

theorem expandingProfile_limit_identification (a b k T Q M C : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hT : 0 ≤ T)
    (m : ℕ) (hQ : 0 ≤ Q) (L : ℕ → ℝ) (hL : ∀ n, 1 ≤ L n)
    (q : ℕ → C(Icc (0 : ℝ) T, FourierL2)) (hq : ∀ n s, ‖q n s‖ ≤ Q)
    (f : ℕ → FourierL2) (hf : ∀ n, ‖f n‖ ≤ M)
    (Q₀ : HomogeneousY a k) (v : Icc (0 : ℝ) T → HomogeneousY a k)
    (hv : ∀ s, ‖v s‖ ≤ C)
    (hvc : ∀ y : E, Continuous (fun s => homogeneousPhysicalCLM a k ha ha1 hk (v s) y))
    (hqp : ∀ (s : Icc (0 : ℝ) T) (y : E),
      Tendsto (fun n => expandingPhysicalContinuous a k (expandingRadius (L n) s)
        ha ha1 hk ((hL n).trans (expandingRadius_ge (L n) s (hL n) s.2.1)) (q n s) y)
        atTop (𝓝 (homogeneousPhysicalCLM a k ha ha1 hk Q₀ y)))
    (hvp : ∀ (s : Icc (0 : ℝ) T) (y : E),
      Tendsto (fun n => expandingPhysicalContinuous a k (expandingRadius (L n) s)
        ha ha1 hk ((hL n).trans (expandingRadius_ge (L n) s (hL n) s.2.1))
        (expandingProfileTrajectory a b k (L n) T ha ha1 hk (hL n) hT m Q hQ (q n) (hq n) (f n) s) y)
        atTop (𝓝 (homogeneousPhysicalCLM a k ha ha1 hk (v s) y)))
    : v = fun t => homogeneousLinearizedTrajectory a b k T ha ha1 hk hT m Q₀
        (v ⟨0, le_rfl, hT⟩) t := by
  apply homogeneousLinearizedTrajectory_eq_of_bounded_mild a b k T C ha ha1 hk hT m Q₀
    (v ⟨0, le_rfl, hT⟩) v hv hvc
  exact fun t => expandingProfile_limit_equation a b k T Q M C ha ha1 hk hT m hQ L hL q hq
    f hf Q₀ v hv hvc hqp hvp t

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousWeakNorm
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The norm bound retained by a weak homogeneous limit -/

open Filter Topology

namespace DefocusingNLS

theorem homogeneousY_norm_le_of_weak_limit (a k M : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (u : ℕ → HomogeneousY a k) (v : HomogeneousY a k)
    (hu : ∀ n, ‖u n‖ ≤ M)
    (hv : ∀ ℓ : HomogeneousY a k →L[ℝ] ℂ,
      Tendsto (fun n => ℓ (u n)) atTop (𝓝 (ℓ v))) : ‖v‖ ≤ M := by
  obtain ⟨w, hw, φ, hφ, hweak⟩ := homogeneousY_weak_subsequence a k M ha1 hk u hu
  have he : w = v := by
    apply homogeneousPhysicalCLM_injective a k ha ha1 hk
    ext y
    let ℓ := (homogeneousPointEvaluation a k ha ha1 hk y).restrictScalars ℝ
    exact tendsto_nhds_unique (hweak ℓ) ((hv ℓ).comp hφ.tendsto_atTop)
  exact he ▸ hw

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingWeakInitialBound
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # A slab-independent norm bound for the initial homogeneous limit -/

open Set Filter Topology
open scoped SchwartzMap

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem expandingProfile_weak_initial_norm (a b k T Q M C : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hT : 0 ≤ T)
    (m : ℕ) (hQ : 0 ≤ Q) (hC : 0 ≤ C) (χ : 𝓢(E, ℂ))
    (hCb : ∀ (L : ℝ) (hL : 1 ≤ L) (f : FourierL2),
      ‖homogeneousLocalizationCLM a k L ha ha1 hk hL χ f‖ ≤ C * ‖f‖)
    (L : ℕ → ℝ) (hL : ∀ n, 1 ≤ L n)
    (q : ℕ → C(Icc (0 : ℝ) T, FourierL2)) (hq : ∀ n t, ‖q n t‖ ≤ Q)
    (f : ℕ → FourierL2) (hf : ∀ n, ‖f n‖ ≤ M) (v : HomogeneousY a k)
    (hv : ∀ ℓ : HomogeneousY a k →L[ℝ] ℂ,
      Tendsto (fun n => ℓ (homogeneousLocalizationCLM a k (L n) ha ha1 hk (hL n) χ
        (expandingProfileTrajectory a b k (L n) T ha ha1 hk (hL n) hT m Q hQ (q n)
          (hq n) (f n) ⟨0, le_rfl, hT⟩))) atTop (𝓝 (ℓ v))) :
    ‖v‖ ≤ C * M := by
  apply homogeneousY_norm_le_of_weak_limit a k (C * M) ha ha1 hk
    (fun n => homogeneousLocalizationCLM a k (L n) ha ha1 hk (hL n) χ (f n)) v
  · intro n
    exact (hCb (L n) (hL n) (f n)).trans (mul_le_mul_of_nonneg_left (hf n) hC)
  · intro ℓ
    simpa only [expandingProfileTrajectory_initial] using hv ℓ

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingLimitRealization
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Every time slice of a local space-time limit is a bounded Y vector -/

open Set Filter Topology
open scoped SchwartzMap

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

attribute [local irreducible] expandingTorusFunction

theorem expandingLimit_exists_homogeneous_slices (a k M T : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (L : ℕ → ℝ) (hL : ∀ n, 1 ≤ L n) (hLinf : Tendsto L atTop atTop)
    (χ : 𝓢(E, ℂ)) (ρ : ℝ) (hρ : 0 < ρ) (hχ : ∀ y : E, ‖y‖ ≤ ρ → χ y = 1)
    (u : ℕ → C(Icc (0 : ℝ) T, FourierL2)) (hu : ∀ n t, ‖u n t‖ ≤ M)
    (v : C(Icc (0 : ℝ) T × E, ℂ))
    (hv : Tendsto (fun n => expandingSpacetimePath a k (L n) T ha ha1 hk (hL n) (u n))
      atTop (𝓝 v)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : Icc (0 : ℝ) T,
      ∃ w : HomogeneousY a k, ‖w‖ ≤ C * M ∧
        (∀ y, homogeneousPhysicalCLM a k ha ha1 hk w y = v (t, y)) ∧
        ∀ ℓ : HomogeneousY a k →L[ℝ] ℂ,
          Tendsto (fun n => ℓ (homogeneousLocalizationCLM a k (expandingRadius (L n) t)
            ha ha1 hk (hL n |>.trans (expandingRadius_ge (L n) t (hL n) t.2.1)) χ (u n t)))
            atTop (𝓝 (ℓ w)) := by
  obtain ⟨C, hC, hCb⟩ := exists_homogeneousLocalization_bound a k ha ha1 hk χ
  refine ⟨C, hC, fun t => ?_⟩
  let R := fun n => expandingRadius (L n) t
  have hR (n : ℕ) : 1 ≤ R n := (hL n).trans (expandingRadius_ge (L n) t (hL n) t.2.1)
  have hRinf : Tendsto R atTop atTop := hLinf.atTop_mul_const (Real.exp_pos _)
  apply homogeneousY_exists_of_physical_limit a k (C * M) ha ha1 hk
    (fun n => homogeneousLocalizationCLM a k (R n) ha ha1 hk (hR n) χ (u n t))
    (fun y => v (t, y))
  · intro n
    exact (hCb (R n) (hR n) (u n t)).trans (mul_le_mul_of_nonneg_left (hu n t) hC)
  · intro y
    have hp := ((continuous_eval_const (t, y)).tendsto v).comp hv
    have he : (fun n => homogeneousPhysicalCLM a k ha ha1 hk
        (homogeneousLocalizationCLM a k (R n) ha ha1 hk (hR n) χ (u n t)) y) =ᶠ[atTop]
        (fun n => expandingSpacetimePath a k (L n) T ha ha1 hk (hL n) (u n) (t, y)) := by
      filter_upwards [eventually_expandingCutoff_one R hR hRinf χ ρ ‖y‖ hρ hχ] with n hn
      rw [homogeneousLocalization_physical]
      change χ ((R n)⁻¹ • y) * _ = _
      rw [hn y le_rfl, one_mul]
      rfl
    exact hp.congr' he.symm

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingWeakLimitPath
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The local space-time limit as a weakly continuous Bochner-measurable Y path -/

open Set Filter Topology MeasureTheory
open scoped SchwartzMap

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem expandingLimit_exists_weaklyContinuous_path (a k M T : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hT : 0 ≤ T)
    (L : ℕ → ℝ) (hL : ∀ n, 1 ≤ L n) (hLinf : Tendsto L atTop atTop)
    (χ : 𝓢(E, ℂ)) (ρ : ℝ) (hρ : 0 < ρ) (hχ : ∀ y : E, ‖y‖ ≤ ρ → χ y = 1)
    (u : ℕ → C(Icc (0 : ℝ) T, FourierL2)) (hu : ∀ n t, ‖u n t‖ ≤ M)
    (v : C(Icc (0 : ℝ) T × E, ℂ))
    (hv : Tendsto (fun n => expandingSpacetimePath a k (L n) T ha ha1 hk (hL n) (u n))
      atTop (𝓝 v)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ w : Icc (0 : ℝ) T → HomogeneousY a k,
      (∀ t, ‖w t‖ ≤ C * M) ∧
      (∀ t y, homogeneousPhysicalCLM a k ha ha1 hk (w t) y = v (t, y)) ∧
      (∀ ℓ : HomogeneousY a k →L[ℝ] ℂ, Continuous (fun t => ℓ (w t))) ∧
      StronglyMeasurable (fun s : ℝ => w (projIcc 0 T hT s)) ∧
      (∀ (t : Icc (0 : ℝ) T) (ℓ : HomogeneousY a k →L[ℝ] ℂ),
        Tendsto (fun n => ℓ (homogeneousLocalizationCLM a k (expandingRadius (L n) t)
          ha ha1 hk ((hL n).trans (expandingRadius_ge (L n) t (hL n) t.2.1)) χ (u n t)))
          atTop (𝓝 (ℓ (w t)))) := by
  obtain ⟨C, hC, h⟩ := expandingLimit_exists_homogeneous_slices a k M T ha ha1 hk
    L hL hLinf χ ρ hρ hχ u hu v hv
  choose w hw hp hweak using h
  have hc (y : E) : Continuous (fun t => homogeneousPhysicalCLM a k ha ha1 hk (w t) y) :=
    (v.continuous.comp (continuous_id.prodMk continuous_const)).congr
      (fun t => (hp t y).symm)
  refine ⟨C, hC, w, hw, hp, ?_, ?_, hweak⟩
  · exact fun ℓ => continuous_functional_of_physical a k (C * M) ha ha1 hk w hw hc ℓ
  · exact stronglyMeasurable_homogeneous_clamped a k T ha ha1 hk hT w hc

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingIdentifiedCompactness
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Every bounded sequence of actual trajectories has an identified local limit -/

open Set Filter Topology
open scoped SchwartzMap

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

attribute [local irreducible] expandingProfileTrajectory expandingSpacetimePath

theorem expandingProfile_exists_identified_limit (a b k T Q M C₀ : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 10 < k) (hT : 0 ≤ T)
    (hQ : 0 ≤ Q) (hM : 0 ≤ M) (hC₀ : 0 ≤ C₀) (m : ℕ)
    (χ : 𝓢(E, ℂ)) (ρ : ℝ) (hρ : 0 < ρ) (hχ : ∀ y : E, ‖y‖ ≤ ρ → χ y = 1)
    (hCb : ∀ (L : ℝ) (hL : 1 ≤ L) (f : FourierL2),
      ‖homogeneousLocalizationCLM a k L ha ha1 (by linarith) hL χ f‖ ≤ C₀ * ‖f‖)
    (L : ℕ → ℝ) (hL : ∀ n, 1 ≤ L n) (hLinf : Tendsto L atTop atTop)
    (q : ℕ → C(Icc (0 : ℝ) T, FourierL2)) (hq : ∀ n t, ‖q n t‖ ≤ Q)
    (f : ℕ → FourierL2) (hf : ∀ n, ‖f n‖ ≤ M) (Q₀ : HomogeneousY a k)
    (hqp : ∀ (s : Icc (0 : ℝ) T) (y : E),
      Tendsto (fun n => expandingPhysicalContinuous a k (expandingRadius (L n) s)
        ha ha1 (by linarith) ((hL n).trans (expandingRadius_ge (L n) s (hL n) s.2.1)) (q n s) y)
        atTop (𝓝 (homogeneousPhysicalCLM a k ha ha1 (by linarith) Q₀ y))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v : C(Icc (0 : ℝ) T × E, ℂ),
      ∃ u₀ : HomogeneousY a k, ‖u₀‖ ≤ C₀ * M ∧
        Tendsto (fun n => expandingProfilePhysicalPath a b k (L (φ n)) T
          ha ha1 (by linarith) (hL (φ n)) hT m Q hQ (q (φ n)) (hq (φ n)) (f (φ n)))
          atTop (𝓝 v) ∧
        (∀ t y, v (t, y) = homogeneousPhysicalCLM a k ha ha1 (by linarith)
          (homogeneousLinearizedTrajectory a b k T ha ha1 (by linarith) hT m Q₀ u₀ t) y) ∧
        (∀ (t : Icc (0 : ℝ) T) (ℓ : HomogeneousY a k →L[ℝ] ℂ),
          Tendsto (fun n => ℓ (homogeneousLocalizationCLM a k (expandingRadius (L (φ n)) t)
            ha ha1 (by linarith) ((hL (φ n)).trans (expandingRadius_ge (L (φ n)) t (hL (φ n)) t.2.1)) χ
            (expandingProfileTrajectory a b k (L (φ n)) T ha ha1 (by linarith) (hL (φ n)) hT
              m Q hQ (q (φ n)) (hq (φ n)) (f (φ n)) t))) atTop
            (𝓝 (ℓ (homogeneousLinearizedTrajectory a b k T ha ha1 (by linarith) hT m Q₀ u₀ t)))) := by
  have hk8 : 8 < k := by linarith
  have hc := exists_expandingProfile_localUniform_limit a b (k - 2) Q M T ha ha1
    (by linarith) hQ hM hT m L hL q hq f hf
  simp only [sub_add_cancel] at hc
  obtain ⟨v, φ, hφ, hv⟩ := hc
  let S := fun n => expandingProfileTrajectory a b k (L (φ n)) T ha ha1 hk8 (hL (φ n)) hT
    m Q hQ (q (φ n)) (hq (φ n)) (f (φ n))
  obtain ⟨K, hK, hKb⟩ := exists_expandingProfileTrajectory_bound a b k ha ha1 hk8 m Q hQ
  let A := (K + 1) * Real.exp ((K + 1) * T) * M
  have hSb (n : ℕ) (t : Icc (0 : ℝ) T) : ‖S n t‖ ≤ A :=
    ((ContinuousMap.norm_coe_le_norm (S n) t).trans
      (hKb (L (φ n)) T (hL (φ n)) hT (q (φ n)) (hq (φ n)) (f (φ n)))).trans
      (mul_le_mul_of_nonneg_left (hf (φ n)) (by positivity))
  obtain ⟨C, _hC, w, hw, hphysical, _hweakcont, _hsm, hweak⟩ :=
    expandingLimit_exists_weaklyContinuous_path a k A T ha ha1 hk8 hT
      (fun n => L (φ n)) (fun n => hL (φ n)) (hLinf.comp hφ.tendsto_atTop)
      χ ρ hρ hχ S hSb v hv
  have hvc (y : E) : Continuous (fun t => homogeneousPhysicalCLM a k ha ha1 hk8 (w t) y) :=
    (v.continuous.comp (continuous_id.prodMk continuous_const)).congr (fun t => (hphysical t y).symm)
  have hvp (t : Icc (0 : ℝ) T) (y : E) :
      Tendsto (fun n => expandingPhysicalContinuous a k (expandingRadius (L (φ n)) t)
        ha ha1 hk8 ((hL (φ n)).trans (expandingRadius_ge (L (φ n)) t (hL (φ n)) t.2.1))
        (S n t) y) atTop (𝓝 (homogeneousPhysicalCLM a k ha ha1 hk8 (w t) y)) := by
    have h := ((continuous_eval_const (t, y)).tendsto v).comp hv
    change Tendsto (fun n => expandingProfilePhysicalPath a b k (L (φ n)) T
      ha ha1 hk8 (hL (φ n)) hT m Q hQ (q (φ n)) (hq (φ n)) (f (φ n)) (t, y))
      atTop (𝓝 (v (t, y))) at h
    simp only [expandingPhysicalContinuous_apply, S]
    simpa only [Function.comp_apply, expandingProfilePhysicalPath, expandingSpacetimePath_apply,
      ← hphysical t y] using h
  have hid := expandingProfile_limit_identification a b k T Q M (C * A) ha ha1 hk8 hT m hQ
    (fun n => L (φ n)) (fun n => hL (φ n)) (fun n => q (φ n)) (fun n => hq (φ n))
    (fun n => f (φ n)) (fun n => hf (φ n)) Q₀ w hw hvc
    (fun t y => (hqp t y).comp hφ.tendsto_atTop) hvp
  have hinit : ‖w ⟨0, le_rfl, hT⟩‖ ≤ C₀ * M := by
    apply expandingProfile_weak_initial_norm a b k T Q M C₀ ha ha1 hk8 hT m hQ hC₀ χ hCb
      (fun n => L (φ n)) (fun n => hL (φ n)) (fun n => q (φ n)) (fun n => hq (φ n))
      (fun n => f (φ n)) (fun n => hf (φ n))
    intro ℓ
    simpa only [expandingRadius, zero_div, Real.exp_zero, mul_one] using hweak ⟨0, le_rfl, hT⟩ ℓ
  refine ⟨φ, hφ, v, w ⟨0, le_rfl, hT⟩, hinit, hv, ?_, ?_⟩
  · intro t y
    exact (hphysical t y).symm.trans (congrArg (fun z => homogeneousPhysicalCLM a k ha ha1 hk8 z y)
      (congrFun hid t))
  · intro t ℓ
    simpa only [congrFun hid t] using hweak t ℓ

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ObservationDecay
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Decay of the scalar observation term in the energy inequality -/

open Set Filter Topology MeasureTheory

namespace DefocusingNLS

theorem observationDecayIntegral_nonneg (c d T : ℝ) (hT : 0 ≤ T) :
    0 ≤ observationDecayIntegral c d T := by
  exact intervalIntegral.integral_nonneg hT (fun _ _ => by positivity)

theorem observationDecayIntegral_le (c d T : ℝ) (hT : 0 ≤ T) :
    observationDecayIntegral c d T ≤ T * Real.exp (-min c d * T) := by
  have hi : IntervalIntegrable (fun s : ℝ =>
      Real.exp (-c * (T - s)) * Real.exp (-d * s)) volume 0 T :=
    (by fun_prop : Continuous (fun s : ℝ =>
      Real.exp (-c * (T - s)) * Real.exp (-d * s))).intervalIntegrable _ _
  have h := intervalIntegral.integral_mono_on hT hi
    (intervalIntegrable_const (c := Real.exp (-min c d * T))) (fun s hs => ?_)
  · simpa only [observationDecayIntegral, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul] using h
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h₁ := mul_le_mul_of_nonneg_right (min_le_left c d) (sub_nonneg.mpr hs.2)
  have h₂ := mul_le_mul_of_nonneg_right (min_le_right c d) hs.1
  nlinarith

theorem tendsto_observationDecayIntegral (c d : ℝ) (hc : 0 < c) (hd : 0 < d) :
    Tendsto (observationDecayIntegral c d) atTop (𝓝 0) := by
  have hdecay : Tendsto (fun T : ℝ => T * Real.exp (-min c d * T)) atTop (𝓝 0) := by
    simpa only [Real.rpow_one] using
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (min c d) (lt_min hc hd)
  exact squeeze_zero' (eventually_ge_atTop (0 : ℝ) |>.mono fun T hT =>
    observationDecayIntegral_nonneg c d T hT)
    (eventually_ge_atTop (0 : ℝ) |>.mono fun T hT =>
      observationDecayIntegral_le c d T hT) hdecay

theorem tendsto_escapedEnergyBound (c d M C : ℝ) (hc : 0 < c) (hd : 0 < d) :
    Tendsto (escapedEnergyBound c d M C) atTop (𝓝 0) := by
  change Tendsto (fun T => Real.exp (-c * T) * M ^ 2 +
    C * observationDecayIntegral c d T) atTop (𝓝 0)
  have he : Tendsto (fun T : ℝ => Real.exp (-c * T)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg (neg_neg_of_pos hc)).2
      tendsto_id)
  simpa only [zero_mul, mul_zero, add_zero] using
    (he.mul_const (M ^ 2)).add ((tendsto_observationDecayIntegral c d hc hd).const_mul C)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SpacetimeStableObservation
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Whole-space decay bounds the compact observation independently of the slab -/

open Set MeasureTheory

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem spacetimeBallPath_norm_le_homogeneous (a k T R : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (v : C(Icc (0 : ℝ) T × E, ℂ)) (w : Icc (0 : ℝ) T → HomogeneousY a k)
    (hw : ∀ t y, v (t, y) = homogeneousPhysicalCLM a k ha ha1 hk (w t) y)
    (t : Icc (0 : ℝ) T) :
    ‖spacetimeBallPath T R v t‖ ≤ ‖homogeneousPhysicalCLM a k ha ha1 hk‖ * ‖w t‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro y
  rw [spacetimeBallPath_apply, hw]
  exact (BoundedContinuousFunction.norm_coe_le_norm _ _).trans
    ((homogeneousPhysicalCLM a k ha ha1 hk).le_opNorm _)

theorem spacetime_stable_observation_integral_le (a k T R C A η : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hT : 0 ≤ T)
    (hC : 0 ≤ C) (_hA : 0 ≤ A) (c : ℝ)
    (v : C(Icc (0 : ℝ) T × E, ℂ)) (w : Icc (0 : ℝ) T → HomogeneousY a k)
    (hw : ∀ t y, v (t, y) = homogeneousPhysicalCLM a k ha ha1 hk (w t) y)
    (hdecay : ∀ t, ‖w t‖ ≤ A * Real.exp (-η * (t : ℝ))) :
    (∫ s in (0 : ℝ)..T, Real.exp (-c * (T - s)) *
      (C * ‖spacetimeBallPath T R v (projIcc 0 T hT s)‖ ^ 2)) ≤
      (C * (‖homogeneousPhysicalCLM a k ha ha1 hk‖ * A) ^ 2) *
        observationDecayIntegral c (2 * η) T := by
  let B : ℝ := ‖homogeneousPhysicalCLM a k ha ha1 hk‖ * A
  have heq (s : ℝ) : (B * Real.exp (-η * s)) ^ 2 =
      B ^ 2 * Real.exp (-(2 * η) * s) := by
    rw [mul_pow, ← Real.exp_nat_mul]
    congr 2
    push_cast
    ring
  have hi : IntervalIntegrable (fun s : ℝ => Real.exp (-c * (T - s)) *
      (C * ‖spacetimeBallPath T R v (projIcc 0 T hT s)‖ ^ 2)) volume 0 T :=
    ((by fun_prop : Continuous (fun s : ℝ => Real.exp (-c * (T - s)))).mul
      (continuous_const.mul (((spacetimeBallPath T R v).continuous.comp
        continuous_projIcc).norm.pow 2))).intervalIntegrable _ _
  have hj : IntervalIntegrable (fun s : ℝ =>
      (C * B ^ 2) * (Real.exp (-c * (T - s)) * Real.exp (-(2 * η) * s))) volume 0 T :=
    (by fun_prop : Continuous (fun s : ℝ =>
      (C * B ^ 2) * (Real.exp (-c * (T - s)) * Real.exp (-(2 * η) * s)))).intervalIntegrable _ _
  have hb (s : ℝ) (hs : s ∈ Icc 0 T) :
      ‖spacetimeBallPath T R v (projIcc 0 T hT s)‖ ≤ B * Real.exp (-η * s) := by
    have hp : (projIcc 0 T hT s : ℝ) = s := congrArg Subtype.val (projIcc_of_mem hT hs)
    calc
      _ ≤ ‖homogeneousPhysicalCLM a k ha ha1 hk‖ * ‖w (projIcc 0 T hT s)‖ :=
        spacetimeBallPath_norm_le_homogeneous a k T R ha ha1 hk v w hw _
      _ ≤ ‖homogeneousPhysicalCLM a k ha ha1 hk‖ * (A * Real.exp (-η * s)) := by
        simpa only [hp] using mul_le_mul_of_nonneg_left (hdecay (projIcc 0 T hT s))
          (norm_nonneg (homogeneousPhysicalCLM a k ha ha1 hk))
      _ = _ := (mul_assoc _ _ _).symm
  have h := intervalIntegral.integral_mono_on hT hi hj (fun s hs => by
    calc
      _ ≤ Real.exp (-c * (T - s)) * (C * (B * Real.exp (-η * s)) ^ 2) := by
        gcongr
        exact hb s hs
      _ = _ := by rw [heq]; ring)
  simpa only [intervalIntegral.integral_const_mul, observationDecayIntegral, B] using h

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingStableLimitEnergy
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Escaped torus energy controlled by decay of its identified limit -/

open Set Filter Topology

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem expandingProfile_stable_limit_energy (a b k T Q M c C R A η : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hT : 0 ≤ T)
    (hQ : 0 ≤ Q) (hM : 0 ≤ M) (hc : 0 ≤ c) (hC : 0 ≤ C) (m : ℕ)
    (L : ℕ → ℝ) (hL : ∀ n, 1 ≤ L n)
    (q : ℕ → C(Icc (0 : ℝ) T, FourierL2)) (hq : ∀ n s, ‖q n s‖ ≤ Q)
    (f : ℕ → FourierL2) (hf : ∀ n, ‖f n‖ ≤ M)
    (henergy : ∀ n (s : Icc (0 : ℝ) T) (w : FourierL2),
      let l := expandingRadiusCurve (L n) T (hL n) s;
      -a * ‖expandingLowEnergy a k l.1 l.2 w‖ ^ 2 +
        (6 - 2 * a - k) * ‖expandingHighEnergy a k l.1 l.2 w‖ ^ 2 +
        2 * inner ℝ w (expandingLinearizedPotential a k l.1 ha ha1 hk l.2 m (q n s) w) ≤
      -c * ‖w‖ ^ 2 + C * ‖expandingPhysicalBall a k l.1 R ha ha1 hk l.2 w‖ ^ 2)
    (v : C(Icc (0 : ℝ) T × E, ℂ))
    (w : Icc (0 : ℝ) T → HomogeneousY a k)
    (hw : ∀ t y, v (t, y) = homogeneousPhysicalCLM a k ha ha1 hk (w t) y)
    (hA : 0 ≤ A) (hdecay : ∀ t, ‖w t‖ ≤ A * Real.exp (-η * (t : ℝ)))
    (hv : Tendsto (fun n => expandingSpacetimePath a k (L n) T ha ha1 hk (hL n)
      (expandingProfileTrajectory a b k (L n) T ha ha1 hk (hL n) hT m Q hQ (q n) (hq n) (f n)))
      atTop (𝓝 v)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      ‖expandingProfileTrajectory a b k (L n) T ha ha1 hk (hL n) hT m Q hQ (q n) (hq n)
        (f n) ⟨T, hT, le_rfl⟩‖ ^ 2 ≤ Real.exp (-c * T) * M ^ 2 +
        (C * (‖homogeneousPhysicalCLM a k ha ha1 hk‖ * A) ^ 2) *
          observationDecayIntegral c (2 * η) T + ε := by
  have hi := spacetime_stable_observation_integral_le a k T R C A η ha ha1 hk hT
    hC hA c v w hw hdecay
  intro ε hε
  filter_upwards [expandingProfile_escaped_energy a b k T Q M c C R ha ha1 hk hT
    hQ hM hc hC m L hL q hq f hf henergy v hv ε hε] with n hn
  apply hn.trans
  linarith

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

theorem weakLimit_map_eq_zero (A : E →L[ℝ] F) (u : ℕ → E) (v : E)
    (hweak : ∀ ℓ : E →L[ℝ] ℂ, Tendsto (fun n => ℓ (u n)) atTop (𝓝 (ℓ v)))
    (hz : ∀ n, A (u n) = 0) : A v = 0 := by
  apply SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ)
  intro ℓ
  have h := hweak (Complex.ofRealCLM.comp (ℓ.comp A))
  have he : (fun n => (Complex.ofRealCLM.comp (ℓ.comp A)) (u n)) = fun _ => 0 := by
    funext n
    simp only [ContinuousLinearMap.comp_apply, hz n, map_zero]
  rw [he] at h
  have hv := tendsto_nhds_unique tendsto_const_nhds h
  have hreal := congrArg Complex.re hv
  simpa only [Complex.zero_re, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
    Complex.ofReal_re] using hreal.symm

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingStableSequence
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Stable whole-space decay forces contraction along every expanding sequence -/

open Set Filter Topology
open scoped SchwartzMap

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

attribute [local irreducible] expandingProfileTrajectory

theorem expandingProfile_stable_sequence (a b k T Q C₀ c C R D η β : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 10 < k) (hT : 0 ≤ T)
    (hQ : 0 ≤ Q) (hC₀ : 0 ≤ C₀) (hc : 0 ≤ c) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hβ : 0 < β) (m : ℕ)
    (χ : 𝓢(E, ℂ)) (ρ : ℝ) (hρ : 0 < ρ) (hχ : ∀ y : E, ‖y‖ ≤ ρ → χ y = 1)
    (hCb : ∀ (L : ℝ) (hL : 1 ≤ L) (f : FourierL2),
      ‖homogeneousLocalizationCLM a k L ha ha1 (by linarith) hL χ f‖ ≤ C₀ * ‖f‖)
    (L : ℕ → ℝ) (hL : ∀ n, 1 ≤ L n) (hLinf : Tendsto L atTop atTop)
    (q : ℕ → C(Icc (0 : ℝ) T, FourierL2)) (hq : ∀ n t, ‖q n t‖ ≤ Q)
    (f : ℕ → FourierL2) (hf : ∀ n, ‖f n‖ ≤ 1) (Q₀ : HomogeneousY a k)
    (π : HomogeneousY a k →L[ℝ] F)
    (hker : ∀ n, π (homogeneousLocalizationCLM a k (L n) ha ha1 (by linarith)
      (hL n) χ (f n)) = 0)
    (hqp : ∀ (s : Icc (0 : ℝ) T) (y : E),
      Tendsto (fun n => expandingPhysicalContinuous a k (expandingRadius (L n) s)
        ha ha1 (by linarith) ((hL n).trans (expandingRadius_ge (L n) s (hL n) s.2.1)) (q n s) y)
        atTop (𝓝 (homogeneousPhysicalCLM a k ha ha1 (by linarith) Q₀ y)))
    (henergy : ∀ n (s : Icc (0 : ℝ) T) (w : FourierL2),
      let l := expandingRadiusCurve (L n) T (hL n) s;
      -a * ‖expandingLowEnergy a k l.1 l.2 w‖ ^ 2 +
        (6 - 2 * a - k) * ‖expandingHighEnergy a k l.1 l.2 w‖ ^ 2 +
        2 * inner ℝ w (expandingLinearizedPotential a k l.1 ha ha1 (by linarith) l.2 m (q n s) w) ≤
      -c * ‖w‖ ^ 2 + C * ‖expandingPhysicalBall a k l.1 R ha ha1 (by linarith) l.2 w‖ ^ 2)
    (hdecay : ∀ u : HomogeneousY a k, π u = 0 → ∀ t : Icc (0 : ℝ) T,
      ‖homogeneousLinearizedTrajectory a b k T ha ha1 (by linarith) hT m Q₀ u t‖ ≤
        D * Real.exp (-η * (t : ℝ)) * ‖u‖)
    (hsmall : escapedEnergyBound c (2 * η) 1
      (C * (‖homogeneousPhysicalCLM a k ha ha1 (by linarith)‖ * (D * C₀)) ^ 2) T < β ^ 2) :
    ∀ᶠ n in atTop, ‖expandingProfileTrajectory a b k (L n) T ha ha1 (by linarith)
      (hL n) hT m Q hQ (q n) (hq n) (f n) ⟨T, hT, le_rfl⟩‖ < β := by
  have hk8 : 8 < k := by linarith
  by_contra h
  obtain ⟨ψ, hψ, hbad⟩ := extraction_of_frequently_atTop (show ∃ᶠ n in atTop,
      β ≤ ‖expandingProfileTrajectory a b k (L n) T ha ha1 hk8
        (hL n) hT m Q hQ (q n) (hq n) (f n) ⟨T, hT, le_rfl⟩‖ by
    simpa only [not_eventually, not_lt] using h)
  obtain ⟨φ, hφ, v, u₀, hu₀, hv, hphysical, hweak⟩ :=
    expandingProfile_exists_identified_limit a b k T Q 1 C₀ ha ha1 hk hT hQ
      zero_le_one hC₀ m χ ρ hρ hχ hCb (fun n => L (ψ n)) (fun n => hL (ψ n))
      (hLinf.comp hψ.tendsto_atTop) (fun n => q (ψ n)) (fun n => hq (ψ n))
      (fun n => f (ψ n)) (fun n => hf (ψ n)) Q₀
      (fun t y => (hqp t y).comp hψ.tendsto_atTop)
  let σ := fun n => ψ (φ n)
  have hu0 : ‖u₀‖ ≤ C₀ := by simpa only [mul_one] using hu₀
  have hinitial : homogeneousLinearizedTrajectory a b k T ha ha1 hk8 hT m Q₀ u₀
      ⟨0, le_rfl, hT⟩ = u₀ := by
    rw [homogeneousLinearizedTrajectory_eq]
    simp only [homogeneousDuhamel, intervalIntegral.integral_same, add_zero,
      homogeneousFreeOperator_zero]
  have hw₀ (ℓ : HomogeneousY a k →L[ℝ] ℂ) :
      Tendsto (fun n => ℓ (homogeneousLocalizationCLM a k (L (σ n)) ha ha1 hk8
        (hL (σ n)) χ (f (σ n)))) atTop (𝓝 (ℓ u₀)) := by
    simpa only [expandingProfileTrajectory_initial, expandingRadius, zero_div,
      Real.exp_zero, mul_one, hinitial] using hweak ⟨0, le_rfl, hT⟩ ℓ
  have hπ : π u₀ = 0 := weakLimit_map_eq_zero π _ u₀ hw₀ (fun n => hker (σ n))
  have hd (t : Icc (0 : ℝ) T) :
      ‖homogeneousLinearizedTrajectory a b k T ha ha1 hk8 hT m Q₀ u₀ t‖ ≤
        (D * C₀) * Real.exp (-η * (t : ℝ)) := by
    calc
      _ ≤ D * Real.exp (-η * (t : ℝ)) * ‖u₀‖ := hdecay u₀ hπ t
      _ ≤ D * Real.exp (-η * (t : ℝ)) * C₀ :=
        mul_le_mul_of_nonneg_left hu0 (by positivity)
      _ = _ := by ring
  let B := escapedEnergyBound c (2 * η) 1
    (C * (‖homogeneousPhysicalCLM a k ha ha1 hk8‖ * (D * C₀)) ^ 2) T
  have hB : B < β ^ 2 := hsmall
  have heps : 0 < (β ^ 2 - B) / 2 := by linarith
  have hb := expandingProfile_stable_limit_energy a b k T Q 1 c C R (D * C₀) η
    ha ha1 hk8 hT hQ zero_le_one hc hC m (fun n => L (σ n)) (fun n => hL (σ n))
    (fun n => q (σ n)) (fun n => hq (σ n)) (fun n => f (σ n)) (fun n => hf (σ n))
    (fun n => henergy (σ n)) v
    (fun t => homogeneousLinearizedTrajectory a b k T ha ha1 hk8 hT m Q₀ u₀ t)
    hphysical (mul_nonneg hD hC₀) hd hv ((β ^ 2 - B) / 2) heps
  obtain ⟨j, hj⟩ := hb.exists
  have hbadj := pow_le_pow_left₀ hβ.le (hbad (φ j)) 2
  change _ ≤ B + (β ^ 2 - B) / 2 at hj
  linarith

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousLinearizedRestart
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Restart for the actual whole-space profile linearization

Splitting the Duhamel integral proves the autonomous restart identity on
finite slabs. The same physical potential is used on both sides.
-/

open Set

namespace DefocusingNLS

attribute [local irreducible] homogeneousFreeOperator

theorem homogeneousDuhamel_congr_on (a b k t : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (ht : 0 ≤ t)
    (r q : ℝ → HomogeneousY a k) (hrq : EqOn r q (Icc 0 t)) :
    homogeneousDuhamel a b k ha ha1 hk t r =
      homogeneousDuhamel a b k ha ha1 hk t q := by
  unfold homogeneousDuhamel
  apply intervalIntegral.integral_congr
  intro s hs
  change homogeneousFreeOperator a b k (t - s) ha ha1 hk (r s) =
    homogeneousFreeOperator a b k (t - s) ha ha1 hk (q s)
  rw [hrq (by simpa only [uIcc_of_le ht] using hs)]

theorem homogeneousLinearizedTrajectory_restrict
    (a b k S T : ℝ) (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (hS : 0 ≤ S) (hST : S ≤ T) (m : ℕ) (q u₀ : HomogeneousY a k)
    (t : Icc (0 : ℝ) S) :
    homogeneousLinearizedTrajectory a b k T ha ha1 hk (hS.trans hST) m q u₀
        ⟨t, t.2.1, t.2.2.trans hST⟩ =
      homogeneousLinearizedTrajectory a b k S ha ha1 hk hS m q u₀ t := by
  let B := homogeneousLinearizedPotential a k ha ha1 hk m q
  let u := homogeneousLinearizedTrajectory a b k T ha ha1 hk (hS.trans hST) m q u₀
  let v : C(Icc (0 : ℝ) S, HomogeneousY a k) :=
    { toFun := fun s => u ⟨s, s.2.1, s.2.2.trans hST⟩
      continuous_toFun := u.continuous.comp (continuous_subtype_val.subtype_mk _) }
  have hv : ∀ s : Icc (0 : ℝ) S,
      v s = homogeneousFreeOperator a b k s ha ha1 hk u₀ +
        homogeneousDuhamel a b k ha ha1 hk s (homogeneousPotentialHistory S hS B v) := by
    intro s
    have heq : homogeneousDuhamel a b k ha ha1 hk s
        (homogeneousPotentialHistory T (hS.trans hST) B u) =
        homogeneousDuhamel a b k ha ha1 hk s (homogeneousPotentialHistory S hS B v) := by
      apply homogeneousDuhamel_congr_on a b k s ha ha1 hk s.2.1
      intro τ hτ
      have hτS : τ ∈ Icc 0 S := ⟨hτ.1, hτ.2.trans s.2.2⟩
      have hτT : τ ∈ Icc 0 T := ⟨hτ.1, hτS.2.trans hST⟩
      change B (u (projIcc 0 T (hS.trans hST) τ)) = B (v (projIcc 0 S hS τ))
      rw [projIcc_of_mem _ hτT, projIcc_of_mem _ hτS]
      rfl
    exact (homogeneousLinearizedTrajectory_eq a b k T ha ha1 hk (hS.trans hST)
      m q u₀ ⟨s, s.2.1, s.2.2.trans hST⟩).trans
        (congrArg (fun w => homogeneousFreeOperator a b k s ha ha1 hk u₀ + w) heq)
  have heq := homogeneousLinearizedTrajectory_unique a b k S ha ha1 hk hS m q u₀ v hv
  exact congrArg (fun w : C(Icc (0 : ℝ) S, HomogeneousY a k) => w t) heq

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousLinearizedSemigroup
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The actual homogeneous linearized semigroup

Finite-slab solutions agree on their common interval and restart at every
nonnegative time. These identities give the strongly continuous evolution
whose time-one map enters the finite-rank decomposition.
-/

open Set Filter Topology
open scoped NNReal

namespace DefocusingNLS

attribute [local irreducible] homogeneousFreeOperator

section

variable (a b k : ℝ) (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
  (m : ℕ) (q : HomogeneousY a k)

theorem homogeneousLinearizedStep_eq_slab (T : ℝ) (hT : 0 ≤ T)
    (t : ℝ≥0) (ht : (t : ℝ) ≤ T) (f : HomogeneousY a k) :
    homogeneousLinearizedStep a b k ha ha1 hk m q t f =
      homogeneousLinearizedTrajectory a b k T ha ha1 hk hT m q f ⟨t, t.2, ht⟩ := by
  symm
  exact homogeneousLinearizedTrajectory_restrict a b k t T ha ha1 hk t.2 ht m q f
    ⟨t, t.2, le_rfl⟩

end

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousRealStableCoordinates
attribute [-simp] _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Real stable coordinates induced by the actual complex contour projection -/

open Set
open scoped NNReal

namespace DefocusingNLS

section

variable (a k : ℝ) (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)

local notation "H" => HomogeneousY a k

@[simp] theorem homogeneousComplexEmbed_norm (u : H) :
    ‖homogeneousComplexEmbed a k ha ha1 hk u‖ = ‖u‖ := by
  simp only [homogeneousComplexEmbed_apply, Prod.norm_def, homogeneousConjugation_norm, max_self]

theorem homogeneousComplexification_embed (A : H →L[ℝ] H) (u : H) :
    homogeneousComplexification a k ha ha1 hk A (homogeneousComplexEmbed a k ha ha1 hk u) =
      homogeneousComplexEmbed a k ha ha1 hk (A u) := by
  rw [homogeneousComplexification_apply, homogeneousComplexReal_embed,
    homogeneousComplexImag_embed]
  simp only [map_zero, smul_zero, add_zero, homogeneousComplexEmbed_apply]

theorem homogeneousStableCoordinates_zero_iff (P : (H × H) →L[ℂ] H × H) (u : H) :
    homogeneousStableCoordinates a k ha ha1 hk P u = 0 ↔
      P (homogeneousComplexEmbed a k ha ha1 hk u) = 0 := by
  constructor
  · intro h
    exact congrArg Subtype.val h
  · intro h
    exact Subtype.ext h

theorem homogeneousStableCoordinates_decay (b : ℝ) (m : ℕ) (q : H)
    (P : (H × H) →L[ℂ] H × H) (D δ : ℝ)
    (hdecay : ∀ s : ℝ≥0, ∀ u, P u = 0 →
      ‖homogeneousComplexLinearizedStep a b k ha ha1 hk m q s u‖ ≤
        D * Real.exp (-δ * (s : ℝ)) * ‖u‖)
    (T : ℝ) (hT : 0 ≤ T) (u : H)
    (hu : homogeneousStableCoordinates a k ha ha1 hk P u = 0) (t : Icc (0 : ℝ) T) :
    ‖homogeneousLinearizedTrajectory a b k T ha ha1 hk hT m q u t‖ ≤
      D * Real.exp (-δ * (t : ℝ)) * ‖u‖ := by
  have h := hdecay ⟨t, t.2.1⟩ (homogeneousComplexEmbed a k ha ha1 hk u)
    ((homogeneousStableCoordinates_zero_iff a k ha ha1 hk P u).mp hu)
  change ‖homogeneousComplexification a k ha ha1 hk
    (homogeneousLinearizedStep a b k ha ha1 hk m q ⟨t, t.2.1⟩)
    (homogeneousComplexEmbed a k ha ha1 hk u)‖ ≤
      D * Real.exp (-δ * (t : ℝ)) * ‖homogeneousComplexEmbed a k ha ha1 hk u‖ at h
  rw [homogeneousComplexification_embed,
    homogeneousComplexEmbed_norm, homogeneousComplexEmbed_norm,
    homogeneousLinearizedStep_eq_slab a b k ha ha1 hk m q T hT ⟨t, t.2.1⟩ t.2.2] at h
  exact h

end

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

theorem tendsto_sampledCutoffProfile_physical (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (χ : 𝓢(E, ℂ)) (hχ : HasCompactSupport (χ : E → ℂ))
    (hχzero : ∀ y : E, 1 ≤ ‖y‖ → χ y = 0)
    (hχone : ∀ y : E, ‖y‖ ≤ 1 / 2 → χ y = 1)
    (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q)
    (L : ℕ → ℝ) (hL : ∀ n, 1 ≤ L n) (hLinf : Tendsto L atTop atTop) (y : E) :
    Tendsto (fun n => expandingPhysicalContinuous a k (L n) ha ha1 hk (hL n)
      (schwartzTorusSample a k (L n) ha1 hk (hL n) (radianFourierKernel
        (cutoffProfileSchwartz (L n) (by linarith [hL n]) χ hχ Q hQ))) y)
      atTop (𝓝 (Q y)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [hLinf.eventually (eventually_ge_atTop (2 * ‖y‖))] with n hn
  exact (sampledCutoffProfile_physical_eq a k (L n) ha ha1 hk (hL n)
    χ hχ hχzero hχone Q hQ y hn).symm

theorem tendsto_sampledCutoffProfilePath_physical (a k T : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (χ : 𝓢(E, ℂ)) (hχ : HasCompactSupport (χ : E → ℂ))
    (hχzero : ∀ y : E, 1 ≤ ‖y‖ → χ y = 0)
    (hχone : ∀ y : E, ‖y‖ ≤ 1 / 2 → χ y = 1)
    (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q)
    (L : ℕ → ℝ) (hL : ∀ n, 1 ≤ L n) (hLinf : Tendsto L atTop atTop)
    (s : Icc (0 : ℝ) T) (y : E) :
    Tendsto (fun n => expandingPhysicalContinuous a k (expandingRadius (L n) s)
      ha ha1 hk ((hL n).trans (expandingRadius_ge (L n) s (hL n) s.2.1))
      (sampledCutoffProfilePath a k (L n) T ha ha1 hk (hL n) χ hχ Q hQ s) y)
      atTop (𝓝 (Q y)) := by
  exact tendsto_sampledCutoffProfile_physical a k ha ha1 hk χ hχ hχzero hχone Q hQ
    (fun n => expandingRadius (L n) s)
    (fun n => (hL n).trans (expandingRadius_ge (L n) s (hL n) s.2.1))
    (hLinf.atTop_mul_const (Real.exp_pos _)) y

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_CutoffStableTransfer
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.homogeneousComplexEmbed_apply _root_.OAI.DefocusingNLS.homogeneousComplexEmbed_norm _root_.OAI.DefocusingNLS.homogeneousComplexImag_apply _root_.OAI.DefocusingNLS.homogeneousComplexImag_embed _root_.OAI.DefocusingNLS.homogeneousComplexReal_apply _root_.OAI.DefocusingNLS.homogeneousComplexReal_embed _root_.OAI.DefocusingNLS.homogeneousComplexificationReal_apply _root_.OAI.DefocusingNLS.homogeneousComplexification_apply _root_.OAI.DefocusingNLS.homogeneousForcedTrajectory_zero _root_.OAI.DefocusingNLS.homogeneousLinearizedHistory_zero _root_.OAI.DefocusingNLS.homogeneousLinearizedStep_zero _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Uniform large-radius contraction for the actual sampled cutoff evolution -/

open Set Filter Topology
open scoped SchwartzMap ContDiff

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)
local notation "Radius" => {L : ℝ // 1 ≤ L}

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem sampledCutoffProfile_uniform_stable_contraction (a b k T Q C₀ c C R D η β : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 10 < k) (hT : 0 ≤ T)
    (hQ : 0 ≤ Q) (hC₀ : 0 ≤ C₀) (hc : 0 ≤ c) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hβ : 0 < β) (m : ℕ)
    (χ : 𝓢(E, ℂ)) (hχ : HasCompactSupport (χ : E → ℂ))
    (hχzero : ∀ y : E, 1 ≤ ‖y‖ → χ y = 0)
    (hχone : ∀ y : E, ‖y‖ ≤ 1 / 2 → χ y = 1)
    (Qp : E → ℂ) (hQp : ContDiff ℝ ∞ Qp) (Q₀ : HomogeneousY a k)
    (hQ₀ : ∀ y, homogeneousPhysicalCLM a k ha ha1 (by linarith) Q₀ y = Qp y)
    (hqb : ∀ L : Radius, ‖cutoffProfileCoefficient a k ha1 (by linarith) χ hχ Qp hQp L‖ ≤ Q)
    (hCb : ∀ (L : ℝ) (hL : 1 ≤ L) (f : FourierL2),
      ‖homogeneousLocalizationCLM a k L ha ha1 (by linarith) hL χ f‖ ≤ C₀ * ‖f‖)
    (π : HomogeneousY a k →L[ℝ] F) (R₀ : ℝ)
    (henergy : ∀ L : Radius, R₀ ≤ L.1 → ∀ w : FourierL2,
      -a * ‖expandingLowEnergy a k L.1 L.2 w‖ ^ 2 +
        (6 - 2 * a - k) * ‖expandingHighEnergy a k L.1 L.2 w‖ ^ 2 +
        2 * inner ℝ w (expandingLinearizedPotential a k L.1 ha ha1 (by linarith) L.2 m
          (cutoffProfileCoefficient a k ha1 (by linarith) χ hχ Qp hQp L) w) ≤
      -c * ‖w‖ ^ 2 + C * ‖expandingPhysicalBall a k L.1 R ha ha1 (by linarith) L.2 w‖ ^ 2)
    (hdecay : ∀ u : HomogeneousY a k, π u = 0 → ∀ t : Icc (0 : ℝ) T,
      ‖homogeneousLinearizedTrajectory a b k T ha ha1 (by linarith) hT m Q₀ u t‖ ≤
        D * Real.exp (-η * (t : ℝ)) * ‖u‖)
    (hsmall : escapedEnergyBound c (2 * η) 1
      (C * (‖homogeneousPhysicalCLM a k ha ha1 (by linarith)‖ * (D * C₀)) ^ 2) T < β ^ 2) :
    ∃ L₀ : ℝ, ∀ L : Radius, L₀ ≤ L.1 → ∀ f : FourierL2, ‖f‖ ≤ 1 →
      π (homogeneousLocalizationCLM a k L.1 ha ha1 (by linarith) L.2 χ f) = 0 →
      ‖expandingProfileTrajectory a b k L.1 T ha ha1 (by linarith) L.2 hT m Q hQ
        (sampledCutoffProfilePath a k L.1 T ha ha1 (by linarith) L.2 χ hχ Qp hQp)
        (fun t => hqb (expandingRadiusCurve L.1 T L.2 t)) f ⟨T, hT, le_rfl⟩‖ < β := by
  classical
  have hk8 : 8 < k := by linarith
  by_contra h
  push Not at h
  choose L hL f hf hker hbad using fun n : ℕ => h (max R₀ (n : ℝ))
  have hLinf : Tendsto (fun n => (L n).1) atTop atTop :=
    tendsto_atTop_mono (fun n => (le_max_right R₀ (n : ℝ)).trans (hL n))
      tendsto_natCast_atTop_atTop
  let q := fun n => sampledCutoffProfilePath a k (L n).1 T ha ha1 hk8 (L n).2 χ hχ Qp hQp
  have hq (n : ℕ) (t : Icc (0 : ℝ) T) : ‖q n t‖ ≤ Q :=
    hqb (expandingRadiusCurve (L n).1 T (L n).2 t)
  have hqp (t : Icc (0 : ℝ) T) (y : E) :
      Tendsto (fun n => expandingPhysicalContinuous a k (expandingRadius (L n).1 t)
        ha ha1 hk8 ((L n).2.trans (expandingRadius_ge (L n).1 t (L n).2 t.2.1)) (q n t) y)
        atTop (𝓝 (homogeneousPhysicalCLM a k ha ha1 hk8 Q₀ y)) := by
    rw [hQ₀]
    exact tendsto_sampledCutoffProfilePath_physical a k T ha ha1 hk8 χ hχ hχzero hχone
      Qp hQp (fun n => (L n).1) (fun n => (L n).2) hLinf t y
  have he (n : ℕ) (s : Icc (0 : ℝ) T) (w : FourierL2) :=
    henergy (expandingRadiusCurve (L n).1 T (L n).2 s)
      (((le_max_left R₀ (n : ℝ)).trans (hL n)).trans
        (expandingRadius_ge (L n).1 s (L n).2 s.2.1)) w
  have hs := expandingProfile_stable_sequence a b k T Q C₀ c C R D η β ha ha1 hk hT
    hQ hC₀ hc hC hD hβ m χ (1 / 2) (by norm_num) hχone hCb
    (fun n => (L n).1) (fun n => (L n).2) hLinf q hq f hf Q₀ π hker hqp he hdecay hsmall
  obtain ⟨n, hn⟩ := hs.exists
  exact (not_lt_of_ge (hbad n)) hn

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialMatchedStableTransferContour
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Stable contraction retaining its contour generator and decay -/

open Set Filter Topology
open scoped SchwartzMap ContDiff NNReal

namespace DefocusingNLS
open ProfileCertificate

local notation "E" => EuclideanSpace ℝ (Fin 12)
local notation "Radius" => {L : ℝ // 1 ≤ L}

attribute [local irreducible] homogeneousComplexLinearizedStep homogeneousStableCoordinates
  expandingProfileTrajectory

theorem radialMatched_exists_stable_transfer_with_contour_oai (hRou : RectangleRouche) :
    ∀ᶠ n in atTop, ∀ z : ProfileMatchingBall,
      (hX : HasRadialExterior (radialShootingNu (n + radialInnerShootingThreshold) z)
        (n + radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius)) →
      (hz : radialMatchingMap n z = 0) →
      ∀ (χ : 𝓢(E, ℂ)) (hχ : HasCompactSupport (χ : E → ℂ)),
      (∀ y : E, 1 ≤ ‖y‖ → χ y = 0) → (∀ y : E, ‖y‖ ≤ 1 / 2 → χ y = 1) →
      ∃ N : ℕ, ∃ hk10 : 10 < ((N + 1 : ℕ) : ℝ),
        let hk : 8 < ((N + 1 : ℕ) : ℝ) := lt_trans (by norm_num) hk10
        let a := radialShootingA n
        let ha := (radialShootingA_bounds n (profileMatchingParameter z)).1
        let ha1 := (radialShootingA_bounds n (profileMatchingParameter z)).2
        let b := radialShootingB (profileMatchingParameter z)
        let m := n + radialInnerShootingThreshold
        let Qp := radialMatchedCartesian n z
        let hQp := radialMatchedCartesian_contDiff n z hX hz
        ∃ q : HomogeneousY a ((N + 1 : ℕ) : ℝ),
          (∀ x : E, homogeneousPhysicalCLM a ((N + 1 : ℕ) : ℝ) ha ha1 hk q x = Qp x) ∧
          ∃ P : (HomogeneousY a ((N + 1 : ℕ) : ℝ) × HomogeneousY a ((N + 1 : ℕ) : ℝ)) →L[ℂ]
              (HomogeneousY a ((N + 1 : ℕ) : ℝ) × HomogeneousY a ((N + 1 : ℕ) : ℝ)),
            IsIdempotentElem P ∧ FiniteDimensional ℂ P.range ∧
            ∃ hcomm : ∀ t, Commute (homogeneousComplexLinearizedStep a b ((N + 1 : ℕ) : ℝ)
              ha ha1 hk m q t) P,
            HasSymmetryRangeGenerator
              (homogeneousComplexLinearizedStep a b ((N + 1 : ℕ) : ℝ) ha ha1 hk m q) P hcomm ∧
            ∃ D δ : ℝ, 0 < δ ∧
              (∀ t : ℝ≥0, ∀ v, P v = 0 →
                ‖homogeneousComplexLinearizedStep a b ((N + 1 : ℕ) : ℝ)
                  ha ha1 hk m q t v‖ ≤ D * Real.exp (-δ * (t : ℝ)) * ‖v‖) ∧
            ∃ Q : ℝ, ∃ hQ : 0 ≤ Q,
              ∃ hqb : ∀ L : Radius,
                ‖cutoffProfileCoefficient a (N + 1 : ℕ) ha1 hk χ hχ Qp hQp L‖ ≤ Q,
              ∀ β : ℝ, 0 < β → ∃ T₀ : ℝ, 0 ≤ T₀ ∧
                ∀ (T : ℝ) (hT : 0 ≤ T), T₀ ≤ T → ∃ L₀ : ℝ,
                  ∀ L : Radius, L₀ ≤ L.1 → ∀ f : FourierL2, ‖f‖ ≤ 1 →
                    homogeneousStableCoordinates a (N + 1 : ℕ) ha ha1 hk P
                      (homogeneousLocalizationCLM a (N + 1 : ℕ) L.1 ha ha1 hk L.2 χ f) = 0 →
                    ‖expandingProfileTrajectory a b (N + 1 : ℕ) L.1 T ha ha1 hk L.2 hT m Q hQ
                      (sampledCutoffProfilePath a (N + 1 : ℕ) L.1 T ha ha1 hk L.2 χ hχ Qp hQp)
                      (fun t => hqb (expandingRadiusCurve L.1 T L.2 t)) f
                      ⟨T, hT, le_rfl⟩‖ < β := by
  filter_upwards [radialMatched_exists_common_order hRou] with n hn
  intro z hX hz χ hχ hχzero hχone
  obtain ⟨N, hk10, q, hq, hg, hbound, c, hc, R, C, hC, he⟩ :=
    hn z hX hz χ hχ hχzero hχone
  let k : ℝ := (N + 1 : ℕ)
  have hk : 8 < k := lt_trans (by norm_num) hk10
  let a := radialShootingA n
  have ha := (radialShootingA_bounds n (profileMatchingParameter z)).1
  have ha1 := (radialShootingA_bounds n (profileMatchingParameter z)).2
  let b := radialShootingB (profileMatchingParameter z)
  let m := n + radialInnerShootingThreshold
  let Qp := radialMatchedCartesian n z
  have hQp := radialMatchedCartesian_contDiff n z hX hz
  obtain ⟨P, hP, hfin, hcomm, ⟨D, δ, hD, hδ, hdecay⟩, G, hG, hspec, hspan⟩ := hg
  obtain ⟨Q, hQ, hqb⟩ := hbound
  obtain ⟨C₀, hC₀, hCb⟩ := exists_homogeneousLocalization_bound a k ha ha1 hk χ
  let π := homogeneousStableCoordinates a k ha ha1 hk P
  let C₁ := C * (‖homogeneousPhysicalCLM a k ha ha1 hk‖ * (D * C₀)) ^ 2
  have hlim := tendsto_escapedEnergyBound c (2 * δ) 1 C₁ hc (by linarith)
  refine ⟨N, hk10, q, hq, P, hP, hfin, hcomm, ⟨G, hG, hspec, hspan⟩, D, δ, hδ, hdecay, Q, hQ, hqb, ?_⟩
  intro β hβ
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp
    (hlim.eventually (gt_mem_nhds (pow_pos hβ 2)))
  refine ⟨max 0 T₀, le_max_left _ _, ?_⟩
  intro T hT hTT
  have hsmall : escapedEnergyBound c (2 * δ) 1 C₁ T < β ^ 2 :=
    hT₀ T ((le_max_right 0 T₀).trans hTT)
  apply sampledCutoffProfile_uniform_stable_contraction a b k T Q C₀ c C R D δ β
    ha ha1 hk10 hT hQ hC₀ hc.le hC hD hβ m χ hχ hχzero hχone Qp hQp q hq hqb hCb π R he
  · intro u hu t
    exact homogeneousStableCoordinates_decay a k ha ha1 hk b m q P D δ hdecay T hT u hu t
  · exact hsmall

end DefocusingNLS

end OAI
end

theorem solution : type_of% @OAI.DefocusingNLS.radialMatched_exists_stable_transfer_with_contour_oai := @OAI.DefocusingNLS.radialMatched_exists_stable_transfer_with_contour_oai
