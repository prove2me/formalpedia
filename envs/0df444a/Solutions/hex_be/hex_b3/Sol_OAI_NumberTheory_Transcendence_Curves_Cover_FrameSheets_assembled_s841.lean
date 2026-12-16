-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheets.assembled_s841
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T11:45:36.5681+00:00
-- url     : https://prove2.me/submissions/1739e96b-09e6-4e2a-9914-63ea6b5dd3bb

import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Category.Grp.Preadditive
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Colimit.DirectLimit
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.FiveLemma
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Module.RingHom
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.AlgebraicGeometry.Sites.EtalePoint
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.AlgebraicTopology.SimplexCategory.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.Basic
import Mathlib.AlgebraicTopology.TopologicalSimplex
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.Normed.Algebra.Basic
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Dense
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Analysis.Normed.Ring.Ultra
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Elements
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
import Mathlib.CategoryTheory.Limits.Types.ColimitTypeFiltered
import Mathlib.CategoryTheory.MorphismProperty.Comma
import Mathlib.CategoryTheory.MorphismProperty.Limits
import Mathlib.CategoryTheory.Presentable.Directed
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.EReal.Operations
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Composition
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.FieldTheory.Separable
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeAbelianGroup
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.FreeGroup.GeneratorEquiv
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Bilinear
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Discriminant
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Etale.Descent
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Etale.Locus
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.Extension.Presentation.Core
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.IsTensorProduct
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.Kaehler.TensorProduct
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Polynomial.GaussNorm
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.GaussNorm
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.PowerSeries.PiTopology
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.QuasiFinite.Basic
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.RingHom.FaithfullyFlat
import Mathlib.RingTheory.RingHom.Finite
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.RingHom.Smooth
import Mathlib.RingTheory.RingHom.Unramified
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.RingTheory.Smooth.AdicCompletion
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.Smooth.Fiber
import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import Mathlib.RingTheory.TensorProduct.DirectLimitFG
import Mathlib.RingTheory.TensorProduct.IsBaseChangeRightExact
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.TotallySplit
import Mathlib.RingTheory.Trace.Basic
import Mathlib.RingTheory.Trace.Defs
import Mathlib.RingTheory.Unramified.Basic
import Mathlib.RingTheory.Unramified.Field
import Mathlib.RingTheory.Unramified.LocalStructure
import Mathlib.RingTheory.Valuation.ExtendToLocalization
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Completion
import Mathlib.Topology.Algebra.Group.Defs
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Algebra.Monoid.FunOnFinite
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Algebra.UniformRing
import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Homotopy.LocallyContractible
import Mathlib.Topology.Homotopy.Path
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.ZMod
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.LocalAtTarget
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Topology.SeparatedMap
import Mathlib.Topology.Sets.Opens
import Mathlib.Topology.Subpath
import Mathlib.Topology.UniformSpace.Matrix
import Mathlib.Topology.UniformSpace.Pi
import Mathlib.Topology.UnitInterval
import Definitions.hex_88.hex_30.Def_OAIQ841OZ008
import Definitions.hex_cc.hex_24.Def_OAIQ841OZ009
import Definitions.hex_01.hex_87.Def_OAIQ841OZ010
import Theorems.hex_56.hex_13.Thm_OAI_NumberTheory_Transcendence_Curves_CurveTopo_assembled_s841
import Theorems.hex_e2.hex_b4.Thm_OAI_NumberTheory_Transcendence_Curves_ProGalois_assembled_s841

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Algebra
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFiniteTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Regular forms on affine curves, and their classes

* Calculus of regular differentials `omegaMap` etc for maps of curves
* Pullback of classes `HdR.map` and change of field `HdR.isBaseChange`
* Stability of `SmoothCurve` under étale extensions and base change
-/

section
noncomputable section

open KaehlerDifferential TensorProduct

namespace OAI.NumberTheory.Transcendence.Curves

variable {k A B C : Type*} [Field k]
variable [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] [CommRing C] [Algebra k C]

section Pushout

variable (k K A B : Type*) [Field k] [Field K] [CommRing A] [CommRing B]
  [Algebra k K] [Algebra k A] [Algebra k B] [Algebra K B] [Algebra A B]
  [IsScalarTower k K B] [IsScalarTower k A B]

attribute [local instance] SMulCommClass.of_commMonoid

lemma SmoothCurve.of_isPushout [Algebra.IsPushout k K A B] [SmoothCurve k A] :
    SmoothCurve K B := by
  let := Algebra.Smooth.of_equiv (Algebra.IsPushout.equiv k K A B)
  constructor
  funext x
  rw [Module.rankAtStalk_eq_of_equiv (tensorKaehlerEquiv k K A B).symm,
    Module.rankAtStalk_baseChange x, SmoothCurve.rankAtStalk]
  rfl

end Pushout

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
instance instSmoothCurveTensorProduct (K : Type*) [Field K] [Algebra k K] [SmoothCurve k A] :
    SmoothCurve K (K ⊗[k] A) :=
  SmoothCurve.of_isPushout k K A _

end OAI.NumberTheory.Transcendence.Curves
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Cover_Splitting
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge.Pair.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.instCoeFunForallCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.Line.cuspAlgebra _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBPR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBQR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.instAwaySCarrierB _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instAlgebraRComplexA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instCommRingA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFiniteTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFreeTWords _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunAffFrameForallForallSolEquiv _root_.OAI.NumberTheory.Transcendence.Sol.instPlotsComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.expand_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.map_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.rescale_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.WMap_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.kBasis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.ofFactor_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.regHom_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.coe_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.reindex_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.reindex_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.reindex_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.repr_self _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Transfer.constantCoeff_series _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Wpoly_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.chi_zero_index _root_.OAI.NumberTheory.Transcendence.Curves.Cover.coe_proj _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_taylor _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_τ _root_.OAI.NumberTheory.Transcendence.Curves.Cover.directSection_coe _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.hasse_zero _root_.OAI.NumberTheory.Transcendence.Curves.Cover.lowerFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiberOf_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_of _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proj_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pullFiber_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.push_lowerFiberOver _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectralAt_neg _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectral_neg _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_ofEq _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.δ_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.τ_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.ω_symm_D _root_.OAI.NumberTheory.Transcendence.Curves.Cover.ω_δ _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.point_apply _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_refl _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_symm _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_trans _root_.OAI.NumberTheory.Transcendence.Curves.GM.base_t _root_.OAI.NumberTheory.Transcendence.Curves.GM.d_eq _root_.OAI.NumberTheory.Transcendence.Curves.GM.expPath_val _root_.OAI.NumberTheory.Transcendence.Curves.GM.pt_t _root_.OAI.NumberTheory.Transcendence.Curves.GM.val_ne_zero _root_.OAI.NumberTheory.Transcendence.Curves.HdR.formIntegral_apply _root_.OAI.NumberTheory.Transcendence.Curves.HdR.integral_classOf _root_.OAI.NumberTheory.Transcendence.Curves.Line.algebraMap_mem_Bdd _root_.OAI.NumberTheory.Transcendence.Curves.Line.baseEval_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.coe_solEquiv _root_.OAI.NumberTheory.Transcendence.Curves.Line.poly_algebraMap _root_.OAI.NumberTheory.Transcendence.Curves.Line.subst_t _root_.OAI.NumberTheory.Transcendence.Curves.Projection.z_restrict _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.mulPunct_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.shift_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.up_apply _root_.OAI.NumberTheory.Transcendence.Curves.holMat_cast _root_.OAI.NumberTheory.Transcendence.Curves.holMat_refl _root_.OAI.NumberTheory.Transcendence.Curves.holMat_symm _root_.OAI.NumberTheory.Transcendence.Curves.poleEquiv_symm_t _root_.OAI.NumberTheory.Transcendence.Curves.polePt_t _root_.OAI.NumberTheory.Transcendence.Curves.reflectSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.cast _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.single_d _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.slot_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.EtRoot.lift_root _root_.OAI.NumberTheory.Transcendence.EtSite.ev_apply _root_.OAI.NumberTheory.Transcendence.EtSite.res_apply _root_.OAI.NumberTheory.Transcendence.EtSite.tensor_apply _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_refl _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_trans _root_.OAI.NumberTheory.Transcendence.Sol.Conj.conj _root_.OAI.NumberTheory.Transcendence.Sol.coe_restrictC _root_.OAI.NumberTheory.Transcendence.Sol.conj_apply _root_.OAI.NumberTheory.Transcendence.Sol.extend_apply _root_.OAI.NumberTheory.Transcendence.Sol.liftAway_apply _root_.OAI.NumberTheory.Transcendence.Sol.ofPi_symm_eval _root_.OAI.NumberTheory.Transcendence.Sol.ofPt_apply _root_.OAI.NumberTheory.Transcendence.Sol.ofPt_pt _root_.OAI.NumberTheory.Transcendence.Sol.polynomialEquiv_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialHomeo_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialHomeo_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.ptHomeo_apply_val _root_.OAI.NumberTheory.Transcendence.Sol.ptHomeo_symm_apply_apply _root_.OAI.NumberTheory.Transcendence.Sol.pt_map _root_.OAI.NumberTheory.Transcendence.Sol.pt_ptHomeo_symm _root_.OAI.NumberTheory.Transcendence.Sol.restrict_apply _root_.OAI.NumberTheory.Transcendence.Sol.restrict_awayHomeo_symm _root_.OAI.NumberTheory.Transcendence.Sol.restrict_liftAway _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_comp_left _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_comp_right _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_tmul _root_.OAI.NumberTheory.Transcendence.Sol.toRingHom_pt _root_.OAI.NumberTheory.Transcendence.Sol.val_awayHomeo
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Splittings of finite étale algebras

Given points over a fixed map R→S, evaluation at these points is a
candidate splitting. We collect criteria and formulas, particularly
with S a field. We also give a trace criterion for étaleness.

For covers, use `A.IsSplitting x` (over an arbitrary target ring) where
`x` enumerates fiber points. In particular over an algebraically closed field
use `A.isSplitting` for the identity enumeration; or over any field use
`IsSplitting.of_injective` / `isSplitting_of_card`. Methods include
`trace`, `charpoly`, `basis`, `matrix_mul` and `idempotent_zero`.
`A.traceDual b` is the dual basis for the trace pairing; `A.dual b` then
gives access to the generic API in `EtaleTrace.Dual`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence
open Module Polynomial

variable {R A S B K : Type} [CommRing R] [CommRing A] [CommRing S]
  [CommRing B] [Field K] [Algebra R A] [Algebra S B]
  {σ : R →+* S} {τ : R →+* K}

open scoped Matrix
variable {I J : Type}

namespace EtaleTrace

namespace Dual

variable {b c : Basis I R A} (d : Dual b c)
include d

theorem symm : Dual c b := by
  classical
  rw [dual_iff] at *
  intro i j
  rw [mul_comm, d, eq_comm (a := j)]

theorem ext {a a' : A} (h : ∀ y, Algebra.trace R A (a * y) = Algebra.trace R A (a' * y)) :
    a = a' :=
  b.repr.injective <| Finsupp.ext fun i => by rw [← d.trace, ← d.trace]; exact h _

theorem transpose (a : A) (i j : I) :
    b.repr (a * b i) j = c.repr (a * c j) i := by
  rw [← d.trace, ← d.symm.trace, mul_right_comm]

variable [Fintype I]

theorem sum_mul : ∑ i, b i * c i = 1 := by
  classical
  refine d.ext fun y => ?_
  rw [one_mul]
  conv_lhs =>
    rw [Finset.sum_mul, map_sum]
    arg 2; ext i
    rw [mul_comm, ← mul_assoc, d.trace]
  rw [Algebra.trace_eq_matrix_trace b y]
  simp [Matrix.trace, Algebra.leftMulMatrix_eq_repr_mul]

/-- Casimir commutation, tested on an arbitrary bilinear function. -/
theorem casimir {V : Type} [AddCommMonoid V] [Module R V]
    (f : A →ₗ[R] A →ₗ[R] V) (a : A) :
    ∑ i, f (a * b i) (c i) = ∑ i, f (b i) (a * c i) := by
  conv_lhs =>
    arg 2; ext i
    rw [← b.sum_repr (a * b i)]
  conv_rhs =>
    arg 2; ext i
    rw [← c.sum_repr (a * c i)]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, d.transpose]
  rw [Finset.sum_comm]

open KaehlerDifferential

/-- Evaluating the Casimir tests equality of points. -/
theorem eq_mul (x y : Sol σ A) (a : A) :
    (∑ i, x (b i) * y (c i)) * x a = (∑ i, x (b i) * y (c i)) * y a := by
  let := σ.toAlgebra
  let f : A →ₗ[R] A →ₗ[R] S := LinearMap.mk₂ R (fun a b => x a * y b)
    (fun _ _ _ => by simp [add_mul])
    (fun _ _ _ => by rw [Sol.map_smul, mul_assoc, Algebra.smul_def]; rfl)
    (fun _ _ _ => by simp [mul_add])
    (fun _ _ _ => by rw [Sol.map_smul, mul_left_comm, Algebra.smul_def]; rfl)
  have e : ∑ i, x (a * b i) * y (c i) = ∑ i, x (b i) * y (a * c i) := d.casimir f a
  simpa only [Finset.sum_mul, Finset.mul_sum, map_mul, mul_assoc, mul_comm, mul_left_comm] using e

theorem dot_self (x : Sol σ A) : ∑ i, x (b i) * x (c i) = 1 := by
  simp only [← map_mul, ← map_sum, d.sum_mul, map_one]

theorem idempotent (x y : Sol σ A) : IsIdempotentElem (∑ i, x (b i) * y (c i)) := by
  unfold IsIdempotentElem
  conv_lhs =>
    rw [Finset.mul_sum]
    arg 2; ext i
    rw [← mul_assoc, d.eq_mul x y (b i), mul_assoc]
  rw [← Finset.mul_sum, d.dot_self, mul_one]

theorem dot_zero [IsDomain S] {x y : Sol σ A} (h : x ≠ y) :
    ∑ i, x (b i) * y (c i) = 0 :=
  by_contra fun hn => h (Sol.ext fun a => mul_left_cancel₀ hn (d.eq_mul x y a))

end Dual

end EtaleTrace

namespace Sol.IsSplitting

variable [Fintype I] {x : I → Sol σ A} (h : Sol.IsSplitting x)
  {b c : Basis J R A} (d : EtaleTrace.Dual b c)

include h d

theorem dot [DecidableEq I] [Fintype J] (i i' : I) :
    ∑ j, x i (b j) * x i' (c j) = if i = i' then 1 else 0 := by
  have e := congrFun ((h.basis b).sum_repr (Pi.single i' 1)) i
  simp [Finset.sum_apply, h.repr d, Pi.single_apply] at e
  simpa only [mul_comm] using e

end Sol.IsSplitting

variable [Module.Free R A] [Module.Finite R A]

theorem IsChange.norm {f : A →+* B} (h : IsChange σ f) (a : A) :
    σ (Algebra.norm R a) = Algebra.norm S (f a) := by
  classical
  let b := Free.chooseBasis R A
  rw [Algebra.norm_eq_matrix_det b, Algebra.norm_eq_matrix_det (h.basis b),
    h.leftMulMatrix, RingHom.map_det]
  rfl

namespace Sol.IsSplitting

variable {x : I → Sol σ A} (h : Sol.IsSplitting x)
include h

theorem idempotent_zero [IsDomain R] [Nontrivial S] {a : A}
    (ha : IsIdempotentElem a) (hx : ∀ i, x i a = 0) : a = 0 := by
  have hn : σ (Algebra.norm R (1 - a)) = 1 := by
    have : evalMap x (1 - a) = 1 := by ext; rw [evalMap_apply]; simp [hx]
    rw [h.isChange.norm, this, map_one]
  have hn' : Algebra.norm R (1 - a) ≠ 0 :=
    fun e => zero_ne_one (by rwa [e, map_zero] at hn)
  rw [Algebra.norm_apply, ne_eq, LinearMap.det_eq_zero_iff_ker_ne_bot,
    not_ne_iff, LinearMap.ker_eq_bot] at hn'
  apply hn'
  change (1 - a)*a = (1 - a)*0
  simp [sub_mul, ha.eq]

end Sol.IsSplitting
end OAI.NumberTheory.Transcendence

/-! ## Specialization to covers -/

namespace OAI.NumberTheory.Transcendence.Curves.Cover

open Module Polynomial

variable {k K : Type} [Field k] [Field K] {L : Line k} (A : Cover L)
  {S : Type} [CommRing S] {ι : k →+* S} {z : S}
  {I J : Type}

variable {A}

namespace IsSplitting

variable {x : I → A.Fiber ι z} (h : A.IsSplitting x)

include h

theorem idempotent_zero [Nontrivial S] {a : A}
    (ha : IsIdempotentElem a) (hx : ∀ i, (x i).val a = 0) : a = 0 :=
  h.sol.idempotent_zero ha hx

variable [Fintype I]

theorem trace (a : A) :
    L.eval ι z h.good (Algebra.trace L.R A a) = ∑ i, (x i).val a :=
  h.sol.trace a

theorem dot [DecidableEq I] [Fintype J] (b : Basis J L.R A) (i i' : I) :
    ∑ j, (x i).val (b j) * (x i').val (A.traceDual b j) =
      if i = i' then 1 else 0 :=
  h.sol.dot (A.dual b) i i'

end IsSplitting

end OAI.NumberTheory.Transcendence.Curves.Cover

namespace OAI.NumberTheory.Transcendence.Curves

open Polynomial

variable {k K : Type} [Field k] [Field K]
  {L : Line k} {U : Set K}

theorem Line.zero_of_eval (L : Line k) (τ : k →+* K) {a : L.R}
    (hU : U.Infinite)
    (h : ∀ z ∈ U, ∀ hz, L.eval τ z hz a = 0) : a = 0 := by
  obtain ⟨n,f,hf⟩ := IsLocalization.Away.surj L.d a
  have H : (f * L.d).map τ = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply hU.mono
    intro z hz
    rw [Set.mem_ofPred, IsRoot, eval_map, eval₂_mul]
    by_cases he : L.d.eval₂ τ z = 0
    · rw [he, mul_zero]
    have u := congrArg (L.eval τ z (Ne.isUnit he)) hf
    rw [map_mul, h z hz, zero_mul, L.sol_poly, L.eval_t] at u
    rw [← u, zero_mul]
  have : f = 0 := by simpa [L.ne] using H
  rw [this, map_zero] at hf
  exact (mul_eq_zero.mp hf).resolve_right (L.d_unit.pow _).ne_zero

namespace Cover

variable (A : Cover L) (τ : k →+* K) [IsAlgClosed K]

theorem eq_of_eval (hU : U.Infinite) {a b : A}
    (h : ∀ p : A.Pt τ, A.z p ∈ U → p a = p b) : a = b := by
  refine (A.dual A.basis).ext fun y => sub_eq_zero.mp
    (L.zero_of_eval τ hU (fun z hz hu => ?_))
  rw [map_sub, (A.isSplitting hu.ne_zero).trace, (A.isSplitting hu.ne_zero).trace,
    sub_eq_zero]
  exact Finset.sum_congr rfl fun p _ => by
    rw [map_mul, map_mul, h p.val (p.property.symm ▸ hz)]

theorem pt_ext {a b : A} (h : ∀ p : A.Pt τ, p a = p b) : a = b :=
  A.eq_of_eval τ Set.infinite_univ (fun p _ => h p)

end Cover
end OAI.NumberTheory.Transcendence.Curves
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_SolMaps
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge.Pair.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunAffFrameForallForallSolEquiv _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Principal and finite maps on affine points

* Points of localizations and the corresponding open embedding
* Properness and finite fibres for finite algebra extensions
-/

section
noncomputable section

open Topology Filter

namespace OAI.NumberTheory.Transcendence.Sol

variable {R A B L : Type*} [CommRing R] [CommRing A] [CommRing B] [CommRing L]
  [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B]

section Away
variable (B) {ι : R →+* L} (s : A) [IsLocalization.Away s B]

variable {B}

theorem range_restrict_away :
    Set.range (restrict A (ι := ι) (B := B)) = {x | IsUnit (x s)} :=
  Set.ext fun x => ⟨by rintro ⟨q,rfl⟩; exact q.restrict_isUnit s,
    fun h => ⟨x.liftAway B s h, restrict_liftAway ..⟩⟩

end Away

open Analytic

end OAI.NumberTheory.Transcendence.Sol
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_ShrinkSpec
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge.Pair.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.instFunLikeCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.instRingHomClassCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.instCoeFunForallCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.Line.cuspAlgebra _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instAwayHMulSQPR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBPR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBQR _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instAlgebraRComplexA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instCommRingA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.U_locPathConnectedSpace _root_.OAI.NumberTheory.Transcendence.Curves.U_pathConnectedSpace _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunAffFrameForallForallSolEquiv _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Curves.Continuation.System.backward_coe _root_.OAI.NumberTheory.Transcendence.Curves.Continuation.System.forward_coe _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.expand_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.map_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.rescale_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.WMap_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.basis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.coe_toRingHom _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.comp_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.compare_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.compare_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.equiv_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.equiv_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.fiber_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.fiber_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.hom_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.homeo_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.homeo_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.id_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.kBasis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.lift_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.map_L _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.map_base _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.map_poly _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.map_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.ofEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.ofEquiv_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.ofFactor_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_symm_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.regHom_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.z_homeo _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.z_homeo_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.z_pt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.z_pt_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.coe_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.reindex_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.reindex_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.reindex_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.repr_self _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.IsSplitting.basis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Transfer.constantCoeff_series _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Wpoly_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.chi_zero_index _root_.OAI.NumberTheory.Transcendence.Curves.Cover.coe_proj _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_taylor _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_τ _root_.OAI.NumberTheory.Transcendence.Curves.Cover.deg_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.directSection_coe _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.hasse_zero _root_.OAI.NumberTheory.Transcendence.Curves.Cover.lowerFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiberOf_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.natDegree_charpoly _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_of _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proj_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pullFiber_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.push_lowerFiberOver _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectralAt_neg _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectral_neg _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_ofEq _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.δ_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.τ_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.ω_symm_D _root_.OAI.NumberTheory.Transcendence.Curves.Cover.ω_δ _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.point_apply _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_refl _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_symm _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_trans _root_.OAI.NumberTheory.Transcendence.Curves.GM.base_t _root_.OAI.NumberTheory.Transcendence.Curves.GM.expPath_val _root_.OAI.NumberTheory.Transcendence.Curves.GM.pt_t _root_.OAI.NumberTheory.Transcendence.Curves.GM.val_ne_zero _root_.OAI.NumberTheory.Transcendence.Curves.HdR.formIntegral_apply _root_.OAI.NumberTheory.Transcendence.Curves.HdR.integral_classOf _root_.OAI.NumberTheory.Transcendence.Curves.Kernel.Carrier.rebase_loop _root_.OAI.NumberTheory.Transcendence.Curves.Kernel.mem_core _root_.OAI.NumberTheory.Transcendence.Curves.Line.baseEval_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.coe_solEquiv _root_.OAI.NumberTheory.Transcendence.Curves.Line.subst_t _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.mulPunct_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.shift_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.up_apply _root_.OAI.NumberTheory.Transcendence.Curves.direct_refl _root_.OAI.NumberTheory.Transcendence.Curves.holMat_cast _root_.OAI.NumberTheory.Transcendence.Curves.holMat_refl _root_.OAI.NumberTheory.Transcendence.Curves.holMat_symm _root_.OAI.NumberTheory.Transcendence.Curves.poleEquiv_symm_t _root_.OAI.NumberTheory.Transcendence.Curves.polePt_t _root_.OAI.NumberTheory.Transcendence.Curves.reflectSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.cast _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.single_d _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.slot_apply _root_.OAI.NumberTheory.Transcendence.Curves.toU_coe _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.EtRoot.lift_root _root_.OAI.NumberTheory.Transcendence.EtSite.ev_apply _root_.OAI.NumberTheory.Transcendence.EtSite.res_apply _root_.OAI.NumberTheory.Transcendence.EtSite.tensor_apply _root_.OAI.NumberTheory.Transcendence.IsChange.sol_apply _root_.OAI.NumberTheory.Transcendence.IsChange.sol_symm_apply _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_refl _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_trans _root_.OAI.NumberTheory.Transcendence.Sol.Conj.conj _root_.OAI.NumberTheory.Transcendence.Sol.IsSplitting.basis_apply _root_.OAI.NumberTheory.Transcendence.Sol.conj_apply _root_.OAI.NumberTheory.Transcendence.Sol.evalMap_apply _root_.OAI.NumberTheory.Transcendence.Sol.extend_apply _root_.OAI.NumberTheory.Transcendence.Sol.ofPi_symm_eval _root_.OAI.NumberTheory.Transcendence.Sol.ofPt_apply _root_.OAI.NumberTheory.Transcendence.Sol.ofPt_pt _root_.OAI.NumberTheory.Transcendence.Sol.ptHomeo_apply_val _root_.OAI.NumberTheory.Transcendence.Sol.ptHomeo_symm_apply_apply _root_.OAI.NumberTheory.Transcendence.Sol.pt_map _root_.OAI.NumberTheory.Transcendence.Sol.pt_ptHomeo_symm _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_comp_left _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_comp_right _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_tmul _root_.OAI.NumberTheory.Transcendence.Sol.toRingHom_pt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Shrinking an affine curve

For a smooth affine curve over a field of characteristic zero we need
cofinal charts by finite étale covers of punctured lines. We state the
projection and navigation specifications here:

* `Shrinking.projection`: a finite projection étale over 0, taking prescribed
  closed points to 0. Over a punctured line, this gives the desired cover.
* `Shrinking.inside`: basis of principal neighbourhoods of cover type.
* `CurveTopo`: charts, and lifting paths up to homotopy upon deleting finitely
  many points.
* `CurveConn`: comparison of geometric and analytic connectivity.

Also provides APIs for points, projection on complex points and so forth.
-/

section
noncomputable section

open Polynomial TensorProduct

namespace OAI.NumberTheory.Transcendence.Curves

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]

namespace Projection

variable (P : Projection k A)

variable {K : Type} [Field K] {ι : k →+* K}

lemma apply_s (x : Sol ι A) :
    x P.s = P.L.d.eval₂ ι (P.z x) := by
  let := ι.toAlgebra
  change Sol.equivAlgHom x (aeval _ _) = aeval (P.z x) _
  rw [← aeval_algHom_apply]; rfl

lemma ne_zero_of_z {x : Sol ι A} (h : P.z x = 0) : x P.s ≠ 0 := by
  rw [P.apply_s, h, ← map_zero ι, eval₂_at_apply]
  exact ι.injective.ne P.good

section

variable [Algebra k[X] A] [IsScalarTower k k[X] A]

private lemma z_eq (h : algebraMap k[X] A X = P.t) :
    P.z (ι := ι) = Sol.polynomialEquiv ι ∘ Sol.restrict k[X] := by
  funext x
  simp only [z, Function.comp_apply, Sol.polynomialEquiv_apply, Sol.restrict_apply, h]

end

lemma finite_fiber (a : K) : {x : Sol ι A | P.z x = a}.Finite := by
  let := (aeval (R := k) P.t).toRingHom.toAlgebra
  let : IsScalarTower k k[X] A := .of_algebraMap_eq (fun a => (aeval P.t |>.commutes a).symm)
  let : Module.Finite k[X] A := P.finite
  simp_rw [P.z_eq (aeval_X ..), Function.comp_apply, ← Equiv.eq_symm_apply]
  exact Sol.finite_restrictFiber ..

variable (σ : k →+* ℂ)

lemma mem_poles (x : Sol σ A) : P.z x ∈ P.L.poles σ ↔ x P.s = 0 := by
  rw [P.apply_s, P.L.mem_poles]

lemma range_restrict :
    Set.range (Sol.restrict A (ι := σ) (B := P.B)) = P.z ⁻¹' U (P.L.poles σ) := by
  rw [Sol.range_restrict_away P.s]
  ext; simp [P.mem_poles]

lemma finite_compl :
    (Set.range (Sol.restrict A (ι := σ) (B := P.B)))ᶜ.Finite := by
  rw [P.range_restrict, ← Set.preimage_compl, U, compl_compl]
  exact (P.L.poles σ).finite_toSet.preimage' fun z _ => P.finite_fiber z

end Projection

open Analytic Topology

end OAI.NumberTheory.Transcendence.Curves
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Shared_FieldDerivation
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.algebraIntegers _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Derivations of field extensions in characteristic zero

Shared utility (exponential papers: the right-equivariant tangent
argument). The main result `derivation_of_independent` solves arbitrarily
prescribed increments on an algebraically independent family. Conversely,
elements algebraic over that family have their increments uniquely
determined.

This file includes, with modifications (module/import changes, universe
generality, namespace, additional results), sections lines 452–489 and
547–643 of

OAI/LinearAlgebra/MatrixExponent/Rectangle/Verification/Geometry/Jacobian.lean
(openai/math, commit 231fff3d84657fd4e36282e32c099d048bbe6b68);
Apache 2.0, see LICENSE.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.FieldDerivation

/-!
# Lifting values on independent elements to dual numbers

A field of characteristic zero is formally smooth over any subfield.
It is also formally smooth over the polynomial subalgebra generated
by independent elements, since passing to its fraction field is a
localization. Consequently we can specify first-order increments
on the generators and on the coefficient field simultaneously.
-/

private theorem smooth (K E : Type*) [Field K] [Field E] [Algebra K E] [CharZero E] :
    Algebra.FormallySmooth K E := by
  obtain ⟨ι, x, hx⟩ := exists_isTranscendenceBasis' K E
  have := hx.isAlgebraic_field
  exact Algebra.FormallySmooth.of_algebraicIndependent_of_isSeparable hx.1

private theorem section_of_smooth {A E : Type*} [CommRing A] [Field E] [Algebra A E]
    [Algebra.FormallySmooth A E] (q : A →+* TrivSqZeroExt E E)
    (hq : ∀ a, (q a).fst = algebraMap A E a) :
    ∃ f : E →+* TrivSqZeroExt E E, (∀ a, (f a).fst = a) ∧
      ∀ a : A, f (algebraMap A E a) = q a := by
  let : Algebra A (TrivSqZeroExt E E) := q.toAlgebra
  let π : TrivSqZeroExt E E →ₐ[A] E :=
    { (TrivSqZeroExt.fstHom E E E).toRingHom with commutes' := hq }
  have ep : Function.Surjective π := fun x => ⟨(x, 0), rfl⟩
  have hn : IsNilpotent (RingHom.ker π) := ⟨2, TrivSqZeroExt.kerIdeal_sq E E⟩
  let f := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id A E) π ep hn
  exact ⟨f.toRingHom, Algebra.FormallySmooth.liftOfSurjective_apply _ π ep hn, f.commutes⟩

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem lift_independent {K E : Type*} [Field K] [Field E] [Algebra K E] [CharZero E]
    {ι : Type*} {x : ι → E} (hx : AlgebraicIndependent K x) (v : ι → E)
    (d : K →+* TrivSqZeroExt E E) (hd : ∀ a, (d a).fst = algebraMap K E a) :
    ∃ f : E →+* TrivSqZeroExt E E, (∀ a, (f a).fst = a) ∧
      (∀ a : K, f (algebraMap K E a) = d a) ∧ ∀ i, (f (x i)).snd = v i := by
  let A := Algebra.adjoin K (Set.range x)
  let L := IntermediateField.adjoin K (Set.range x)
  have : Algebra.FormallySmooth A L := .of_isLocalization (nonZeroDivisors A)
  have : Algebra.FormallySmooth L E := smooth L E
  have : Algebra.FormallySmooth A E := .comp A L E
  let y : ι → TrivSqZeroExt E E := fun i => (x i, v i)
  let φ := MvPolynomial.eval₂Hom d y
  have hC (r : K) : φ (MvPolynomial.C r) = d r := MvPolynomial.eval₂Hom_C d y r
  have hX (i : ι) : φ (MvPolynomial.X i) = y i := MvPolynomial.eval₂Hom_X' d y i
  let π := (TrivSqZeroExt.fstHom E E E).toRingHom
  have hh : π.comp φ = (MvPolynomial.aeval x).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simpa [hC, π] using hd a
    · intro i
      simp [hX, π, y]
      rfl
  let q : A →+* TrivSqZeroExt E E := φ.comp hx.aevalEquiv.symm.toRingHom
  have eval (p : MvPolynomial ι K) : q (hx.aevalEquiv p) = φ p := by
    change φ (hx.aevalEquiv.symm (hx.aevalEquiv p)) = _
    rw [AlgEquiv.symm_apply_apply]
  have hq (a : A) : (q a).fst = algebraMap A E a := by
    obtain ⟨p, rfl⟩ := hx.aevalEquiv.surjective a
    rw [eval, hx.algebraMap_aevalEquiv]
    exact DFunLike.congr_fun hh p
  obtain ⟨f, hf, hf'⟩ := section_of_smooth q hq
  have hp (p : MvPolynomial ι K) : f (MvPolynomial.aeval x p) = φ p := by
    rw [← hx.algebraMap_aevalEquiv, hf', eval]
  refine ⟨f, hf, ?_, ?_⟩
  · intro a
    simpa [hC] using hp (MvPolynomial.C a)
  · intro i
    simpa [hX, y] using congrArg TrivSqZeroExt.snd (hp (MvPolynomial.X i))

/-! # Independent coordinates and derivations of field extensions -/

section

variable {F K E : Type*} [Field F] [Field K] [Field E] [Algebra K E] [CharZero E]

/-- Prescribe increments over an arbitrary derivation on the coefficient field. -/
theorem extend_derivation [Algebra F K] [Algebra F E] [IsScalarTower F K E]
    {ι : Type*} {x : ι → E} (h : AlgebraicIndependent K x) (D : Derivation F K K) (v : ι → E) :
    ∃ D' : Derivation F E E, (∀ a, D' (algebraMap K E a) = algebraMap K E (D a)) ∧
      ∀ i, D' (x i) = v i := by
  obtain ⟨f, hf, hc, hi⟩ := lift_independent h v (prolong D) (fun _ => rfl)
  have extend (x : K) : (f (algebraMap K E x)).snd = algebraMap K E (D x) := by rw [hc]; rfl
  have hz (a : F) : (f (algebraMap F E a)).snd = 0 := by
    rw [IsScalarTower.algebraMap_apply F K E, extend, D.map_algebraMap, map_zero]
  exact ⟨extract f hf hz, extend, hi⟩

/-- The infinitesimal increments of an independent family may be prescribed arbitrarily. -/
theorem derivation_of_independent {ι : Type*} {x : ι → E}
    (hx : AlgebraicIndependent K x) (v : ι → E) :
    ∃ D : Derivation K E E, ∀ i, D (x i) = v i := by
  obtain ⟨D, _, h⟩ := extend_derivation hx (0 : Derivation K K K) v
  exact ⟨D, h⟩

/-! ## Uniqueness and converses -/

variable {y : E}

theorem deriv_zero_of_isAlgebraic (D : Derivation K E E) (h : IsAlgebraic K y) :
    D y = 0 := by
  have : CharZero K := CharZero.of_module E
  have hsep := (minpoly.irreducible h.isIntegral).separable
  have hp := D.map_aeval (minpoly K y) y
  rw [minpoly.aeval, map_zero, smul_eq_mul] at hp
  exact (mul_eq_zero.mp hp.symm).resolve_left (hsep.aeval_derivative_ne_zero (minpoly.aeval ..))

theorem isAlgebraic_iff_deriv_zero : IsAlgebraic K y ↔ ∀ D : Derivation K E E, D y = 0 := by
  refine ⟨fun h D => deriv_zero_of_isAlgebraic D h, fun h => ?_⟩
  by_contra hy
  have hyt : AlgebraicIndependent K (fun _ : Unit => y) :=
    algebraicIndependent_unique_type_iff.mpr hy
  obtain ⟨D, hD⟩ := derivation_of_independent hyt (fun _ => 1)
  exact zero_ne_one ((h D).symm.trans (hD ()))

open IntermediateField

end

end OAI.NumberTheory.Transcendence.FieldDerivation
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Shrink
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instSubsingletonPPlaceRat _root_.OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge.Pair.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.instFunLikeCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.instRingHomClassCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.instCoeFunForallCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Line.cuspAlgebra _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instAwayHMulSQPR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBPR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBQR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instAlgebraRComplexA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instCommRingA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFiniteTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFreeTWords _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.instNonemptyCarry _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunAffFrameForallForallSolEquiv _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.expand_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.map_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.rescale_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.WMap_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.basis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.coe_toRingHom _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.comp_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.compare_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.compare_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.equiv_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.equiv_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.fiber_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.fiber_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.hom_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.homeo_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.homeo_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.id_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.kBasis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.lift_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.map_L _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.map_base _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.map_poly _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.map_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.ofEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.ofEquiv_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.ofFactor_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_symm_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.regHom_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.z_homeo _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.z_homeo_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.z_pt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.z_pt_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.coe_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.reindex_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.reindex_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.reindex_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.repr_self _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.IsSplitting.basis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Transfer.constantCoeff_series _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Wpoly_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.chi_zero_index _root_.OAI.NumberTheory.Transcendence.Curves.Cover.coe_proj _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_taylor _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_τ _root_.OAI.NumberTheory.Transcendence.Curves.Cover.deg_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.directSection_coe _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.hasse_zero _root_.OAI.NumberTheory.Transcendence.Curves.Cover.lowerFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiberOf_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.natDegree_charpoly _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_of _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proj_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pullFiber_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.push_lowerFiberOver _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectralAt_neg _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectral_neg _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_ofEq _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.δ_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.τ_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.ω_symm_D _root_.OAI.NumberTheory.Transcendence.Curves.Cover.ω_δ _root_.OAI.NumberTheory.Transcendence.Curves.GM.d_eq _root_.OAI.NumberTheory.Transcendence.Curves.Line.Change.hom_base _root_.OAI.NumberTheory.Transcendence.Curves.Line.Change.hom_poly _root_.OAI.NumberTheory.Transcendence.Curves.Line.Change.hom_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.algebraMap_mem_Bdd _root_.OAI.NumberTheory.Transcendence.Curves.Line.baseEval_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.coe_solEquiv _root_.OAI.NumberTheory.Transcendence.Curves.Line.poly_algebraMap _root_.OAI.NumberTheory.Transcendence.Curves.Line.subst_t _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.mulPunct_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.shift_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.up_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Finite projection

We prove the shrinking specifications for smooth affine curves in characteristic zero:

1. Start with any finite projection (Noether normalization) and replace it by a high
power plus a low-order correction so as to kill the given closed points. Call this t.
2. Use CRT to find a function g vanishing simply at all zeros of t.
3. The function t^N + c g is again finite if N sufficiently large.
4. Choose c so all zeros are simple, by generic smoothness. The argument uses a
product of residue fields to capture putative bad zeros at every c simultaneously.
Differentiating the pencil in that product yields dc = 0 away from base locus, so
the tuple c would be algebraic, impossible.
5. Use Jacobi–Zariski for étaleness, then shrink target.
-/

open KaehlerDifferential TensorProduct Polynomial

namespace OAI.NumberTheory.Transcendence.Curves
namespace ProjectionProof

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]

section

variable {R : Type} [CommRing R]

lemma exists_residue_injective [IsDomain R] [Algebra k R] (f : R →ₐ[k] A)
    (hf : Function.Injective f) :
    ∃ (p : Ideal A) (_ : p.IsPrime),
      Function.Injective ((IsScalarTower.toAlgHom k A p.ResidueField).comp f) := by
  obtain ⟨p, -, hp, h⟩ := Ideal.exists_ideal_comap_le_prime (f := f) ⊥ ⊥
    ((RingHom.injective_iff_ker_eq_bot f).mp hf).le
  refine ⟨p, hp, (RingHom.injective_iff_ker_eq_bot _).mpr
    (le_bot_iff.mp fun x hx => h (show f x ∈ p from Ideal.algebraMap_residueField_eq_zero.mp hx))⟩

lemma algebraic_of_D_zero [CharZero k] {x : A} (h : D k A x = 0) :
    IsAlgebraic k x := by
  by_contra hx
  obtain ⟨p, hp, hi⟩ := exists_residue_injective (aeval (R := k) x)
    (transcendental_iff_injective.mp hx)
  let K := p.ResidueField
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  let y := (IsScalarTower.toAlgHom k A K) x
  have hd : D k K y = 0 := by
    rw [show y = algebraMap A K x from rfl, ← map_D k k, h, map_zero]
  have ht : Transcendental k y := by
    rwa [transcendental_iff_injective, aeval_algHom]
  refine ht (FieldDerivation.isAlgebraic_iff_deriv_zero.mpr fun d => ?_)
  simpa using congrArg d.liftKaehlerDifferential hd

end

variable (k A) in
lemma rank_one [SmoothCurve k A] (R : Type) [CommRing R] [Nontrivial R]
    [Algebra A R] [Module.Free R (R ⊗[A] Ω[A⁄k])] :
    Module.finrank R (R ⊗[A] Ω[A⁄k]) = 1 := by
  obtain ⟨p⟩ := (inferInstance : Nonempty (PrimeSpectrum R))
  simpa [Module.rankAtStalk_eq_finrank_of_free, SmoothCurve.rankAtStalk]
    using Module.rankAtStalk_baseChange (R := A) (M := Ω[A⁄k]) p

section

variable [SmoothCurve k A] [CharZero k]

lemma dim_bound {n : ℕ} (f : MvPolynomial (Fin n) k →ₐ[k] A)
    (hf : Function.Injective f) : n ≤ 1 := by
  obtain ⟨p, hp, h⟩ := exists_residue_injective f hf
  let K := p.ResidueField
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  let x i := f (MvPolynomial.X i)
  have hi : AlgebraicIndependent k (fun i => algebraMap A K (x i)) := by
    have e : MvPolynomial.aeval (fun i => algebraMap A K (x i)) =
        (IsScalarTower.toAlgHom k A K).comp f := by ext i; rw [MvPolynomial.aeval_X]; rfl
    rwa [AlgebraicIndependent, e]
  have hi' : LinearIndependent K (fun i => (1:K) ⊗ₜ[A] D k A (x i)) := by
    apply LinearIndependent.of_comp (mapBaseChange k A K)
    refine linearIndependent_iff'.mpr fun s g eq i his => ?_
    obtain ⟨d, hd⟩ := FieldDerivation.derivation_of_independent hi
      (fun j => if j = i then 1 else 0)
    simpa [hd, mapBaseChange_tmul, his] using congrArg d.liftKaehlerDifferential eq
  simpa [rank_one k A K] using hi'.fintype_card_le_finrank

variable (k A) in
lemma normalization : ∃ t : A, (aeval (R := k) t).Finite := by
  cases subsingleton_or_nontrivial A
  · exact ⟨0, .of_surjective _ fun _ => ⟨0, Subsingleton.elim ..⟩⟩
  obtain ⟨n, f, hf, h⟩ := exists_finite_inj_algHom_of_fg k A
  have hn := dim_bound f hf
  obtain ⟨g, hg⟩ : ∃ g : k[X] →ₐ[k] MvPolynomial (Fin n) k, Function.Surjective g := by
    clear f hf h
    rcases show n = 0 ∨ n = 1 by omega with rfl|rfl
    · refine ⟨aeval 0, fun p => ⟨C (p.coeff 0), ?_⟩⟩
      rw [aeval_C]
      exact (MvPolynomial.eq_C_of_isEmpty p).symm
    · exact ⟨(MvPolynomial.uniqueAlgEquiv k (Fin 1)).symm.toAlgHom,
        (MvPolynomial.uniqueAlgEquiv k (Fin 1)).symm.surjective⟩
  refine ⟨f.comp g X, ?_⟩
  rw [aeval_algHom, aeval_X_left, AlgHom.comp_id]
  exact h.comp (.of_surjective _ hg)

end

section

open Submodule Set

lemma generators {t : A} (ht : (aeval (R := k) t).Finite) :
    ∃ B : Finset A, ∀ M : Submodule k A, (B : Set A) ⊆ M →
      (∀ x ∈ M, t * x ∈ M) → M = ⊤ := by
  let := (aeval (R := k) t).toRingHom.toAlgebra
  have : Module.Finite k[X] A := ht
  obtain ⟨B, hB⟩ := (Module.Finite.fg_top (R := k[X]) (M := A))
  refine ⟨B, fun M h hm => eq_top_iff.mpr fun x h0 => ?_⟩
  clear h0
  have hx : x ∈ span k[X] (B : Set A) := hB.symm ▸ mem_top
  induction hx using span_induction with
  | mem x hx => exact h hx
  | zero => exact zero_mem M
  | add _ _ _ _ h₁ h₂ => exact add_mem h₁ h₂
  | smul p x _ hx =>
    rw [Algebra.smul_def]
    change aeval t p * x ∈ M
    induction p using Polynomial.induction_on' with
    | add _ _ h₁ h₂ => rw [map_add, add_mul]; exact add_mem h₁ h₂
    | monomial n a =>
      rw [aeval_monomial, mul_assoc, ← Algebra.smul_def]
      apply M.smul_mem
      induction n with
      | zero => simpa
      | succ n ih => rw [pow_succ', mul_assoc]; exact hm _ ih

lemma power_finite {t : A} (ht : (aeval (R := k) t).Finite)
    {W : Submodule k A} (hW : W.FG) :
    ∃ N > 1, ∀ a ∈ W, (aeval (R := k) (t ^ N + a)).Finite := by
  obtain ⟨B, hB⟩ := generators ht
  let r (n : ℕ) := (fun p : ℕ × A => t ^ p.1 * p.2) '' (Iio n ×ˢ (B : Set A))
  let F n := span k (r n)
  have mem {i n : ℕ} {b} (hi : i < n) (hb : b ∈ B) : t ^ i * b ∈ r n :=
    ⟨(i, b), ⟨hi, hb⟩, rfl⟩
  have sub {n} (hn : 0 < n) : (B : Set A) ⊆ r n :=
    fun _ hb => by simpa using mem hn hb
  have mo : Monotone F := fun _ _ h => span_mono (image_mono
    (prod_mono (Iio_subset_Iio h) Subset.rfl))
  have top : ⨆ n, F n = ⊤ := by
    apply hB
    · exact fun _ hb => (le_iSup F 1) (subset_span (sub zero_lt_one hb))
    · change (⨆ n, F n) ≤ comap (LinearMap.mul k A t) (⨆ n, F n)
      refine iSup_le fun n => span_le.mpr ?_
      rintro _ ⟨⟨i, b⟩, ⟨-, hb⟩, rfl⟩
      change t * (t ^ i * b) ∈ (⨆ n, F n)
      rw [← mul_assoc, ← pow_succ']
      exact (le_iSup F _) (subset_span (mem (lt_add_one _) hb))
  have compact := hW.mul (fg_span B.finite_toSet)
  rw [fg_iff_compact, CompleteLattice.isCompactElement_iff_le_of_directed_sSup_le] at compact
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ := compact (range F) (range_nonempty _)
    mo.directed_le.directedOn_range (show _ ≤ ⨆ n, F n by rw [top]; exact le_top)
  let N := n+2
  have hN : 1 < N := by omega
  refine ⟨N, hN, fun a ha => ?_⟩
  let z := t ^ N + a
  let := (aeval (R := k) z).toRingHom.toAlgebra
  have : IsScalarTower k k[X] A := .of_algebraMap_eq fun x => ((aeval z).commutes x).symm
  let M := span k[X] (r N)
  have Bsub : (B : Set A) ⊆ M := (sub (by omega)).trans subset_span
  have Fsub : F n ≤ M.restrictScalars k :=
    (mo (show n ≤ N by omega)).trans (span_le.mpr subset_span)
  have stable : M ≤ comap (LinearMap.mul k[X] A t) M := by
    apply span_le.mpr
    rintro _ ⟨⟨i, b⟩, ⟨(hi : i < N), hb⟩, rfl⟩
    change t * (t ^ i * b) ∈ M
    rw [← mul_assoc, ← pow_succ']
    rcases lt_or_eq_of_le (show i+1 ≤ N by omega) with h|h
    · exact subset_span (mem h hb)
    rw [h, show t ^ N = z - a from (add_sub_cancel_right _ _).symm, sub_mul]
    refine sub_mem ?_ (Fsub (hn (mul_mem_mul ha (subset_span hb))))
    rw [← aeval_X (R := k) z]
    change algebraMap k[X] A X * b ∈ M
    rw [← Algebra.smul_def]
    exact M.smul_mem X (Bsub hb)
  have hm : M = ⊤ := by
    apply restrictScalars_injective k
    exact hB (M.restrictScalars k) Bsub fun _ hx => stable hx
  change Module.Finite k[X] A
  constructor
  rw [← hm]
  exact fg_span (((finite_Iio N).prod B.finite_toSet).image _)

variable (k) [SmoothCurve k A]

attribute [local instance] Ideal.Quotient.field

lemma finite_quotient (m : Ideal A) [m.IsMaximal] : Module.Finite k (A ⧸ m) :=
  finite_of_finite_type_of_isJacobsonRing k _

lemma normalization_zero [CharZero k] (S : Finset (MaximalSpectrum A)) :
    ∃ t : A, (aeval (R := k) t).Finite ∧ ∀ m ∈ S, t ∈ m.asIdeal := by
  let f : A →ₗ[k] ((m : S) → A ⧸ m.val.asIdeal) :=
    .pi fun _ => (Ideal.Quotient.mkₐ k _).toLinearMap
  have (m : S) : Module.Finite k (A ⧸ m.val.asIdeal) := finite_quotient ..
  obtain ⟨g, hg⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨t, ht⟩ := normalization k A
  obtain ⟨N, -, h⟩ := power_finite ht (Module.Finite.fg_top.map g)
  let y := f.rangeRestrict (t^N)
  refine ⟨_, h (-g y) (neg_mem (mem_map_of_mem mem_top)), ?_⟩
  have hz : f (t^N + -g y) = 0 := by
    rw [map_add, map_neg, ← sub_eq_add_neg, sub_eq_zero]
    exact congrArg Subtype.val (DFunLike.congr_fun hg y).symm
  exact fun m hm => Ideal.Quotient.eq_zero_iff_mem.mp (congrFun hz ⟨m, hm⟩)

end

attribute [local instance] Ideal.Quotient.field

section

variable (k) [SmoothCurve k A]

variable (A) in
lemma dual_family :
    ∃ (n : ℕ) (w : Fin n → Ω[A⁄k]) (d : Fin n → Derivation k A A),
      ∀ x, D k A x = ∑ i, d i x • w i := by
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' A Ω[A⁄k]
  obtain ⟨g, hg⟩ := Module.projective_lifting_property f LinearMap.id hf
  refine ⟨n, fun i => f (Pi.single i 1),
    fun i => ((LinearMap.proj i).comp g).compDer (D k A), fun x => ?_⟩
  change _ = ∑ i, g (D k A x) i • f (Pi.single i 1)
  conv => lhs; rw [← LinearMap.id_apply (R := A) (D k A x), ← hg]
  simp_rw [← map_smul, ← map_sum, LinearMap.comp_apply]
  congr 1
  ext j
  simp [Pi.single_apply]

lemma exists_good (m : Ideal A) [m.IsMaximal] : ∃ x, Good k x m := by
  obtain ⟨n, w, d, h⟩ := dual_family k A
  by_contra! hh
  let K := A ⧸ m
  have := Module.nontrivial_of_finrank_pos
    (show 0 < Module.finrank K (K ⊗[A] Ω[A⁄k]) by rw [rank_one k A]; exact Nat.zero_lt_one)
  obtain ⟨y, hy⟩ := exists_ne (0 : K ⊗[A] Ω[A⁄k])
  apply hy
  clear hy
  induction y with
  | zero => first | simp | rfl
  | add y z hy hz => rw [hy, hz, add_zero]
  | tmul a v =>
    induction v using omega_induction with
    | add v v' hv hv' => rw [tmul_add, hv, hv', add_zero]
    | term b x =>
      rw [← smul_tmul, h x, tmul_sum]
      apply Finset.sum_eq_zero
      intro i _
      have hz : algebraMap A K (d i x) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (not_not.mp fun hn => hh x ⟨d i, hn⟩)
      rw [← smul_tmul, Algebra.smul_def (d i x), hz, zero_mul, zero_tmul]

variable [CharZero k]

lemma exists_good_zero (m : Ideal A) [m.IsMaximal] :
    ∃ x ∈ m, Good k x m := by
  obtain ⟨x, d, hd⟩ := exists_good k m
  let q := Ideal.Quotient.mkₐ k m
  let p := minpoly k (q x)
  have := finite_quotient k m
  have h : aeval (q x) p = 0 := minpoly.aeval ..
  refine ⟨aeval x p, Ideal.Quotient.eq_zero_iff_mem.mp
    (show q _ = 0 by rw [← aeval_algHom_apply]; exact h), d, ?_⟩
  suffices q (d (aeval x p)) ≠ 0 from fun h => this (Ideal.Quotient.eq_zero_iff_mem.mpr h)
  rw [d.map_aeval, smul_eq_mul, map_mul, ← aeval_algHom_apply]
  exact mul_ne_zero ((minpoly.irreducible (Algebra.IsIntegral.isIntegral (R := k) (q x))).separable
    |>.aeval_derivative_ne_zero h)
    (fun h => hd (Ideal.Quotient.eq_zero_iff_mem.mp h))

lemma simultaneous (S : Set (Ideal A)) [Finite S]
    (hm : ∀ m ∈ S, m.IsMaximal) :
    ∃ x : A, ∀ m ∈ S, x ∈ m ∧ Good k x m := by
  have (m : S) : m.val.IsMaximal := hm _ m.property
  have pair : Pairwise (Function.onFun IsCoprime fun m : S => m.val ^ 2) :=
    fun _ _ h => (Ideal.isCoprime_of_isMaximal (Subtype.val_injective.ne h)).pow
  choose y hy using fun m : S => exists_good_zero k m.val
  obtain ⟨x, hx⟩ := (Ideal.quotientInfRingEquivPiQuotient _ pair).surjective
    (fun m => Ideal.Quotient.mk _ (y m))
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  refine ⟨x, fun m hm => ?_⟩
  let i : S := ⟨m, hm⟩
  have eq : x - y i ∈ m ^ 2 := Ideal.Quotient.eq.mp (congrFun hx i)
  obtain ⟨h, d, hd⟩ := hy i
  refine ⟨?_, d, fun hx => hd ?_⟩
  · exact sub_add_cancel x (y i) ▸ m.add_mem (Ideal.pow_le_self (by decide) eq) h
  suffices d (x - y i) ∈ m by
    simpa only [map_sub, sub_sub_cancel] using m.sub_mem hx this
  rw [pow_two] at eq
  exact Submodule.mul_induction_on (C := fun z => d z ∈ m) eq
    (fun a ha b hb => d.leibniz a b ▸ m.add_mem (Ideal.mul_mem_right _ _ ha) (Ideal.mul_mem_right _ _ hb))
    (fun a b ha hb => map_add d a b ▸ m.add_mem ha hb)

end

lemma fiber_zero {t : A} (ht : (aeval (R := k) t).Finite) :
    {m : Ideal A | m.IsPrime ∧ t ∈ m}.Finite ∧
    ∀ m : Ideal A, m.IsPrime → t ∈ m → m.IsMaximal := by
  let := (aeval (R := k) t).toRingHom.toAlgebra
  have : Module.Finite k[X] A := ht
  let I := RingHom.ker (evalRingHom (0:k))
  have hI : I.IsMaximal := RingHom.ker_isMaximal_of_surjective _ fun x => ⟨C x, eval_C⟩
  have eq (m : Ideal A) (hm : m.IsPrime) (h : t ∈ m) :
      I = m.comap (algebraMap k[X] A) := by
    apply hI.eq_of_le (Ideal.IsPrime.ne_top inferInstance)
    unfold I
    rw [ker_evalRingHom, map_zero, sub_zero, Ideal.span_singleton_le_iff_mem]
    show aeval t (X : k[X]) ∈ m
    rwa [aeval_X]
  refine ⟨(Algebra.QuasiFinite.finite_primesOver (S := A) I).subset ?_, fun m hm h =>
    Ideal.isMaximal_of_isIntegral_of_isMaximal_comap m (eq m hm h ▸ hI)⟩
  exact fun m h => ⟨h.1, ⟨eq m h.1 h.2⟩⟩

section

variable (k) [SmoothCurve k A] [CharZero k]

/-- Generic pencil away from base points. -/
lemma pencil (r g : A) :
    ∃ c : k, c ≠ 0 ∧ ∀ m : Ideal A, m.IsMaximal → r + c • g ∈ m →
      g ∉ m → Good k (r + c • g) m := by
  by_contra! H
  let S := ({0}ᶜ : Set k)
  choose m hm hr hg bad using fun c : S => H c.val c.property
  let R := (c : S) → A ⧸ m c
  let f : A →ₐ[k] R := AlgHom.pi (fun c => Ideal.Quotient.mkₐ k _)
  let z : R := fun c => algebraMap _ _ c.val
  have rel (a b : A) (h : ∀ c : S, a + c.val • b ∈ m c) : f a + z * f b = 0 := by
    funext c
    have := Ideal.Quotient.eq_zero_iff_mem.mpr (h c)
    change Ideal.Quotient.mkₐ k _ (_ + _ • _) = 0 at this
    rw [map_add, map_smul, Algebra.smul_def] at this
    exact this
  obtain ⟨n, w, d, hd⟩ := dual_family k A
  have lin : D k R (f r) + z • D k R (f g) = 0 := by
    rw [← omegaMap_D, ← omegaMap_D, hd r, hd g, map_sum, map_sum,
      Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [omegaMap_smul, omegaMap_smul, ← mul_smul, ← add_smul, rel, zero_smul]
    intro c
    rw [← Derivation.map_smul, ← map_add]
    exact not_not.mp fun hn => bad c ⟨d i, hn⟩
  have add := congrArg (D k R) (rel _ _ hr)
  rw [map_add, Derivation.leibniz, ← add_assoc, lin, zero_add, map_zero] at add
  let inv : R := fun c => (f g c)⁻¹
  have inv_mul : inv * f g = 1 :=
    funext fun c => inv_mul_cancel₀ (show f g c ≠ 0 from
      fun h => hg c (Ideal.Quotient.eq_zero_iff_mem.mp h))
  have dz : D k R z = 0 := by rw [← one_smul R (D k R z), ← inv_mul, mul_smul, add, smul_zero]
  obtain ⟨p, hp, hp'⟩ := algebraic_of_D_zero dz
  have : Infinite k := Infinite.of_injective _ (Nat.cast_injective (R := k))
  refine hp (p.eq_zero_of_infinite_isRoot ((show S.Infinite from
    (Set.finite_singleton _).infinite_compl).mono ?_))
  intro x hx
  let c : S := ⟨x, hx⟩
  have hz := congrArg (Pi.evalAlgHom k _ c) hp'
  rw [map_zero, ← aeval_algHom_apply, show Pi.evalAlgHom k _ c z = algebraMap _ _ x from rfl,
    aeval_algebraMap_apply] at hz
  exact (map_eq_zero _).mp hz

lemma finite_simple (S : Finset (MaximalSpectrum A)) :
    ∃ z : A, (aeval (R := k) z).Finite ∧ (∀ m ∈ S, z ∈ m.asIdeal) ∧
      ∀ m : Ideal A, m.IsPrime → z ∈ m → Good k z m := by
  obtain ⟨t, ht, hS⟩ := normalization_zero k S
  obtain ⟨hf, hm⟩ := fiber_zero ht
  have := hf.to_subtype
  obtain ⟨g, hg⟩ := simultaneous k {m : Ideal A | m.IsPrime ∧ t ∈ m}
    (fun m h => hm m h.1 h.2)
  obtain ⟨N, hN, h⟩ := power_finite ht (Submodule.fg_span_singleton g)
  obtain ⟨c, hc, hgen⟩ := pencil k (t^N) g
  have fin := h (c • g) (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  refine ⟨_, fin, fun m hM => ?_, fun m hp hz => ?_⟩
  · have ht := hS m hM
    exact add_mem (Ideal.pow_mem_of_mem _ ht _ (by omega))
      (Submodule.smul_of_tower_mem _ _ (hg _ ⟨inferInstance, ht⟩).1)
  · by_cases hmg : g ∈ m
    · have hmt : t ∈ m := hp.mem_of_pow_mem N (by
        simpa using m.sub_mem hz (m.smul_of_tower_mem c hmg))
      obtain ⟨d, hd⟩ := (hg m ⟨hp, hmt⟩).2
      refine ⟨d, fun hz' => hd ?_⟩
      have hdt : d (t^N) ∈ m := by
        rw [d.leibniz_pow, smul_eq_mul]
        exact nsmul_mem (m.mul_mem_right _ (m.pow_mem_of_mem hmt _ (by omega))) N
      rw [map_add, d.map_smul] at hz'
      simpa only [add_sub_cancel_left, inv_smul_smul₀ hc] using
        m.smul_of_tower_mem (c⁻¹) (m.sub_mem hz' hdt)
    · exact hgen m ((fiber_zero fin).2 m hp hz) hz hmg

end

lemma etale_of_mapBaseChange (R S T : Type*) [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T]
    [Algebra.FormallySmooth R T] (h : Function.Bijective (mapBaseChange R S T)) :
    Algebra.FormallyEtale S T := by
  constructor
  · suffices h0 : ∀ x : Ω[T⁄S], x = 0 from ⟨fun x y => (h0 x).trans (h0 y).symm⟩
    intro x
    obtain ⟨y, rfl⟩ := map_surjective R S T x
    exact (exact_mapBaseChange_map R S T y).mpr (h.2 y)
  · suffices h0 : ∀ x : Algebra.H1Cotangent S T, x = 0 from ⟨fun x y => (h0 x).trans (h0 y).symm⟩
    intro x
    have hz : Algebra.H1Cotangent.δ R S T x = 0 := h.1 (by
      rw [map_zero]
      exact (Algebra.H1Cotangent.exact_δ_mapBaseChange ..).mpr ⟨x, rfl⟩)
    obtain ⟨y, rfl⟩ := (Algebra.H1Cotangent.exact_map_δ ..).mp hz
    rw [Subsingleton.elim y 0, map_zero]

lemma unit_bijective {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (e : M ≃ₗ[R] R) (f : M →ₗ[R] R) (x : M) (h : IsUnit (f x)) : Function.Bijective f := by
  refine ⟨(injective_iff_map_eq_zero f).mpr fun y hy => ?_, fun r => ?_⟩
  · have eq := congrArg f (show e y • x = e x • y by
      apply e.injective; rw [map_smul, map_smul]; exact mul_comm ..)
    rw [map_smul, map_smul, hy, smul_zero, smul_eq_mul] at eq
    apply e.injective
    rw [map_zero]
    exact h.mul_left_eq_zero.mp eq
  · obtain ⟨c, rfl⟩ := h.dvd (a := r)
    exact ⟨c • x, by rw [map_smul]; exact mul_comm ..⟩

section

variable [SmoothCurve k A] [Algebra k[X] A] [IsScalarTower k k[X] A]

lemma mem_etale (p : PrimeSpectrum A) (h : Good k (algebraMap k[X] A X) p.asIdeal) :
    p ∈ Algebra.etaleLocus k[X] A := by
  obtain ⟨d, hd⟩ := h
  let R := Localization.AtPrime p.asIdeal
  have : Algebra.FormallyEtale A R := .of_isLocalization p.asIdeal.primeCompl
  have : Algebra.FormallySmooth k R := .comp k A R
  change Algebra.FormallyEtale k[X] R
  apply etale_of_mapBaseChange k k[X] R
  let e := tensorKaehlerEquivOfFormallyEtale k A R
  let φ₀ := ((Algebra.linearMap A R).comp d.liftKaehlerDifferential).liftBaseChange R
  let φ := φ₀.comp e.symm.toLinearMap
  let f := mapBaseChange k k[X] R
  let x := (1:R) ⊗ₜ[k[X]] D k k[X] X
  have hu : IsUnit (φ (f x)) := by
    unfold φ φ₀ e f x
    rw [mapBaseChange_tmul, map_D, one_smul, IsScalarTower.algebraMap_apply k[X] A R,
      LinearMap.comp_apply, LinearEquiv.coe_coe,
      tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,
      LinearMap.liftBaseChange_tmul, one_smul, LinearMap.comp_apply,
      Derivation.liftKaehlerDifferential_comp_D]
    exact IsLocalization.map_units R (⟨_, hd⟩ : p.asIdeal.primeCompl)
  have hφ : Function.Bijective φ := by
    have : Module.Free R (R ⊗[A] Ω[A⁄k]) := Module.free_of_flat_of_isLocalRing
    refine unit_bijective (e.symm.trans (LinearEquiv.ofFinrankEq _ _ ?_)) φ (f x) hu
    rw [rank_one k A R, Module.finrank_self]
  have hf := unit_bijective ((LinearEquiv.baseChange _ R _ _ (polynomialEquiv k)).trans
    (AlgebraTensorModule.rid _ _ _)) (φ.comp f) x hu
  exact ⟨fun _ _ h => hf.1 (congrArg φ h), fun y =>
    (hf.2 (φ y)).imp fun _ h => hφ.1 h⟩

end

section

variable [SmoothCurve k A] [Algebra k[X] A] [IsScalarTower k k[X] A]
  [Module.Finite k[X] A]

lemma open_etale (h : ∀ m : Ideal A, m.IsPrime → algebraMap k[X] A X ∈ m →
    Good k (algebraMap k[X] A X) m) :
    ∃ L : Line k, L.d.eval 0 ≠ 0 ∧ L.d.eval 1 = 0 ∧ L.d.eval (-1) = 0 ∧
      Algebra.Etale k[X] (Localization.Away (algebraMap k[X] A L.d)) := by
  have : Algebra.FinitePresentation k[X] A :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  let bad := PrimeSpectrum.comap (algebraMap k[X] A) '' (Algebra.etaleLocus k[X] A)ᶜ
  have hb : IsClosed bad := PrimeSpectrum.isClosedMap_comap_of_isIntegral _
    (Algebra.isIntegral_def.mp inferInstance) _ Algebra.isOpen_etaleLocus.isClosed_compl
  let zero : PrimeSpectrum k[X] := ⟨RingHom.ker (evalRingHom 0), RingHom.ker_isPrime _⟩
  have hz : zero ∈ badᶜ := by
    rintro ⟨p, hp, e⟩
    refine hp (mem_etale p (h p.asIdeal p.isPrime ?_))
    change X ∈ (PrimeSpectrum.comap (algebraMap k[X] A) p).asIdeal
    rw [e]
    exact eval_X
  obtain ⟨_, ⟨p, rfl⟩, hp, hsub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hz hb.isOpen_compl
  let d := p * (X ^ 2 - 1)
  have hd : d.eval 0 ≠ 0 := by simpa [d] using (show p.eval 0 ≠ 0 from hp)
  suffices he : Algebra.Etale k[X] (Localization.Away (algebraMap k[X] A d)) from
    ⟨⟨d, fun e => hd (by rw [e, eval_zero])⟩, hd, by show d.eval _ = _; simp [d],
      by show d.eval _ = _; simp [d], he⟩
  refine Algebra.basicOpen_subset_etaleLocus_iff_etale.mp fun q hq => ?_
  by_contra hn
  have hd' : d ∉ (PrimeSpectrum.comap (algebraMap k[X] A) q).asIdeal := hq
  have hp' : p ∉ (PrimeSpectrum.comap (algebraMap k[X] A) q).asIdeal :=
    fun hm => hd' (Ideal.mul_mem_right _ _ hm)
  exact hsub hp' ⟨q, hn, rfl⟩

end

attribute [local instance] Algebra.TensorProduct.rightAlgebra

lemma projection [SmoothCurve k A] [CharZero k] (S : Finset (MaximalSpectrum A)) :
    ∃ P : Projection k A, ∀ m ∈ S, P.t ∈ m.asIdeal := by
  obtain ⟨z, hfin, hS, h⟩ := finite_simple k S
  let := (aeval (R := k) z).toRingHom.toAlgebra
  have : IsScalarTower k k[X] A := .of_algebraMap_eq fun r => ((aeval z).commutes r).symm
  have : Module.Finite k[X] A := hfin
  have hz : algebraMap k[X] A X = z := aeval_X ..
  obtain ⟨L, h0, h1, h2, het⟩ := open_etale (by simpa only [hz] using h)
    (k := k) (A := A)
  let B := L.R ⊗[k[X]] A
  let s := algebraMap k[X] A L.d
  have : IsLocalization.Away s B := by
    simpa only [Algebra.algebraMapSubmonoid_powers] using
      IsLocalization.tensorRight (S := A) L.R (Submonoid.powers L.d)
  have : Algebra.Etale k[X] B := .of_equiv
    ((IsLocalization.algEquiv (Submonoid.powers s) (Localization.Away s) B).restrictScalars k[X])
  have : Algebra.Etale k[X] L.R := .of_isLocalizationAway L.d
  have : Algebra.Etale L.R B := .of_restrictScalars k[X] _ _
  have : IsScalarTower k A B := IsScalarTower.to₁₃₄ k k[X] A B
  let C : Cover L := { carrier := B }
  refine ⟨{ t := z
            finite := hfin
            L := L
            B := C
            alg := inferInstanceAs (Algebra A B)
            tower := inferInstanceAs (IsScalarTower k A B)
            t_map := ?_
            away := inferInstanceAs (IsLocalization.Away s B)
            good := h0
            one := h1
            neg_one := h2 }, hS⟩
  rw [C.t_eq]
  change algebraMap A B z = algebraMap k[X] B X
  exact (congrArg _ hz.symm).trans (IsScalarTower.algebraMap_apply k[X] A B X).symm

end ProjectionProof

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]

lemma Projection.notMem (P : Projection k A) {m : Ideal A} [m.IsPrime]
    (h : P.t ∈ m) : P.s ∉ m := by
  let K := m.ResidueField
  let x : Sol (algebraMap k K) A :=
    ⟨algebraMap A K, fun a => (IsScalarTower.algebraMap_apply k A K a).symm⟩
  have hz : P.z x = 0 := Ideal.algebraMap_residueField_eq_zero.mpr h
  exact fun hs => P.ne_zero_of_z hz (Ideal.algebraMap_residueField_eq_zero.mpr hs)

variable (k) [CharZero k] [SmoothCurve k A]

/-- Make the shrinking contain a given finite set of primes. -/
theorem projection_at (S : Finset (PrimeSpectrum A)) :
    ∃ P : Projection k A, ∀ p ∈ S, P.s ∉ p.asIdeal := by
  classical
  have h (p : PrimeSpectrum A) : ∃ m : MaximalSpectrum A, p.asIdeal ≤ m.asIdeal := by
    obtain ⟨m, hm, h⟩ := p.asIdeal.exists_le_maximal p.isPrime.ne_top
    exact ⟨⟨m, hm⟩, h⟩
  choose m hm using h
  obtain ⟨P, hP⟩ := ProjectionProof.projection (k := k) (S.image m)
  exact ⟨P, fun p hp hs =>
    P.notMem (hP (m p) (Finset.mem_image_of_mem _ hp)) (hm p hs)⟩

end OAI.NumberTheory.Transcendence.Curves
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Patching
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsAlgClosedClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsAlgClosedCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge.Pair.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.instFunLikeCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.instRingHomClassCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.instCoeFunForallCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Line.cuspAlgebra _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instAlgebraRComplexA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instCommRingA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFiniteTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFreeTWords _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunAffFrameForallForallSolEquiv _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.expand_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.map_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.rescale_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.homeo_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.homeo_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.IsSplitting.basis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_taylor _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_τ _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.lowerFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiberOf_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pullFiber_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_ofEq _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.τ_t _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.point_apply _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_refl _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_symm _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_trans _root_.OAI.NumberTheory.Transcendence.Curves.GM.base_t _root_.OAI.NumberTheory.Transcendence.Curves.GM.expPath_val _root_.OAI.NumberTheory.Transcendence.Curves.GM.pt_t _root_.OAI.NumberTheory.Transcendence.Curves.GM.val_ne_zero _root_.OAI.NumberTheory.Transcendence.Curves.HdR.formIntegral_apply _root_.OAI.NumberTheory.Transcendence.Curves.HdR.integral_classOf _root_.OAI.NumberTheory.Transcendence.Curves.Line.baseEval_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.coe_solEquiv _root_.OAI.NumberTheory.Transcendence.Curves.Line.subst_t _root_.OAI.NumberTheory.Transcendence.Curves.holMat_cast _root_.OAI.NumberTheory.Transcendence.Curves.holMat_refl _root_.OAI.NumberTheory.Transcendence.Curves.holMat_symm _root_.OAI.NumberTheory.Transcendence.Curves.poleEquiv_symm_t _root_.OAI.NumberTheory.Transcendence.Curves.polePt_t _root_.OAI.NumberTheory.Transcendence.Curves.reflectSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.cast _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.single_d _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.slot_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.EtRoot.lift_root _root_.OAI.NumberTheory.Transcendence.EtSite.ev_apply _root_.OAI.NumberTheory.Transcendence.EtSite.res_apply _root_.OAI.NumberTheory.Transcendence.EtSite.tensor_apply _root_.OAI.NumberTheory.Transcendence.IsChange.sol_apply _root_.OAI.NumberTheory.Transcendence.IsChange.sol_symm_apply _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_refl _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_trans _root_.OAI.NumberTheory.Transcendence.Sol.Conj.conj _root_.OAI.NumberTheory.Transcendence.Sol.IsSplitting.basis_apply _root_.OAI.NumberTheory.Transcendence.Sol.conj_apply _root_.OAI.NumberTheory.Transcendence.Sol.evalMap_apply _root_.OAI.NumberTheory.Transcendence.Sol.extend_apply _root_.OAI.NumberTheory.Transcendence.Sol.ofPi_symm_eval _root_.OAI.NumberTheory.Transcendence.Sol.ofPt_apply _root_.OAI.NumberTheory.Transcendence.Sol.ofPt_pt _root_.OAI.NumberTheory.Transcendence.Sol.ptHomeo_apply_val _root_.OAI.NumberTheory.Transcendence.Sol.ptHomeo_symm_apply_apply _root_.OAI.NumberTheory.Transcendence.Sol.pt_map _root_.OAI.NumberTheory.Transcendence.Sol.pt_ptHomeo_symm _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_comp_left _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_comp_right _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_tmul _root_.OAI.NumberTheory.Transcendence.Sol.toRingHom_pt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Patching curves by a pair of projections

A pair of principal opens covering the curve can be chosen via projections,
i.e., each is given as a cover of a punctured line. We give an explicit
equalizer diagram for functions and forms and package overlap algebras for
convenient use avoiding instance diamonds.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

section Points

variable {k A K : Type*} [Field k] [Field K] [IsAlgClosed K]
  [CommRing A] [Algebra k A] [Algebra.FiniteType k A]

theorem Sol.exists_over_maximal (ι : k →+* K) (m : Ideal A) [m.IsMaximal] :
    ∃ x : Sol ι A, RingHom.ker x = m := by
  let := ι.toAlgebra
  let := Ideal.Quotient.field m
  have := finite_of_finite_type_of_isJacobsonRing k (A ⧸ m)
  let f : A ⧸ m →ₐ[k] K := IsAlgClosed.lift
  refine ⟨Sol.equivAlgHom.symm (f.comp (Ideal.Quotient.mkₐ k m)), ?_⟩
  ext x
  change f (Ideal.Quotient.mk m x) = 0 ↔ _
  rw [map_eq_zero, Ideal.Quotient.eq_zero_iff_mem]

/-- Nullstellensatz for points. -/
theorem Sol.eq_of_forall [IsReduced A] (ι : k →+* K) {a b : A}
    (h : ∀ x : Sol ι A, x a = x b) : a = b := by
  have hj : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := k)
  suffices a - b ∈ (⊥ : Ideal A) from sub_eq_zero.mp this
  rw [← isJacobsonRing_iff.mp hj ⊥ Ideal.isRadical_bot]
  refine Ideal.mem_sInf.mpr fun m hm => ?_
  have : m.IsMaximal := hm.2
  obtain ⟨x, rfl⟩ := Sol.exists_over_maximal ι m
  exact RingHom.mem_ker.mpr (by rw [map_sub, h x, sub_self])

theorem Sol.coprime_of_forall (ι : k →+* K) {a b : A}
    (h : ∀ x : Sol ι A, x a = 0 → x b ≠ 0) : IsCoprime a b := by
  suffices Ideal.span {a, b} = ⊤ from Ideal.mem_span_pair.mp
    ((Ideal.eq_top_iff_one _).mp this)
  by_contra hn
  obtain ⟨m, hm, hsub⟩ := Ideal.exists_le_maximal _ hn
  obtain ⟨x, rfl⟩ := Sol.exists_over_maximal ι m
  exact h x (hsub (Ideal.subset_span (by simp))) (hsub (Ideal.subset_span (by simp)))

end Points

namespace Curves

section ModuleMV

variable {R M N P Q : Type*} [CommRing R]
  [AddCommGroup M] [AddCommGroup N] [AddCommGroup P] [AddCommGroup Q]
  [Module R M] [Module R N] [Module R P] [Module R Q]

open Submonoid

theorem mv_inj {s t : R} (h : IsCoprime s t)
    (f : M →ₗ[R] N) (g : M →ₗ[R] P)
    [IsLocalizedModule (powers s) f] [IsLocalizedModule (powers t) g]
    {x y} (hf : f x = f y) (hg : g x = g y) : x = y := by
  obtain ⟨⟨_, n, rfl⟩, hn⟩ := IsLocalizedModule.exists_of_eq (S := powers s) hf
  obtain ⟨⟨_, m, rfl⟩, hm⟩ := IsLocalizedModule.exists_of_eq (S := powers t) hg
  change s^n • x = s^n • y at hn
  change t^m • x = t^m • y at hm
  obtain ⟨a, b, e⟩ := h.pow (m := n) (n := m)
  rw [← one_smul R x, ← one_smul R y, ← e]
  simp only [add_smul, mul_smul, hn, hm]

private theorem mv_half (s : R)
    (f : M →ₗ[R] N) (g : M →ₗ[R] P) (f' : N →ₗ[R] Q) (g' : P →ₗ[R] Q)
    [IsLocalizedModule (powers s) f] [IsLocalizedModule (powers s) g']
    (comm : ∀ z, f' (f z) = g' (g z)) {x y} (eq : f' x = g' y) :
    ∃ (k : ℕ) (z : M), f z = s^k • x ∧ g z = s^k • y := by
  obtain ⟨⟨z, _, n, rfl⟩, hz⟩ := IsLocalizedModule.surj (powers s) f x
  change s^n • x = f z at hz
  have hg : g' (g z) = g' (s^n • y) := by rw [← comm, ← hz, map_smul, map_smul, eq]
  obtain ⟨⟨_, m, rfl⟩, hm⟩ := IsLocalizedModule.exists_of_eq (S := powers s) hg
  refine ⟨m+n, s^m • z, ?_, ?_⟩
  · rw [map_smul, pow_add, mul_smul, hz]
  · rw [map_smul, pow_add, mul_smul]; exact hm

theorem mv_glue {s t : R} (h : IsCoprime s t)
    (f : M →ₗ[R] N) (g : M →ₗ[R] P) (f' : N →ₗ[R] Q) (g' : P →ₗ[R] Q)
    [IsLocalizedModule (powers s) f] [IsLocalizedModule (powers t) g]
    [IsLocalizedModule (powers t) f'] [IsLocalizedModule (powers s) g']
    (comm : ∀ z, f' (f z) = g' (g z)) {x y} (eq : f' x = g' y) :
    ∃ z, f z = x ∧ g z = y := by
  obtain ⟨n, z, hx, hy⟩ := mv_half s f g f' g' comm eq
  obtain ⟨m, w, hy', hx'⟩ := mv_half t g f g' f' (fun a => (comm a).symm) eq.symm
  obtain ⟨a, b, e⟩ := h.pow (m := n) (n := m)
  refine ⟨a • z + b • w, ?_, ?_⟩ <;>
    simp only [map_add, map_smul, hx, hx', hy, hy', ← mul_smul, ← add_smul, e, one_smul]

end ModuleMV

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]

namespace Projection

open TensorProduct

namespace Pair

variable (T : Pair k A)

lemma ext_funcs {a b : A}
    (h : algebraMap A T.P.B a = algebraMap A T.P.B b)
    (h' : algebraMap A T.Q.B a = algebraMap A T.Q.B b) :
    a = b :=
  mv_inj T.coprime (Algebra.linearMap A T.P.B) (Algebra.linearMap A T.Q.B) h h'

open Submonoid

attribute [local instance] locFunc

lemma glue_funcs {p : T.P.B} {q : T.Q.B}
    (h : algebraMap T.P.B T.R p = algebraMap T.Q.B T.R q) :
    ∃ a : A, algebraMap A T.P.B a = p ∧ algebraMap A T.Q.B a = q :=
  mv_glue T.coprime (Algebra.linearMap A T.P.B) (Algebra.linearMap A T.Q.B)
    ((Algebra.linearMap T.P.B T.R).restrictScalars A)
    ((Algebra.linearMap T.Q.B T.R).restrictScalars A)
    (fun a => (IsScalarTower.algebraMap_apply A T.P.B T.R a).symm.trans
      (IsScalarTower.algebraMap_apply A T.Q.B T.R a)) h

end Pair
end Projection

namespace Projection.Pair

variable (T : Projection.Pair k A)

attribute [local instance] locForm

open KaehlerDifferential

variable [SmoothCurve k A] (ι : k →+* ℂ)

/-- A covering pair of projections including a finite set of complex points
in the overlap. -/
lemma exists_through (S : Finset (Sol ι A)) :
    ∃ T : Pair k A, ∀ x ∈ S, ∃ y : Sol ι T.R, y.restrict A = x := by
  classical
  have : CharZero k := ι.charZero
  let pt (x : Sol ι A) : PrimeSpectrum A := ⟨RingHom.ker x, RingHom.ker_isPrime _⟩
  obtain ⟨P, hP⟩ := projection_at k (S.image pt)
  have hf := P.finite_compl ι
  rw [Sol.range_restrict_away P.s] at hf
  obtain ⟨Q, hQ⟩ := projection_at k ((S ∪ hf.toFinset).image pt)
  have cop : IsCoprime P.s Q.s := by
    refine Sol.coprime_of_forall ι fun x hx =>
      hQ (pt x) (Finset.mem_image_of_mem pt (Finset.mem_union_right _ (hf.mem_toFinset.mpr ?_)))
    exact fun h => (show IsUnit (x P.s) from h).ne_zero hx
  obtain ⟨T, hp, hq⟩ := exists_pair P Q cop
  refine ⟨T, fun x hx => ?_⟩
  change x ∈ Set.range (Sol.restrict A (B := T.R))
  rw [Sol.range_restrict_away (T.Q.s * T.P.s), hp, hq]
  rw [Set.mem_ofPred, map_mul]
  exact IsUnit.mul
    (isUnit_iff_ne_zero.mpr (hQ (pt x) (Finset.mem_image_of_mem _ (Finset.mem_union_left _ hx))))
    (isUnit_iff_ne_zero.mpr (hP (pt x) (Finset.mem_image_of_mem _ hx)))

end Projection.Pair

open TensorProduct

lemma Cover.reduced {L : Line k} (B : Cover L) : IsReduced B := by
  let K := FractionRing L.R
  have := Algebra.FormallyUnramified.isReduced_of_field K (K ⊗[L.R] B)
  exact isReduced_of_injective
    (Algebra.TensorProduct.includeRight : B →ₐ[L.R] K ⊗[L.R] B)
    (Module.Flat.tensorProduct_mk_injective ..)

lemma reduced_curve (ι : k →+* ℂ) [SmoothCurve k A] : IsReduced A := by
  obtain ⟨T, -⟩ := Projection.Pair.exists_through ι (A := A) ∅
  have := T.P.B.reduced
  have := T.Q.B.reduced
  refine ⟨fun x hx => T.ext_funcs ?_ ?_⟩
  · rw [map_zero]; exact (hx.map _).eq_zero
  · rw [map_zero]; exact (hx.map _).eq_zero

lemma ext_points [SmoothCurve k A] (ι : k →+* ℂ) {a b : A}
    (h : ∀ x : Sol ι A, x a = x b) : a = b :=
  have := reduced_curve ι (A := A)
  Sol.eq_of_forall ι h

end Curves
end OAI.NumberTheory.Transcendence
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Connectivity
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge.Pair.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.instCoeFunForallCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunAffFrameForallForallSolEquiv _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.expand_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.map_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.rescale_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.WMap_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.kBasis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.ofFactor_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.regHom_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.coe_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.reindex_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.reindex_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.reindex_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.repr_self _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Transfer.constantCoeff_series _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Wpoly_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.chi_zero_index _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_taylor _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_τ _root_.OAI.NumberTheory.Transcendence.Curves.Cover.directSection_coe _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.hasse_zero _root_.OAI.NumberTheory.Transcendence.Curves.Cover.lowerFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiberOf_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_of _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pullFiber_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.push_lowerFiberOver _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectralAt_neg _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectral_neg _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_ofEq _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.δ_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.τ_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.ω_symm_D _root_.OAI.NumberTheory.Transcendence.Curves.Cover.ω_δ _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.point_apply _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_refl _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_symm _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_trans _root_.OAI.NumberTheory.Transcendence.Curves.GM.base_t _root_.OAI.NumberTheory.Transcendence.Curves.GM.expPath_val _root_.OAI.NumberTheory.Transcendence.Curves.GM.pt_t _root_.OAI.NumberTheory.Transcendence.Curves.GM.val_ne_zero _root_.OAI.NumberTheory.Transcendence.Curves.Line.baseEval_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.subst_t _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.mulPunct_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.shift_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.up_apply _root_.OAI.NumberTheory.Transcendence.Curves.holMat_cast _root_.OAI.NumberTheory.Transcendence.Curves.holMat_refl _root_.OAI.NumberTheory.Transcendence.Curves.holMat_symm _root_.OAI.NumberTheory.Transcendence.Curves.poleEquiv_symm_t _root_.OAI.NumberTheory.Transcendence.Curves.polePt_t _root_.OAI.NumberTheory.Transcendence.Curves.reflectSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.EtRoot.lift_root _root_.OAI.NumberTheory.Transcendence.EtSite.ev_apply _root_.OAI.NumberTheory.Transcendence.EtSite.res_apply _root_.OAI.NumberTheory.Transcendence.EtSite.tensor_apply _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_refl _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_trans _root_.OAI.NumberTheory.Transcendence.Sol.Conj.conj _root_.OAI.NumberTheory.Transcendence.Sol.conj_apply _root_.OAI.NumberTheory.Transcendence.Sol.extend_apply _root_.OAI.NumberTheory.Transcendence.Sol.ofPi_symm_eval _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_comp_left _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_comp_right _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_tmul
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Connected components of smooth affine curves

* Obtain coordinates via finite projections; derive path surjectivity.
* Algebraize a clopen by doing so on a pair of cover charts, then gluing.
  Works directly over algebraically closed subfields since we have the
  statement over those fields for cover charts.
* Geometric vs analytic connectivity: after complex base change, reduce to
  both sides testing triviality of clopens. Include a general lemma for
  testing geometric connectivity over an algebraically closed extension.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves

open Analytic

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]


private lemma twice (A B : Type) {C : Type} [CommRing A] [CommRing B] [CommRing C]
    [Algebra k A] [Algebra k B] [Algebra k C] [Algebra A B] [Algebra A C] [Algebra B C]
    [IsScalarTower k A B] [IsScalarTower k A C] [IsScalarTower k B C] [IsScalarTower A B C]
    {ι : k →+* ℂ} (y : Sol ι C) :
    (y.restrict B).restrict A = y.restrict A :=
  Sol.ext fun a => congrArg _ (IsScalarTower.algebraMap_apply A B C a).symm

section Clopen

variable {ι : k →+* ℂ}

private lemma pair_cover (T : Projection.Pair k A) (x : Sol ι A) :
    x ∈ Set.range (Sol.restrict A (B := T.P.B)) ∨ x ∈ Set.range (Sol.restrict A (B := T.Q.B)) := by
  rw [Sol.range_restrict_away T.P.s, Sol.range_restrict_away T.Q.s]
  have h : IsCoprime (x T.P.s) (x T.Q.s) := T.coprime.map x.toRingHom
  by_cases e : x T.Q.s = 0
  · rw [e] at h
    exact .inl (isCoprime_zero_right.mp h)
  · exact .inr (isUnit_iff_ne_zero.mpr e)

lemma clopen_algebraic [Cover.Clopen] [IsAlgClosed k] [SmoothCurve k A]
    {S : Set (Sol ι A)} (h : IsClopen S) :
    ∃ e : A, IsIdempotentElem e ∧ ∀ x : Sol ι A, x e ≠ 0 ↔ x ∈ S := by
  classical
  let f (x : Sol ι A) : ℂ := if x ∈ S then 1 else 0
  have localE (P : Projection k A) : ∃ e : P.B, ∀ y : Sol ι P.B, y e = f (y.restrict A) := by
    obtain ⟨e,he,hf⟩ := Cover.Clopen.exists_idempotent P.B ι _ (h.preimage (Sol.continuous_restrict A))
    refine ⟨e, fun y => ?_⟩
    unfold f
    split
    · exact (hf y).mpr ‹_›
    · by_contra hn
      exact ‹y.restrict A ∉ S› ((hf y).mp ((mul_eq_left₀ hn).mp (he.map y)))
  obtain ⟨T,-⟩ := Projection.Pair.exists_through (A := A) ι ∅
  obtain ⟨p,hp⟩ := localE T.P
  obtain ⟨q,hq⟩ := localE T.Q
  have eq : algebraMap T.P.B T.R p = algebraMap T.Q.B T.R q := by
    refine ext_points ι fun y => ?_
    rw [← Sol.restrict_apply, ← Sol.restrict_apply, hp, hq, twice, twice]
  obtain ⟨e,hep,heq⟩ := T.glue_funcs eq
  have he (x : Sol ι A) : x e = f x := by
    rcases pair_cover T x with ⟨y,rfl⟩ | ⟨y,rfl⟩
    · rw [Sol.restrict_apply, hep, hp]
    · rw [Sol.restrict_apply, heq, hq]
  refine ⟨e, ext_points ι fun x => ?_, fun x => ?_⟩ <;>
    by_cases hx : x ∈ S <;> simp [he, f, hx]

theorem CurveComponents.assemblyStep [Cover.Clopen] [CurveTopo] : CurveComponents where
  cut {_} _ _ _ {A} _ _ _ {ι} x := by
    have := CurveTopo.loc A ι
    exact clopen_algebraic (S := pathComponent x)
      (by rw [pathComponent_eq_connectedComponent]; exact isClopen_connectedComponent)

end Clopen

open TensorProduct

end OAI.NumberTheory.Transcendence.Curves
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Punctured
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Segment paths

Path class helpers; direct (short, for nearby points) paths in the
punctured plane. To test analyticity of a path transport `T` at `x : U A`
one can use
`AnalyticAt ℂ (fun z => T (direct x (toU A z))) (x : ℂ)`.
-/

section
noncomputable section

open Set Filter Path.Homotopic.Quotient
open scoped Topology

namespace OAI.NumberTheory.Transcendence.Curves

/-! ## More identities of the path groupoid -/

/-! ## Segment homotopies and paths -/

/-! ## Punctured line -/
variable (A : Finset ℂ)

variable {A}

lemma eventually_coe_toU (x : U A) : ∀ᶠ z in 𝓝 (x : ℂ), (toU A z : ℂ) = z :=
  ((isOpen_U A).eventually_mem x.prop).mono fun _ => coe_toU

/-! ## Direct paths -/

end OAI.NumberTheory.Transcendence.Curves
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MumfordTate_M_RHRadial
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Moderate growth from regular singularity

For multivalued solutions of a linear ODE in a punctured disk, we need
moderate growth *along some choice among the solution branches at each
point*. In fact we don't require such a choice to be continuous etc.
This file proves the estimate by Gronwall along each radial line, starting
on a fixed circle inside the disk. Rather than assuming a specific ODE,
we assume its consequence, a suitable bound for the derivative.

Branches are given by path classes in a punctured plane. We allow a
reparametrization of the domain, e.g., to work at infinity.
-/

section
noncomputable section

open Filter Asymptotics Set
open scoped Topology

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.RH

open Curves

variable {E : Type*} [NormedAddCommGroup E]

variable {a : ℂ}

namespace Moderate

variable {f g : ℂ → E}

theorem congr (hf : Moderate f a) (e : f =ᶠ[𝓝[≠] a] g) : Moderate g a :=
  hf.imp fun _ h => h.congr' e .rfl

end Moderate

open Metric

end OAI.NumberTheory.Transcendence.MumfordTate.M.RH
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Shared_Liouville
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instCompleteSpaceCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Entire functions of polynomial growth are polynomials
-/

section
noncomputable section

open Bornology Filter Asymptotics Polynomial

namespace Differentiable

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

variable [CompleteSpace E]

/-- **Liouville's theorem**, polynomial-growth version: an entire function
that grows at most polynomially at infinity is a polynomial. -/
theorem exists_sum_of_isBigO_pow {f : ℂ → E} {n : ℕ} (h : Differentiable ℂ f)
    (hb : f =O[cobounded ℂ] (· ^ n)) :
    ∃ c : ℕ → E, ∀ z, f z = ∑ i ∈ Finset.range (n + 1), z ^ i • c i := by
  induction n generalizing f with
  | zero =>
    rw [Metric.cobounded_eq_cocompact] at hb
    obtain ⟨C, hC⟩ := hb.bound
    simp only [pow_zero, norm_one, mul_one] at hC
    obtain ⟨s, hs, ho⟩ := mem_cocompact.mp hC
    obtain ⟨D, hD⟩ := hs.exists_bound_of_continuousOn h.continuous.continuousOn
    have b : Bornology.IsBounded (Set.range f) := by
      refine isBounded_iff_forall_norm_le.mpr ⟨max C D, ?_⟩
      rintro _ ⟨z, rfl⟩
      by_cases hz : z ∈ s
      · exact le_max_of_le_right (hD z hz)
      exact le_max_of_le_left (ho hz)
    exact ⟨fun _ => f 0, fun z => by simpa using h.apply_eq_apply_of_bounded b z 0⟩
  | succ n ih =>
    have d : Differentiable ℂ (dslope f 0) := by
      rw [← differentiableOn_univ, Complex.differentiableOn_dslope univ_mem]
      exact h.differentiableOn
    have b : dslope f 0 =O[cobounded ℂ] (· ^ n) := by
      obtain ⟨C, hC⟩ := hb.bound
      refine isBigO_iff.mpr ⟨C + ‖f 0‖, ?_⟩
      filter_upwards [hC, tendsto_norm_cobounded_atTop.eventually (eventually_ge_atTop 1)] with z hz h1
      replace h1 : 1 ≤ ‖z‖ := h1
      rw [← mul_le_mul_iff_right₀ (zero_lt_one.trans_le h1), ← norm_smul]
      have e := sub_smul_dslope f 0 z
      rw [sub_zero] at e
      rw [e, mul_left_comm, ← norm_mul, ← pow_succ', add_mul]
      apply (norm_sub_le ..).trans
      refine add_le_add hz (le_mul_of_one_le_right (norm_nonneg _) ?_)
      rw [norm_pow]
      exact one_le_pow₀ h1
    obtain ⟨c, hc⟩ := ih d b
    refine ⟨(Nat.casesOn · (f 0) c), fun z => ?_⟩
    rw [Finset.sum_range_succ']
    simp_rw [pow_succ', mul_smul, ← Finset.smul_sum, pow_zero, one_smul]
    change f z = z • (∑ i ∈ Finset.range (n + 1), z ^ i • c i) + f 0
    rw [← hc]
    exact (eq_add_of_sub_eq (by simpa using (sub_smul_dslope f 0 z).symm))

/-- **Liouville's theorem**, polynomial-growth version. -/
theorem exists_polynomial_of_isBigO {f : ℂ → ℂ} {n : ℕ} (h : Differentiable ℂ f)
    (hb : f =O[cobounded ℂ] (· ^ n)) :
    ∃ p : ℂ[X], p.natDegree ≤ n ∧ ∀ z, f z = p.eval z := by
  obtain ⟨c, hc⟩ := h.exists_sum_of_isBigO_pow hb
  refine ⟨∑ i ∈ Finset.range (n + 1), monomial i (c i), ?_, fun z => ?_⟩
  · exact natDegree_sum_le_of_forall_le _ _ (fun i hi =>
      (natDegree_monomial_le _).trans (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
  · simp only [hc, smul_eq_mul, eval_finsetSum, eval_monomial, mul_comm]

end Differentiable
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Cover_Tame
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instIsAlgClosedClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsAlgClosedCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instNormedAlgebraClosureAtCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge.Pair.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.instCoeFunForallCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.Line.cuspAlgebra _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBPR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBQR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.instAwaySCarrierB _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instAlgebraRComplexA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instCommRingA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.instNonemptyCarry _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunAffFrameForallForallSolEquiv _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Curves.Continuation.System.backward_coe _root_.OAI.NumberTheory.Transcendence.Curves.Continuation.System.forward_coe _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.expand_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.map_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.rescale_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.WMap_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.kBasis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.ofFactor_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.regHom_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.coe_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.reindex_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.reindex_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.reindex_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.repr_self _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Transfer.constantCoeff_series _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Wpoly_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.chi_zero_index _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_taylor _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_τ _root_.OAI.NumberTheory.Transcendence.Curves.Cover.directSection_coe _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.hasse_zero _root_.OAI.NumberTheory.Transcendence.Curves.Cover.lowerFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiberOf_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_of _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pullFiber_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.push_lowerFiberOver _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectralAt_neg _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectral_neg _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_ofEq _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.δ_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.τ_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.ω_symm_D _root_.OAI.NumberTheory.Transcendence.Curves.Cover.ω_δ _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.point_apply _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_refl _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_symm _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_trans _root_.OAI.NumberTheory.Transcendence.Curves.GM.base_t _root_.OAI.NumberTheory.Transcendence.Curves.GM.d_eq _root_.OAI.NumberTheory.Transcendence.Curves.GM.expPath_val _root_.OAI.NumberTheory.Transcendence.Curves.GM.pt_t _root_.OAI.NumberTheory.Transcendence.Curves.GM.val_ne_zero _root_.OAI.NumberTheory.Transcendence.Curves.HdR.formIntegral_apply _root_.OAI.NumberTheory.Transcendence.Curves.HdR.integral_classOf _root_.OAI.NumberTheory.Transcendence.Curves.Kernel.Carrier.rebase_loop _root_.OAI.NumberTheory.Transcendence.Curves.Kernel.mem_core _root_.OAI.NumberTheory.Transcendence.Curves.Line.algebraMap_mem_Bdd _root_.OAI.NumberTheory.Transcendence.Curves.Line.poly_algebraMap _root_.OAI.NumberTheory.Transcendence.Curves.Line.subst_t _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.act_ofSheaf _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiAction_act _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.glAction_act _root_.OAI.NumberTheory.Transcendence.Curves.Projection.z_restrict _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.mulPunct_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.shift_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.up_apply _root_.OAI.NumberTheory.Transcendence.Curves.holMat_cast _root_.OAI.NumberTheory.Transcendence.Curves.holMat_refl _root_.OAI.NumberTheory.Transcendence.Curves.holMat_symm _root_.OAI.NumberTheory.Transcendence.Curves.poleEquiv_symm_t _root_.OAI.NumberTheory.Transcendence.Curves.polePt_t _root_.OAI.NumberTheory.Transcendence.Curves.reflectSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.cast _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.single_d _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.slot_apply _root_.OAI.NumberTheory.Transcendence.EtRoot.lift_root _root_.OAI.NumberTheory.Transcendence.EtSite.ev_apply _root_.OAI.NumberTheory.Transcendence.EtSite.res_apply _root_.OAI.NumberTheory.Transcendence.EtSite.tensor_apply _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_refl _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_trans _root_.OAI.NumberTheory.Transcendence.Sol.Conj.conj _root_.OAI.NumberTheory.Transcendence.Sol.conj_apply _root_.OAI.NumberTheory.Transcendence.Sol.extend_apply _root_.OAI.NumberTheory.Transcendence.Sol.ofPi_symm_eval _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_comp_left _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_comp_right _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_tmul
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Tame functions on coverings

By `TameFn` here we mean holomorphic with moderate growth at the
punctures. We test growth along meromorphic approaches, requiring
moderate growth along arbitrary pointwise lifts (the convenient
form for taking traces). We show they give exactly elements of
finite covers over ℂ.
-/

section
noncomputable section

open Polynomial Filter Topology Bornology Asymptotics
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Curves OAI.NumberTheory.Transcendence.MumfordTate.M.RH

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.RH.Moderate

lemma pow {E : Type*} [NormedRing E] {f : ℂ → E} {a : ℂ}
    (hf : Moderate f a) (n : ℕ) : Moderate (fun z => f z ^ n) a := by
  induction n with
  | zero => simp only [pow_zero]; exact .const _
  | succ n ih => simp only [pow_succ]; exact ih.mul hf

-- Promoted from private lemma in PV.
lemma pole_extend {a : ℂ} {d f : ℂ → ℂ}
    (hd : DifferentiableAt ℂ d a) (h0 : d a = 0) (hf : Moderate f a) :
    ∀ᶠ n : ℕ in atTop, DifferentiableAt ℂ (fun z => d z ^ n * f z) a := by
  have dd : d =O[𝓝[≠] a] (· - a) := by
    simpa only [h0, sub_zero] using hd.hasDerivAt.isBigO_sub.mono
      (nhdsWithin_le_nhds (a := a) (s := {a}ᶜ))
  rw [← map_add_atTop_eq_nat 2, eventually_map]
  filter_upwards [hf.eventually] with n hn
  let F := fun z => d z ^ (n + 2) * f z
  have F0 : F a = 0 := by simp [F, h0]
  have sf : slope F a =O[𝓝[≠] a] (· - a) := by
    refine ((isBigO_refl (fun z => (z - a)⁻¹) _).mul
      ((dd.pow (n + 2)).mul hn)).congr' ?_ ?_
    · exact Eventually.of_forall fun z => by
        rw [slope_def_module, F0, sub_zero, smul_eq_mul]
    · filter_upwards [self_mem_nhdsWithin] with z hz
      have := sub_ne_zero.mpr hz
      rw [add_comm n, pow_add, mul_assoc _ ((z - a)^n), ← mul_pow, mul_inv_cancel₀ this,
        one_pow, mul_one, sq, inv_mul_cancel_left₀ this]
  refine (hasDerivAt_iff_tendsto_slope.mpr (sf.trans_tendsto ?_)).differentiableAt
  simpa using (tendsto_nhdsWithin_of_tendsto_nhds
    (s := {a}ᶜ) (a := a) tendsto_id).sub_const a

end OAI.NumberTheory.Transcendence.MumfordTate.M.RH.Moderate

namespace OAI.NumberTheory.Transcendence.Curves

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

variable {k : Type} [Field k]

namespace Line
variable (L : Line ℂ)

lemma rational {f : L.Base → ℂ} (h : TameFn Subtype.val f) :
    ∃ r : L.R, ∀ z, L.baseEval z r = f z := by
  let S := L.poles (RingHom.id ℂ)
  have hco : (fun w => (toU S w : ℂ)) =ᶠ[cofinite] id :=
    S.finite_toSet.eventually_cofinite_notMem.mono fun _ => coe_toU
  let g (n : ℕ) (w : ℂ) := L.d.eval w ^ n * f (toU S w)
  have hd (w : ℂ) : DifferentiableAt ℂ (fun w => L.d.eval w) w :=
    (L.d.hasDerivAt w).differentiableAt
  have aux : ∀ᶠ n in atTop, ∀ a ∈ S, DifferentiableAt ℂ (g n) a := by
    refine (eventually_all_finset _).mpr fun a ha =>
      Moderate.pole_extend (hd a) ((L.mem_poles ..).mp ha)
        (h.growth (s := toU S) (analyticAt_id.meromorphicAt.congr ?_))
    exact hco.symm.filter_mono (nhdsNE_le_cofinite a)
  obtain ⟨n,hn⟩ := aux.exists
  have ent : Differentiable ℂ (g n) := by
    intro a
    by_cases ha : a ∈ S
    · exact hn a ha
    let z : U S := ⟨a, ha⟩
    refine ((hd a).pow n).mul (h.hol (s := toU S) ?_ ?_).differentiableAt
    · change ContinuousAt (toU S) z
      rw [ContinuousAt, toU_coe]; exact tendsto_toU _
    · exact analyticAt_id.congr (EventuallyEq.symm (eventually_coe_toU z))
  have hi : Moderate (fun w => g n w⁻¹) 0 := by
    have e : (fun w => (toU S w⁻¹ : ℂ)) =ᶠ[𝓝[≠] 0] Inv.inv :=
      (hco.comp_tendsto inv_injective.tendsto_cofinite).filter_mono (nhdsNE_le_cofinite _)
    have m : MeromorphicAt (Subtype.val ∘ toU S ∘ Inv.inv) 0 :=
      analyticAt_id.meromorphicAt.inv.congr e.symm
    refine Moderate.mul (Moderate.pow ?_ n) (h.growth m)
    apply ((L.tame_baseEval (algebraMap ℂ[X] L.R L.d)).growth m).congr
    filter_upwards [e] with w ew
    rw [Function.comp_apply, Function.comp_apply, L.sol_poly, L.baseEval_t, ew]; rfl
  obtain ⟨k,hk⟩ := hi
  have hb : g n =O[cobounded ℂ] (· ^ k) := by
    simpa only [Function.comp_def, inv_inv, sub_zero] using
      hk.comp_tendsto tendsto_inv₀_cobounded'
  obtain ⟨q,-,hq⟩ := ent.exists_polynomial_of_isBigO hb
  obtain ⟨r,hr⟩ := (L.d_unit.pow n).exists_left_inv
  refine ⟨r * algebraMap ℂ[X] L.R q, fun z => ?_⟩
  have he : L.baseEval z r * L.d.eval z.val ^ n = 1 := by
    simpa only [map_mul, map_pow, map_one, L.sol_poly, L.baseEval_t] using! congrArg (L.baseEval z) hr
  rw [map_mul, L.sol_poly, L.baseEval_t]
  change _ * q.eval z.val = _
  rw [← hq]; unfold g; rw [toU_coe, ← mul_assoc, he, one_mul]

end Line

end OAI.NumberTheory.Transcendence.Curves


namespace OAI.NumberTheory.Transcendence.Curves

variable {X : Type} [TopologicalSpace X] {S : Finset ℂ}
    {p : X → U S}

lemma TameFn.trace {f : X → ℂ} (hf : TameFn (Subtype.val ∘ p) f)
    (hp : FinCovering p) :
    TameFn Subtype.val (fun a => ∑ᶠ x : Pfiber p a, f x.val) := by
  have := hp.finite
  let (a : U S) : Fintype (Pfiber p a) := Fintype.ofFinite _
  let lift (s : ℂ → U S) (a : ℂ) (x : Pfiber p (s a)) (w : ℂ) :=
    (hp.covering.monodromy (direct _ (s w)) x).val
  have key s a : (fun b => ∑ᶠ x : Pfiber p b, f x.val) ∘ s =
      fun w => ∑ x, f (lift s a x w) := by
    funext w
    rw [Function.comp_apply, finsum_eq_sum_of_fintype]
    exact (((Covering.action hp.covering).act (direct (s a) (s w))).sum_comp
      (fun x => f x.val)).symm
  have proj s a x : (Subtype.val ∘ p) ∘ lift s a x = Subtype.val ∘ s :=
    funext fun w => congrArg Subtype.val (hp.covering.monodromy (direct _ (s w)) x).property
  constructor
  · intro s a hs h
    rw [key s a]
    refine Finset.analyticAt_fun_sum _ fun x _ => hf.hol ?_ (by rwa [proj])
    unfold ContinuousAt
    have : lift s a x a = x.val := by simp [lift, hp.covering.monodromy_refl]
    rw [this]; exact (hp.covering.tendsto_monodromy_direct x).comp hs
  · intro s a h
    rw [key s a]
    exact Moderate.sum fun x _ => hf.growth (by rwa [proj])

namespace Cover

variable {L : Line ℂ} (A : Cover L)
local notation "ι" => RingHom.id ℂ

lemma pt_baseEval (x : L.Base) (p : A.Fiber ι x.val) (r : L.R) :
    p.val (algebraMap L.R A r) = L.baseEval x r := by
  have e : A.res p.val = L.baseEval x := L.sol_ext (p.property.trans (L.baseEval_t _).symm)
  exact DFunLike.congr_fun e r

lemma algebraize {f : A.Pt ι → ℂ} (h : TameFn A.z f) :
    ∃ a : A, ∀ p : A.Pt ι, p a = f p := by
  classical
  let b := A.basis
  let c := A.traceDual b
  have hcoeff i : ∃ r : L.R, ∀ x : L.Base,
      L.baseEval x r = ∑ p : A.Fiber ι x.val, f p.val * p.val (c i) := by
    obtain ⟨r,e⟩ := L.rational ((h.mul (A.tame_eval ι (c i))).trace (p := A.proj ι) (A.proj_finCovering ι))
    refine ⟨r,fun x => ?_⟩
    rw [e x, ← finsum_comp_equiv (A.projFiber ι x).symm, finsum_eq_sum_of_fintype]
    rfl
  choose r hr using hcoeff
  refine ⟨∑ i, b i * algebraMap L.R A (r i), ?_⟩
  suffices ∀ x : L.Base, ∀ p : A.Fiber ι x.val,
      p.val (∑ i, b i * algebraMap L.R A (r i)) = f p.val from
    fun p => this (A.proj ι p) ⟨p,rfl⟩
  intro x p
  have dot := (A.isSplitting (L.eval_isUnit_coe ι x).ne_zero).dot b p
  simp only [map_sum, map_mul, A.pt_baseEval x p, hr, Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold c
  simp_rw [mul_left_comm (p.val (b _)) (f _), ← Finset.mul_sum, dot]
  simp

end Cover

end OAI.NumberTheory.Transcendence.Curves
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Cover_Existence
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsAlgClosedClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsAlgClosedCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge.Pair.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.instCoeFunForallCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.Line.cuspAlgebra _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBPR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBQR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.instAwaySCarrierB _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunAffFrameForallForallSolEquiv _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.expand_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.map_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.rescale_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.WMap_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.kBasis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.ofFactor_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.regHom_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.coe_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.reindex_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.reindex_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.reindex_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.repr_self _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Transfer.constantCoeff_series _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Wpoly_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.chi_zero_index _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_taylor _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_τ _root_.OAI.NumberTheory.Transcendence.Curves.Cover.directSection_coe _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.hasse_zero _root_.OAI.NumberTheory.Transcendence.Curves.Cover.lowerFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiberOf_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_of _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pullFiber_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.push_lowerFiberOver _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectralAt_neg _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectral_neg _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_ofEq _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.δ_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.τ_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.ω_symm_D _root_.OAI.NumberTheory.Transcendence.Curves.Cover.ω_δ _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.point_apply _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_refl _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_symm _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_trans _root_.OAI.NumberTheory.Transcendence.Curves.GM.base_t _root_.OAI.NumberTheory.Transcendence.Curves.GM.d_eq _root_.OAI.NumberTheory.Transcendence.Curves.GM.expPath_val _root_.OAI.NumberTheory.Transcendence.Curves.GM.pt_t _root_.OAI.NumberTheory.Transcendence.Curves.GM.val_ne_zero _root_.OAI.NumberTheory.Transcendence.Curves.HdR.formIntegral_apply _root_.OAI.NumberTheory.Transcendence.Curves.HdR.integral_classOf _root_.OAI.NumberTheory.Transcendence.Curves.Line.algebraMap_mem_Bdd _root_.OAI.NumberTheory.Transcendence.Curves.Line.poly_algebraMap _root_.OAI.NumberTheory.Transcendence.Curves.Line.subst_t _root_.OAI.NumberTheory.Transcendence.Curves.Projection.z_restrict _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.mulPunct_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.shift_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.up_apply _root_.OAI.NumberTheory.Transcendence.Curves.holMat_cast _root_.OAI.NumberTheory.Transcendence.Curves.holMat_refl _root_.OAI.NumberTheory.Transcendence.Curves.holMat_symm _root_.OAI.NumberTheory.Transcendence.Curves.poleEquiv_symm_t _root_.OAI.NumberTheory.Transcendence.Curves.polePt_t _root_.OAI.NumberTheory.Transcendence.Curves.reflectSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.cast _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.single_d _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.slot_apply _root_.OAI.NumberTheory.Transcendence.EtRoot.lift_root _root_.OAI.NumberTheory.Transcendence.EtSite.ev_apply _root_.OAI.NumberTheory.Transcendence.EtSite.res_apply _root_.OAI.NumberTheory.Transcendence.EtSite.tensor_apply _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_refl _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_trans _root_.OAI.NumberTheory.Transcendence.Sol.Conj.conj _root_.OAI.NumberTheory.Transcendence.Sol.conj_apply _root_.OAI.NumberTheory.Transcendence.Sol.extend_apply _root_.OAI.NumberTheory.Transcendence.Sol.ofPi_symm_eval _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_comp_left _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_comp_right _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_tmul
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Full faithfulness and complex existence

We show the functor to finite covering spaces is fully faithful over
algebraically closed fields. And (using the separation lemma) we
show essential surjectivity when working over ℂ; descent will follow.
-/

section
noncomputable section

open Filter Topology Module

namespace OAI.NumberTheory.Transcendence.Curves.Cover

variable {k : Type} [Field k] [IsAlgClosed k] {L : Line k}

variable (A : Cover L) {ι : k →+* ℂ}

lemma pt_mem_range (p : A.Pt ι) (h : A.z p ∈ Set.range ι) (a : A) :
    p a ∈ Set.range ι := by
  obtain ⟨x,hx⟩ := h
  have hne : L.d.eval₂ (RingHom.id k) x ≠ 0 := by
    apply mt (congrArg ι)
    rw [Polynomial.hom_eval₂, hx, map_zero]
    exact (A.eval_isUnit p).ne_zero
  let g : A.Fiber (RingHom.id k) x → A.Fiber ι (A.z p) :=
    fun q => ⟨q.val.map ι,(congrArg ι q.property).trans hx⟩
  have hg : Function.Injective g := fun _ _ h =>
    Subtype.ext (Sol.ext fun b => ι.injective (congrArg (fun q => q.val b) h))
  have hc := (A.card_fiber hne).trans (A.card_fiber (A.eval_isUnit p).ne_zero).symm
  obtain ⟨q,hq⟩ := ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hg,hc⟩).2 ⟨p,rfl⟩
  exact ⟨_,congrArg (fun r => r.val a) hq⟩

lemma algebraize_ground {f : A.Pt ι → ℂ} (h : TameFn A.z f)
    (hf : ∀ p, A.z p ∈ Set.range ι → f p ∈ Set.range ι) :
    ∃ a : A, ∀ p : A.Pt ι, p a = f p := by
  let B := A.map ι
  let e : Change ι A B := A.change ι
  let g : B.Pt (RingHom.id ℂ) ≃ₜ A.Pt ι := e.homeo rfl
  have hz p : A.z (g p) = B.z p := e.z_homeo rfl p
  obtain ⟨b,hb⟩ := B.algebraize (h.comp g.continuous hz)
  have ge p a : g p a = p (e a) := e.homeo_apply rfl p a
  let := ι.toAlgebra
  obtain ⟨r,hr⟩ := (Algebra.linearMap k ℂ).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr ι.injective)
  have proj (x : ℂ) (hx : x ∈ Set.range ι) : ι (r x) = x := by
    obtain ⟨y,rfl⟩ := hx
    exact congrArg ι (DFunLike.congr_fun hr y)
  have aux (t : B) : ∃ a : A, ∀ p, A.z (g p) ∈ Set.range ι → g p a = ι (r (p t)) := by
    induction t using e.induction with
    | add t u ih ik =>
      obtain ⟨a,ha⟩ := ih
      obtain ⟨c,hc⟩ := ik
      exact ⟨a+c, fun p hp => by simp [ha _ hp,hc _ hp]⟩
    | smul x a =>
      refine ⟨r x • a,fun p hp => ?_⟩
      obtain ⟨y,hy⟩ := A.pt_mem_range (g p) hp a
      rw [Algebra.smul_def, map_mul, Sol.commutes, Algebra.smul_def, map_mul, Sol.commutes,
        ← ge, ← hy, RingHom.id_apply, mul_comm x]
      change _ = ι (r (y • x))
      rw [map_smul, smul_eq_mul, map_mul, mul_comm]
  obtain ⟨a, ha⟩ := aux b
  have he : e a = b := by
    refine B.eq_of_eval (RingHom.id ℂ) (Set.infinite_range_of_injective ι.injective)
      fun p hp => ?_
    rw [← hz] at hp
    rw [← ge, ha p hp, hb p]
    exact proj _ (hf _ hp)
  refine ⟨a, fun q => ?_⟩
  obtain ⟨p,rfl⟩ := g.surjective q
  rw [ge, he]
  exact hb p

open MumfordTate.M.RH in
theorem Clopen.assemblyStep : Clopen where
  exists_idempotent A ι S h := by
    classical
    let f (p : A.Pt ι) : ℂ := if p ∈ S then 1 else 0
    have hf : TameFn A.z f := by
      constructor
      · intro s x hs _
        by_cases hx : s x ∈ S
        · exact analyticAt_const.congr ((hs.eventually (h.2.eventually_mem hx)).mono
            fun _ h => (ite_eq_left h).symm)
        · exact analyticAt_const.congr ((hs.eventually (h.1.isOpen_compl.eventually_mem hx)).mono
            fun _ h => (ite_eq_right h).symm)
      · intro s x _
        refine (Moderate.const (1 : ℂ)).of_isBigO (.of_bound 1 (.of_forall fun y => ?_))
        by_cases hy : s y ∈ S <;> simp [f,hy]
    have hr (p : A.Pt ι) : f p ∈ Set.range ι := by
      by_cases hp : p ∈ S
      · exact ⟨1,by simp [f,hp]⟩
      · exact ⟨0,by simp [f,hp]⟩
    obtain ⟨a,ha⟩ := A.algebraize_ground hf (fun p _ => hr p)
    exact ⟨a,A.pt_ext ι fun p => by by_cases hp : p ∈ S <;> simp [ha,f,hp],
      fun p => by simp [ha,f]⟩

end OAI.NumberTheory.Transcendence.Curves.Cover
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Paths_GalRel
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsProbabilityMeasureGQHaarGQ _root_.OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge.Pair.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveAway _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurvePolynomial _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveTensorProduct _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunAffFrameForallForallSolEquiv _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.expand_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.map_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.rescale_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_taylor _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_τ _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.lowerFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiberOf_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pullFiber_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_ofEq _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.τ_t _root_.OAI.NumberTheory.Transcendence.Curves.GM.base_t _root_.OAI.NumberTheory.Transcendence.Curves.GM.expPath_val _root_.OAI.NumberTheory.Transcendence.Curves.GM.pt_t _root_.OAI.NumberTheory.Transcendence.Curves.GM.val_ne_zero _root_.OAI.NumberTheory.Transcendence.Curves.HdR.formIntegral_apply _root_.OAI.NumberTheory.Transcendence.Curves.HdR.integral_classOf _root_.OAI.NumberTheory.Transcendence.Curves.Line.baseEval_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.subst_t _root_.OAI.NumberTheory.Transcendence.Curves.Projection.z_restrict _root_.OAI.NumberTheory.Transcendence.Curves.holMat_cast _root_.OAI.NumberTheory.Transcendence.Curves.holMat_refl _root_.OAI.NumberTheory.Transcendence.Curves.holMat_symm _root_.OAI.NumberTheory.Transcendence.Curves.poleEquiv_symm_t _root_.OAI.NumberTheory.Transcendence.Curves.polePt_t _root_.OAI.NumberTheory.Transcendence.Curves.reflectSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.cast _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.single_d _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.slot_apply _root_.OAI.NumberTheory.Transcendence.EtRoot.lift_root _root_.OAI.NumberTheory.Transcendence.EtSite.ev_apply _root_.OAI.NumberTheory.Transcendence.EtSite.res_apply _root_.OAI.NumberTheory.Transcendence.EtSite.tensor_apply _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_refl _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_trans _root_.OAI.NumberTheory.Transcendence.Sol.ofPi_symm_eval _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_comp_left _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_comp_right _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_tmul
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Galois action on paths

We work with complex automorphisms and allow the embedding to move;
this avoids choices of paths for comparisons across embeddings.
The relation `ProPath.GalRel σ p p'` tests, for all finite étale
covers over the source ring, that the profinite paths match by conjugation
on their fibers. We develop its naturality and basic properties.

`ProGalois` is our (to-be-proved) main existence and uniqueness
interface for smooth affine curves.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Set Function Filter Topology

namespace Sol

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
  {ι ι' ι'' : R →+* ℂ} {x : Sol ι A} {x' : Sol ι' A} {x'' : Sol ι'' A}
  {σ τ : Gal(ℂ/ℚ)}

theorem Conj.conj_eq (h : Conj σ x x') :
    Sol.conj σ h.base x = x' := ext h

end Sol
namespace Curves

/-! ## Finite étale algebras -/

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]
  {ι ι' : k →+* ℂ} {σ : Gal(ℂ/ℚ)}
  {x y z : Sol ι A} {x' y' z' : Sol ι' A}

/-! ## Conjugate profinite paths -/

namespace ProPath

namespace GalRel

variable {p : ProPath x y} {p' : ProPath x' y'}

theorem mul {ι'' : k →+* ℂ} {x'' y'' : Sol ι'' A} {p'' : ProPath x'' y''}
    {τ : Gal(ℂ/ℚ)} (h : GalRel σ p p') (h' : GalRel τ p' p'') :
    GalRel (τ * σ) p p'' :=
  ⟨h.source.trans h'.source, h.target.trans h'.target,
    fun B u _ e => (h.tr B (Sol.Conj.conj σ h.source u)).trans (h'.tr B (fun b => e b))⟩

end GalRel

end ProPath

namespace ProPath
variable [ProGalois] [SmoothCurve k A]

variable (σ)

variable {σ} in
theorem GalRel.gal_eq {p : ProPath x y} {q : ProPath x' y'}
    (h : GalRel σ p q) : gal σ h.source h.target p = q :=
  (galRel ..).unique h

end ProPath

end Curves

/-! ## Algebraic endpoints -/

namespace Sol

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
  {ι ι' : R →+* ℂ} {x : Sol ι A} {σ : Gal(ℂ/ℚ)}

theorem Conj.of_galRes_eq (hx : x.Algebraic)
    {x' : Sol ι' A} (h : Conj σ x x') {τ : Gal(ℂ/ℚ)} (e : galRes τ = galRes σ) :
    Conj τ x x' :=
  fun a => (coe_galRes τ ⟨x a,hx a⟩).symm.trans (by rw [e, coe_galRes]; exact h a)

theorem algebraic_extend {k : Type*} [Field k] [NumberField k] [Algebra k A]
    (x : Sol (RingHom.id k) A) (ι : k →+* ℂ) : (x.extend ι).Algebraic :=
  fun a => mem_algebraicClosure_iff.mpr
    ((Algebra.IsAlgebraic.isAlgebraic (x a)).algHom ⟨ι, fun r => by simp⟩)

end Sol
namespace Curves

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]
  {ι ι' : k →+* ℂ} {σ τ : Gal(ℂ/ℚ)}
  {x y : Sol ι A} {x' y' : Sol ι' A}

namespace ProPath

theorem GalRel.of_galRes_eq {p : ProPath x y} {p' : ProPath x' y'}
    (h : GalRel σ p p') (hx : x.Algebraic) (hy : y.Algebraic)
    (e : galRes τ = galRes σ) : GalRel τ p p' :=
  ⟨h.source.of_galRes_eq hx e, h.target.of_galRes_eq hy e,
    fun B _ _ g => (h.tr B (g.of_galRes_eq (B.algebraic hx _) e.symm)).of_galRes_eq
      (B.algebraic hy _) e⟩

variable [ProGalois] [SmoothCurve k A]

theorem continuous_gal {X : Type*} [TopologicalSpace X]
    {g : X → Gal(ℂ/ℚ)} {p : X → ProPath x y}
    (hx : x.Algebraic) (hy : y.Algebraic)
    (hx' : ∀ t, Sol.Conj (g t) x x') (hy' : ∀ t, Sol.Conj (g t) y y')
    (hc : Continuous (galRes ∘ g)) (hp : Continuous p) :
    Continuous (fun t => gal (g t) (hx' t) (hy' t) (p t)) :=
  GalRel.continuous (fun _ => galRel ..) hp
    (fun B u => (B.algebraic hx u).continuous_conj g hc hx')
    (fun B u => (B.algebraic hy u).continuous_conj g hc hy')

end ProPath

end Curves
end OAI.NumberTheory.Transcendence
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Paths_GalExists
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge.Pair.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunAffFrameForallForallSolEquiv _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Existence of matched paths

Profinite path transport constraints into finite fibers are clopen.
By compactness, to find a profinite path satisfying a tensor-stable
family of constraints, it suffices to check that each pair of points
to match is joined. For curves (`CurveComponents`) this in turn can
be tested on geometric idempotents.

In particular we prove existence of Galois conjugate profinite paths.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open TensorProduct Set Filter Topology

/-! ## Points on tensor products -/

namespace Curves

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]
  {ι ι' : k →+* ℂ} {σ : Gal(ℂ/ℚ)}
  {x y : Sol ι A} {x' y' : Sol ι' A}

namespace FinEt

theorem exists_tr_iff (B : FinEt k A) (u : B.Fiber x) (v : B.Fiber y) :
    (∃ p, B.tr p u = v) ↔ Joined (B.point u) (B.point v) := by
  constructor
  · rintro ⟨p, h⟩
    obtain ⟨q, _⟩ := (B.tr_eq_iff ..).mp h
    exact q.joined
  · intro h
    let q : ProPath (B.point u) (B.point v) := ⟨h, 1⟩
    exact ⟨(q.map (B.proj ι)).cast (B.proj_point u).symm (B.proj_point v).symm,
      (B.tr_eq_iff ..).mpr ⟨q, by
        erw [ProPath.cast_cast]
        rfl⟩⟩

end FinEt

/-! ## Testing components -/

theorem idempotent_eq_of_joined (h : Joined x y) (a : A) (ha : IsIdempotentElem a) :
    x a = y a := by
  let f (x : Sol ι A) : ({0, 1} : Set ℂ) :=
    ⟨x a, IsIdempotentElem.iff_eq_zero_or_one.mp (ha.map x)⟩
  let p := h.somePath.map (f := f) ((Sol.continuous_apply _).subtype_mk _)
  exact congrArg Subtype.val ((isPreconnected_range p.continuous).subsingleton
    ⟨0, p.source⟩ ⟨1, p.target⟩)

end Curves
end OAI.NumberTheory.Transcendence
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Geo_Topos_OverMap
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.EtO.instAdditiveOEtOSheets _root_.OAI.NumberTheory.Transcendence.EtO.instHasMulOEtOSheets _root_.OAI.NumberTheory.Transcendence.EtO.instHasSMulOEtOSheets _root_.OAI.NumberTheory.Transcendence.EtO.instHasSMulOStalkEtOSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.OverPoint.instIsIsoSchemeMapLoc _root_.OAI.NumberTheory.Transcendence.OverPoint.instIsIsoSchemeMapLocTo _root_.OAI.NumberTheory.Transcendence.OverPoint.instIsLocalHomOPushSchemeEtFieldRingHomMapO _root_.OAI.NumberTheory.Transcendence.OverPoint.instIsLocalHomOΩRingHomVal _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveForallPi _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunAffFrameForallForallSolEquiv _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunFrameForallForallPtOverEquiv _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instHasSMulOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.Site.FPath.instCompactSpace _root_.OAI.NumberTheory.Transcendence.Site.FPath.instGroup _root_.OAI.NumberTheory.Transcendence.Site.FPath.instT2Space _root_.OAI.NumberTheory.Transcendence.Site.FPath.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunPairingForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instEtaleHomScheme _root_.OAI.NumberTheory.Transcendence.instEtaleLeftScheme _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.add_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.EtO.globalEquiv_apply _root_.OAI.NumberTheory.Transcendence.EtO.secEquiv_apply _root_.OAI.NumberTheory.Transcendence.EtSite.chartEquiv_apply _root_.OAI.NumberTheory.Transcendence.EtSite.ev_apply _root_.OAI.NumberTheory.Transcendence.EtSite.map_pt _root_.OAI.NumberTheory.Transcendence.EtSite.res_apply _root_.OAI.NumberTheory.Transcendence.EtSite.tensor_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.add_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.neg_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sub_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.zero_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.id_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.eval_apply _root_.OAI.NumberTheory.Transcendence.ModSh.pre_apply _root_.OAI.NumberTheory.Transcendence.ModSh.res_apply _root_.OAI.NumberTheory.Transcendence.OverPoint.Lift.apply_center_up _root_.OAI.NumberTheory.Transcendence.OverPoint.Lift.downO_germ _root_.OAI.NumberTheory.Transcendence.OverPoint.Lift.germ_appTop _root_.OAI.NumberTheory.Transcendence.OverPoint.Lift.support_spanPt _root_.OAI.NumberTheory.Transcendence.OverPoint.center_push _root_.OAI.NumberTheory.Transcendence.OverPoint.hom_apply _root_.OAI.NumberTheory.Transcendence.OverPoint.map_rv _root_.OAI.NumberTheory.Transcendence.OverPoint.push_locPt _root_.OAI.NumberTheory.Transcendence.OverPoint.push_mapLoc _root_.OAI.NumberTheory.Transcendence.OverPoint.push_mapLocTo _root_.OAI.NumberTheory.Transcendence.OverPoint.rv_ofRing _root_.OAI.NumberTheory.Transcendence.OverPoint.spMap_mapO _root_.OAI.NumberTheory.Transcendence.OverPoint.val_mapO _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.eval_apply _root_.OAI.NumberTheory.Transcendence.RingSh.pre_apply _root_.OAI.NumberTheory.Transcendence.RingSh.res_apply _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_add _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_of_mem _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_zero _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.intCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.mul_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.natCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.one_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pow_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pullOpen_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.smul_app _root_.OAI.NumberTheory.Transcendence.Sheets.RegOn.sec_app _root_.OAI.NumberTheory.Transcendence.Sheets.coactAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.coact_add _root_.OAI.NumberTheory.Transcendence.Sheets.coact_const _root_.OAI.NumberTheory.Transcendence.Sheets.coact_neg _root_.OAI.NumberTheory.Transcendence.Sheets.coact_ofCoact _root_.OAI.NumberTheory.Transcendence.Sheets.coact_ofCoalgebra _root_.OAI.NumberTheory.Transcendence.Sheets.coact_sub _root_.OAI.NumberTheory.Transcendence.Sheets.coact_zero _root_.OAI.NumberTheory.Transcendence.Sheets.extendAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.extract_coact _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_app _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_symm_app _root_.OAI.NumberTheory.Transcendence.Site.FPath.refl_trans _root_.OAI.NumberTheory.Transcendence.Site.FPath.symm_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.symm_trans _root_.OAI.NumberTheory.Transcendence.Site.FPath.trAdd_toEquiv _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_refl _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_trans _root_.OAI.NumberTheory.Transcendence.Site.FPath.tr_refl _root_.OAI.NumberTheory.Transcendence.Site.FPath.tr_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.tr_trans _root_.OAI.NumberTheory.Transcendence.Site.FPath.trans_refl _root_.OAI.NumberTheory.Transcendence.Site.FPath.trans_symm _root_.OAI.NumberTheory.Transcendence.Site.G.coact_sheets _root_.OAI.NumberTheory.Transcendence.Site.G.dupRingHom_apply _root_.OAI.NumberTheory.Transcendence.Site.G.dup_germ _root_.OAI.NumberTheory.Transcendence.Site.G.dup_global _root_.OAI.NumberTheory.Transcendence.Site.G.dup_intCast _root_.OAI.NumberTheory.Transcendence.Site.G.dup_natCast _root_.OAI.NumberTheory.Transcendence.Site.G.dup_smul _root_.OAI.NumberTheory.Transcendence.Site.G.extractRingHom_apply _root_.OAI.NumberTheory.Transcendence.Site.G.extract_dup _root_.OAI.NumberTheory.Transcendence.Site.G.extract_germ _root_.OAI.NumberTheory.Transcendence.Site.G.extract_global _root_.OAI.NumberTheory.Transcendence.Site.G.extract_intCast _root_.OAI.NumberTheory.Transcendence.Site.G.extract_map _root_.OAI.NumberTheory.Transcendence.Site.G.extract_map₂ _root_.OAI.NumberTheory.Transcendence.Site.G.extract_natCast _root_.OAI.NumberTheory.Transcendence.Site.G.extract_smul _root_.OAI.NumberTheory.Transcendence.Site.G.lift_germ _root_.OAI.NumberTheory.Transcendence.Site.G.mapRingHom_germ _root_.OAI.NumberTheory.Transcendence.Site.G.map_extract_dup _root_.OAI.NumberTheory.Transcendence.Site.G.map_germ _root_.OAI.NumberTheory.Transcendence.Site.G.map_global _root_.OAI.NumberTheory.Transcendence.Site.G.map_id _root_.OAI.NumberTheory.Transcendence.Site.G.map₂_germ _root_.OAI.NumberTheory.Transcendence.Site.G.map₂_global _root_.OAI.NumberTheory.Transcendence.Site.G.pair_germ _root_.OAI.NumberTheory.Transcendence.Site.G.skyEquiv_apply _root_.OAI.NumberTheory.Transcendence.Site.coact_chart _root_.OAI.NumberTheory.Transcendence.TopSite.map_pt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Morphisms and charts of a point-tested site

Unit, composition and pullback of charts. Identification with
`MorphismProperty.Over`. Geometric morphisms induced by maps of base objects.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory CategoryTheory.Limits

universe u

variable {C : Type u} [Category.{0} C]
variable {P : MorphismProperty C}
variable {ι : Type u} {Z : ι → C} {X Y : C}

namespace OverSite

open OverPoint

variable [HasPullbacks C] [P.IsStableUnderBaseChange] [P.IsMultiplicative]
    [P.HasOfPostcompProperty P]

variable {f : X ⟶ Y} {U : OverChart P X} {V : OverChart P Y} {g : U.left ⟶ V.left}

/-- A lift of `f` to `V.left` induces a section of the inverse image chart. -/
theorem triangle_global (g : X ⟶ V.left) (w : g ≫ V.hom = f) :
    ((map P Z f).over V).Global (fun p => ⟨p.hom ≫ g, by simp [w]⟩) := by
  intro U
  have w' : CommSq (U.hom ≫ g) U.hom V.hom f := ⟨by rw [Category.assoc, w]⟩
  exact (square_good w').congr fun p x => Lift.ext (x.fac_assoc _)

/-- Tautological section `p.taut`. -/
theorem taut_global (V : OverChart P Y) :
    ((map P Z V.hom).over V).Global (fun p => p.taut V.hom) :=
  fun U => (triangle_global _ (Category.id_comp V.hom) U).congr fun _ _ =>
    Lift.ext (Category.comp_id _)

end OverSite

end OAI.NumberTheory.Transcendence
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Deep_Et_EtO
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveForallPi _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunAffFrameForallForallSolEquiv _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunFrameForallForallPtOverEquiv _root_.OAI.NumberTheory.Transcendence.Site.FPath.instCompactSpace _root_.OAI.NumberTheory.Transcendence.Site.FPath.instGroup _root_.OAI.NumberTheory.Transcendence.Site.FPath.instT2Space _root_.OAI.NumberTheory.Transcendence.Site.FPath.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Schemes, charts and the structure sheaf on the étale site

* Morphisms from the strict localizations glue uniquely to a morphism
  of schemes provided they are étale locally represented by such.
* Charts on the small étale site are sheaves (subcanonicity).
* Ring sheaf `EtO X` with stalks the strict henselizations
  and sections identified with the usual global sections functor.
-/

section
noncomputable section
open CategoryTheory Limits AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence

open OverPoint

variable {X Y Z : Scheme.{0}}

namespace EtSite

variable {U V W : X.EtChart} {ι : Type*}

variable {D : Y.EtChart} {f : X ⟶ Y}

lemma over_good_iff (s : ∀ x : X.GeomPt, x.Lift U.hom → (x.push f).Lift D.hom) :
    ((map f).over D).Good (U := U) s ↔
      ∃ (g : U.left ⟶ D.left) (w : CommSq g U.hom D.hom f),
        ∀ x t, s x t = t.map w := by
  refine ⟨fun hs => ?_, fun ⟨g, w, h⟩ => (OverSite.square_good w).congr fun x t => (h x t).symm⟩
  have pb := D.isPullback f
  let e (x : X.GeomPt) := Lift.equiv x pb
  have h : ((EtSite X).chart (D.pull f)).Good (U := U) (fun x t => (e x).symm (s x t)) :=
    (OverSite.square_good pb.toCommSq).map.reflect (fun x => (e x).injective)
      (hs.congr fun x t => ((e x).apply_symm_apply _).symm)
  obtain ⟨i, hi⟩ := (chart_good_iff _).mp h
  refine ⟨i.left ≫ D.fst f, ⟨by rw [Category.assoc, pb.w, i.w_assoc]⟩, fun x t => ?_⟩
  exact ((e x).symm_apply_eq.mp (congrFun (congrFun hi x) t)).trans
    (Lift.ext (Category.assoc ..))

lemma over_global_iff (s : ∀ x : X.GeomPt, (x.push f).Lift D.hom) :
    ((map f).over D).Global s ↔ ∃ g : X ⟶ D.left, g ≫ D.hom = f ∧
      ∀ x, (s x).hom = x.hom ≫ g := by
  refine ⟨fun hs => ?_, fun ⟨g, w, h⟩ U => (OverSite.triangle_global g w U).congr
    fun x _ => Lift.ext (h x).symm⟩
  obtain ⟨g, w, e⟩ := (over_good_iff _).mp (hs (Scheme.EtChart.of (𝟙 X)))
  exact ⟨g, w.w.trans (Category.id_comp _), fun x =>
    congrArg Lift.hom (e x ⟨x.hom, Category.comp_id _⟩)⟩

end EtSite

end OAI.NumberTheory.Transcendence
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Deep_Comonad_Finite
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.EtO.instAdditiveOEtOSheets _root_.OAI.NumberTheory.Transcendence.EtO.instHasMulOEtOSheets _root_.OAI.NumberTheory.Transcendence.EtO.instHasSMulOEtOSheets _root_.OAI.NumberTheory.Transcendence.EtO.instHasSMulOStalkEtOSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveForallPi _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunAffFrameForallForallSolEquiv _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunFrameForallForallPtOverEquiv _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instHasSMulOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.Site.FPath.instCompactSpace _root_.OAI.NumberTheory.Transcendence.Site.FPath.instGroup _root_.OAI.NumberTheory.Transcendence.Site.FPath.instT2Space _root_.OAI.NumberTheory.Transcendence.Site.FPath.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunPairingForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Finite products and predicates
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Sheets
open Site (G)
open CategoryTheory

variable {S : Site} {A : S.pt → Type*} {B : S.pt → Type*}
variable {a : Sheets A} {b : Sheets B}
variable {P Q : ∀ p, A p → Prop}

theorem Open.map_val (hp : a.Open P) : hp.sub.Map a (fun _ => Subtype.val) :=
  fun _ _ h => h

end OAI.NumberTheory.Transcendence.Sheets
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Deep_Lisse_Basic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.EtO.instAdditiveOEtOSheets _root_.OAI.NumberTheory.Transcendence.EtO.instHasMulOEtOSheets _root_.OAI.NumberTheory.Transcendence.EtO.instHasSMulOEtOSheets _root_.OAI.NumberTheory.Transcendence.EtO.instHasSMulOStalkEtOSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instSub _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instZero _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveForallPi _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunAffFrameForallForallSolEquiv _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instHasSMulOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.Site.FPath.instCompactSpace _root_.OAI.NumberTheory.Transcendence.Site.FPath.instT2Space _root_.OAI.NumberTheory.Transcendence.Site.FPath.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunPairingForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local systems and the finite path groupoid

In the concrete points-and-sheets model of sheaves,
* `Sheets.IsLocal` says that a sheaf is a local system, i.e. locally constant.
* `Sheets.Lisse` requires in addition that the fibers are finite.
* `Site.FPath` uses these finite local systems, giving the profinite fundamental groupoid.

These notions are used both for topological spaces and for small étale sites,
e.g. in the étale–Betti comparison for suitable families over a curve
(moving the reader/writer data in paper 1).
-/

section

noncomputable section

universe u

namespace OAI.NumberTheory.Transcendence

open CategoryTheory

variable {S : Site.{u}} {A : S.pt → Type*} {B : S.pt → Type*}
  {a : Sheets A} {b : Sheets B}

namespace Site.FPath

variable {x y z w : S.pt}

theorem tr_hom (g : S.FPath x y) (ha : a.Lisse) (hb : b.Lisse)
    (f : a.Hom b) (i : A x) : g.tr hb (f x i) = f y (g.tr ha i) :=
  g.tr_map ha hb f.map i

theorem trans_assoc (g : S.FPath x y) (h : S.FPath y z) (k : S.FPath z w) :
    (g.trans h).trans k = g.trans (h.trans k) := rfl

theorem mul_def (g h : S.FPath x x) : g * h = h.trans g := rfl

end Site.FPath

end OAI.NumberTheory.Transcendence
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Deep_Lisse_Near
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.EtO.instAdditiveOEtOSheets _root_.OAI.NumberTheory.Transcendence.EtO.instHasMulOEtOSheets _root_.OAI.NumberTheory.Transcendence.EtO.instHasSMulOEtOSheets _root_.OAI.NumberTheory.Transcendence.EtO.instHasSMulOStalkEtOSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunAffFrameForallForallSolEquiv _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunFrameForallForallPtOverEquiv _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instHasSMulOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.Site.FPath.instCompactSpace _root_.OAI.NumberTheory.Transcendence.Site.FPath.instGroup _root_.OAI.NumberTheory.Transcendence.Site.FPath.instT2Space _root_.OAI.NumberTheory.Transcendence.Site.FPath.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunPairingForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Finite refinements and products

Refinement lemmas for concrete sites, including working "near" a chart point.
Finite products of sheaves in the concrete model.
-/

section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory

namespace Sheets

variable {S : Site} {U : S.Obj}
variable {A : S.pt → Type*} {B : S.pt → Type*} {a : Sheets A} {b : Sheets B}
  {C : S.pt → Type*} {c : Sheets C}

theorem Good.pair {s : S.Fam A U} {t : S.Fam B U} (hs : a.Good s) (ht : b.Good t) :
    (a.prod b).Good (fun p x => (s p x, t p x)) := ⟨hs, ht⟩

variable {ι : Type*} [Finite ι] {D : ι → S.pt → Type*}

theorem map_eval (d : ∀ i, Sheets (D i)) (i) :
    (pi d).Map (d i) (fun _ x => x i) := fun _ _ h => h i

end Sheets

end OAI.NumberTheory.Transcendence
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Deep_Lisse_Operations
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.EtO.instAdditiveOEtOSheets _root_.OAI.NumberTheory.Transcendence.EtO.instHasMulOEtOSheets _root_.OAI.NumberTheory.Transcendence.EtO.instHasSMulOEtOSheets _root_.OAI.NumberTheory.Transcendence.EtO.instHasSMulOStalkEtOSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunAffFrameForallForallSolEquiv _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instHasSMulOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.Site.FPath.instCompactSpace _root_.OAI.NumberTheory.Transcendence.Site.FPath.instT2Space _root_.OAI.NumberTheory.Transcendence.Site.FPath.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunPairingForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.add_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.EtO.globalEquiv_apply _root_.OAI.NumberTheory.Transcendence.EtO.secEquiv_apply _root_.OAI.NumberTheory.Transcendence.EtSite.chartEquiv_apply _root_.OAI.NumberTheory.Transcendence.EtSite.map_pt _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.add_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.neg_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sub_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.zero_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.id_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.eval_apply _root_.OAI.NumberTheory.Transcendence.ModSh.pre_apply _root_.OAI.NumberTheory.Transcendence.ModSh.res_apply _root_.OAI.NumberTheory.Transcendence.OverSite.map_pt _root_.OAI.NumberTheory.Transcendence.OverSite.square_app _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.eval_apply _root_.OAI.NumberTheory.Transcendence.RingSh.pre_apply _root_.OAI.NumberTheory.Transcendence.RingSh.res_apply _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_add _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_of_mem _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_zero _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.intCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.mul_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.natCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.one_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pow_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pullOpen_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.smul_app _root_.OAI.NumberTheory.Transcendence.Sheets.RegOn.sec_app _root_.OAI.NumberTheory.Transcendence.Sheets.coactAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.coact_add _root_.OAI.NumberTheory.Transcendence.Sheets.coact_const _root_.OAI.NumberTheory.Transcendence.Sheets.coact_neg _root_.OAI.NumberTheory.Transcendence.Sheets.coact_ofCoact _root_.OAI.NumberTheory.Transcendence.Sheets.coact_ofCoalgebra _root_.OAI.NumberTheory.Transcendence.Sheets.coact_sub _root_.OAI.NumberTheory.Transcendence.Sheets.coact_zero _root_.OAI.NumberTheory.Transcendence.Sheets.extendAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.extract_coact _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_app _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_symm_app _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_refl _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_trans _root_.OAI.NumberTheory.Transcendence.Site.G.coact_sheets _root_.OAI.NumberTheory.Transcendence.Site.G.dupRingHom_apply _root_.OAI.NumberTheory.Transcendence.Site.G.dup_germ _root_.OAI.NumberTheory.Transcendence.Site.G.dup_global _root_.OAI.NumberTheory.Transcendence.Site.G.dup_intCast _root_.OAI.NumberTheory.Transcendence.Site.G.dup_natCast _root_.OAI.NumberTheory.Transcendence.Site.G.dup_smul _root_.OAI.NumberTheory.Transcendence.Site.G.extractRingHom_apply _root_.OAI.NumberTheory.Transcendence.Site.G.extract_dup _root_.OAI.NumberTheory.Transcendence.Site.G.extract_germ _root_.OAI.NumberTheory.Transcendence.Site.G.extract_global _root_.OAI.NumberTheory.Transcendence.Site.G.extract_intCast _root_.OAI.NumberTheory.Transcendence.Site.G.extract_map _root_.OAI.NumberTheory.Transcendence.Site.G.extract_map₂ _root_.OAI.NumberTheory.Transcendence.Site.G.extract_natCast _root_.OAI.NumberTheory.Transcendence.Site.G.extract_smul _root_.OAI.NumberTheory.Transcendence.Site.G.lift_germ _root_.OAI.NumberTheory.Transcendence.Site.G.mapRingHom_germ _root_.OAI.NumberTheory.Transcendence.Site.G.map_extract_dup _root_.OAI.NumberTheory.Transcendence.Site.G.map_germ _root_.OAI.NumberTheory.Transcendence.Site.G.map_global _root_.OAI.NumberTheory.Transcendence.Site.G.map_id _root_.OAI.NumberTheory.Transcendence.Site.G.map₂_germ _root_.OAI.NumberTheory.Transcendence.Site.G.map₂_global _root_.OAI.NumberTheory.Transcendence.Site.G.pair_germ _root_.OAI.NumberTheory.Transcendence.Site.G.skyEquiv_apply _root_.OAI.NumberTheory.Transcendence.Site.coact_chart _root_.OAI.NumberTheory.Transcendence.TopSite.map_pt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local systems: operations and functoriality

Products, pullbacks, and the induced operations on finite paths.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory

variable {S : Site} {U V : S.Obj}
variable {A : S.pt → Type*} {B : S.pt → Type*} {C : S.pt → Type*}
  {a : Sheets A} {b : Sheets B} {c : Sheets C}
variable {ι : Type*} [Finite ι] {D : ι → S.pt → Type*} {d : ∀ i, Sheets (D i)}
variable {I : Type*} {J : Type*}
variable {R : Site}

namespace Sheets

theorem IsLocal.pull (ha : a.IsLocal) (f : Geom R S) : (f.pullSheets a).IsLocal :=
  of_frames fun p => by
    obtain ⟨U, x, e, -⟩ := ha.frame (f p)
    obtain ⟨V, y, u, hu, -⟩ := (f.over U).exists_good x
    exact ⟨V, y, _, ⟨e.pull f (mkSec _ u hu)⟩⟩

end Sheets

namespace Site.FPath

variable {p q : S.pt}
open Sheets

theorem tr_pi (g : S.FPath p q) (hd : ∀ i, (d i).Lisse) :
    g.tr (Lisse.pi hd) = Equiv.piCongrRight (fun i => g.tr (hd i)) := by
  ext v i
  exact (g.tr_map (Lisse.pi hd) (hd i) (map_eval d i) v).symm


theorem tr_global (g : S.FPath p q) (ha : a.Lisse)
    {s : ∀ r, A r} (hs : a.Global s) : g.tr ha (s p) = s q :=
  g.tr_hom (lisse_const S Unit) ha (mkGlobal a s hs) ()

@[simp]
theorem tr_const (g : S.FPath p q) (I : Type*) [Finite I] :
    g.tr (lisse_const S I) = .refl _ := by
  ext i
  exact g.tr_global _ (global_const S i)

end Site.FPath

end OAI.NumberTheory.Transcendence
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Geo_Topos_Quotient
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.EtO.instAdditiveOEtOSheets _root_.OAI.NumberTheory.Transcendence.EtO.instHasMulOEtOSheets _root_.OAI.NumberTheory.Transcendence.EtO.instHasSMulOEtOSheets _root_.OAI.NumberTheory.Transcendence.EtO.instHasSMulOStalkEtOSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveForallPi _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunAffFrameForallForallSolEquiv _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunFrameForallForallPtOverEquiv _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instHasSMulOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.Site.FPath.instCompactSpace _root_.OAI.NumberTheory.Transcendence.Site.FPath.instGroup _root_.OAI.NumberTheory.Transcendence.Site.FPath.instT2Space _root_.OAI.NumberTheory.Transcendence.Site.FPath.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunPairingForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Quotient sheaves

Descent of morphisms/operations along surjections. Construction of a quotient
sheaf, given stalkwise quotient maps whose kernel pairs are open.
-/

section

namespace OAI.NumberTheory.Transcendence.Sheets

open CategoryTheory

variable {S : Site}
variable {A : S.pt → Type*} {B : S.pt → Type*} {C : S.pt → Type*}
variable {A' : S.pt → Type*} {B' : S.pt → Type*}
variable {a : Sheets A} {b : Sheets B} {c : Sheets C}
variable {a' : Sheets A'} {b' : Sheets B'}
variable {f : ∀ p, A p → B p}

theorem map_quotient (hf : a.KernelPairOpen f) (hsurj : ∀ p, Function.Surjective (f p)) :
    a.Map (a.quotient f hf hsurj) f :=
  fun _ _ hs => (a.quotientBasis f hf hsurj).good ⟨_, hs, rfl⟩

end OAI.NumberTheory.Transcendence.Sheets
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Deep_Lisse_Paths
attribute [-instance] _root_.AlgebraicGeometry.Scheme.instCategoryEtChart _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instDiscreteTopologyTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.EtO.instAdditiveOEtOSheets _root_.OAI.NumberTheory.Transcendence.EtO.instHasMulOEtOSheets _root_.OAI.NumberTheory.Transcendence.EtO.instHasSMulOEtOSheets _root_.OAI.NumberTheory.Transcendence.EtO.instHasSMulOStalkEtOSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunAffFrameForallForallSolEquiv _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instHasSMulOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunPairingForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.add_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.EtO.globalEquiv_apply _root_.OAI.NumberTheory.Transcendence.EtO.secEquiv_apply _root_.OAI.NumberTheory.Transcendence.EtSite.chartEquiv_apply _root_.OAI.NumberTheory.Transcendence.EtSite.map_pt _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.add_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.neg_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sub_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.zero_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.id_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.eval_apply _root_.OAI.NumberTheory.Transcendence.ModSh.pre_apply _root_.OAI.NumberTheory.Transcendence.ModSh.res_apply _root_.OAI.NumberTheory.Transcendence.OverSite.map_pt _root_.OAI.NumberTheory.Transcendence.OverSite.square_app _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.eval_apply _root_.OAI.NumberTheory.Transcendence.RingSh.pre_apply _root_.OAI.NumberTheory.Transcendence.RingSh.res_apply _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_add _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_of_mem _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_zero _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.intCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.mul_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.natCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.one_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pow_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pullOpen_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.smul_app _root_.OAI.NumberTheory.Transcendence.Sheets.RegOn.sec_app _root_.OAI.NumberTheory.Transcendence.Sheets.extendAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_app _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_symm_app _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_refl _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_trans _root_.OAI.NumberTheory.Transcendence.TopSite.map_pt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Existence of finite paths; local realization on frames

Finite paths are choices of equivalences on finite local systems,
subject to naturality constraints. We give them their profinite topology.
The key existence lemma is that frames on sufficiently fine charts can
be realized simultaneously on any finite set of tests by actual paths.
For simplicity we prove the version for a preconnected site.

Hence Galois theory on a preconnected site:
* finite paths exist (`nonempty`);
* monodromy fully faithful (`exists_map`, `map_unique`);
* every continuous finite action realized (`realize`, `realize_tr`);
* separation of closed subgroups by fixed vectors (`mem_closure_of_fixed`).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory Topology

variable {S : Site} {p q r : S.pt}

namespace Site

namespace FPath

namespace Condition

attribute [local instance] OAI.NumberTheory.Transcendence.Site.FPath.instDiscreteTopologyEquivFin
theorem Holds.trans {c : Condition S} {g : Space p q} {h : Space q r}
    (hg : c.Holds g) (hh : c.Holds h) :
    c.Holds (fun t => (g t).trans (h t)) := by
  intro i; unfold Holds at hg hh; simp only [Equiv.trans_apply, hg, hh]

theorem Holds.symm {c : Condition S} {g : Space p q} (hg : c.Holds g) :
    c.Holds (fun t => (g t).symm) := by
  intro i; dsimp; rw [Equiv.symm_apply_eq, hg, Equiv.apply_symm_apply]

end Condition

attribute [local instance] OAI.NumberTheory.Transcendence.Site.FPath.instTopologicalSpaceEquivFin
attribute [local instance] OAI.NumberTheory.Transcendence.Site.FPath.instDiscreteTopologyEquivFin
/-- Compactness principle: a condition on all paths which is open in test space
can be guaranteed with only finitely many naturality constraints. -/
theorem finite_control {U : Set (Space p q)} (ho : IsOpen U)
    (h : ∀ g : S.FPath p q, g.test ∈ U) :
    ∃ s : Finset (Condition S), ∀ g : Space p q, (∀ c ∈ s, c.Holds g) → g ∈ U := by
  obtain ⟨s, hs⟩ := ho.isClosed_compl.isCompact.elim_finite_subfamily_closed
    _ Condition.closed (by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro g ⟨hg, hc⟩
      obtain ⟨k, rfl⟩ := (mem_range_test _).mpr (Set.mem_iInter.mp hc)
      exact hg (h k))
  exact ⟨s, fun g hg => by
    by_contra hn
    exact (hs.subset ⟨hn, Set.mem_iInter₂.mpr hg⟩ : g ∈ (∅ : Set _))⟩

/-- Control the effect on finitely many tests. -/
theorem finite_control_test (p q : S.pt) (ts : Finset (FTest S)) :
    ∃ s : Finset (Condition S), ∀ g : Space p q, (∀ c ∈ s, c.Holds g) →
      ∃ k : S.FPath p q, ∀ t ∈ ts, g t = k.test t := by
  refine finite_control (U := {g | ∃ k : S.FPath p q, ∀ t ∈ ts, g t = k.test t})
    ?_ (fun k => ⟨k, fun _ _ => rfl⟩)
  rw [Set.ofPred_exists]
  refine isOpen_iUnion fun k => ?_
  simp only [Set.ofPred_forall]
  exact isOpen_biInter_finset fun _ _ =>
    (isOpen_discrete {_}).preimage (continuous_apply _)

open Sheets


theorem nonempty_space (h : S.Preconnected) (p q : S.pt) : Nonempty (Space p q) := by
  refine Classical.nonempty_pi.mpr fun t => ?_
  let P r := Nonempty (t.obj p ≃ t.obj r)
  have : S.Clopen P := fun r => by
    obtain ⟨U, x, e, -⟩ := t.isLocal.frame r
    exact ⟨U, x, fun _ y => ⟨Nonempty.map (·.trans (e _ y)), Nonempty.map (·.trans (e _ y).symm)⟩⟩
  exact (h this p q).mp ⟨.refl _⟩

theorem partial_frames (h : S.Preconnected) (p : S.pt)
    (s : Finset (Condition S)) (ts : Finset (FTest S)) :
    ∃ (U : S.Obj) (_ : S.ptOver U p) (g : ∀ q, S.ptOver U q → Space p q),
      (∀ q y, ∀ c ∈ s, c.Holds (g q y)) ∧
      (∀ t ∈ ts, ∀ i, t.sheets.Good (fun q y => g q y t i)) := by
  classical
  let js := (s.image Condition.a ∪ s.image Condition.b) ∪ ts
  obtain ⟨U, x, e, he⟩ := family_frame (fun t : js => t.val.isLocal) p
  let g (q) (y : S.ptOver U q) : Space p q :=
    fun t => if ht : t ∈ js then e ⟨t, ht⟩ q y else (nonempty_space h p q).some t
  have hg (t : FTest S) (ht : t ∈ js) i :
      t.sheets.Good (fun q y => g q y t i) := by
    simpa only [g, dite_eq_left ht] using (e ⟨t, ht⟩).good i
  have : Near x (fun q y => ∀ c : s, c.val.Holds (g q y)) := by
    apply Near.all
    rintro ⟨c, hc⟩
    have ha : c.a ∈ js := Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hc))
    have hb : c.b ∈ js := Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hc))
    show Near x (fun q y => ∀ _, _)
    apply Near.all
    intro i
    exact (hg _ hb _).near_eq (c.f.map (hg _ ha i)) (by simp [g, ha, hb, he])
  obtain ⟨V, y, f, -, h'⟩ := this
  exact ⟨V, y, fun q z => g q (S.map f q z), fun q z c hc => h' q z ⟨c, hc⟩,
    fun _ ht i => (hg _ (Finset.mem_union_right _ ht) i).res f⟩

theorem nonempty (h : S.Preconnected) (p q : S.pt) : Nonempty (S.FPath p q) := by
  obtain ⟨s, hs⟩ := finite_control_test p q ∅
  let P r := ∃ g : Space p r, ∀ c ∈ s, c.Holds g
  have : S.Clopen P := fun r => by
    obtain ⟨U, x, g, hg, -⟩ := partial_frames h r s ∅
    exact ⟨U, x, fun u y =>
      ⟨fun ⟨_, hk⟩ => ⟨_, fun c hc => (hk c hc).trans (hg u y c hc)⟩,
       fun ⟨_, hk⟩ => ⟨_, fun c hc => (hk c hc).trans (hg u y c hc).symm⟩⟩⟩
  obtain ⟨g, hg⟩ := (h this p q).mp ⟨fun _ => .refl _, fun _ _ _ => rfl⟩
  exact (hs g hg).nonempty

/-- Simultaneously frame finitely many tests by actual paths. -/
theorem frames (h : S.Preconnected) (p : S.pt) (ts : Finset (FTest S)) :
    ∃ (U : S.Obj) (x : S.ptOver U p) (k : ∀ q, S.ptOver U q → S.FPath p q),
      k p x = .refl p ∧
      ∀ t ∈ ts, ∀ i, t.sheets.Good (fun q y => (k q y).test t i) := by
  obtain ⟨s, hs⟩ := finite_control_test p p ts
  obtain ⟨U, x, g, hc, hg⟩ := partial_frames h p s ts
  have (q) (y : S.ptOver U q) : ∃ k : S.FPath p q, ∀ t ∈ ts, k.test t = g q y t := by
    obtain ⟨l⟩ := nonempty h p q
    obtain ⟨k, hk⟩ := hs _ fun c hcs => (hc q y c hcs).trans (c.holds l.symm)
    exact ⟨k.trans l, fun t ht => by
      simp [FPath.trans, ← hk t ht, FPath.symm, Equiv.trans_assoc]⟩
  choose k hk using this
  exact ⟨U, x, fun q y => (k p x).symm.trans (k q y), symm_trans _,
    fun t ht i => (hg t ht ((k p x).symm.test t i)).congr
      (fun q y => by simp [FPath.trans, hk q y t ht])⟩

variable {A : S.pt → Type*} {B : S.pt → Type*} {a : Sheets A} {b : Sheets B}

theorem Web.frames_of_test (w : Web p) (ha : a.Lisse)
    (hw : ∀ j, ha.model.test.sheets.Good (fun q y => (w.path q y).test ha.model.test j)) :
    w.Frames ha :=
  fun i => ha.model.from_map (hw (ha.model.equiv p i))

theorem frame (h : S.Preconnected) (p : S.pt) (ha : a.Lisse) : ∃ w : Web p, w.Frames ha := by
  obtain ⟨U, x, k, e, hk⟩ := frames h p {ha.model.test}
  exact ⟨⟨U, x, k, e⟩, Web.frames_of_test _ _ (hk _ (by simp))⟩

theorem frame_pair (h : S.Preconnected) (p : S.pt) (ha : a.Lisse) (hb : b.Lisse) :
    ∃ w : Web p, w.Frames ha ∧ w.Frames hb := by
  classical
  obtain ⟨U, x, k, e, hk⟩ := frames h p {ha.model.test, hb.model.test}
  exact ⟨⟨U, x, k, e⟩, Web.frames_of_test _ _ (hk _ (by simp)),
    Web.frames_of_test _ _ (hk _ (by simp))⟩

theorem Web.Frames.local_move {w : Web p} {ha : a.Lisse} (hw : w.Frames ha)
    {U : S.Obj} {s : S.Fam A U} (hs : a.Good s) (y : S.ptOver U p) :
    ∃ (V : S.Obj) (z : S.ptOver V p) (f : V ⟶ w.U) (g : V ⟶ U),
      S.map g p z = y ∧ S.map f p z = w.x ∧
      ∀ q t, (w.path q (S.map f q t)).tr ha (s p y) = s q (S.map g q t) := by
  obtain ⟨V, z, f, g, hz, hz'⟩ := S.refine_pair w.x y
  obtain ⟨W, v, i, rfl, hi⟩ := a.local_eq ((hw (s p y)).res f) (hs.res g) z
    (by simp [hz, hz', w.here])
  exact ⟨W, v, i ≫ f, i ≫ g, by simpa, by simpa, by simpa⟩

/-- Full faithfulness of the local-system representation on the path groupoid. -/
theorem map_of_tr (h : S.Preconnected) (ha : a.Lisse) (hb : b.Lisse)
    {f : ∀ p, A p → B p}
    (hf : ∀ p q (k : S.FPath p q) i, k.tr hb (f p i) = f q (k.tr ha i)) :
    a.Map b f :=
  fun _ s hs => b.locality fun p y => by
    obtain ⟨w, wa, wb⟩ := frame_pair h p ha hb
    obtain ⟨V, z, g, l, hz, -, e⟩ := wa.local_move hs y
    exact ⟨V, z, l, hz, ((wb (f p (s p y))).res g).congr fun q t => by rw [hf, e]⟩

theorem exists_map (h : S.Preconnected) (ha : a.Lisse) (hb : b.Lisse)
    (f : A p → B p) (hf : ∀ k : S.FPath p p, ∀ i, k.tr hb (f i) = f (k.tr ha i)) :
    ∃ g : ∀ p, A p → B p, a.Map b g ∧ g p = f := by
  let k := fun q => (nonempty h p q).some
  let g q v := (k q).tr hb (f (((k q).tr ha).symm v))
  have e (q) (l : S.FPath p q) (i) : g q (l.tr ha i) = l.tr hb (f i) := by
    apply ((k q).tr hb).symm.injective
    simpa [g] using (hf (l.trans (k q).symm) i).symm
  refine ⟨g, map_of_tr h ha hb fun q r l v => ?_,
    funext fun i => by simpa using e p (.refl _) i⟩
  obtain ⟨i, rfl⟩ := ((k q).tr ha).surjective v
  rw [e]
  simpa using (e r ((k q).trans l) i).symm


/-- The topology can be tested with one element of one fiber at a time. -/
theorem nhds_basis {U : Set (S.FPath p q)} (k : S.FPath p q) (hU : U ∈ 𝓝 k) :
    ∃ (t : FTest S) (v : t.obj p), ∀ l : S.FPath p q,
      l.tr t.lisse v = k.tr t.lisse v → l ∈ U := by
  obtain ⟨V, hv, ho, hk⟩ := mem_nhds_iff.mp hU
  obtain ⟨W, hw, rfl⟩ := isOpen_induced_iff.mp ho
  obtain ⟨I, u, hu, hw⟩ := isOpen_pi_iff.mp hw k.test hk
  let J := Σ t : I, t.val.obj p
  let d := fun j : J => j.1.val
  let c := pi fun j => (d j).sheets
  have hc : c.Lisse := Lisse.pi fun j => (d j).lisse
  let v := fun j : J => j.2
  refine ⟨hc.model.test, hc.model.equiv p v, fun l hl => hv (hw fun t ht => ?_)⟩
  rw [tr_map l hc _ hc.model.to_map, tr_map k hc _ hc.model.to_map] at hl
  have e := (hc.model.equiv q).injective hl
  suffices l.test t = k.test t from this.symm ▸ (hu t ht).2
  rw [tr_pi l (fun j => (d j).lisse), tr_pi k (fun j => (d j).lisse)] at e
  ext i : 1
  simpa [d, v, tr_test] using congr_fun e ⟨⟨t, ht⟩, i⟩

theorem near_of_tr (h : S.Preconnected) (ha : a.Lisse)
    {P : ∀ p, A p → Prop}
    (hP : ∀ p q (k : S.FPath p q) i, P p i → P q (k.tr ha i))
    {U : S.Obj} {s : S.Fam A U} (hs : a.Good s) (y : S.ptOver U p) (hy : P p (s p y)) :
    Near y (fun q z => P q (s q z)) := by
  obtain ⟨w, hw⟩ := frame h p ha
  obtain ⟨V, v, f, g, ev, -, hh⟩ := hw.local_move hs y
  exact ⟨V, v, g, ev,
    fun q z => by dsimp; exact (hh q z) ▸ hP p q (w.path q _) _ hy⟩


theorem exists_lisse_sub (h : S.Preconnected) (ha : a.Lisse)
    {P : ∀ p, A p → Prop}
    (hP : ∀ p q (k : S.FPath p q) i, P p i → P q (k.tr ha i)) :
    ∃ b : Sheets (fun p => Subtype (P p)), b.Lisse ∧ b.Map a (fun _ => Subtype.val) := by
  have ho : a.Open P := fun _ _ hs _ => near_of_tr h ha hP hs
  have iff (p q) (k : S.FPath p q) (i) : P p i ↔ P q (k.tr ha i) :=
    ⟨hP p q k i, fun hi => by simpa using hP q p k.symm _ hi⟩
  have := ha.finite
  refine ⟨ho.sub, ⟨fun p => ?_, fun _ => inferInstance⟩, ho.map_val⟩
  obtain ⟨w, hw⟩ := frame h p ha
  exact ⟨w.U, w.x, fun q y => ((w.path q y).tr ha).subtypeEquiv (iff p q _),
    fun i => hw i.val⟩

theorem exists_lisse_quotient (h : S.Preconnected) (ha : a.Lisse)
    (f : ∀ p, A p → B p) (hf : ∀ p, Function.Surjective (f p))
    (tr' : ∀ {p q}, S.FPath p q → B p ≃ B q)
    (he : ∀ p q (k : S.FPath p q) i, f q (k.tr ha i) = tr' k (f p i)) :
    ∃ b : Sheets B, ∃ hb : b.Lisse, a.Map b f ∧
      ∀ p q (k : S.FPath p q), k.tr hb = tr' k := by
  have hop : a.KernelPairOpen f := fun _ _ _ hs ht _ y hy =>
    near_of_tr h (ha.prod ha) (P := fun p z => f p z.1 = f p z.2) (by
      intro p q k i hi
      rw [tr_prod k ha ha]
      change f q (k.tr ha _) = f q (k.tr ha _)
      rw [he, he, hi]) (hs.pair ht) y hy
  let b := a.quotient f hop hf
  have hm : a.Map b f := map_quotient hop hf
  have := ha.finite
  have hb : b.Lisse := by
    refine ⟨fun p => ?_, fun q => Finite.of_surjective _ (hf q)⟩
    obtain ⟨w, hw⟩ := frame h p ha
    refine ⟨w.U, w.x, fun q y => tr' (w.path q y), fun i => ?_⟩
    obtain ⟨v, rfl⟩ := hf p i
    exact (hm (hw v)).congr fun q y => he ..
  exact ⟨b, hb, hm, fun p q k => by
    ext v
    obtain ⟨i, rfl⟩ := hf p v
    rw [tr_map k ha hb hm, he]⟩

/-- Realize given finite transport on given fibers as monodromy. -/
theorem realize_tr (h : S.Preconnected) (p : S.pt) [Finite (B p)]
    (tr' : ∀ {q r}, S.FPath q r → B q ≃ B r)
    (hid : ∀ q, tr' (.refl q) = .refl _)
    (ht : ∀ q r s (k : S.FPath q r) (l : S.FPath r s),
      tr' (k.trans l) = (tr' k).trans (tr' l))
    (hc : IsLocallyConstant fun k : S.FPath p p => tr' k) :
    ∃ b : Sheets B, ∃ hb : b.Lisse, ∀ q r (k : S.FPath q r), k.tr hb = tr' k := by
  -- Find a single element with stabilizer acting trivially.
  obtain ⟨t, v, hv⟩ := nhds_basis (.refl p) ((hc {Equiv.refl _}).mem_nhds (hid p))
  have key (q) (k l : S.FPath p q) (e : k.tr t.lisse v = l.tr t.lisse v) :
      tr' k = tr' l := by
    have e' : tr' (k.trans l.symm) = Equiv.refl _ := hv _ (by simp [e])
    calc tr' k
        _ = tr' ((k.trans l.symm).trans l) := by simp [trans_assoc]
        _ = tr' l := by rw [ht, e', Equiv.refl_trans]
  -- Frames from the orbit trivialize the desired system.
  let P q (i : t.obj q) := ∃ k : S.FPath p q, k.tr t.lisse v = i
  obtain ⟨o, ho, hm⟩ := exists_lisse_sub h t.lisse (P := P) (by
    rintro q r l i ⟨k, rfl⟩
    exact ⟨k.trans l, by simp⟩)
  choose k hk using (fun q (i : Subtype (P q)) => show ∃ _, _ from i.property)
  let f q (z : Subtype (P q) × B p) := tr' (k q z.1) z.2
  have hf (q) : Function.Surjective (f q) := by
    obtain ⟨l⟩ := nonempty h p q
    let i : Subtype (P q) := ⟨_, l, rfl⟩
    exact fun b => ⟨(i, _), (tr' (k q i)).apply_symm_apply b⟩
  obtain ⟨b, hb, -, e⟩ := exists_lisse_quotient h (ho.prod (lisse_const S (B p))) f hf tr' (by
    intro q r l z
    rw [tr_prod l ho (lisse_const S (B p)), tr_const]
    have : tr' (k r (l.tr ho z.1)) = tr' ((k q z.1).trans l) :=
      key r _ _ (by rw [hk, tr_trans, Equiv.trans_apply, hk]; exact (l.tr_map ho _ hm _).symm)
    rw [ht] at this
    exact DFunLike.congr_fun this z.2)
  exact ⟨b, hb, e⟩

/-- Every continuous finite action of the fundamental group is a monodromy. -/
theorem realize (h : S.Preconnected) {I : Type*} [Finite I]
    (act : S.FPath p p →* Equiv.Perm I) (hc : IsLocallyConstant act) :
    ∃ b : Sheets (fun _ : S.pt => I), ∃ hb : b.Lisse, ∀ k : S.FPath p p, k.tr hb = act k := by
  let r q := (nonempty h p q).some
  let l q := (r p).symm.trans (r q)
  let close {q s} (k : S.FPath q s) := (l q).trans (k.trans (l s).symm)
  have ce (k : S.FPath p p) : close k = k := by simp [close, l]; exact trans_refl k
  obtain ⟨b, hb, e⟩ := realize_tr h p (B := fun _ => I) (fun k => act (close k))
    (fun q => by simp [close]; exact map_one act)
    (fun q r s k g => by
      have : close (k.trans g) = close g * close k := by
        simp only [mul_def, close, trans_assoc]
        rw [← trans_assoc (l r).symm, symm_trans, refl_trans]
      rw [this, map_mul]; rfl)
    (by simpa only [ce])
  exact ⟨b, hb, fun k => by rw [e, ce]⟩

end FPath
end Site
end OAI.NumberTheory.Transcendence
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Deep_Lisse_Affine
attribute [-instance] _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.Local.instIsScalarTowerSubtypeMemValuationSubringIntegers _root_.OAI.NumberTheory.Transcendence.Arith.Local.instIsScalarTowerSubtypeMemValuationSubringIntegers_1 _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instSubsingletonPPlaceRat _root_.OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge.Pair.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFiniteTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.EtO.instAdditiveOEtOSheets _root_.OAI.NumberTheory.Transcendence.EtO.instHasMulOEtOSheets _root_.OAI.NumberTheory.Transcendence.EtO.instHasSMulOEtOSheets _root_.OAI.NumberTheory.Transcendence.EtO.instHasSMulOStalkEtOSheetsSheets _root_.OAI.NumberTheory.Transcendence.EtO.instModuleOStalk _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.instNonemptyCarry _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.OverPoint.SmallAtlas.Nbhd.instIsCofiltered _root_.OAI.NumberTheory.Transcendence.OverPoint.SmallAtlas.Nbhd.instSmallCategory _root_.OAI.NumberTheory.Transcendence.OverPoint.instCommRingO _root_.OAI.NumberTheory.Transcendence.OverPoint.instEtaleTransBasis _root_.OAI.NumberTheory.Transcendence.OverPoint.instFlatLocMap _root_.OAI.NumberTheory.Transcendence.OverPoint.instFlatProj _root_.OAI.NumberTheory.Transcendence.OverPoint.instIsIsoSchemeMapLoc _root_.OAI.NumberTheory.Transcendence.OverPoint.instIsIsoSchemeMapLocTo _root_.OAI.NumberTheory.Transcendence.OverPoint.instIsLocalHomOPushSchemeEtFieldRingHomMapO _root_.OAI.NumberTheory.Transcendence.OverPoint.instIsLocalHomOsCenterORingHomOfOs _root_.OAI.NumberTheory.Transcendence.OverPoint.instIsLocalHomOΩRingHomVal _root_.OAI.NumberTheory.Transcendence.OverPoint.instNonemptyAffineBasis _root_.OAI.NumberTheory.Transcendence.OverPoint.instStrictHenselianO _root_.OAI.NumberTheory.Transcendence.OverPoint.instStrictUniqueLiftLocMap _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instHasSMulOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Sol.instPlotsComplex _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunPairingForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat _root_.OAI.NumberTheory.Transcendence.OverPoint.instDirectedSystemIdxBasisRingCoeRingHomStageMap
attribute [-simp] _root_.AlgebraicGeometry.Scheme.Hom.eval_spCoord _root_.AlgebraicGeometry.Scheme.pt.evalΓ_adj _root_.AlgebraicGeometry.Scheme.pt.evalΓ_global _root_.AlgebraicGeometry.Sp.adj_comp_map _root_.AlgebraicGeometry.Sp.adj_id _root_.AlgebraicGeometry.Sp.adj_map _root_.AlgebraicGeometry.Sp.adj_symm_appTop _root_.AlgebraicGeometry.Sp.adj_toSpecΓ _root_.AlgebraicGeometry.Sp.appTop_map_global _root_.AlgebraicGeometry.Sp.eval_raw _root_.AlgebraicGeometry.Sp.global_symm_appTop_map _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.expand_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.map_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.rescale_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.homeo_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.homeo_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.IsSplitting.basis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_taylor _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_τ _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.lowerFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiberOf_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pullFiber_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pull_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_ofEq _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.τ_t _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.point_apply _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_refl _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_symm _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_trans _root_.OAI.NumberTheory.Transcendence.Curves.GM.base_t _root_.OAI.NumberTheory.Transcendence.Curves.GM.expPath_val _root_.OAI.NumberTheory.Transcendence.Curves.GM.pt_t _root_.OAI.NumberTheory.Transcendence.Curves.GM.val_ne_zero _root_.OAI.NumberTheory.Transcendence.Curves.HdR.formIntegral_apply _root_.OAI.NumberTheory.Transcendence.Curves.HdR.integral_classOf _root_.OAI.NumberTheory.Transcendence.Curves.Line.baseEval_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.coe_solEquiv _root_.OAI.NumberTheory.Transcendence.Curves.Line.eval_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.subst_t _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.act_ofSheaf _root_.OAI.NumberTheory.Transcendence.Curves.Projection.z_restrict _root_.OAI.NumberTheory.Transcendence.Curves.holMat_cast _root_.OAI.NumberTheory.Transcendence.Curves.holMat_refl _root_.OAI.NumberTheory.Transcendence.Curves.holMat_symm _root_.OAI.NumberTheory.Transcendence.Curves.poleEquiv_symm_t _root_.OAI.NumberTheory.Transcendence.Curves.polePt_t _root_.OAI.NumberTheory.Transcendence.Curves.reflectSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.cast _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.single_d _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.slot_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.add_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.EtO.globalEquiv_apply _root_.OAI.NumberTheory.Transcendence.EtO.secEquiv_apply _root_.OAI.NumberTheory.Transcendence.EtRoot.lift_root _root_.OAI.NumberTheory.Transcendence.EtSite.chartEquiv_apply _root_.OAI.NumberTheory.Transcendence.EtSite.ev_apply _root_.OAI.NumberTheory.Transcendence.EtSite.map_pt _root_.OAI.NumberTheory.Transcendence.EtSite.res_apply _root_.OAI.NumberTheory.Transcendence.EtSite.tensor_apply _root_.OAI.NumberTheory.Transcendence.IsChange.sol_apply _root_.OAI.NumberTheory.Transcendence.IsChange.sol_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.add_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.neg_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sub_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.zero_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.id_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.eval_apply _root_.OAI.NumberTheory.Transcendence.ModSh.pre_apply _root_.OAI.NumberTheory.Transcendence.ModSh.res_apply _root_.OAI.NumberTheory.Transcendence.OverPoint.Lift.downO_germ _root_.OAI.NumberTheory.Transcendence.OverPoint.Lift.germ_appTop _root_.OAI.NumberTheory.Transcendence.OverPoint.Lift.support_spanPt _root_.OAI.NumberTheory.Transcendence.OverPoint.center_locPt _root_.OAI.NumberTheory.Transcendence.OverPoint.mapLocTo_id _root_.OAI.NumberTheory.Transcendence.OverPoint.ofStage_stageMap _root_.OAI.NumberTheory.Transcendence.OverPoint.push_locPt _root_.OAI.NumberTheory.Transcendence.OverPoint.push_mapLoc _root_.OAI.NumberTheory.Transcendence.OverPoint.push_mapLocTo _root_.OAI.NumberTheory.Transcendence.OverPoint.spMap_mapO _root_.OAI.NumberTheory.Transcendence.OverPoint.spMap_stageMap _root_.OAI.NumberTheory.Transcendence.OverPoint.span_locLift _root_.OAI.NumberTheory.Transcendence.OverPoint.span_proj _root_.OAI.NumberTheory.Transcendence.OverPoint.support_locPoint _root_.OAI.NumberTheory.Transcendence.OverPoint.val_mapO _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.eval_apply _root_.OAI.NumberTheory.Transcendence.RingSh.pre_apply _root_.OAI.NumberTheory.Transcendence.RingSh.res_apply _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_add _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_of_mem _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_zero _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.intCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.mul_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.natCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.one_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pow_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pullOpen_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.smul_app _root_.OAI.NumberTheory.Transcendence.Sheets.IsLocal.trAdd_toEquiv _root_.OAI.NumberTheory.Transcendence.Sheets.IsLocal.tr_refl _root_.OAI.NumberTheory.Transcendence.Sheets.IsLocal.tr_symm _root_.OAI.NumberTheory.Transcendence.Sheets.IsLocal.tr_trans _root_.OAI.NumberTheory.Transcendence.Sheets.RegOn.sec_app _root_.OAI.NumberTheory.Transcendence.Sheets.extendAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_app _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_symm_app _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_refl _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_trans _root_.OAI.NumberTheory.Transcendence.Sol.Conj.conj _root_.OAI.NumberTheory.Transcendence.Sol.IsSplitting.basis_apply _root_.OAI.NumberTheory.Transcendence.Sol.coe_restrictC _root_.OAI.NumberTheory.Transcendence.Sol.conj_apply _root_.OAI.NumberTheory.Transcendence.Sol.evalMap_apply _root_.OAI.NumberTheory.Transcendence.Sol.extend_apply _root_.OAI.NumberTheory.Transcendence.Sol.liftAway_apply _root_.OAI.NumberTheory.Transcendence.Sol.ofPt_apply _root_.OAI.NumberTheory.Transcendence.Sol.ofPt_pt _root_.OAI.NumberTheory.Transcendence.Sol.polynomialEquiv_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialHomeo_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialHomeo_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.ptHomeo_apply_val _root_.OAI.NumberTheory.Transcendence.Sol.ptHomeo_symm_apply_apply _root_.OAI.NumberTheory.Transcendence.Sol.pt_map _root_.OAI.NumberTheory.Transcendence.Sol.pt_ofPt _root_.OAI.NumberTheory.Transcendence.Sol.pt_ptHomeo_symm _root_.OAI.NumberTheory.Transcendence.Sol.restrict_apply _root_.OAI.NumberTheory.Transcendence.Sol.restrict_awayHomeo_symm _root_.OAI.NumberTheory.Transcendence.Sol.restrict_liftAway _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_comp_left _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_comp_right _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_tmul _root_.OAI.NumberTheory.Transcendence.Sol.toRingHom_pt _root_.OAI.NumberTheory.Transcendence.Sol.val_awayHomeo _root_.OAI.NumberTheory.Transcendence.TopSite.map_pt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Lisse sheaves on the small étale site

Here we represent finite local systems over a connected affine scheme by
finite étale algebras (`Sheets.Lisse.represent`); conversely every finite
étale algebra gives a finite local system (`EtSite.lisse_sol`). We develop
the notation for affine charts (`EtSite.affine`) and frames thereon.

For the related full faithfulness / Yoneda statements see also the APIs
on the étale site (`OAI.NumberTheory.Transcendence.Deep.Et`).

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory AlgebraicGeometry TensorProduct

variable {X : Scheme.{0}}
variable {R S A B : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B]

namespace OverPoint

variable (x : (Sp R).GeomPt)

theorem ps_mem_basicOpen (r : R) :
    x.ps ∈ PrimeSpectrum.basicOpen r ↔ x.rv r ≠ 0 := by
  rw [PrimeSpectrum.mem_basicOpen, ps, center, ← map_rv]
  generalize (default : Sp x.Ω) = p
  let q : PrimeSpectrum x.Ω := p
  change x.rv r ∉ q.asIdeal ↔ _
  have h : q = ⟨⊥, inferInstance⟩ := Subsingleton.elim ..
  rw [h]; rfl

theorem ps_surjective : Function.Surjective (ps (R := R)) := center_surjective

end OverPoint

open OverPoint

theorem rv_ext_idem {s t : R} (hs : IsIdempotentElem s) (ht : IsIdempotentElem t)
    (h : ∀ x : (Sp R).GeomPt, x.rv s = x.rv t) : s = t := by
  suffices e : (⟨s, hs⟩ : {s : R // IsIdempotentElem s}) = ⟨t, ht⟩ from congrArg Subtype.val e
  apply PrimeSpectrum.isIdempotentElemEquivClopens.injective
  ext p
  obtain ⟨x, rfl⟩ := ps_surjective p
  exact (x.ps_mem_basicOpen s).trans (by rw [h]; exact (x.ps_mem_basicOpen t).symm)

namespace EtSite

theorem of_clopen {P : X.GeomPt → Prop} (h : (EtSite X).Clopen P) :
    ∃ s : Set X, IsClopen s ∧ ∀ x, P x ↔ x.center ∈ s := by
  let s : Set X := {x | P (ofPoint x)}
  have key (x : X.GeomPt) : ∀ᶠ y in nhds x.center, P x ↔ y ∈ s := by
    obtain ⟨U, t, ht⟩ := h x
    filter_upwards [U.hom.isOpenMap.isOpen_range.mem_nhds ⟨_, t.apply_center_up⟩] with y hy
    exact ht (ofPoint y) (((ofPoint y).nonempty_lift_iff U.hom).mpr (by simpa)).some
  refine ⟨s, And.symm ⟨isOpen_iff_mem_nhds.mpr ?_, isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr ?_)⟩,
    fun x => (key x).self_of_nhds⟩
  · intro x hx
    simpa using (key (ofPoint x)).mono (fun _ e => e.mp hx)
  · intro x hx
    change ∀ᶠ y in nhds x, y ∉ s
    change ¬P (ofPoint x) at hx
    simpa using (key (ofPoint x)).mono (fun _ e => mt e.mpr hx)

theorem preconnected (X : Scheme.{0}) [PreconnectedSpace X] :
    (EtSite X).Preconnected := by
  intro P h
  obtain ⟨s, hs, h⟩ := of_clopen h
  suffices ∀ x y, P x → P y from fun x y => ⟨this x y, this y x⟩
  rintro x y
  rw [h, h]
  intro hx
  rw [hs.eq_univ ⟨_, hx⟩]
  trivial

open scoped Classical in
theorem of_clopen_affine {P : (Sp R).GeomPt → Prop} (h : (EtSite (Sp R)).Clopen P) :
    ∃ e : R, IsIdempotentElem e ∧ ∀ x, x.rv e = if P x then 1 else 0 := by
  obtain ⟨s, hs, h⟩ := of_clopen h
  obtain ⟨e, he, hs⟩ := PrimeSpectrum.exists_idempotent_basicOpen_eq_of_isClopen (R := R) hs
  refine ⟨e, he, fun x => ?_⟩
  have hh : P x ↔ x.rv e ≠ 0 := (h x).trans <| by
    change x.ps ∈ (s : Set (PrimeSpectrum R)) ↔ _
    rw [hs]
    exact x.ps_mem_basicOpen e
  rcases IsIdempotentElem.iff_eq_zero_or_one.mp (he.map x.rv) with H|H <;> simp [hh, H]

end EtSite

namespace Sheets

theorem IsLocal.clopen_eq {S : Site} {M : S.pt → Type*} {a : Sheets M}
    (ha : a.IsLocal) {s t : ∀ x, M x} (hs : a.Global s) (ht : a.Global t) :
    S.Clopen (fun x => s x = t x) := by
  intro x
  obtain ⟨U, y, e, he⟩ := ha.frame x
  have h := ((hs U).near_eq (e.good (s x)) (x := y) (by simp [he])).and
    ((ht U).near_eq (e.good (t x)) (x := y) (by simp [he]))
  obtain ⟨V, z, f, -, h⟩ := h
  exact ⟨V, z, fun p w => by dsimp; rw [(h p w).1, (h p w).2, Equiv.apply_eq_iff_eq]⟩

end Sheets

variable {I : Type} [Finite I] {D : I → Type} [∀ i, CommRing (D i)] [∀ i, Algebra R (D i)]

namespace Sheets

open EtSite
attribute [local instance] sp_etale

variable {M : (EtSite (Sp R)).pt → Type*} {a : Sheets M}
variable [Algebra R S] [Algebra.Etale R S] [Algebra R A] [Algebra.Etale R A]

variable {s t : ∀ x : (Sp R).GeomPt, Sol x.rv S → M x}

open scoped Classical in
/-- The locus where two sections agree. -/
theorem AffGood.equalizer (hs : a.AffGood s) (ht : a.AffGood t) (ha : a.IsLocal) :
    ∃ e : S, IsIdempotentElem e ∧
      ∀ (x : (Sp R).GeomPt) (u : Sol x.rv S), u e = if s x u = t x u then 1 else 0 := by
  let V := affine R S
  let f := OverSite.map (@Etale) EtField.sp V.hom
  have h {v : ∀ x : (Sp R).GeomPt, Sol x.rv S → M x} (hv : a.AffGood v) :
      (f.pullSheets a).Global (fun y => v _ ((f y).liftSol (y.taut V.hom))) :=
    fun U => f.pull_good (OverSite.taut_global V U) hv
  obtain ⟨e, he, H⟩ := of_clopen_affine ((ha.pull f).clopen_eq (h hs) (h ht))
  refine ⟨e, he, fun x u => ?_⟩
  obtain ⟨u, rfl⟩ := x.liftSol.surjective u
  induction x, u using Lift.induction with
  | taut y => exact H y

variable [∀ i, Algebra.Etale R (D i)]

theorem AffGood.glue (v : ∀ (i : I) (x : (Sp R).GeomPt), Sol x.rv (D i) → M x)
    (h : ∀ i, a.AffGood (v i)) :
    ∃ w : ∀ x : (Sp R).GeomPt, Sol x.rv (∀ i, D i) → M x, a.AffGood w ∧
      ∀ i x u, w x (u.comp (Pi.evalAlgHom R D i)) = v i x u := by
  refine ⟨fun x u => (fun p : Σ i, Sol x.rv (D i) => v p.1 x p.2)
    (Sol.ofPi.symm u), ?_, ?_⟩
  · apply pi
    intro i
    exact Good.congr (h i) fun x t => by dsimp; rw [Sol.ofPi_symm_eval]
  · intro i x u; dsimp; rw [Sol.ofPi_symm_eval]

variable {J : Type*}

private theorem affine_refinement (U : (Sp R).EtChart) (p : U.left) :
    ∃ (C : Type) (_ : CommRing C) (_ : Algebra R C) (_ : Algebra.Etale R C)
      (g : affine R C ⟶ U), p ∈ Set.range g.left := by
  suffices h : ∃ (C : CommRingCat) (f : Spec C ⟶ U.left), Etale f ∧ p ∈ Set.range f by
    obtain ⟨C, f, hf, hp⟩ := h
    let i : Sp C ⟶ U.left := f
    have : Etale i := hf
    let := (Sp.pre (i ≫ U.hom)).toAlgebra
    have w : i ≫ U.hom = Sp.map (algebraMap R C) := (Sp.map_pre _).symm
    have : Algebra.Etale R C := etale_iff.mp (w ▸ inferInstanceAs (Etale (i ≫ U.hom)))
    exact ⟨C, _, _, this, ⟨i, w⟩, hp⟩
  obtain ⟨i, hi⟩ := U.left.affineCover.exists_eq p
  have : Etale (U.left.affineCover.f i) := by infer_instance
  exact ⟨_, U.left.affineCover.f i, this, hi⟩

theorem IsLocal.affine_frame (ha : a.IsLocal)
    (e : ∀ x, Nonempty (J ≃ M x)) :
    ∃ (S : Type) (_ : CommRing S) (_ : Algebra R S) (_ : Algebra.Etale R S)
      (_ : Module.FaithfullyFlat R S), Nonempty (a.AffFrame S J) := by
  have h (p : Sp R) :
      ∃ (C : Type) (_ : CommRing C) (_ : Algebra R C) (_ : Algebra.Etale R C),
        p ∈ Set.range (affine R C).hom ∧ Nonempty (a.AffFrame C J) := by
    obtain ⟨x, rfl⟩ := center_surjective p
    obtain ⟨U, u, f, -⟩ := ha.frame x
    obtain ⟨C, _, _, _, g, y, hy⟩ := affine_refinement U u.up.center
    exact ⟨C, _, _, inferInstance, ⟨y, by rw [← g.w, Scheme.Hom.comp_apply, hy,
      Lift.apply_center_up]⟩, ⟨((f.res g).relabel (e x).some).affine⟩⟩
  choose C _ _ _ hp f using h
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover
    (fun p => Set.range (affine R (C p)).hom)
    (fun p _ => (affine R (C p)).hom.isOpenMap.isOpen_range.mem_nhds (hp p))
  refine ⟨∀ i : t, C i, inferInstance, inferInstance, inferInstance, ?_,
    ⟨.pi (fun i => (f i).some)⟩⟩
  apply Module.FaithfullyFlat.of_comap_surjective

  change Function.Surjective (affine R (∀ i : t, C i)).hom
  intro p
  obtain ⟨i, hi, y, hy⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ p))
  let g := affineMap (Pi.evalAlgHom R (fun i : t => C i) ⟨i, hi⟩)
  exact ⟨g.left y, by rw [← Scheme.Hom.comp_apply, g.w]; exact hy⟩

theorem Lisse.affine_frame (ha : a.Lisse) [ConnectedSpace (PrimeSpectrum R)] :
    ∃ (S : Type) (_ : CommRing S) (_ : Algebra R S) (_ : Algebra.Etale R S)
      (_ : Module.FaithfullyFlat R S) (n : ℕ), Nonempty (a.AffFrame S (Fin n)) := by
  have : ConnectedSpace (Sp R) := inferInstanceAs (ConnectedSpace (PrimeSpectrum R))
  obtain ⟨p⟩ := (inferInstance : Nonempty (Sp R))
  let x := ofPoint p
  have := ha.finite x
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (M x)
  obtain ⟨S, _, _, _, _, h⟩ := ha.isLocal.affine_frame (fun y =>
    (Site.FPath.nonempty (preconnected _) x y).map fun g => e.symm.trans (g.tr ha))
  exact ⟨S, _, _, _, inferInstance, n, h⟩

variable [Module.FaithfullyFlat R S]

theorem AffFrame.compare {N : (EtSite (Sp R)).pt → Type*} {b : Sheets N}
    (f : a.AffFrame S J) (g : b.AffFrame S J)
    (h : ∀ x u v i j, f x u i = f x v j → g x u i = g x v j) :
    ∃ m : ∀ x, M x ≃ N x, a.Map b (fun x => m x) := by
  let u (x : (Sp R).GeomPt) : Sol x.rv S := (hasSol x).some
  refine ⟨fun x => (f x (u x)).symm.trans (g x (u x)), map_of_enough_germs fun x w => ?_⟩
  obtain ⟨i, rfl⟩ := (f x (u x)).surjective w
  exact ⟨_, x.liftSol.symm (u x), _, by simp, f.good i,
    Good.congr (g.good i) fun y _ => h _ _ _ _ _ (Equiv.apply_symm_apply _ _).symm⟩

end Sheets

namespace EtSite

variable [Algebra R S]

theorem idem_ext {a b : S} (ha : IsIdempotentElem a) (hb : IsIdempotentElem b)
    (h : ∀ (x : (Sp R).GeomPt) (u : Sol x.rv S), u a = u b) : a = b :=
  rv_ext_idem ha hb fun y => h _ (_root_.OAI.NumberTheory.Transcendence.OverPoint.liftSol _ (y.taut _))

private theorem zero_cover {J : Type*} (e : J → S)
    (h : ∀ (x : (Sp R).GeomPt) (u : Sol x.rv S), ∃ i, u (e i) ≠ 0)
    (z : S) (hz : ∀ i, e i * z = 0) : z = 0 := by
  let K := LinearMap.ker (LinearMap.mulRight S z)
  have top : K = ⊤ := by
    by_contra hK
    obtain ⟨P, hp, le⟩ := Ideal.exists_le_maximal K hK
    obtain ⟨y, hy⟩ := ps_surjective ⟨P, inferInstance⟩
    have : ∃ i, y.rv (e i) ≠ 0 := h _ (liftSol _ (y.taut _))
    obtain ⟨i, hi⟩ := this
    rw [← y.ps_mem_basicOpen, hy, PrimeSpectrum.mem_basicOpen] at hi
    exact hi (le (hz i))
  have : (1 : S) ∈ K := top ▸ trivial
  simpa using (show 1 * z = 0 from this)

end EtSite

end OAI.NumberTheory.Transcendence
end
end

/-!
### Descending the representing algebra

Look at the étale equivalence relation on a single affine chart D
presenting the sheaf. Represent it by the diagonal idempotent
E ∈ D ⊗ D. The descended algebra is the equalizer B ⊆ D.

Compute after base change to an affine frame S (faithfully flat).
This gives a finite family of maps dᵢ : D → S; restrict to B and
show this splits B after extending scalars to S. Indeed we get
point mass functions by evaluating E at these sections in the first
slot. These lie in S ⊗ B because flat tensor preserves equalizers.

See `Lisse.represent` for the resulting theorem.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Sheets

open AlgebraicGeometry TensorProduct EtSite
open scoped Classical

variable {R S D : Type} [CommRing R] [CommRing S] [CommRing D]
variable [Algebra R S] [Algebra R D]
variable {M : (EtSite (Sp R)).pt → Type*} {a : Sheets M}

namespace Descend

open Algebra.TensorProduct (includeLeft includeRight)

local notation "l" => (includeLeft : D →ₐ[R] D ⊗[R] D)
local notation "r" => (includeRight : D →ₐ[R] D ⊗[R] D)

variable {τ : ∀ x : (Sp R).GeomPt, Sol x.rv D → M x}

theorem witness [Algebra.Etale R D] (ha : a.IsLocal) (hτ : a.AffGood τ) :
    Nonempty (Witness τ) := by
  have : Algebra.Etale R (D ⊗[R] D) := .comp _ D _
  obtain ⟨E, he, detect⟩ := (hτ.res l).equalizer (hτ.res r) ha
  let g := IsScalarTower.toAlgHom R (D ⊗[R] D) (Localization.Away E)
  refine ⟨⟨E, he, detect, Localization.Away E, g.comp l, g.comp r, ?_, ?_⟩⟩
  · intro x u
    have h : IsUnit (g E) := IsLocalization.Away.algebraMap_isUnit E
    have h' : (u.comp g) E ≠ 0 := (h.map u).ne_zero
    rw [detect] at h'
    exact of_not_not fun h => h' (ite_eq_right h)
  · intro z hz
    change algebraMap _ (Localization.Away E) (l z) = algebraMap _ _ (r z) at hz
    obtain ⟨n, h⟩ := IsLocalization.Away.exists_of_eq E hz
    rw [← he.pow_succ_eq n, pow_succ', mul_assoc, mul_assoc, h]

namespace Witness

variable (W : Witness τ)

theorem idem_diag (d : D →ₐ[R] S) : IsIdempotentElem (W.diag d) := W.idem.map _

theorem diag_detect (d : D →ₐ[R] S) (x : (Sp R).GeomPt) (u : Sol x.rv (S ⊗[R] D)) :
    u (W.diag d) =
      if τ x ((u.comp includeLeft).comp d) = τ x (u.comp includeRight) then 1 else 0 := by
  let v := u.comp (Algebra.TensorProduct.map d (AlgHom.id R D))
  have h₁ : v.comp l = (u.comp includeLeft).comp d := by ext; simp [v]
  have h₂ : v.comp r = u.comp includeRight := by ext; simp [v]
  change v W.E = _
  simpa only [h₁, h₂] using W.detect x v

theorem inc_injective [Module.Flat R S] :
    Function.Injective (W.inc (S := S)) :=
  Module.Flat.lTensor_preserves_injective_linearMap (M := S) W.B.val.toLinearMap
    Subtype.val_injective

theorem exists_inc_diag [Module.Flat R S] (d : D →ₐ[R] S) :
    ∃ z, W.inc z = W.diag d := by
  suffices h : Algebra.TensorProduct.map (AlgHom.id R S) W.p (W.diag d) =
      Algebra.TensorProduct.map (AlgHom.id R S) W.q (W.diag d) by
    obtain ⟨z, hz⟩ := (AlgHom.tensorEqualizerEquiv R S W.p W.q).surjective ⟨_, h⟩
    rw [AlgHom.tensorEqualizerEquiv_apply] at hz
    exact ⟨z, by have hh := congrArg Subtype.val hz; rwa [AlgHom.coe_tensorEqualizer] at hh⟩
  apply idem_ext (R := R) ((W.idem_diag d).map _) ((W.idem_diag d).map _)
  intro x u
  have H (f : D →ₐ[R] W.O) :
      u (Algebra.TensorProduct.map (AlgHom.id R S) f (W.diag d)) =
      if τ x ((u.comp includeLeft).comp d) = τ x ((u.comp includeRight).comp f)
      then 1 else 0 := by
    let v := u.comp (Algebra.TensorProduct.map (AlgHom.id R S) f)
    have h₁ : v.comp includeLeft = u.comp includeLeft := by ext; simp [v]
    have h₂ : v.comp includeRight = (u.comp includeRight).comp f := by ext; simp [v]
    rw [← h₁, ← h₂]
    exact W.diag_detect d x v
  rw [H, H, W.related]

theorem diag_eval (d : D →ₐ[R] S) (z : S ⊗[R] W.B) :
    W.diag d * includeLeft (S := R) (eval d (W.inc z)) = W.diag d * W.inc z := by
  induction z with
  | zero => first | simp | rfl
  | add _ _ h k => simp only [map_add, mul_add, h, k]
  | tmul s b =>
    have h := congrArg (Algebra.TensorProduct.map d (AlgHom.id R D)) (W.comm b b.property)
    rw [map_mul, map_mul, Algebra.TensorProduct.includeLeft_apply,
      Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.map_tmul,
      Algebra.TensorProduct.map_tmul, map_one, map_one] at h
    change W.diag d * (d b ⊗ₜ 1) = W.diag d * (1 ⊗ₜ (b : D)) at h
    have h' := congrArg (· * (s ⊗ₜ 1)) h
    simpa [eval, inc, mul_assoc, mul_comm (d b) s] using h'

variable {I : Type} [Finite I]

omit [Finite I] in
theorem splitMap_apply (d : I → D →ₐ[R] S) (z) (i) :
    W.splitMap d z i = eval (d i) (W.inc z) := rfl

variable (d : I → D →ₐ[R] S)
  (hd : ∀ x (u : Sol x.rv S), Function.Bijective (fun i => τ x (u.comp (d i))))

include hd

omit [Finite I] in
theorem splitMap_injective [Module.Flat R S] : Function.Injective (W.splitMap d) := by
  rw [injective_iff_map_eq_zero]
  intro z h
  apply W.inc_injective
  rw [map_zero]
  refine zero_cover (R := R) (fun i => W.diag (d i)) ?_ _ ?_
  · intro x u
    obtain ⟨i, hi⟩ := (hd x (u.comp includeLeft)).surjective (τ x (u.comp includeRight))
    exact ⟨i, by rw [diag_detect, ite_eq_left hi]; exact one_ne_zero⟩
  · intro i
    rw [← W.diag_eval, ← splitMap_apply, h]
    simp

omit [Finite I] in
theorem eval_diag (i j : I) : eval (d j) (W.diag (d i)) = if i = j then 1 else 0 := by
  apply idem_ext (R := R) ((W.idem_diag _).map _) (by split; exact .one; exact .zero)
  intro x u
  let v := u.comp ((eval (d j)).restrictScalars R)
  change v (W.diag _) = _
  have h₁ : v.comp includeLeft = u := by ext; simp [v, eval]
  have h₂ : v.comp includeRight = u.comp (d j) := by ext; simp [v, eval]
  rw [diag_detect, h₁, h₂]
  have eq : τ x (u.comp (d i)) = τ x (u.comp (d j)) ↔ i = j :=
    (hd x u).injective.eq_iff
  simp only [eq, apply_ite u, map_one, map_zero]

theorem splitMap_surjective [Module.Flat R S] : Function.Surjective (W.splitMap d) := by
  cases nonempty_fintype I
  choose z h using fun i => W.exists_inc_diag (d i)
  intro t
  refine ⟨∑ i, t i • z i, funext fun j => ?_⟩
  simp only [map_sum, map_smul]
  simp [splitMap_apply, h, W.eval_diag d hd]

omit hd

theorem _root_.OAI.NumberTheory.Transcendence.Sol.exists_tensor_pair {K : Type*} [CommRing K] {σ : R →+* K} (u : Sol σ S) (v : Sol σ D) :
    ∃ z : Sol σ (S ⊗[R] D), z.comp includeLeft = u ∧ z.comp includeRight = v := by
  let := σ.toAlgebra
  change Sol (algebraMap R K) _ at u v
  let w := Algebra.TensorProduct.lift (Sol.equivAlgHom u) (Sol.equivAlgHom v)
    (fun _ _ => Commute.all ..)
  change ∃ z : Sol (algebraMap R K) (S ⊗[R] D), z.comp includeLeft = u ∧ z.comp includeRight = v
  exact ⟨Sol.equivAlgHom.symm w, by ext; simp [w], by ext; simp [w]⟩

theorem desc {x : (Sp R).GeomPt} {u v : Sol x.rv D} (h : τ x u = τ x v) (b : W.B) :
    u b = v b := by
  obtain ⟨z, rfl, rfl⟩ := Sol.exists_tensor_pair u v
  have he : z W.E = 1 := by rw [W.detect, ite_eq_left h]
  have := congrArg z (W.comm b b.property)
  rw [map_mul, map_mul, he, one_mul, one_mul] at this
  exact this

end Witness

variable [Algebra.Etale R S] [Module.FaithfullyFlat R S] [Algebra.Etale R D]

theorem represent {I : Type} [Finite I] (f : a.AffFrame S I)
    (hτ : a.AffGood τ) (d : I → D →ₐ[R] S)
    (hd : ∀ x u i, τ x (u.comp (d i)) = f x u i) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra R B) (_ : Algebra.Etale R B)
      (_ : Module.Finite R B) (m : ∀ x, M x ≃ Sol x.rv B),
      a.Map (sol R B) (fun x => m x) := by
  obtain ⟨W⟩ := witness f.lisse.isLocal hτ
  have h (x) (u : Sol x.rv S) : Function.Bijective (fun i => τ x (u.comp (d i))) := by
    simp_rw [hd]; exact (f x u).bijective
  let e := AlgEquiv.ofBijective (W.splitMap d) ⟨W.splitMap_injective d h,
    W.splitMap_surjective d h⟩
  have : Algebra.IsFiniteSplit S (S ⊗[R] W.B) := .of_algEquiv e.symm
  have : Module.Finite R W.B := .of_finite_tensorProduct_of_faithfullyFlat S
  have : Algebra.Etale R W.B := .of_etale_tensorProduct_of_faithfullyFlat S
  have eval (x) (u) (i) (b : W.B) : splitFrame e x u i b = u (d i b) := by
    change u (W.splitMap d (1 ⊗ₜ b) i) = _
    simp [W.splitMap_apply, Witness.inc, Witness.eval]
  refine ⟨W.B, _, _, _, inferInstance, f.compare (splitFrame e) ?_⟩
  intro x u v i j eq
  ext b
  rw [eval, eval]
  rw [← hd, ← hd] at eq
  exact W.desc eq b

end Descend

theorem Lisse.represent [ConnectedSpace (PrimeSpectrum R)] (ha : a.Lisse) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra R B) (_ : Algebra.Etale R B)
      (_ : Module.Finite R B) (m : ∀ x, M x ≃ Sol x.rv B),
      a.Map (sol R B) (fun x => m x) := by
  obtain ⟨S, _, _, _, _, n, ⟨f⟩⟩ := ha.affine_frame
  obtain ⟨τ, hτ, e⟩ := AffGood.glue (D := fun _ => S) _ f.good
  exact Descend.represent f hτ (Pi.evalAlgHom R _) (fun x u i => e i x u)

end OAI.NumberTheory.Transcendence.Sheets
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Deep_Lisse_EtGalois
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge.Pair.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Sol.instPlotsComplex _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.expand_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.map_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.rescale_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.homeo_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.homeo_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.IsSplitting.basis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_taylor _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_τ _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.lowerFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiberOf_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pullFiber_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pull_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_ofEq _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.τ_t _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.point_apply _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_refl _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_symm _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_trans _root_.OAI.NumberTheory.Transcendence.Curves.GM.base_t _root_.OAI.NumberTheory.Transcendence.Curves.GM.expPath_val _root_.OAI.NumberTheory.Transcendence.Curves.GM.pt_t _root_.OAI.NumberTheory.Transcendence.Curves.GM.val_ne_zero _root_.OAI.NumberTheory.Transcendence.Curves.HdR.formIntegral_apply _root_.OAI.NumberTheory.Transcendence.Curves.HdR.integral_classOf _root_.OAI.NumberTheory.Transcendence.Curves.Line.baseEval_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.coe_solEquiv _root_.OAI.NumberTheory.Transcendence.Curves.Line.eval_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.subst_t _root_.OAI.NumberTheory.Transcendence.Curves.Projection.z_restrict _root_.OAI.NumberTheory.Transcendence.Curves.holMat_cast _root_.OAI.NumberTheory.Transcendence.Curves.holMat_refl _root_.OAI.NumberTheory.Transcendence.Curves.holMat_symm _root_.OAI.NumberTheory.Transcendence.Curves.poleEquiv_symm_t _root_.OAI.NumberTheory.Transcendence.Curves.polePt_t _root_.OAI.NumberTheory.Transcendence.Curves.reflectSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.cast _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.single_d _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.slot_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.IsChange.sol_apply _root_.OAI.NumberTheory.Transcendence.IsChange.sol_symm_apply _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_add _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_of_mem _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_zero _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pullOpen_app _root_.OAI.NumberTheory.Transcendence.Sheets.RegOn.sec_app _root_.OAI.NumberTheory.Transcendence.Sheets.extendAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_app _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_symm_app _root_.OAI.NumberTheory.Transcendence.Sol.Conj.conj _root_.OAI.NumberTheory.Transcendence.Sol.IsSplitting.basis_apply _root_.OAI.NumberTheory.Transcendence.Sol.coe_restrictC _root_.OAI.NumberTheory.Transcendence.Sol.conj_apply _root_.OAI.NumberTheory.Transcendence.Sol.evalMap_apply _root_.OAI.NumberTheory.Transcendence.Sol.extend_apply _root_.OAI.NumberTheory.Transcendence.Sol.liftAway_apply _root_.OAI.NumberTheory.Transcendence.Sol.ofPt_apply _root_.OAI.NumberTheory.Transcendence.Sol.ofPt_pt _root_.OAI.NumberTheory.Transcendence.Sol.polynomialEquiv_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialHomeo_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialHomeo_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.ptHomeo_apply_val _root_.OAI.NumberTheory.Transcendence.Sol.ptHomeo_symm_apply_apply _root_.OAI.NumberTheory.Transcendence.Sol.pt_map _root_.OAI.NumberTheory.Transcendence.Sol.pt_ofPt _root_.OAI.NumberTheory.Transcendence.Sol.pt_ptHomeo_symm _root_.OAI.NumberTheory.Transcendence.Sol.restrict_apply _root_.OAI.NumberTheory.Transcendence.Sol.restrict_awayHomeo_symm _root_.OAI.NumberTheory.Transcendence.Sol.restrict_liftAway _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_comp_left _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_comp_right _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_tmul _root_.OAI.NumberTheory.Transcendence.Sol.toRingHom_pt _root_.OAI.NumberTheory.Transcendence.Sol.val_awayHomeo _root_.OAI.NumberTheory.Transcendence.TopSite.map_pt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Étale Galois theory

Combining the abstract Galois theory of finite local systems with
their representability by finite étale covers on an affine scheme.
We also show a criterion for a finite étale algebra over the generic
fiber to extend to the base. As an application treated here, transport of
roots of units. Others (§§F,B,T): realizing packets with idempotent
markers on the measurement curve.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory AlgebraicGeometry TensorProduct
open OverPoint

variable {R S A B : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B]

namespace EtSite

variable {σ : R →+* S} [Algebra R A]

attribute [local instance] sp_etale

theorem triangle (s : Sol σ A) :
    Sp.map s.toRingHom ≫ Sp.map (algebraMap R A) = Sp.map σ := by
  rw [← Sp.map_comp]
  exact congrArg Sp.map (RingHom.ext s.commutes)

theorem of_triangle (g : Sp S ⟶ Sp A)
    (h : g ≫ Sp.map (algebraMap R A) = Sp.map σ) :
    ∃ s : Sol σ A, Sp.map s.toRingHom = g := by
  have e : (Sp.pre g).comp (algebraMap R A) = σ := by
    apply Function.LeftInverse.injective Sp.pre_map
    rw [Sp.map_comp, Sp.map_pre, h]
  have := DFunLike.congr_fun e
  exact ⟨⟨Sp.pre g, this⟩, Sp.map_pre g⟩

theorem hom_ev (x : (Sp S).GeomPt) (s : Sol σ A) :
    ((spMap σ x).liftSol.symm (ev x s)).hom = x.hom ≫ Sp.map s.toRingHom := by
  change Sp.map (x.rv.comp s.toRingHom) = _
  rw [Sp.map_comp, map_rv]

variable [Algebra.Etale R A]

theorem global_ev (s : Sol σ A) :
    ((spMap σ).pullSheets (sol R A)).Global (fun x => ev x s) := by
  have hu : ((spMap σ).over (affine R A)).Global
      (fun x => (spMap σ x).liftSol.symm (ev x s)) :=
    (over_global_iff _).mpr ⟨_, triangle s, fun x => hom_ev x s⟩
  intro U
  exact ((spMap σ).pull_good (hu U) affGood_sol).congr fun x _ => Equiv.apply_symm_apply ..

theorem of_global {u : ∀ x, Sol (spMap σ x).rv A}
    (h : ((spMap σ).pullSheets (sol R A)).Global u) :
    ∃ s : Sol σ A, ∀ x, ev x s = u x := by
  have hu : ((spMap σ).over (affine R A)).Global
      (fun x => (spMap σ x).liftSol.symm (u x)) := by
    rw [← Geom.pull_chart]
    exact ((spMap σ).pull_map (Sheets.map_reindex_symm ..)).global h
  obtain ⟨g, hg, eq⟩ := (over_global_iff _).mp hu
  obtain ⟨s, rfl⟩ := of_triangle g hg
  exact ⟨s, fun x => (spMap σ x).liftSol.symm.injective (Lift.ext
    ((hom_ev x s).trans (eq x).symm))⟩

variable [Algebra R B]

theorem of_map [Algebra.Etale R B] {f : ∀ x : (Sp R).GeomPt, Sol x.rv B → Sol x.rv A}
    (h : (sol R B).Map (sol R A) f) :
    ∃ g : A →ₐ[R] B, ∀ x u, u.comp g = f x u := by
  obtain ⟨s, hs⟩ := of_global
    (((spMap _).pull_map h).global (global_ev (self R B)))
  exact ⟨Sol.equivAlgHom s, sol_induction hs⟩

end EtSite

namespace EtSite

open Site

variable [ConnectedSpace (PrimeSpectrum R)]
variable {x : (EtSite (Sp R)).pt}

theorem sp_preconnected (R : Type) [CommRing R] [PreconnectedSpace (PrimeSpectrum R)] :
    (EtSite (Sp R)).Preconnected := by
  have : PreconnectedSpace (Sp R) := inferInstanceAs (PreconnectedSpace (PrimeSpectrum R))
  exact preconnected _

theorem realize {I : Type*} [Finite I] (act : EtPath x x →* Equiv.Perm I)
    (hc : IsLocallyConstant act) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra R A)
      (_ : Algebra.Etale R A) (_ : Module.Finite R A)
      (e : I ≃ Sol x.rv A), ∀ g : EtPath x x, ∀ i, g.trSol (e i) = e (act g i) := by
  obtain ⟨a, ha, h⟩ := FPath.realize (sp_preconnected _) act hc
  obtain ⟨A, _, _, _, _, e, he⟩ := ha.represent
  exact ⟨A, _, _, inferInstance, inferInstance, e x, fun g i => by rw [← h]; exact g.tr_map ha lisse_sol he i⟩

variable [Algebra R A] [Algebra.Etale R A] [Module.Finite R A]

variable [Algebra R B] [Algebra.Etale R B] [Module.Finite R B]

theorem full (f : Sol x.rv B → Sol x.rv A)
    (h : ∀ g : EtPath x x, ∀ s, g.trSol (f s) = f (g.trSol s)) :
    ∃ m : A →ₐ[R] B, ∀ s, s.comp m = f s := by
  obtain ⟨t, ht, rfl⟩ := FPath.exists_map (sp_preconnected _) lisse_sol lisse_sol f h
  obtain ⟨m, hm⟩ := of_map ht
  exact ⟨m, hm x⟩

end EtSite

namespace EtSite

open scoped Classical
open Site

variable [ConnectedSpace (PrimeSpectrum R)] {x : (EtSite (Sp R)).pt}
variable [Algebra R A] [Algebra.Etale R A] [Module.Finite R A]

theorem invariant_idem (P : Sol x.rv A → Prop)
    (h : ∀ (g : EtPath x x) s, P (g.trSol s) ↔ P s) :
    ∃ a : A, IsIdempotentElem a ∧
      ∀ y (g : EtPath x y) s, g.trSol s a = if P s then 1 else 0 := by
  obtain ⟨f, hf, eq⟩ := FPath.exists_map (sp_preconnected _) lisse_sol
    (Sheets.lisse_const _ Prop) P (fun g s => by rw [FPath.tr_const]; exact propext (h g s).symm)
  rw [map_sol_iff] at hf
  have hu : (Sheets.const (EtSite (Sp R)) Prop).AffGood (fun x (_ : Sol x.rv A) => True) :=
    Sheets.global_const _ _ _
  obtain ⟨a, idem, ea⟩ := hf.equalizer hu (Sheets.isLocal_const _ _)
  refine ⟨a, idem, fun y g s => ?_⟩
  have e := g.tr_map lisse_sol (Sheets.lisse_const _ Prop) (map_sol_iff.mpr hf) s
  rw [FPath.tr_const, eq, Equiv.refl_apply] at e
  rw [ea, FPath.trSol, ← e]
  simp

open Algebra.TensorProduct (includeLeft includeRight)

end EtSite

end OAI.NumberTheory.Transcendence
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Paths_ArithmeticBridge
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsAlgClosedClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsAlgClosedCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsProbabilityMeasureGQHaarGQ _root_.OAI.NumberTheory.Transcendence.Arith.instNormedAlgebraClosureAtCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFiniteTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFreeTWords _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Arc.emb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Emb.base_galois _root_.OAI.NumberTheory.Transcendence.Arith.Local.abv_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_resK _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_toLocal _root_.OAI.NumberTheory.Transcendence.Arith.Local.emb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.localGal_bot _root_.OAI.NumberTheory.Transcendence.Arith.Local.resPrime_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.resQ_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.expand_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.map_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.rescale_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_taylor _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_τ _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.lowerFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiberOf_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pullFiber_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_ofEq _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.τ_t _root_.OAI.NumberTheory.Transcendence.Curves.GM.base_t _root_.OAI.NumberTheory.Transcendence.Curves.GM.expPath_val _root_.OAI.NumberTheory.Transcendence.Curves.GM.pt_t _root_.OAI.NumberTheory.Transcendence.Curves.GM.val_ne_zero _root_.OAI.NumberTheory.Transcendence.Curves.HdR.formIntegral_apply _root_.OAI.NumberTheory.Transcendence.Curves.HdR.integral_classOf _root_.OAI.NumberTheory.Transcendence.Curves.Line.baseEval_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.subst_t _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiAction_proAct _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.coe_proLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.glAction_proAct _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_cast _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_mem _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.push_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.trunc_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.ProPathMap.comp_map _root_.OAI.NumberTheory.Transcendence.Curves.ProPathMap.map_cast _root_.OAI.NumberTheory.Transcendence.Curves.ProPathMap.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.ProPathMap.map_symm _root_.OAI.NumberTheory.Transcendence.Curves.ProPathMap.ofContinuousMap_map _root_.OAI.NumberTheory.Transcendence.Curves.Projection.z_restrict _root_.OAI.NumberTheory.Transcendence.Curves.holMat_cast _root_.OAI.NumberTheory.Transcendence.Curves.holMat_refl _root_.OAI.NumberTheory.Transcendence.Curves.holMat_symm _root_.OAI.NumberTheory.Transcendence.Curves.poleEquiv_symm_t _root_.OAI.NumberTheory.Transcendence.Curves.polePt_t _root_.OAI.NumberTheory.Transcendence.Curves.reflectSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.cast _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.single_d _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.slot_apply _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.copies_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galMod _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sigma_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sum_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_P _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_T _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.unit_gal _root_.OAI.NumberTheory.Transcendence.Groups.gl1_hTate_P _root_.OAI.NumberTheory.Transcendence.Groups.gl1_hTate_T _root_.OAI.NumberTheory.Transcendence.MixedTate.TMatrix.toSys_P _root_.OAI.NumberTheory.Transcendence.Mobile.family_label _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.alpha_ne_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.gal_alpha _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.kum_level_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.root_ne_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.root_pow _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.zero_alpha _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.zero_root _root_.OAI.NumberTheory.Transcendence.mem_logSpace _root_.OAI.NumberTheory.Transcendence.tateChar_ne_zero _root_.OAI.NumberTheory.Transcendence.tateChar_one _root_.OAI.NumberTheory.Transcendence.tateChar_pow _root_.OAI.NumberTheory.Transcendence.tateRoot_ne_zero _root_.OAI.NumberTheory.Transcendence.tateRoot_pow
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Arithmetic monodromy via idempotents

A pair, consisting of a geometric profinite loop and a Galois element, acts on
the fibers at a rational point of all finite étale covers. We compare these pairs
to étale paths in the site's Galois formalism. The two actions have the same orbits
on single fibers, detected by idempotents. Thus by tensor and compactness they
realize exactly the same families of permutations.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge

open Set Function Topology
open scoped TensorProduct

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]

section Descent

variable [Algebra k ℂ]

private lemma twist_mul (σ τ : Gal(ℂ/k)) (z : ℂ ⊗[k] A) :
    twist σ (twist τ z) = twist (σ*τ) z := by
  induction z with
  | zero => first | simp | rfl
  | add x y h g => rw [map_add, map_add, map_add, h, g]
  | tmul => simp [twist]

private lemma twist_one (z : ℂ ⊗[k] A) : twist 1 z = z := by
  induction z with
  | zero => first | simp | rfl
  | add x y h g => rw [map_add, h, g]
  | tmul => simp [twist]

private lemma descend (z : ℂ ⊗[k] A) (h : ∀ σ, twist σ z = z) :
    ∃ a : A, (1:ℂ) ⊗ₜ[k] a = z := by
  have := (algebraMap k ℂ).charZero
  let b := Module.Free.chooseBasis k A
  let d := b.baseChange ℂ
  have hb (i) (σ : Gal(ℂ/k)) (w : ℂ ⊗[k] A) :
      σ (d.repr w i) = d.repr (twist σ w) i := by
    induction w with
    | zero => first | simp | rfl
    | add _ _ e g => simp only [map_add, Finsupp.add_apply, e, g]
    | tmul => simp [d, twist]; rw [Algebra.smul_def, map_mul, AlgEquiv.commutes, Algebra.smul_def]
  change z ∈ (Algebra.TensorProduct.includeRight : A →ₐ[k] ℂ ⊗[k] A).range
  rw [← d.linearCombination_repr z]
  rw [Finsupp.linearCombination_apply, Finsupp.sum]
  apply sum_mem
  intro i _
  obtain ⟨r, e⟩ := IntermediateField.mem_bot.mp ((Fields.fixed_iff k (d.repr z i)).mp
    (fun σ => by rw [hb, h]))
  rw [← e, algebraMap_smul]
  rw [show d i = (1:ℂ) ⊗ₜ[k] b i by simp [d]]
  refine ⟨r • b i, ?_⟩
  simp

private lemma saturated [Algebra.FiniteType k A] (e : ℂ ⊗[k] A) (he : IsIdempotentElem e) :
    ∃ a : A, IsIdempotentElem a ∧ 1 ⊗ₜ a ∈ satIdeal e ∧ (1 ⊗ₜ a) * e = e := by
  have mem (σ) : twist σ e ∈ satIdeal e := Ideal.subset_span ⟨_, rfl⟩
  have h : satIdeal e ≤ satIdeal e * satIdeal e := by
    apply Ideal.span_le.mpr
    rintro _ ⟨σ, rfl⟩
    change twist σ e ∈ satIdeal e * satIdeal e
    exact (he.map (twist σ)).eq ▸ Ideal.mul_mem_mul (mem σ) (mem σ)
  have := Algebra.FiniteType.isNoetherianRing ℂ (ℂ ⊗[k] A)
  obtain ⟨r, hr, g⟩ := Submodule.exists_mem_and_smul_eq_self_of_fg_of_le_smul _ _
    (IsNoetherian.noetherian _) h
  simp only [smul_eq_mul] at g
  have t (σ) : twist σ r ∈ satIdeal e := by
    have : satIdeal e ≤ Ideal.comap (twist σ) (satIdeal e) := by
      apply Ideal.span_le.mpr
      rintro _ ⟨τ, rfl⟩
      change twist σ (twist τ e) ∈ satIdeal e
      rw [twist_mul]
      exact mem _
    exact this hr
  obtain ⟨a, rfl⟩ := descend r (fun σ => by
    have := congrArg (twist σ) (g _ (t σ⁻¹))
    rwa [map_mul, twist_mul, mul_inv_cancel, twist_one, mul_comm, g _ (t σ)] at this)
  refine ⟨a, ?_, hr, g _ (by simpa only [twist_one] using mem 1)⟩
  apply Algebra.TensorProduct.includeRight_injective (algebraMap k ℂ).injective
  rw [map_mul]
  exact g _ hr

end Descent

variable {ι : k →+* ℂ}

/-- A component comparison including arithmetic conjugation. -/
lemma conjugate_joined [SmoothCurve k A] [CurveComponents]
    (x y : Sol ι A)
    (h : ∀ a, IsIdempotentElem a → x a = y a) :
    ∃ (σ : Gal(ℂ/ℚ)) (z : Sol ι A), Sol.Conj σ x z ∧ Joined z y := by
  let := ι.toAlgebra
  let f : Sol (RingHom.id ℂ) (ℂ ⊗[k] A) ≃ₜ Sol ι A := Sol.tensorHomeomorph
  have tm (w) (c : ℂ) (a : A) : f.symm w (c ⊗ₜ a) = c * w a :=
    w.extendTensor_tmul (σ:=RingHom.id ℂ) c a
  obtain ⟨e, he, cut⟩ := CurveComponents.cut (f.symm y)
  obtain ⟨a, ha, ma, g⟩ := saturated e he
  have h₁ : f.symm y e ≠ 0 := (cut _).mpr (.refl _)
  have h₂ : f.symm x (1 ⊗ₜ a) ≠ 0 := by
    rw [tm, h a ha, ← tm]
    exact left_ne_zero_of_mul (by rw [← map_mul, g]; exact h₁)
  obtain ⟨τ, hτ⟩ : ∃ τ : Gal(ℂ/k), f.symm x (twist τ e) ≠ 0 := by
    by_contra! k
    have : satIdeal e ≤ RingHom.ker (f.symm x).toRingHom :=
      Ideal.span_le.mpr (by rintro _ ⟨τ, rfl⟩; exact k τ)
    exact h₂ (this ma)
  have := ι.charZero
  let σ : Gal(ℂ/ℚ) := τ.symm.restrictScalars ℚ
  let z := Sol.conj σ (fun a => τ.symm.commutes a : ∀ a, σ (ι a) = ι a) x
  have tw (b) : f.symm x (twist τ b) = τ (f.symm z b) := by
    induction b with
    | zero => first | simp | rfl
    | add _ _ h g => simp only [map_add, h, g]
    | tmul c d =>
      have : τ (z d) = x d := τ.apply_symm_apply _
      simp [twist, tm, this]
  rw [tw, map_ne_zero_iff _ τ.injective] at hτ
  refine ⟨σ, z, fun _ => rfl, ?_⟩
  have j : Joined (f (f.symm z)) (f (f.symm y)) :=
    ⟨((cut _).mp hτ).symm.somePath.map f.continuous⟩
  simpa using j

variable (x : Sol ι A)

namespace Actions

variable {x} {G H : Type*} [TopologicalSpace G] [TopologicalSpace H]
    (r : Actions x G)

lemma preserves_idempotent (B : FinEt k A) (g : G) (u : B.Fiber x)
    (a : B) (ha : IsIdempotentElem a) :
    u a = r.act B g u a := by
  have nz (a : B) (ha : IsIdempotentElem a) (h : u a ≠ 0) :
      r.act B g u a ≠ 0 := by
    have hu : IsUnit (u.toRingHom a) := isUnit_iff_ne_zero.mpr h
    let D : FinEt k A :=
      { carrier := Localization.Away a
        etale := Algebra.Etale.comp A B _
        finite := .of_surjective (IsScalarTower.toAlgHom A B _).toLinearMap
          (IsLocalization.Away.algebraMap_surjective_of_isIdempotentElem a ha) }
    let i : B →ₐ[A] D := IsScalarTower.toAlgHom ..
    let v : D.Fiber x := ⟨IsLocalization.Away.lift a hu,
      fun b => by rw [← i.commutes]; exact (IsLocalization.Away.lift_eq ..).trans (u.commutes b)⟩
    have e1 := IsLocalization.Away.lift_eq (S := Localization.Away a) a hu
    have e2 : ∀ b, v.comp i b = IsLocalization.Away.lift a hu (algebraMap B (Localization.Away a) b) :=
      fun b => rfl
    rw [show u = v.comp i from Sol.ext fun b => ((e2 b).trans (e1 b)).symm,
      r.natural]
    exact ((IsLocalization.Away.algebraMap_isUnit a).map (r.act D g v)).ne_zero
  rcases IsIdempotentElem.iff_eq_zero_or_one.mp (ha.map u) with h|h
  · have n := nz _ ha.one_sub (by simp [h])
    rw [map_sub, map_one, sub_ne_zero] at n
    exact h.trans ((IsIdempotentElem.iff_eq_zero_or_one.mp (ha.map _)).resolve_right (Ne.symm n)).symm
  · exact h.trans ((IsIdempotentElem.iff_eq_zero_or_one.mp (ha.map _)).resolve_left
      (nz a ha (by simp [h]))).symm

lemma exists_match [CompactSpace G] (c : r.Complete)
    (s : Actions x H) (h : H) : ∃ g : G, ∀ B, r.act B g = s.act B h := by
  let I := (B : FinEt k A) × B.Fiber x
  have : Nonempty I := ⟨FinEt.trivial k A, x.toRingHom, fun _ => rfl⟩
  let t (i : I) := {g | r.act i.1 g i.2 = s.act i.1 h i.2}
  have cn i : (t i).Nonempty := c _ _ _ (s.preserves_idempotent _ h _)
  have cl i : IsClosed (t i) := ((r.lc _ _).isClopen_fiber _).isClosed
  have d : Directed (· ⊇ ·) t := by
    have sub {B D : FinEt k A} (f : D →ₐ[A] B) (u : B.Fiber x) (v : D.Fiber x)
        (e : u.comp f = v) : t ⟨B, u⟩ ⊆ t ⟨D, v⟩ := by
      intro g (m : r.act B g u = s.act B h u)
      change r.act D g v = s.act D h v
      rw [← e, r.natural, s.natural, m]
    rintro ⟨B, u⟩ ⟨D, v⟩
    exact ⟨⟨B.tensor D, u.tensorLift v⟩,
      sub _ _ _ (Sol.tensorLift_comp_left u v),
      sub _ _ _ (Sol.tensorLift_comp_right u v)⟩
  obtain ⟨g, hg⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    t d cn (fun i => (cl i).isCompact) cl
  exact ⟨g, fun B => Equiv.ext fun u => mem_iInter.mp hg ⟨B, u⟩⟩

end Actions

section Et

variable [ConnectedSpace (PrimeSpectrum A)]

open Site.FPath

lemma et_complete : (et x).Complete := by
  intro B u v h
  let P w := ∃ g, perm x B g u = w
  have inv (g) (w) : P w → P (perm x B g w) := by
    rintro ⟨k, rfl⟩
    exact ⟨g*k, by rw [map_mul]; rfl⟩
  have iff (g) (w) : P (perm x B g w) ↔ P w :=
    ⟨fun a => by simpa using inv g⁻¹ _ a, inv g w⟩
  obtain ⟨a, ha, d⟩ := EtSite.invariant_idem (x:=point x) (fun s => P (cmp x B s))
    (fun g s => iff g (cmp x B s))
  have k (w) : P w ↔ w a = 1 := by
    have e := d _ (.refl _) ((cmp x B).symm w)
    rw [trSol_refl, Equiv.refl_apply, Equiv.apply_symm_apply] at e
    change w a = _ at e
    rw [e]
    simp
  change P v
  rw [k, ← h a ha, ← k]
  exact ⟨1, by simp⟩

lemma full (B D : FinEt k A) (f : B.Fiber x → D.Fiber x)
    (hf : ∀ g u, perm x D g (f u) = f (perm x B g u)) :
    ∃ φ : D →ₐ[A] B, ∀ u : B.Fiber x, u.comp φ = f u := by
  obtain ⟨φ, h⟩ := EtSite.full (x:=point x)
    (fun s => (cmp x D).symm (f (cmp x B s)))
    (fun g s => congrArg (cmp x D).symm (hf g (cmp x B s)))
  exact ⟨φ, fun u => congrArg (cmp x D) (h ((cmp x B).symm u))⟩

lemma realize {I : Type} [Finite I] (r : Γ x →* Equiv.Perm I) (hc : IsLocallyConstant r) :
    ∃ (B : FinEt k A) (e : B.Fiber x ≃ I), ∀ g u, e (perm x B g u) = r g (e u) := by
  obtain ⟨E, _, _, _, _, e, h⟩ := EtSite.realize (x:=point x) r hc
  let : Algebra k E := Algebra.compHom E (algebraMap k A)
  let : IsScalarTower k A E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let B := FinEt.of k A E
  refine ⟨B, (e.trans (cmp x B)).symm, fun g u => ?_⟩
  change e.symm (g.trSol _) = r g (e.symm ((cmp x B).symm u))
  erw [Equiv.symm_apply_eq, ← h, Equiv.apply_symm_apply]

end Et

section Pairs

namespace Pair

variable {x}

lemma compact (hx : x.Algebraic) : CompactSpace (Pair x) := by
  let q (a : A) : qbar := ⟨x a, hx a⟩
  have e : range (key (x:=x)) = ⋂ a, {z | z.1 (q a) = q a} := by
    ext ⟨s, p⟩
    obtain ⟨σ, rfl⟩ := galRes_surjective s
    simp only [mem_iInter, mem_ofPred_eq]
    constructor
    · rintro ⟨g, m⟩ a
      rw [← show galRes g.σ = galRes σ from congrArg Prod.fst m]
      exact Subtype.ext ((coe_galRes ..).trans (g.fix a))
    · intro h
      exact ⟨⟨σ, fun a => (coe_galRes σ (q a)).symm.trans (congrArg Subtype.val (h a)), p⟩, rfl⟩
  constructor
  rw [inducing.isCompact_iff, image_univ, e]
  refine (isClosed_iInter fun a => ?_).isCompact
  have lc : IsLocallyConstant (fun s : GQ => s (q a)) :=
    (IsLocallyConstant.iff_eventually_eq _).mpr
      (eventually_krull_apply_eq (Algebra.IsAlgebraic.isAlgebraic _))
  exact ((lc.isClopen_fiber _).isClosed.preimage continuous_fst)

lemma complete [SmoothCurve k A] [CurveComponents]
    (a : Sol (RingHom.id k) A) (hx : (a.extend ι).Algebraic) : (family hx).Complete := by
  intro B u v h
  obtain ⟨σ, z, c, j⟩ := conjugate_joined (B.point u) (B.point v) h
  have ha := a.conj_extend c.base
  rw [show z = B.point (Sol.conj σ ha u) from Sol.ext (fun b => (c b).symm)] at j
  obtain ⟨p, hp⟩ := (B.exists_tr_iff _ _).mpr j
  exact ⟨⟨σ, ha, p⟩, hp⟩

/-- Two pairs inducing the same family have the same Galois restriction:
we can test on constant covers. -/
lemma sigma_eq (g h : Pair x) (e : ∀ B, g.move B = h.move B) : galRes g.σ = galRes h.σ := by
  have := ι.charZero
  let := ι.toAlgebra
  refine AlgEquiv.ext (fun z => Subtype.ext ?_)
  rw [coe_galRes, coe_galRes]
  have hz : IsIntegral k (z:ℂ) :=
    ((mem_algebraicClosure_iff.mp z.property).isIntegral.tower_top)
  let L := IntermediateField.adjoin k ({(z:ℂ)} : Set ℂ)
  have : Module.Finite k L := IntermediateField.adjoin.finiteDimensional hz
  have : Algebra.Etale k L :=
    .mk ((Algebra.FormallyEtale.iff_isSeparable ..).mpr inferInstance)
      (Algebra.FinitePresentation.of_finiteType.mp inferInstance)
  let B : FinEt k A := { carrier := A ⊗[k] L }
  let w : Sol ι (A ⊗[k] L) := x.tensorLift (Sol.equivAlgHom.symm L.val)
  let u : B.Fiber x := ⟨w.toRingHom, fun b => by
    change w (b ⊗ₜ 1) = x b
    simp [w]⟩
  let z' : L := ⟨_, IntermediateField.subset_adjoin k _ rfl⟩
  let r : L →ₐ[k] B := Algebra.TensorProduct.includeRight
  let f : Sol ι B → Sol ι L := fun s => s.comp r
  have fc : Continuous f := (Sol.continuous_iff _).mpr fun _ => Sol.continuous_apply _
  have : Finite (Sol ι L) := Finite.of_equiv (L →ₐ[k] ℂ) Sol.equivAlgHom.symm
  have mv (d : Pair x) : d.move B u (r z') = d.σ z := by
    have j : Joined (B.point (Sol.conj d.σ d.fix u)) (B.point (d.move B u)) :=
      (B.exists_tr_iff ..).mp ⟨d.p, rfl⟩
    have eq := (isPreconnected_range (j.somePath.map fc).continuous).subsingleton
      ⟨0, (j.somePath.map fc).source⟩ ⟨1, (j.somePath.map fc).target⟩
    have : w (r z') = z := by
      change w (1 ⊗ₜ z') = _
      rw [show w = _ from rfl, Sol.tensorLift_tmul, map_one, one_mul]
      rfl
    exact (DFunLike.congr_fun eq.symm z').trans (congrArg d.σ this)
  rw [← mv, ← mv, e]

variable [ProGalois] [SmoothCurve k A]

lemma p_eq (hx : x.Algebraic) (g h : Pair x) (e : ∀ B, g.move B = h.move B) : g.p = h.p := by
  apply ProPath.finite_ext
  intro B v
  obtain ⟨u, rfl⟩ := (Sol.conj g.σ g.fix).surjective v
  change g.move B u = _
  rw [e, (show Sol.conj g.σ g.fix u = Sol.conj h.σ h.fix u from
    (Sol.Conj.of_galRes_eq (B.algebraic hx _) (.conj h.σ h.fix u) (sigma_eq g h e)).conj_eq)]
  rfl

lemma move_mul (g h : Pair x) (B) : (g.mul h).move B = g.move B * h.move B := by
  ext1 u
  change B.tr ((ProPath.gal g.σ g.fix g.fix h.p).trans g.p)
      (Sol.conj g.σ g.fix (Sol.conj h.σ h.fix u)) =
    B.tr g.p (Sol.conj g.σ g.fix (B.tr h.p _))
  rw [B.tr_trans, (ProPath.galRel ..).tr_conj]

end Pair

variable [ConnectedSpace (PrimeSpectrum A)] {x}

lemma Pair.exists_match (hx : x.Algebraic) (g : Pair x) : ∃ γ, Match g γ := by
  obtain ⟨γ, e⟩ := (et x).exists_match (et_complete x) (Pair.family hx) g
  exact ⟨γ, fun B => (e B).symm⟩

variable [SmoothCurve k A] [CurveComponents] [NumberField k]
  (a : Sol (RingHom.id k) A)

lemma exists_match (γ : Γ (a.extend ι)) : ∃ g, Match g γ := by
  have hx := a.algebraic_extend ι
  have := Pair.compact hx
  exact (Pair.family hx).exists_match (Pair.complete a hx) (et _) γ

variable [ProGalois]

/-- Descend a pair representation to an étale representation. -/
lemma descend_pair {H : Type} [Group H]
    (f : Pair (a.extend ι) → H) (c : IsLocallyConstant f)
    (mul : ∀ g h, f (g.mul h) = f g * f h)
    (ext : ∀ g h, galRes g.σ = galRes h.σ → g.p = h.p → f g = f h) :
    ∃ r : Γ (a.extend ι) →* H, IsLocallyConstant r ∧ ∀ g γ, Match g γ → f g = r γ := by
  have hx := a.algebraic_extend ι
  have := Pair.compact hx
  choose p hp using exists_match (ι:=ι) a
  have eq g γ (m : Match g γ) : f g = f (p γ) :=
    have e B := (m B).trans (hp γ B).symm
    ext _ _ (Pair.sigma_eq _ _ e) (Pair.p_eq hx _ _ e)
  refine ⟨MonoidHom.mk' (f ∘ p) ?_, ?_, eq⟩
  · intro γ δ
    simp only [comp_apply]
    rw [← mul, eq ((p γ).mul (p δ)) (γ*δ) (by intro B; rw [Pair.move_mul, hp γ B, hp δ B, map_mul])]
  · change IsLocallyConstant (f ∘ p)
    have cl : IsClosed {z : Pair (a.extend ι) × Γ (a.extend ι) | Match z.1 z.2} := by
      simp only [Match, Equiv.ext_iff, ofPred_forall]
      refine isClosed_iInter fun B => isClosed_iInter fun u => isClosed_eq ?_ ?_
      · exact ((Pair.family hx).lc B u).continuous.comp continuous_fst
      · exact ((lc_perm _ B).comp (fun e => e u)).continuous.comp continuous_snd
    intro s
    rw [← isClosed_compl_iff, ← preimage_compl]
    have e : (f ∘ p) ⁻¹' sᶜ = Prod.snd '' ({z | Match z.1 z.2} ∩ Prod.fst ⁻¹' (f ⁻¹' sᶜ)) :=
      Subset.antisymm (fun γ h => ⟨(p γ, γ), ⟨hp γ, h⟩, rfl⟩) (by
        rintro _ ⟨⟨g, γ⟩, ⟨m, n⟩, rfl⟩
        change f (p γ) ∈ sᶜ
        rw [← eq g γ m]
        exact n)
    rw [e]
    have k : IsClosed (f ⁻¹' sᶜ) := (c s).isClosed_compl
    exact ((cl.inter (k.preimage continuous_fst)).isCompact.image continuous_snd).isClosed

end Pairs

end OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Paths_Matrices
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompactSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompactSpaceSubtypeMemSubmonoidPrincipalOfT2Space _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompleteSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousAdd _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousConstSMul _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousNeg _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousSMul _root_.OAI.NumberTheory.Transcendence.Curves.Series.instDiscreteTopologyTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instGroupSubtypeTWordsMemSubmonoidMagnusImage _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalAddGroup _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalGroupSubtypeMemSubmonoidPrincipal _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalRing _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalSemiring _root_.OAI.NumberTheory.Transcendence.Curves.Series.instT2Space _root_.OAI.NumberTheory.Transcendence.Curves.Series.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instTotallyDisconnectedSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instUniformSpace _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Matrices in word bases, and triangularity

Matrices act on columns. The associated graded map of a lift of
a path series consists of tensor powers of the map on single
letters. In particular, lift is bijective when the map on single
letters is.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves

open Function Matrix

variable {R S α β γ : Type*} {b : Bound} {m n k : ℕ}

namespace Series
variable [CommRing R]

/-! ## Leading terms -/

/-! ## Invertibility by linear terms -/



/-! ## Left regular representation -/

section
variable [Finite α] [DecidableEq α]

variable (f : TWords R α n)

theorem leftMatrix_mulVec (g : TWords R α n) :
    leftMatrix f *ᵥ g.coeff = (f * g).coeff :=
  toMatrix_mulVec (LinearMap.mulLeft R f) _

end

end Series

open Series

end OAI.NumberTheory.Transcendence.Curves
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Paths_ProBetti
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_of _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Covering.act _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_symm _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_trans _root_.OAI.NumberTheory.Transcendence.Curves.GM.val_empty _root_.OAI.NumberTheory.Transcendence.Curves.GM.val_letter _root_.OAI.NumberTheory.Transcendence.Curves.GM.wordEquiv_one _root_.OAI.NumberTheory.Transcendence.Curves.GM.wordEquiv_symm_empty _root_.OAI.NumberTheory.Transcendence.Curves.GM.wordEquiv_symm_letter _root_.OAI.NumberTheory.Transcendence.Curves.GM.wordEquiv_zero _root_.OAI.NumberTheory.Transcendence.Curves.HdR.formIntegral_apply _root_.OAI.NumberTheory.Transcendence.Curves.HdR.integral_classOf _root_.OAI.NumberTheory.Transcendence.Curves.Kernel.Carrier.rebase_loop _root_.OAI.NumberTheory.Transcendence.Curves.Kernel.mem_words_zero _root_.OAI.NumberTheory.Transcendence.Curves.Kernel.rebase_refl _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.add_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.eval_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.mk_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.pull_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.refl _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.smul_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.sub_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.trans _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.act_ofSheaf _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.comparison_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equivLoopChar_apply _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equivLoopChar_symm_gen _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_W _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_X _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_apply _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_const _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_mul _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_one _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_pow _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_relabel _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Series.eval_expPoly _root_.OAI.NumberTheory.Transcendence.Curves.Series.exp_apply_singleton _root_.OAI.NumberTheory.Transcendence.Curves.Series.exp_zero _root_.OAI.NumberTheory.Transcendence.Curves.Series.inverse_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_cons_cons _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_nil _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_pi_single _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_singleton _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_zero _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_relabel _root_.OAI.NumberTheory.Transcendence.Curves.Series.pos_of_aug_zero _root_.OAI.NumberTheory.Transcendence.Curves.Series.pos_one _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_apply _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_const _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_id _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_relabel _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.Anchor.aug_hol _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.Anchor.hol_ordinary _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.aug_coeff _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.aug_residue _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.aug_scaled _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.gauge_center _root_.OAI.NumberTheory.Transcendence.Curves.aug_holonomy _root_.OAI.NumberTheory.Transcendence.Curves.holMat_cast _root_.OAI.NumberTheory.Transcendence.Curves.holMat_refl _root_.OAI.NumberTheory.Transcendence.Curves.holMat_symm _root_.OAI.NumberTheory.Transcendence.Curves.holonomySeries_app _root_.OAI.NumberTheory.Transcendence.Curves.holonomy_nil _root_.OAI.NumberTheory.Transcendence.Curves.holonomy_refl _root_.OAI.NumberTheory.Transcendence.Curves.iteratedIntegral_cast _root_.OAI.NumberTheory.Transcendence.Curves.iteratedIntegral_nil _root_.OAI.NumberTheory.Transcendence.Curves.pathMatrix_deg _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.cast _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.single_d _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.slot_apply _root_.OAI.NumberTheory.Transcendence.Curves.trunc_holonomy _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.High.zero _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.aug_Δ _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.map_bracket _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.map_delta _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.scale_X _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.Δ_c _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.Δ_one _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.aug_send _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.axis_replicate _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.axis_twice _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.axis_x _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.circ_zero _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.runU_id _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.runU_x _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.send_X _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.x_letter _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.merged_word
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Truncated Betti coordinates of profinite paths

For coefficients in **any profinite commutative ring**, the class
of an ordinary path extends to profinite paths, continuously.
Any continuous map of profinite path groupoids (continuity on homs)
therefore induces linear maps on the truncated Betti modules.
This is the linear algebra we need to use Galois actions on paths.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves

open Series Function Matrix

universe u
variable {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {w x y z : X}
section
variable {R S α β γ : Type u} {n : ℕ}
  [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
  [CompactSpace R] [TotallyDisconnectedSpace R]
  [CommRing S] [TopologicalSpace S] [IsTopologicalRing S]
  [CompactSpace S] [TotallyDisconnectedSpace S]

namespace PathBasis

variable (b : PathBasis X α)

theorem map_proBetti {φ : R →+* S} (h : Continuous φ) (p : ProPath x y) :
    Series.map φ (b.proBetti R n p) = b.proBetti S n p := by
  induction p using ProPath.induction
  · exact isClosed_eq ((Series.continuous_map h).comp b.continuous_proBetti)
      b.continuous_proBetti
  · simp

variable [Finite α]

theorem matrix_ext_pro (x y : X) {ι : Type*} {A B : Matrix ι (Word α n) R}
    (h : ∀ p : ProPath x y,
      A *ᵥ (b.proBetti R n p).coeff = B *ᵥ (b.proBetti R n p).coeff) : A = B :=
  b.matrix_ext x y (fun p => by simpa using h (.of p))

variable [DecidableEq α]

theorem gl_ext_pro (x y : X) {A B : GL (Word α n) R}
    (h : ∀ p : ProPath x y,
      A.val *ᵥ (b.proBetti R n p).coeff = B.val *ᵥ (b.proBetti R n p).coeff) : A = B :=
  Units.ext (b.matrix_ext_pro x y h)

end PathBasis

/-! ## Maps between profinite path groupoids -/

variable {f : X → Y} {g : Y → Z}

namespace PathBasis

variable (b : PathBasis X α)

variable [Finite α]

variable [DecidableEq α]

section
variable (b' : PathBasis Y α) (F : ProPathMap f)
  (hs : Surjective (F.map (x := x) (y := y)))

theorem proPushGL_mulVec (u : TWords R α n) :
    (b.proPushGL R n b' F hs).val *ᵥ u.coeff = (b.proPush R n b' F x y u).coeff :=
  toMatrix_mulVec _ _

theorem proPushGL_proBetti (p : ProPath x y) :
    (b.proPushGL R n b' F hs).val *ᵥ (b.proBetti R n p).coeff =
      (b'.proBetti R n (F.map p)).coeff := by
  rw [proPushGL_mulVec, proPush_proBetti]

end

/-! ## Continuity of matrix families -/

theorem embedding_units {M : Type*} [Monoid M] [TopologicalSpace M] [T2Space M]
    [ContinuousMul M] [CompactSpace M] :
    Topology.IsEmbedding (Units.val : Mˣ → _) :=
  (Units.continuous_val.isClosedEmbedding Units.val_injective).isEmbedding

variable {D : Type*} [TopologicalSpace D]

theorem continuous_gl_iff (x y : X) {A : D → GL (Word α n) R} :
    Continuous A ↔ ∀ p : ProPath x y,
      Continuous (fun d => (A d).val *ᵥ (b.proBetti R n p).coeff) := by
  have : CompactSpace (Matrix (Word α n) (Word α n) R) :=
    inferInstanceAs (CompactSpace (Word α n → Word α n → R))
  constructor
  · exact fun h _ => (Units.continuous_val.comp h).matrix_mulVec continuous_const
  intro h
  rw [embedding_units.continuous_iff]
  have hc (v : TWords R α n) : Continuous (fun d => (A d).val *ᵥ v.coeff) := by
    induction v using b.betti_induction x y with
    | add v w i j =>
      change Continuous (fun d => (A d).val *ᵥ (v.coeff + w.coeff))
      simp only [mulVec_add]
      exact i.add j
    | smul r v i =>
      change Continuous (fun d => (A d).val *ᵥ (r • v.coeff))
      simp only [mulVec_smul]
      exact (continuous_const (y := r)).smul i
    | path p => simpa using h (.of p)
  apply continuous_matrix
  intro i j
  simpa [Function.comp_def] using
    (continuous_apply i).comp (hc (.ofFn (Pi.single j 1)))

end PathBasis
end

/-! ## The image of paths -/

variable {R S α β : Type u} [CommRing R] [CommRing S] {n : ℕ}

namespace PathBasis

variable (b : PathBasis X α)

variable [Finite α] [Finite R] [TopologicalSpace R] [DiscreteTopology R]

@[simp] theorem mapImage_proLabel [Finite S] [TopologicalSpace S] [DiscreteTopology S]
    (φ : R →+* S) (p : ProPath x y) :
    mapImage φ (b.proLabel R n p) = b.proLabel S n p :=
  Subtype.ext (b.map_proBetti continuous_of_discreteTopology p)

end PathBasis

end OAI.NumberTheory.Transcendence.Curves
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Torsion_ZHat
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.copies_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sigma_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sum_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.unit_gal
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Profinite integers

We use the product of the p-adic integers, with its product topology.
Here we develop its reduction maps and their inverse-limit property.
Also records our name `QZ` for rational numbers mod 1.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

namespace ZHat
open Function Topology Filter

section Mod
variable (m : ℕ) [NeZero m]

lemma mod_eq_zero (x : ZHat) :
    mod m x = 0 ↔ (m : ZHat) ∣ x := by
  refine ⟨(exists_mod m (NeZero.ne _)).choose_spec _, ?_⟩
  rintro ⟨y, rfl⟩
  simp

lemma mod_eq (x y : ZHat) :
    mod m x = mod m y ↔ (m : ZHat) ∣ x - y := by
  rw [← sub_eq_zero, ← map_sub, mod_eq_zero]

lemma surjective_mod : Surjective (mod m) :=
  ZMod.ringHom_surjective _

@[fun_prop]
lemma continuous_mod : Continuous (mod m) := by
  refine continuous_iff_isClosed.mpr (fun s _ => ?_)
  rw [show mod m ⁻¹' s = ⋃ i ∈ s, {x | mod m x = i} by ext; simp]
  refine s.toFinite.isClosed_biUnion (fun i _ => ?_)
  obtain ⟨y, rfl⟩ := surjective_mod m i
  let f (z : ZHat) := (m : ZHat) * z + y
  rw [show {x | mod m x = mod m y} = Set.range f by
    ext x
    simp only [Set.mem_ofPred_eq, mod_eq, dvd_def, sub_eq_iff_eq_add, Set.mem_range, f]
    exact exists_congr fun _ => eq_comm]
  exact (isCompact_range (by unfold f; fun_prop)).isClosed
end Mod

end ZHat
end OAI.NumberTheory.Transcendence
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Paths_GalMatrix
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsProbabilityMeasureGQHaarGQ _root_.OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge.Pair.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveAway _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurvePolynomial _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveTensorProduct _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunAffFrameForallForallSolEquiv _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.GM.base_t _root_.OAI.NumberTheory.Transcendence.Curves.GM.expPath_val _root_.OAI.NumberTheory.Transcendence.Curves.GM.pt_t _root_.OAI.NumberTheory.Transcendence.Curves.GM.val_empty _root_.OAI.NumberTheory.Transcendence.Curves.GM.val_letter _root_.OAI.NumberTheory.Transcendence.Curves.GM.val_ne_zero _root_.OAI.NumberTheory.Transcendence.Curves.GM.wordEquiv_one _root_.OAI.NumberTheory.Transcendence.Curves.GM.wordEquiv_symm_empty _root_.OAI.NumberTheory.Transcendence.Curves.GM.wordEquiv_symm_letter _root_.OAI.NumberTheory.Transcendence.Curves.GM.wordEquiv_zero _root_.OAI.NumberTheory.Transcendence.Curves.HdR.formIntegral_apply _root_.OAI.NumberTheory.Transcendence.Curves.HdR.integral_classOf _root_.OAI.NumberTheory.Transcendence.Curves.Line.baseEval_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.subst_t _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.comparison_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equivLoopChar_apply _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equivLoopChar_symm_gen _root_.OAI.NumberTheory.Transcendence.Curves.Projection.z_restrict _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_W _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_X _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_apply _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_const _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_mul _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_one _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_pow _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_relabel _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Series.eval_expPoly _root_.OAI.NumberTheory.Transcendence.Curves.Series.exp_apply_singleton _root_.OAI.NumberTheory.Transcendence.Curves.Series.exp_zero _root_.OAI.NumberTheory.Transcendence.Curves.Series.inverse_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_cons_cons _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_nil _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_pi_single _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_singleton _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_zero _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_relabel _root_.OAI.NumberTheory.Transcendence.Curves.Series.pos_of_aug_zero _root_.OAI.NumberTheory.Transcendence.Curves.Series.pos_one _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_apply _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_const _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_id _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_relabel _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.Anchor.aug_hol _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.Anchor.hol_ordinary _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.aug_coeff _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.aug_residue _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.aug_scaled _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.gauge_center _root_.OAI.NumberTheory.Transcendence.Curves.aug_holonomy _root_.OAI.NumberTheory.Transcendence.Curves.holMat_cast _root_.OAI.NumberTheory.Transcendence.Curves.holMat_refl _root_.OAI.NumberTheory.Transcendence.Curves.holMat_symm _root_.OAI.NumberTheory.Transcendence.Curves.holonomySeries_app _root_.OAI.NumberTheory.Transcendence.Curves.holonomy_nil _root_.OAI.NumberTheory.Transcendence.Curves.holonomy_refl _root_.OAI.NumberTheory.Transcendence.Curves.pathMatrix_deg _root_.OAI.NumberTheory.Transcendence.Curves.poleEquiv_symm_t _root_.OAI.NumberTheory.Transcendence.Curves.polePt_t _root_.OAI.NumberTheory.Transcendence.Curves.reflectSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.cast _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.single_d _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.slot_apply _root_.OAI.NumberTheory.Transcendence.Curves.trunc_holonomy _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.copies_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sigma_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sum_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.unit_gal _root_.OAI.NumberTheory.Transcendence.EtRoot.lift_root _root_.OAI.NumberTheory.Transcendence.EtSite.ev_apply _root_.OAI.NumberTheory.Transcendence.EtSite.res_apply _root_.OAI.NumberTheory.Transcendence.EtSite.tensor_apply _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.High.zero _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.aug_Δ _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.map_bracket _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.map_delta _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.scale_X _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.Δ_c _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.Δ_one _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.aug_send _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.axis_replicate _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.axis_twice _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.axis_x _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.circ_zero _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.runU_id _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.runU_x _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.send_X _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.x_letter _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.merged_word _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_refl _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_trans _root_.OAI.NumberTheory.Transcendence.Sol.ofPi_symm_eval _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_comp_left _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_comp_right _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_tmul
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Galois matrices in path bases

Betti coordinates send conjugate paths into one another via matrices over
the profinite integers. We define them by this characterization, using
dummy values in the bad case so the definitions have no dependency on proofs.
All the results are genuine under `ProGalois` (an assembly node).
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves

open Set Function Filter Topology
open Series Matrix

section

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]
  {ι ι' ι'' : k →+* ℂ} {σ τ : Gal(ℂ/ℚ)}
  {α β : Type} [Finite α] [DecidableEq α]

namespace PathBasis

variable (b : PathBasis (Sol ι A) α) (n : ℕ) (b' : PathBasis (Sol ι' A) α)
  (x y : Sol ι A) (x' y' : Sol ι' A)

variable {x y x' y'} [ProGalois] [SmoothCurve k A]

variable {b b' n} in
theorem IsGalMatrix.unique {M N}
    (h : b.IsGalMatrix n b' x y x' y' σ M)
    (k : b.IsGalMatrix n b' x y x' y' σ N) : M = N :=
  b.gl_ext_pro x y fun p =>
    let r := ProPath.galRel σ h.1 h.2.1 p
    (h.2.2 _ _ r).trans (k.2.2 _ _ r).symm

variable {b b' n} in
theorem IsGalMatrix.eq {M}
    (h : b.IsGalMatrix n b' x y x' y' σ M) :
    b.galMatrix n b' x y x' y' σ = M := by
  have e : ∃! N, b.IsGalMatrix n b' x y x' y' σ N := ⟨_,h,fun _ k => k.unique h⟩
  rw [galMatrix,dite_eq_left e]
  exact e.exists.choose_spec.unique h

theorem isGalMatrix_proPush (σ : Gal(ℂ/ℚ)) (hx : Sol.Conj σ x x')
    (hy : Sol.Conj σ y y') :
    b.IsGalMatrix n b' x y x' y' σ
      (b.proPushGL ZHat n b' (ProPathMap.gal σ hx.base)
        (gal_map_surjective σ hx.base x y)) := by
  have e := hx.base
  have ex : x' = Sol.conj σ e x := hx.conj_eq.symm
  have ey : y' = Sol.conj σ e y := hy.conj_eq.symm
  subst x' y'
  refine ⟨hx,hy,fun p p' h => ?_⟩
  rw [proPushGL_proBetti, ← h.gal_eq]
  rfl

theorem isGalMatrix (hx : Sol.Conj σ x x') (hy : Sol.Conj σ y y') :
    b.IsGalMatrix n b' x y x' y' σ (b.galMatrix n b' x y x' y' σ) := by
  rw [(b.isGalMatrix_proPush n b' σ hx hy).eq]
  exact b.isGalMatrix_proPush n b' σ hx hy

theorem galMatrix_proBetti {p : ProPath x y} {p' : ProPath x' y'}
    (h : ProPath.GalRel σ p p') :
    (b.galMatrix n b' x y x' y' σ).val *ᵥ (b.proBetti ZHat n p).coeff =
      (b'.proBetti ZHat n p').coeff :=
  (b.isGalMatrix n b' h.source h.target).2.2 p p' h

variable {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
  [CompactSpace R] [TotallyDisconnectedSpace R]

@[simp] theorem galMatrix_one (x y : Sol ι A) :
    b.galMatrix n b x y x y 1 = 1 :=
  b.gl_ext_pro x y (fun p => (b.galMatrix_proBetti n b (.one p)).trans (by simp))

theorem galMatrix_mul (b'' : PathBasis (Sol ι'' A) α)
    {x'' y'' : Sol ι'' A} (hx : Sol.Conj σ x x') (hy : Sol.Conj σ y y')
    (hx' : Sol.Conj τ x' x'') (hy' : Sol.Conj τ y' y'') :
    b.galMatrix n b'' x y x'' y'' (τ * σ) =
      b'.galMatrix n b'' x' y' x'' y'' τ * b.galMatrix n b' x y x' y' σ := by
  apply b.gl_ext_pro x y
  intro p
  have h := ProPath.galRel σ hx hy p
  rw [Units.val_mul, ← mulVec_mulVec, b.galMatrix_proBetti n b' h,
    b'.galMatrix_proBetti n b'' (ProPath.galRel τ hx' hy' _)]
  exact b.galMatrix_proBetti n b'' (h.mul (ProPath.galRel ..))

theorem galMatrix_ext (hx : x.Algebraic) (hy : y.Algebraic)
    (hx' : Sol.Conj σ x x') (hy' : Sol.Conj σ y y')
    (e : galRes σ = galRes τ) :
    b.galMatrix n b' x y x' y' σ = b.galMatrix n b' x y x' y' τ := by
  apply b.gl_ext_pro x y
  intro p
  have h := ProPath.galRel σ hx' hy' p
  rw [b.galMatrix_proBetti n b' h, b.galMatrix_proBetti n b' (h.of_galRes_eq hx hy e.symm)]

theorem continuous_galMatrix {D : Type*} [TopologicalSpace D] {g : D → Gal(ℂ/ℚ)}
    (hx : x.Algebraic) (hy : y.Algebraic)
    (hx' : ∀ t, Sol.Conj (g t) x x') (hy' : ∀ t, Sol.Conj (g t) y y')
    (hc : Continuous (galRes ∘ g)) :
    Continuous (fun t => b.galMatrix n b' x y x' y' (g t)) := by
  rw [b.continuous_gl_iff x y]
  intro p
  have h t := b.galMatrix_proBetti n b' (ProPath.galRel (g t) (hx' t) (hy' t) p)
  simp_rw [h]
  have hp := ProPath.continuous_gal hx hy hx' hy' hc (continuous_const (y := p))
  exact Series.continuous_coeff.comp (b'.continuous_proBetti.comp hp)

theorem galMatrix_transport {z : Sol ι A} {z' : Sol ι' A}
    (hz : Sol.Conj σ z z') {p : ProPath x y} {p' : ProPath x' y'}
    (h : ProPath.GalRel σ p p') :
    (b.galMatrix n b' z y z' y' σ).val * leftMatrix (b.proBetti ZHat n p) =
      leftMatrix (b'.proBetti ZHat n p') * (b.galMatrix n b' z x z' x' σ).val := by
  apply b.matrix_ext_pro z x
  intro q
  have g := ProPath.galRel σ hz h.source q
  rw [← mulVec_mulVec, leftMatrix_mulVec, ← proBetti_trans, ← mulVec_mulVec,
    b.galMatrix_proBetti n b' g, leftMatrix_mulVec,
    b.galMatrix_proBetti n b' (g.trans h), proBetti_trans]

theorem mod_galMatrix_transport (m : ℕ) [NeZero m]
    {z : Sol ι A} {z' : Sol ι' A}
    (hz : Sol.Conj σ z z') {p : ProPath x y} {p' : ProPath x' y'}
    (h : ProPath.GalRel σ p p') :
    GeneralLinearGroup.map (ZHat.mod m) (b.galMatrix n b' z y z' y' σ)
      * labelGL (b.proLabel (ZMod m) n p) =
      labelGL (b'.proLabel (ZMod m) n p')
      * GeneralLinearGroup.map (ZHat.mod m) (b.galMatrix n b' z x z' x' σ) := by
  have e := congrArg (fun P : Matrix _ _ ZHat => P.map (ZHat.mod m))
    (b.galMatrix_transport n b' hz h)
  simp only [Matrix.map_mul, map_leftMatrix,
    map_proBetti _ (ZHat.continuous_mod m)] at e
  exact Units.ext e

end PathBasis
end

/-! ## Absolute Galois action for rational endpoints -/

end OAI.NumberTheory.Transcendence.Curves
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_RCost_Split
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.instFunLikeCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.instRingHomClassCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.instCoeFunForallCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.Line.cuspAlgebra _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBPR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBQR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.instAwaySCarrierB _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instAlgebraRComplexA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instCommRingA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A trivializing cover

For R's small-twist height estimate, we only need a weak notion of splitting:
a cover `T` together with `deg A` maps over the punctured line to `A`, bijective
on geometric fibers as a family. No geometrically connected or group condition.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves

namespace Cover

open Function

variable {k : Type} [Field k] {L : Line k} {A T : Cover L}

theorem Splits.splitBy {I : Type*} {f : I → A →ₐ[L.R] T} (h : Splits f)
    (hi : I ≃ Fin A.deg) : A.SplitBy T :=
  ⟨fun i => f (hi.symm i), fun p => (h p).comp hi.symm.bijective⟩

end Cover
end OAI.NumberTheory.Transcendence.Curves
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Paths_Sheets
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instIsAlgClosedClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsAlgClosedCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge.Pair.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.instCoeFunForallCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.Line.cuspAlgebra _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBPR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBQR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.instAwaySCarrierB _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instAlgebraRComplexA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instCommRingA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunAffFrameForallForallSolEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Finite path sheets

Interfaces for arithmetic covers carrying concrete monodromy labels.

* `Cover.FrameSheets`: fibers labeled by full frames of truncated path
  modules (modulo any positive integer).
* `Line.PathSheets`: the characteristic path cover itself, with fibers
  identified with the actual images.

These are schemes over the original number field, with markings at all
complex points compatible with arbitrary Galois conjugation. Also includes
arithmetic splitting covers of polynomially bounded degree.

Both interfaces are assembly nodes.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves

open Series Matrix Function

variable {k : Type} [Field k] {L : Line k}

namespace Cover

variable (E : Cover L)

variable {ι : k →+* ℂ} {x y : Sol ι L.R} {z w : U (L.poles ι)}

theorem card_asFinEt_fiber (x : Sol ι L.R) :
    Nat.card (E.asFinEt.Fiber x) = E.deg := by
  exact (Nat.card_congr (E.fiberOfSol x)).trans (by
    rw [Nat.card_eq_fintype_card, E.card_fiber (L.eval_isUnit x).ne_zero])

end Cover

end OAI.NumberTheory.Transcendence.Curves
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Paths_FiniteLabels
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsAlgClosedClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsAlgClosedCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsProbabilityMeasureGQHaarGQ _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.GM.expPath_val _root_.OAI.NumberTheory.Transcendence.Curves.HdR.formIntegral_apply _root_.OAI.NumberTheory.Transcendence.Curves.HdR.integral_classOf _root_.OAI.NumberTheory.Transcendence.Curves.holMat_cast _root_.OAI.NumberTheory.Transcendence.Curves.holMat_refl _root_.OAI.NumberTheory.Transcendence.Curves.holMat_symm _root_.OAI.NumberTheory.Transcendence.Curves.poleEquiv_symm_t _root_.OAI.NumberTheory.Transcendence.Curves.reflectSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.cast _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.single_d _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.slot_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Arithmetic covers attached to finite path labels

Realize two fiber systems via arithmetic monodromy, extending labels
to all points and embeddings. This part does not require degree estimates.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.FiniteLabels

open Set Function Topology Matrix
open ArithmeticBridge Series

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]
    {ι ι' ι'' : k →+* ℂ}

variable {x : Sol ι A} {y : Sol ι' A} {z : Sol ι'' A}

variable {α : Type} [Finite α] [DecidableEq α]

variable (a : Sol (RingHom.id k) A) (n m : ℕ) [NeZero m]
    (b : PathBasis (Sol ι A) α) (b' : PathBasis (Sol ι' A) α)
    (b'' : PathBasis (Sol ι'' A) α)

variable [SmoothCurve k A] [ProGalois]

lemma act_thenArrow (f : Arrow x y) (g : Arrow y z)
    (w : Sol ι'' A) (hw : Sol.Conj g.σ f.mid w) (B) (u : B.Fiber x) :
    (thenArrow f g w hw).act B u = g.act B (f.act B u) := by
  change B.tr ((ProPath.gal g.σ hw g.conj f.p).trans g.p)
      (Sol.conj g.σ hw (Sol.conj f.σ f.conj u)) = _
  rw [B.tr_trans, (ProPath.galRel ..).tr_conj]
  rfl

lemma mat_thenArrow (f : Arrow x y) (g : Arrow y z)
    (w : Sol ι'' A) (hw : Sol.Conj g.σ f.mid w) :
    mat a n m b b'' (thenArrow f g w hw) = mat a n m b' b'' g * mat a n m b b' f := by
  have e := a.conj_extend g.conj.base
  have tr := b'.mod_galMatrix_transport n b'' m e (ProPath.galRel g.σ hw g.conj f.p)
  simp only [mat, thenArrow, PathBasis.proLabel_trans]
  rw [b.galMatrix_mul n b' b'' (a.conj_extend f.conj.base) f.conj e hw,
    map_mul, map_mul, mul_assoc, ← mul_assoc _ _ (GeneralLinearGroup.map _ (b.galMatrix ..)), ← tr]
  simp only [mul_assoc]

variable [NumberField k]

omit [ProGalois] in
lemma conjugate (ι ι' : k →+* ℂ) : ∃ σ : Gal(ℂ/ℚ), ∀ t, σ (ι t) = ι' t := by
  let i : k →ₐ[ℚ] ℂ := ⟨ι, by simp⟩
  let j : k →ₐ[ℚ] ℂ := ⟨ι', by simp⟩
  let e : k ≃ₐ[ℚ] i.fieldRange := AlgEquiv.ofInjectiveField i
  obtain ⟨σ, h⟩ := Fields.exists_extend (j.comp e.symm.toAlgHom)
    (.inl (by erw [← e.trdeg_eq, trdeg_eq_zero]; exact Cardinal.aleph0_pos))
  exact ⟨σ, fun t => (h (e t)).trans (congrArg j (e.symm_apply_apply _))⟩

omit [ProGalois] [Finite α] [DecidableEq α] [SmoothCurve k A] in
include b' in
lemma arrow_nonempty : Nonempty (Arrow x y) := by
  obtain ⟨σ, h⟩ := conjugate ι ι'
  exact ⟨σ, Sol.conj σ h x, Sol.Conj.conj σ h x, .of (b'.refPath _ _)⟩

variable [ConnectedSpace (PrimeSpectrum A)] [CurveComponents]

lemma etRep :
    ∃ r : Γ (a.extend ι) →* GroupMat α n m, IsLocallyConstant r ∧
      ∀ g γ, Match g γ → mat a n m b b (loop g) = r γ := by
  apply descend_pair
  · unfold mat loop
    have hx := a.algebraic_extend ι
    have gp := b.continuous_galMatrix n b hx hx (fun g => g.fix) (fun g => g.fix) Pair.continuous_σ
    intro s
    apply IsOpen.preimage _ (isOpen_discrete s)
    apply Continuous.mul
    · exact continuous_of_discreteTopology.comp (b.continuous_proLabel.comp Pair.continuous_p)
    · apply PathBasis.embedding_units.continuous_iff.mpr
      exact (Units.continuous_val.comp gp).matrix_map (ZHat.continuous_mod m)
  · intro g h
    exact mat_thenArrow a n m b b b (loop h) (loop g) _ g.fix
  · intro g h e hp
    have hx := a.algebraic_extend ι
    simp only [mat, loop, b.galMatrix_ext n b hx hx g.fix g.fix e, hp]

variable {X J : Type}

omit [NumberField k] [SmoothCurve k A] [CurveComponents] [ProGalois]
  [ConnectedSpace (PrimeSpectrum A)] in
lemma restrict_perm [Finite J] (i : J ↪ X) (p : Equiv.Perm X)
    (h : ∀ j, p (i j) ∈ range i) :
    ∃ e : Equiv.Perm J, ∀ j, i (e j) = p (i j) := by
  choose f hf using h
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp (by
    intro a b he; apply i.injective; apply p.injective; rw [← hf, ← hf, he])), hf⟩

omit [NumberField k] [SmoothCurve k A] [CurveComponents] [ProGalois] in
lemma realize_sub [Finite J] (i : J ↪ X) (r : Γ x →* Equiv.Perm X)
    (hc : IsLocallyConstant r) (h : ∀ γ j, r γ (i j) ∈ range i) :
    ∃ (B : FinEt k A) (e : B.Fiber x ≃ J),
      ∀ γ u, i (e (perm x B γ u)) = r γ (i (e u)) := by
  choose p hp using fun γ => restrict_perm i (r γ) (h γ)
  let d : Γ x →* Equiv.Perm J := MonoidHom.mk' p (by
    intro γ δ
    exact Equiv.ext fun j => i.injective (by rw [hp, Equiv.Perm.mul_apply, hp, hp, map_mul]; rfl))
  have lc : IsLocallyConstant p := by
    rw [IsLocallyConstant.iff_eventually_eq] at *
    intro γ
    filter_upwards [hc γ] with δ h
    exact Equiv.ext fun j => i.injective (by rw [hp, hp, h])
  obtain ⟨B, e, m⟩ := realize x d lc
  exact ⟨B, e, fun γ u => by rw [m]; exact hp γ _⟩

lemma label_base [Finite J] (i : J ↪ X) (r : GroupMat α n m →* Equiv.Perm X)
    (h : Stable a n m i r) :
    ∃ (B : FinEt k A) (e : B.Fiber (a.extend ι) ≃ J),
      ∀ f : Arrow (a.extend ι) (a.extend ι), ∀ u,
        i (e (f.act B u)) = r (mat a n m b b f) (i (e u)) := by
  obtain ⟨d, lc, hd⟩ := etRep a n m b
  obtain ⟨B, e, g⟩ := realize_sub i (r.comp d) (lc.comp r) (by
    intro γ j
    obtain ⟨p, hp⟩ := exists_match a γ
    rw [MonoidHom.comp_apply, ← hd p γ hp]
    exact h b b _ j)
  refine ⟨B, e, ?_⟩
  rintro ⟨σ, w, t, p⟩ u
  have e' : w = a.extend ι := Sol.ext (fun z => (t z).symm.trans (a.conj_extend t.base z))
  subst w
  let q : Pair (a.extend ι) := ⟨σ, t, p⟩
  obtain ⟨γ, hm⟩ := Pair.exists_match (a.algebraic_extend ι) q
  change i (e (q.move B u)) = r (mat a n m b b (loop q)) _
  rw [hd q γ hm, hm B]
  exact g _ _

lemma labels [Finite J] (i : J ↪ X) (r : GroupMat α n m →* Equiv.Perm X)
    (h : Stable a n m i r)
    (b₀ : PathBasis (Sol ι A) α) :
    ∃ (B : FinEt k A) (e : ∀ {s} (_ : PathBasis (Sol s A) α) (x : Sol s A), B.Fiber x ≃ J),
      ∀ {s t} (b : PathBasis (Sol s A) α) (b' : PathBasis (Sol t A) α)
        {x : Sol s A} {y : Sol t A} (f : Arrow x y) (u),
        i (e b' y (f.act B u)) = r (mat a n m b b' f) (i (e b x u)) := by
  obtain ⟨B, d, hd⟩ := label_base a n m b₀ i r h
  have step {s} (b : PathBasis (Sol s A) α) (x : Sol s A) :
      ∃ e : B.Fiber x ≃ J, ∀ f : Arrow (a.extend ι) x, ∀ u,
        i (e (f.act B u)) = r (mat a n m b₀ b f) (i (d u)) := by
    obtain ⟨g⟩ : Nonempty (Arrow x (a.extend ι)) := arrow_nonempty b₀
    obtain ⟨p, hp⟩ := restrict_perm i _ (h b b₀ g)
    refine ⟨(g.act B).trans (d.trans p.symm), fun f u => ?_⟩
    apply (r (mat a n m b b₀ g)).injective
    have k := hd (thenArrow f g _ (Sol.Conj.conj _ g.conj.base _)) u
    rw [mat_thenArrow a n m b₀ b b₀, act_thenArrow, map_mul] at k
    rwa [← hp, Equiv.trans_apply, Equiv.trans_apply, Equiv.apply_symm_apply]
  choose e he using fun {s} => @step s
  refine ⟨B, e, ?_⟩
  intro s t b b' x y f u
  obtain ⟨g⟩ : Nonempty (Arrow (a.extend ι) x) := arrow_nonempty b
  obtain ⟨u, rfl⟩ := (g.act B).surjective u
  have k := he b' y (thenArrow g f _ (Sol.Conj.conj _ f.conj.base _)) u
  rw [act_thenArrow, mat_thenArrow a n m b₀ b b', map_mul] at k
  rw [he b x]
  exact k

include b in
lemma exists_frameTag : ∃ B, Nonempty (FrameTag a α n m B) := by
  let r := MulAction.toPermHom (GroupMat α n m) (GroupMat α n m)
  obtain ⟨B, e, h⟩ := labels a n m (Embedding.refl _) r
    (by intro _ _ _ _ _ _ _ _; exact ⟨_, rfl⟩) b
  exact ⟨B, ⟨e, @h⟩⟩

omit [NumberField k] [ConnectedSpace (PrimeSpectrum A)] [CurveComponents]

-- In particular recover both requested transport rules separately.

namespace FrameTag

variable {a n m} {B : FinEt k A}
    (T : FrameTag a α n m B)

omit [SmoothCurve k A] [ProGalois] in
lemma bijective : Bijective fun u => (B.proj ι u, T.tag b u) := by
  have aux (x) (u) (h : B.proj ι u = x) :
      T.tag b u = T.label b x (B.fiberEquiv _ ⟨u, h⟩) := by
    subst x
    rfl
  constructor
  · intro u v h
    have hu : B.proj ι u = B.proj ι v := congrArg Prod.fst h
    have k : T.tag b u = T.tag b v := congrArg Prod.snd h
    rw [aux _ u hu, aux _ v rfl] at k
    exact congrArg Subtype.val ((B.fiberEquiv _).injective ((T.label b _).injective k))
  · rintro ⟨x, g⟩
    obtain ⟨u, rfl⟩ := (T.label b x).surjective g
    obtain ⟨⟨w, h⟩, rfl⟩ := (B.fiberEquiv _).surjective u
    exact ⟨w, Prod.ext h (aux _ _ h)⟩

lemma tag_tr {u v : Sol ι B} (p : ProPath u v) :
    T.tag b v = labelGL (b.proLabel (ZMod m) n (p.map (B.proj ι))) * T.tag b u := by
  have h := T.rule b b ⟨1, _, .one _, p.map (B.proj ι)⟩ (B.fiberEquiv _ ⟨u, rfl⟩)
  simp only [mat, b.galMatrix_one, map_one, mul_one] at h
  have e : (Arrow.mk 1 _ (.one (B.proj ι u)) (p.map (B.proj ι))).act B
      (B.fiberEquiv _ ⟨u, rfl⟩) = B.fiberEquiv _ ⟨v, rfl⟩ :=
    (B.tr_eq_iff _ (B.fiberEquiv _ ⟨u, rfl⟩) _).mpr ⟨p, rfl⟩
  rw [e] at h
  exact h

omit [SmoothCurve k A] [ProGalois] in
lemma tag_conj {σ : Gal(ℂ/ℚ)} {u : Sol ι B} {v : Sol ι' B}
    (c : Sol.Conj σ u v) :
    T.tag b' v = GeneralLinearGroup.map (ZHat.mod m)
      (b.galMatrix n b' (a.extend ι) (B.proj ι u) (a.extend ι') (B.proj ι' v) σ) * T.tag b u := by
  have c' : Sol.Conj σ (B.fiberEquiv _ ⟨u, rfl⟩) (B.fiberEquiv _ ⟨v, rfl⟩) := c
  have h := T.rule b b' ⟨_, _, c'.base, .refl _⟩ (B.fiberEquiv _ ⟨u, rfl⟩)
  simp only [Arrow.act, Equiv.trans_apply, B.tr_refl, Equiv.refl_apply,
    mat, b'.proLabel_refl, map_one, one_mul] at h
  rw [c'.conj_eq] at h
  exact h

end FrameTag

end OAI.NumberTheory.Transcendence.Curves.FiniteLabels
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_RCost_SplitDiagonal
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge.Pair.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.Line.cuspAlgebra _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBPR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBQR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.instAwaySCarrierB _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instAlgebraRComplexA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instCommRingA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunAffFrameForallForallSolEquiv _root_.OAI.NumberTheory.Transcendence.Sol.instPlotsComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Split covers and sections on the diagonal

* `Cover.Splits.of_fiber`: testing splitting at one fiber.
* `Cover.Splits.casimir`: the family is orthogonal in trace coordinates.
* `RCost.Short.diag`: diagonal pullback on the tensor product of sections.
* The diagonal image contains all multiples of the puncture polynomial of
  a given growth (using bounds on the dual frame).

The exactness in term two of the resulting piece of Koszul complex
will instead follow from bounded division later.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves
open Module Function
open scoped TensorProduct

variable {k : Type} [Field k] {L : Line k} {A T : Cover L}

namespace Cover

section Casimir
variable {J : Type} [Fintype J] (b : Basis J L.R A)

theorem casimir_idempotent (g g' : A →ₐ[L.R] T) :
    IsIdempotentElem (casimir b g g') :=
  (A.dual b).idempotent (Sol.equivAlgHom.symm g) (Sol.equivAlgHom.symm g')

theorem point_casimir_zero_iff {K : Type} [CommRing K] [IsDomain K]
    {ι : k →+* K} {z : K} (p : T.Fiber ι z) (g g' : A →ₐ[L.R] T) :
    p.val (casimir b g g') = 0 ↔ pullFiber g p ≠ pullFiber g' p := by
  have hz : IsUnit (L.d.eval₂ ι z) := p.property ▸ T.eval_isUnit p.val
  let e := A.fiberEquiv z hz
  rw [← e.injective.ne_iff]
  simp only [casimir, map_sum, map_mul]
  change ∑ j, (e (pullFiber g p)) (b j) * (e (pullFiber g' p)) (A.traceDual b j)
    = 0 ↔ _
  constructor
  · intro h h'
    rw [h', (A.dual b).dot_self] at h
    exact one_ne_zero h
  · exact (A.dual b).dot_zero

end Casimir

variable {I : Type*} {f : I → A →ₐ[L.R] T}

variable [Fintype I]

theorem Splits.of_fiber_split {K : Type} [CommRing K] [IsDomain K]
    {ι : k →+* K} {z : K} {S : Type} {x : S → T.Fiber ι z}
    (hi : Fintype.card I = A.deg)
    (hx : T.IsSplitting x)
    (h : ∀ s, Injective fun i => pullFiber (f i) (x s)) :
    Splits f := by
  intro E _ _ ι' z' p
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  have hz : L.d.eval₂ ι' z' ≠ 0 := p.property ▸ (T.eval_isUnit p.val).ne_zero
  constructor
  · intro i i' he
    by_contra hn
    have ha : Cover.casimir A.basis (f i) (f i') = 0 :=
      hx.idempotent_zero (casimir_idempotent ..) fun s =>
        (point_casimir_zero_iff _ (x s) ..).mpr ((h s).ne hn)
    exact (point_casimir_zero_iff A.basis p (f i) (f i')).mp (by rw [ha, map_zero]) he
  · rw [A.card_fiber hz, hi]

theorem Splits.of_fiber {K : Type} [Field K] [IsAlgClosed K]
    {ι : k →+* K} {z : K}
    (hi : Fintype.card I = A.deg)
    (hz : L.d.eval₂ ι z ≠ 0)
    (h : ∀ p : T.Fiber ι z, Injective fun i => pullFiber (f i) p) :
    Splits f :=
  Splits.of_fiber_split hi (T.isSplitting hz) h

theorem SplitBy.of_fiber (f : I → A →ₐ[L.R] T)
    {K : Type} [Field K] [IsAlgClosed K] {ι : k →+* K} {z : K}
    (hi : Fintype.card I = A.deg)
    (hz : L.d.eval₂ ι z ≠ 0)
    (h : ∀ p : T.Fiber ι z, Injective fun i => pullFiber (f i) p) :
    A.SplitBy T :=
  Splits.splitBy (Splits.of_fiber hi hz h) (Fintype.equivFinOfCardEq hi)

end Cover

end OAI.NumberTheory.Transcendence.Curves
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Paths_SheetBounds
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsAlgClosedClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsAlgClosedCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.Line.cuspAlgebra _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBPR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBQR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.instAwaySCarrierB _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instAlgebraRComplexA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instCommRingA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.expand_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.map_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.rescale_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.WMap_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.kBasis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.ofFactor_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.regHom_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Transfer.constantCoeff_series _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Wpoly_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.chi_zero_index _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_taylor _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_τ _root_.OAI.NumberTheory.Transcendence.Curves.Cover.hasse_zero _root_.OAI.NumberTheory.Transcendence.Curves.Cover.lowerFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiberOf_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.push_lowerFiberOver _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectralAt_neg _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectral_neg _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_ofEq _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.δ_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.τ_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.ω_symm_D _root_.OAI.NumberTheory.Transcendence.Curves.Cover.ω_δ _root_.OAI.NumberTheory.Transcendence.Curves.GM.base_t _root_.OAI.NumberTheory.Transcendence.Curves.GM.d_eq _root_.OAI.NumberTheory.Transcendence.Curves.GM.expPath_val _root_.OAI.NumberTheory.Transcendence.Curves.GM.pt_t _root_.OAI.NumberTheory.Transcendence.Curves.GM.val_empty _root_.OAI.NumberTheory.Transcendence.Curves.GM.val_letter _root_.OAI.NumberTheory.Transcendence.Curves.GM.val_ne_zero _root_.OAI.NumberTheory.Transcendence.Curves.GM.wordEquiv_one _root_.OAI.NumberTheory.Transcendence.Curves.GM.wordEquiv_symm_empty _root_.OAI.NumberTheory.Transcendence.Curves.GM.wordEquiv_symm_letter _root_.OAI.NumberTheory.Transcendence.Curves.GM.wordEquiv_zero _root_.OAI.NumberTheory.Transcendence.Curves.HdR.formIntegral_apply _root_.OAI.NumberTheory.Transcendence.Curves.HdR.integral_classOf _root_.OAI.NumberTheory.Transcendence.Curves.Line.subst_t _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.comparison_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equivLoopChar_apply _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equivLoopChar_symm_gen _root_.OAI.NumberTheory.Transcendence.Curves.Projection.z_restrict _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_W _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_X _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_apply _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_const _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_mul _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_one _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_pow _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_relabel _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Series.eval_expPoly _root_.OAI.NumberTheory.Transcendence.Curves.Series.exp_apply_singleton _root_.OAI.NumberTheory.Transcendence.Curves.Series.exp_zero _root_.OAI.NumberTheory.Transcendence.Curves.Series.inverse_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_cons_cons _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_nil _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_pi_single _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_singleton _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_zero _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_relabel _root_.OAI.NumberTheory.Transcendence.Curves.Series.pos_of_aug_zero _root_.OAI.NumberTheory.Transcendence.Curves.Series.pos_one _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_apply _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_const _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_id _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_relabel _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.Anchor.aug_hol _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.Anchor.hol_ordinary _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.aug_coeff _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.aug_residue _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.aug_scaled _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.gauge_center _root_.OAI.NumberTheory.Transcendence.Curves.aug_holonomy _root_.OAI.NumberTheory.Transcendence.Curves.holMat_cast _root_.OAI.NumberTheory.Transcendence.Curves.holMat_refl _root_.OAI.NumberTheory.Transcendence.Curves.holMat_symm _root_.OAI.NumberTheory.Transcendence.Curves.holonomySeries_app _root_.OAI.NumberTheory.Transcendence.Curves.holonomy_nil _root_.OAI.NumberTheory.Transcendence.Curves.holonomy_refl _root_.OAI.NumberTheory.Transcendence.Curves.pathMatrix_deg _root_.OAI.NumberTheory.Transcendence.Curves.poleEquiv_symm_t _root_.OAI.NumberTheory.Transcendence.Curves.polePt_t _root_.OAI.NumberTheory.Transcendence.Curves.reflectSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.cast _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.single_d _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.slot_apply _root_.OAI.NumberTheory.Transcendence.Curves.trunc_holonomy _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.High.zero _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.aug_Δ _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.map_bracket _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.map_delta _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.scale_X _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.Δ_c _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.Δ_one _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.aug_send _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.axis_replicate _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.axis_twice _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.axis_x _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.circ_zero _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.runU_id _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.runU_x _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.send_X _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.x_letter _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.merged_word
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Arithmetic splitting bounds for finite sheets

The arithmetic action on one fiber suffices to produce a splitting cover.
For frames its order is bounded by a wreath product; for path vectors by
the order of a general linear group.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.FiniteLabels

open ArithmeticBridge Function Series

variable {k : Type} [Field k] {ι : k →+* ℂ} {L : Line k}

section Split

variable (x : Sol ι L.R)

attribute [local instance] OAI.NumberTheory.Transcendence.Curves.FiniteLabels.finiteF
lemma splits (E T : Cover L) (f : F x T → Equiv.Perm (F x E))
    (h : ∀ γ u i, action x E γ (f u i) = f (action x T γ u) i) :
    E.SplitBy T := by
  let := Fintype.ofFinite (F x E)
  choose g hg using fun i =>
    full x T.asFinEt E.asFinEt (fun u => f u i) (fun γ u => h γ u i)
  apply Cover.SplitBy.of_fiber g _ (L.eval_isUnit x).ne_zero
  · intro t
    obtain ⟨u, rfl⟩ := (T.fiberOfSol x).surjective t
    intro i j e
    have : u.comp (g i) = u.comp (g j) := (E.fiberOfSol x).injective e
    rw [hg, hg] at this
    exact (f u).injective this
  · rw [← Nat.card_eq_fintype_card]
    exact E.card_asFinEt_fiber x

lemma regular {G : Type} [Group G] (T : Cover L) (e : F x T ≃ G)
    (h : ∀ γ, ∃ g : G, ∀ u, e (action x T γ u) = g * e u) :
    T.Regular := by
  constructor
  · refine splits x T T (fun u => e.trans ((Equiv.mulLeft (e u)).trans e.symm)) ?_
    intro γ u i
    obtain ⟨g, hg⟩ := h γ
    apply e.injective
    simp [hg]
  · have : Nonempty (F x T) := ⟨e.symm 1⟩
    exact (T.card_asFinEt_fiber x).symm.trans_ne (Nat.card_pos (α:=F x T)).ne'

lemma closure_exists (E : Cover L) :
    ∃ T : Cover L, T.Regular ∧ E.SplitBy T ∧ T.deg = Nat.card (action x E).range := by
  let G := (action x E).range
  let π := (action x E).rangeRestrict
  have lc : IsLocallyConstant π := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro γ
    filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp
      (lc_perm x E.asFinEt) γ] with δ h
    exact Subtype.ext h
  let r := MulAction.toPermHom G G
  obtain ⟨B, e, h⟩ := realize x (r.comp π) (lc.comp r)
  let T := coverOf B
  change F x T ≃ G at e
  change ∀ γ u, e (action x T γ u) = π γ * e u at h
  refine ⟨T, regular x T e (fun γ => ⟨_, h γ⟩), splits x E T (fun u => (e u).val) ?_,
    (T.card_asFinEt_fiber x).symm.trans (Nat.card_congr e)⟩
  intro γ u i
  rw [h]
  rfl

end Split

attribute [local instance] finiteF

section Wreath

variable (x : Sol ι L.R)

/-- A compatible right action transitive on each block yields the
wreath-product bound. -/
lemma wreath {G : Type} [Group G] [Finite G]
    (A E : Cover L) (π : A →ₐ[L.R] E) (tag : E.Pt ι → G)
    (bij : Bijective fun u => (Cover.pull π u, tag u))
    (act : ∀ g, ∃ φ : E →ₐ[L.R] E, ∀ u : E.Pt ι,
      Cover.pull π (Cover.pull φ u) = Cover.pull π u ∧ tag (Cover.pull φ u) = tag u * g) :
    Nat.card (action x E).range ≤ A.deg.factorial * Nat.card G ^ A.deg := by
  let p : F x E → F x A := fun u => u.comp π
  let t : F x E → G := fun u => tag (E.asFinEt.point u)
  have pt (T : Cover L) : Injective (T.asFinEt.point (x:=x)) := by
    intro u v e
    exact (T.asFinEt.fiberEquiv x).symm.injective (Subtype.ext e)
  have ext (u v : F x E) (h : p u = p v) (k : t u = t v) : u = v := by
    have eq : E.asFinEt.point u = E.asFinEt.point v :=
      bij.1 (Prod.ext (congrArg A.asFinEt.point h) k)
    exact pt _ eq
  have h₀ (i : F x A) : ∃ u, p u = i ∧ t u = 1 := by
    obtain ⟨w, hw⟩ := bij.2 (A.asFinEt.point i, 1)
    have e : Cover.pull π w = A.asFinEt.point i := congrArg Prod.fst hw
    refine ⟨⟨w.toRingHom, fun b => ?_⟩, pt _ e, congrArg Prod.snd hw⟩
    rw [← π.commutes]
    exact (DFunLike.congr_fun e _).trans (i.commutes b)
  choose u₀ pu tu using h₀
  choose γ hy using fun g : (action x E).range => g.property
  let r g := (action x A (γ g), fun i => t (g.val (u₀ i)))
  have inj : Injective r := by
    intro g h e
    have rr (i) : g.val (u₀ i) = h.val (u₀ i) := by
      refine ext _ _ ?_ (congrFun (congrArg Prod.snd e) i)
      rw [← hy, ← hy]
      change ((et x).act E.asFinEt _ _).comp π = ((et x).act E.asFinEt _ _).comp π
      rw [← (et x).natural (D:=A.asFinEt), ← (et x).natural (D:=A.asFinEt)]
      exact DFunLike.congr_fun (congrArg Prod.fst e) _
    apply Subtype.ext
    refine Equiv.ext fun v => ?_
    obtain ⟨φ, hφ⟩ := act (t v)
    let w := u₀ (p v)
    have hw : w.comp φ = v := by
      have f := hφ (E.asFinEt.point w)
      have wt : t w = 1 := tu _
      exact ext _ _ ((pt A (a₁:=p (w.comp φ)) (a₂:=p w) f.1).trans (pu _))
        (f.2.trans (show t w * t v = t v by rw [wt, one_mul]))
    rw [← hw, ← hy, ← hy]
    change (et x).act E.asFinEt _ _ = (et x).act E.asFinEt _ _
    rw [(et x).natural (B:=E.asFinEt), (et x).natural (B:=E.asFinEt)]
    change (action x E _ w).comp φ = (action x E _ w).comp φ
    rw [hy, hy, rr]
  have perm : Nat.card (Equiv.Perm (F x A)) = (Nat.card (F x A)).factorial := by
    classical
    let := Fintype.ofFinite (F x A)
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Nat.card_eq_fintype_card]
  simpa [perm, Nat.card_prod, Nat.card_fun, A.card_asFinEt_fiber x] using
    Nat.card_le_card_of_injective r inj

end Wreath

variable {α : Type} [Finite α] [DecidableEq α] {n m : ℕ} [NeZero m]

lemma card_mat : Nat.card (GroupMat α n m) ≤ m ^ (Nat.card (Word α n) ^ 2) := by
  have h := Nat.card_le_card_of_injective (Units.val : GroupMat α n m → _)
    (fun _ _ => Units.ext)
  change _ ≤ Nat.card (Word α n → Word α n → ZMod m) at h
  simpa [Nat.card_fun, ← pow_mul, pow_two] using h

variable [NumberField k] [CurveComponents]

namespace FrameTag

variable {A : Type} [CommRing A] [Algebra k A] [SmoothCurve k A]
    [ConnectedSpace (PrimeSpectrum A)] {a : Sol (RingHom.id k) A}
    {B : FinEt k A}

lemma shift (s : FrameTag a α n m B) (b : PathBasis (Sol ι A) α)
    (g : GroupMat α n m) :
    ∃ φ : B →ₐ[A] B, ∀ y u, s.label b y (u.comp φ) = s.label b y u * g := by
  let x := a.extend ι
  let l := s.label b x
  let f := fun u => l.symm (l u * g)
  have hf u : s.label b x (f u) = l u * g := l.apply_symm_apply _
  obtain ⟨φ, hφ⟩ := full x B B f (by
    intro γ u
    obtain ⟨p, hp⟩ := exists_match a γ
    rw [← hp B]
    change (loop p).act B (f u) = f ((loop p).act B u)
    apply (s.label b x).injective
    rw [s.rule, hf, hf]
    unfold l
    rw [s.rule, mul_assoc])
  refine ⟨φ, fun y u => ?_⟩
  let p : ProPath x y := .of (b.refPath _ _)
  let q : Arrow x y := ⟨1, x, .one x, p⟩
  obtain ⟨u, rfl⟩ := (B.tr p).surjective u
  rw [← FinEt.tr_comp]
  change s.label b y (q.act B (u.comp φ)) = s.label b y (q.act B u) * g
  rw [s.rule, s.rule, hφ, hf, ← mul_assoc]

end FrameTag

omit [Finite α] [DecidableEq α] [NumberField k] [CurveComponents] in
private lemma connected_spectrum (A : Cover L) (b : PathBasis (A.Pt ι) α)
    (x : A.Pt ι) : ConnectedSpace (PrimeSpectrum A) := by
  refine { toNonempty := PrimeSpectrum.nonempty_iff_nontrivial.mpr
             x.toRingHom.domain_nontrivial
           toPreconnectedSpace := preconnectedSpace_iff_clopen.mpr (fun S hS => ?_) }
  obtain ⟨e, he, rfl⟩ := PrimeSpectrum.isClopen_iff.mp hS
  rcases IsIdempotentElem.iff_eq_zero_or_one.mp (he.map x) with h|h
  · have : e = 0 := A.pt_ext ι fun y => by rw [idempotent_eq_of_joined (b.joined y x) e he, h, map_zero]
    simp [this]
  · have : e = 1 := A.pt_ext ι fun y => by rw [idempotent_eq_of_joined (b.joined y x) e he, h, map_one]
    simp [this]

variable [ProGalois]

lemma frameSheet (A : Cover L) (b : PathBasis (A.Pt ι) α)
    (a : Sol (RingHom.id k) A) :
    Nonempty (A.FrameSheet a α n m) := by
  have := connected_spectrum A b (a.extend ι)
  obtain ⟨B, ⟨s⟩⟩ := exists_frameTag a n m b
  let := Algebra.compHom B (algebraMap L.R A)
  let : IsScalarTower L.R A B := .of_algebraMap_eq fun _ => rfl
  let : IsScalarTower k L.R B := .of_algebraMap_eq fun x =>
    (IsScalarTower.algebraMap_apply k A B x).trans (by
      rw [IsScalarTower.algebraMap_apply k L.R A x]; rfl)
  let D : FinEt k L.R := {
    carrier := B
    etale := .comp _ A _
    finite := .trans A _
  }
  let E := coverOf D
  let π : A →ₐ[L.R] E := IsScalarTower.toAlgHom L.R A B
  refine ⟨{
    E := E
    proj := π
    tag c := s.tag c
    bijective c := s.bijective c
    tag_tr c := fun p => s.tag_tr c p
    tag_conj c d := fun h => s.tag_conj c d h
    split := ?_
  }⟩
  let x := A.res (a.extend ι)
  obtain ⟨T, r, h, d⟩ := closure_exists x E
  refine ⟨T, r, h, d.trans_le ((wreath x A E π (s.tag b) (s.bijective b) ?_).trans ?_)⟩
  · intro g
    obtain ⟨φ, hφ⟩ := s.shift b g
    refine ⟨(φ.restrictScalars L.R : B →ₐ[L.R] B), fun u => ?_⟩
    let u : Sol ι B := u
    let v := u.comp (φ.restrictScalars k)
    have e : B.proj ι v = B.proj ι u := Sol.ext fun a => congrArg _ (φ.commutes a)
    refine ⟨e, ?_⟩
    have aux (y) (hy : B.proj ι v = y) :
        s.tag b v = s.label b y (B.fiberEquiv _ ⟨v, hy⟩) := by
      subst y
      rfl
    exact (aux _ e).trans (hφ _ (B.fiberEquiv _ ⟨u, rfl⟩))
  · rw [pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left card_mat _)

end OAI.NumberTheory.Transcendence.Curves.FiniteLabels

namespace OAI.NumberTheory.Transcendence.Curves

theorem Cover.FrameSheets.assemblyStep [CurveComponents] [ProGalois] :
    Cover.FrameSheets where
  nonempty b a _ _ := FiniteLabels.frameSheet _ b a

end OAI.NumberTheory.Transcendence.Curves
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Proofs_CurvePeriodFoundations
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Curve Period Foundations -/

section

theorem OAI.NumberTheory.Transcendence.Curves.Cover.Clopen.assembled :
    OAI.NumberTheory.Transcendence.Curves.Cover.Clopen :=
  @OAI.NumberTheory.Transcendence.Curves.Cover.Clopen.assemblyStep

theorem OAI.NumberTheory.Transcendence.Curves.CurveComponents.assembled :
    OAI.NumberTheory.Transcendence.Curves.CurveComponents :=
  @OAI.NumberTheory.Transcendence.Curves.CurveComponents.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.Cover.Clopen.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.CurveTopo.assembled_s841)

theorem OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheets.assembled_s841_oai :
    OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheets :=
  @OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheets.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.CurveComponents.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.ProGalois.assembled_s841)
end
end

theorem solution : type_of% @OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheets.assembled_s841_oai := @OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheets.assembled_s841_oai
