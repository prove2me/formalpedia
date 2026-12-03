-- Prove2me | solution 1 for OAI.LinearAlgebra.SpectralBooks.rank_and_exponent_of_nonTreeWireMetric_q683
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T21:12:16.128738+00:00
-- url     : https://prove2.me/submissions/aa43b03b-a91b-4a5d-91c3-f193dfd27663

import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.AffineMonoid.Basic
import Mathlib.Algebra.Algebra.IsSimpleRing
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Algebra.EuclideanDomain.Basic
import Mathlib.Algebra.EuclideanDomain.Field
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Action.Pretransitive
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Module.PositiveLinearMap
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.Pow
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Cone.Dual
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.PartitionOfUnity
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.Convex.Strong
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.OfNorm
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.Normed.Affine.Convex
import Mathlib.Analysis.Normed.Affine.Isometry
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Seminorm
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Subadditive
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.CategoryTheory.Countable
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.FinEnum
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Lattice.Lemmas
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Piecewise
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Preimage
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.Pointwise
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Lattice
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.Star
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.InsertIdx
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Cast.Order.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Rat.Star
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sym.Card
import Mathlib.Dynamics.FixedPoints.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.PrimeField
import Mathlib.Geometry.Convex.Cone.Pointed
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.EckmannHilton
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.GroupAction.Ring
import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.GroupTheory.Perm.Support
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.LinearAlgebra.AffineSpace.Slope
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Logic.Equiv.Sum
import Mathlib.MeasureTheory.Category.MeasCat
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Order.CompletePartialOrder
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Fin.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Probability.CDF
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Independence.BoundedContinuousFunction
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.StrongLaw
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.Hermite.Gaussian
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Linarith.Lemmas
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Ring.Basic
import Mathlib.Tactic.SplitIfs
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.SeparationQuotient.Basic
import Mathlib.Topology.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.ContinuousMap.BoundedCompactlySupported
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.Ordered
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.GDelta.MetrizableSpace
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.Homotopy.Equiv
import Mathlib.Topology.Homotopy.HSpaces
import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Homotopy.LocallyContractible
import Mathlib.Topology.Homotopy.Path
import Mathlib.Topology.Homotopy.Product
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Topology.Subpath
import Mathlib.Topology.UniformSpace.Uniformizable
import Mathlib.Topology.UnitInterval
import Definitions.hex_3b.hex_58.Def_OAIQ556S000
import Definitions.hex_54.hex_13.Def_OAIQ683EF002
import Theorems.hex_1a.hex_59.Thm_OAI_LinearAlgebra_SpectralBooks_SpectralPlacementPrices_catZero_q683
import Theorems.hex_c0.hex_90.Thm_OAI_LinearAlgebra_SpectralBooks_exists_book_prices_of_doubled_cubes_q683
import Theorems.hex_74.hex_48.Thm_OAI_LinearAlgebra_SpectralBooks_exists_jointly_convex_spectral_plane_q683

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
namespace OAI

section OAICompat434

theorem _root_.ProbabilityTheory.charFun_map_eq_charFun_map_inner_one {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : MeasureTheory.Measure Ω} {Y : Ω → E} (hY : AEMeasurable Y μ) (t : E) :
    MeasureTheory.charFun (μ.map Y) t = MeasureTheory.charFun (μ.map fun ω => inner ℝ (Y ω) t) 1 := by
  have h2 : AEMeasurable (fun ω => inner ℝ (Y ω) t) μ := by fun_prop
  rw [MeasureTheory.charFun_apply, MeasureTheory.charFun_apply_real,
    MeasureTheory.integral_map hY (by fun_prop), MeasureTheory.integral_map h2 (by fun_prop)]
  simp
end OAICompat434

end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
section
noncomputable section
open scoped Topology ContinuousMap
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
open scoped BigOperators ENNReal

noncomputable section

noncomputable section
open Filter Topology
namespace HyperbolicObstruction
namespace MetricLimit
universe u
variable (U : Ultrafilter ℕ) (X : ℕ → Type u) [∀ n, MetricSpace (X n)] (o : ∀ n, X n)

variable {U X o}

variable (h : ∀ n, CATZero (X n))

include h

lemma point_segment (x y : Bounded U X o) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    point (segment h x y t) = CATZero.segment (catZero h) (point x) (point y) t := by
  apply CATZero.eq_segment_of_dist (catZero h) ht
  · have he := segment_dist h x y (s := 0) (by norm_num) ht
    rw [segment_zero, zero_sub, abs_neg, abs_of_nonneg ht.1] at he
    exact he
  · have he := segment_dist h x y ht (t := 1) (by norm_num)
    rw [segment_one, abs_of_nonpos (sub_nonpos.mpr ht.2)] at he
    simpa only [neg_sub] using he

end MetricLimit
end HyperbolicObstruction

end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end

end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.FinitePolyhedron.Voltage.deckAction _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

open scoped BigOperators

namespace MatrixMultiplication.Foundation

namespace Tensor

section Algebra

variable {K X Y Z X' Y' Z' : Type*} [CommSemiring K]

theorem rankOne_rankAtMost (a : X → K) (b : Y → K) (c : Z → K) :
    RankAtMost (rankOne a b c) 1 := by
  refine ⟨fun _ => a, fun _ => b, fun _ => c, ?_⟩
  funext x y z
  simp

theorem RankAtMost.scale {T : Tensor K X Y Z} {r : ℕ}
    (h : RankAtMost T r) (u : K) :
    RankAtMost (fun x y z => u * T x y z) r := by
  rcases h with ⟨a, b, c, rfl⟩
  refine ⟨fun i x => u * a i x, b, c, ?_⟩
  funext x y z
  simp [rankOne, Finset.mul_sum, mul_assoc]

theorem RankAtMost.product {U V W : Type*}
    {T : Tensor K X Y Z} {S : Tensor K U V W} {r s : ℕ}
    (hT : RankAtMost T r) (hS : RankAtMost S s) :
    RankAtMost (Tensor.product T S) (r * s) := by
  rcases hT with ⟨a, b, c, rfl⟩
  rcases hS with ⟨d, e, f, rfl⟩
  let aa : (Fin r × Fin s) → (X × U) → K := fun i x => a i.1 x.1 * d i.2 x.2
  let bb : (Fin r × Fin s) → (Y × V) → K := fun i y => b i.1 y.1 * e i.2 y.2
  let cc : (Fin r × Fin s) → (Z × W) → K := fun i z => c i.1 z.1 * f i.2 z.2
  have heq : Tensor.product
      (fun x y z => ∑ i, rankOne (a i) (b i) (c i) x y z)
      (fun u v w => ∑ j, rankOne (d j) (e j) (f j) u v w) =
      fun x y z => ∑ i, rankOne (aa i) (bb i) (cc i) x y z := by
    funext x y z
    simp only [Tensor.product, Fintype.sum_prod_type, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    dsimp [rankOne, aa, bb, cc]
    ring
  rw [heq]
  simpa only [Fintype.card_prod, Fintype.card_fin] using rankAtMost_sum_rankOne aa bb cc

theorem RankAtMost.power {T : Tensor K X Y Z} {r : ℕ}
    (h : RankAtMost T r) (n : ℕ) : RankAtMost (Tensor.power T n) (r ^ n) := by
  rcases h with ⟨a, b, c, rfl⟩
  let aa : (Fin n → Fin r) → (Fin n → X) → K := fun f x => ∏ i, a (f i) (x i)
  let bb : (Fin n → Fin r) → (Fin n → Y) → K := fun f y => ∏ i, b (f i) (y i)
  let cc : (Fin n → Fin r) → (Fin n → Z) → K := fun f z => ∏ i, c (f i) (z i)
  have heq : Tensor.power (fun x y z => ∑ j, rankOne (a j) (b j) (c j) x y z) n =
      fun x y z => ∑ f, rankOne (aa f) (bb f) (cc f) x y z := by
    funext x y z
    simp only [Tensor.power, Fintype.prod_sum]
    apply Finset.sum_congr rfl
    intro f hf
    simp only [rankOne, aa, bb, cc, Finset.prod_mul_distrib]
  rw [heq]
  simpa only [Fintype.card_pi_const, Fintype.card_fin] using rankAtMost_sum_rankOne aa bb cc

end Algebra

section Pullback
variable {K X Y Z X' Y' Z' : Type*} [CommSemiring K]

theorem pullback_eq_restrict [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    (fx : X' → X) (fy : Y' → Y) (fz : Z' → Z) (T : Tensor K X Y Z) :
    pullback fx fy fz T = restrict
      (fun x' x => if x = fx x' then 1 else 0)
      (fun y' y => if y = fy y' then 1 else 0)
      (fun z' z => if z = fz z' then 1 else 0) T := by
  classical
  funext x y z
  simp [pullback, restrict, ite_mul, mul_ite]

theorem RankAtMost.pullback {T : Tensor K X Y Z} {r : ℕ}
    (h : RankAtMost T r) (fx : X' → X) (fy : Y' → Y) (fz : Z' → Z) :
    RankAtMost (pullback fx fy fz T) r := by
  rcases h with ⟨a, b, c, rfl⟩
  exact ⟨fun i x => a i (fx x), fun i y => b i (fy y),
    fun i z => c i (fz z), rfl⟩

end Pullback

end Tensor
end MatrixMultiplication.Foundation

end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.RationalMatrixAlgorithm.cost_ofDivisionFree _root_.OAI.LinearAlgebra.SpectralBooks.RationalProgram.cost_ofDivisionFree _root_.OAI.MatrixMultiplication.Arithmetic.MatrixAlgorithm.pad_cost_eq _root_.OAI.MatrixMultiplication.Arithmetic.Program.cost_mapInput _root_.OAI.MatrixMultiplication.Arithmetic.Program.cost_mapSource _root_.OAI.MatrixMultiplication.Arithmetic.RecursiveBlock.Family.cost_ofMatrix
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section

open scoped BigOperators

namespace MatrixMultiplication.Arithmetic

variable {F : Type*} [Field F]

namespace Expression

variable {Input : Type*}

theorem sumFin_cost {n : ℕ} (f : Fin n → Expression F Input) :
    (sumFin f).cost = (∑ i, (f i).cost) + n := by
  induction n with
  | zero => simp [sumFin, cost]
  | succ n ih =>
    simp only [sumFin, cost, ih, Fin.sum_univ_succ]
    omega

end Expression

@[simp] theorem naiveEntry_cost {a b c : ℕ} (i : Fin a) (k : Fin c) :
    (naiveEntry (F := F) (b := b) i k).cost = 2 * b := by
  simp [naiveEntry, Expression.sumFin_cost, Expression.cost, two_mul]

@[simp] theorem naiveAlgorithm_cost (a b c : ℕ) :
    (naiveAlgorithm (F := F) a b c).cost = 2 * a * b * c := by
  let p := Expression.compileFamily (fun ik : Fin a × Fin c => naiveEntry (F := F) (b := b) ik.1 ik.2)
  change p.program.cost = _
  rw [p.cost_eq]
  simp only [naiveEntry_cost, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
  ring

end MatrixMultiplication.Arithmetic

end

end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

open scoped BigOperators

namespace MatrixMultiplication.Foundation
namespace Tensor

variable {K A B C D E F : Type*} [CommSemiring K]

theorem contract_matrixCoefficients [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (left : A × B → K) (right : B × C → K) (i : A) (k : C) :
    contract (matrixCoefficients A B C) left right (k, i) =
      ∑ j, left (i, j) * right (j, k) := by
  simp [contract, matrixCoefficients, Fintype.sum_prod_type, ite_and, ite_mul]

theorem matrixCoefficients_cyclic [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (x : B × C) (y : C × A) (z : A × B) :
    matrixCoefficients (K := K) A B C z x y = matrixCoefficients B C A x y z := by
  have h : (z.2 = x.1 ∧ x.2 = y.1 ∧ y.2 = z.1) ↔
      (x.2 = y.1 ∧ y.2 = z.1 ∧ z.2 = x.1) :=
    ⟨fun h => ⟨h.2.1, h.2.2, h.1⟩, fun h => ⟨h.2.2, h.1, h.2.1⟩⟩
  simp only [matrixCoefficients, h]

theorem matrixCoefficients_power [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (n : ℕ) (x : (Fin n → A) × (Fin n → B))
    (y : (Fin n → B) × (Fin n → C)) (z : (Fin n → C) × (Fin n → A)) :
    Tensor.power (matrixCoefficients (K := K) A B C) n
      (fun i => (x.1 i, x.2 i)) (fun i => (y.1 i, y.2 i)) (fun i => (z.1 i, z.2 i)) =
      matrixCoefficients (Fin n → A) (Fin n → B) (Fin n → C) x y z := by
  simp only [Tensor.power, matrixCoefficients, Fintype.prod_boole, forall_and, ← funext_iff]

theorem matrixCoefficients_cyclic_rank [DecidableEq A] [DecidableEq B] [DecidableEq C]
    {r : ℕ} (h : RankAtMost (matrixCoefficients (K := K) A B C) r) :
    RankAtMost (matrixCoefficients (K := K) B C A) r := by
  rcases h with ⟨a, b, c, heq⟩
  refine ⟨b, c, a, ?_⟩
  funext x y z
  rw [← matrixCoefficients_cyclic (K := K) x y z]
  rw [congrFun (congrFun (congrFun heq z) x) y]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [rankOne]
  ring

end Tensor
end MatrixMultiplication.Foundation

end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.RationalProgram.cost_ofDivisionFree _root_.OAI.MatrixMultiplication.Arithmetic.naiveEntry_cost
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section

open scoped BigOperators

namespace MatrixMultiplication.Arithmetic.RecursiveBlock

open MatrixMultiplication.Foundation

variable {F : Type*} [Field F]

namespace LinearExpression

variable {Input : Type*}

theorem cost_sumFin (n : ℕ) (f : Fin n → Expression F Input) :
    (sumFin n f).cost = (∑ i, (f i).cost) + n := by
  induction n with
  | zero => simp [sumFin, Expression.cost]
  | succ n ih =>
    simp only [sumFin, Expression.cost, ih, Fin.sum_univ_succ]
    omega

theorem cost_linear {Term : Type*} [Fintype Term]
    (a : Term → F) (wire : Term → Input) :
    (linear a wire).cost = 2 * Fintype.card Term := by
  simp [linear, cost_sumFin, Expression.cost, two_mul]

end LinearExpression

namespace Family

variable {Input Mid Output : Type*}

theorem cost_expressions [Fintype Output] (e : Output → Expression F Input) :
    (expressions e).cost = ∑ o, (e o).cost :=
  (Expression.compileFamily e).cost_eq

omit [Field F] in
theorem cost_mapInputs {NewInput : Type*} (f : Input → NewInput)
    (p : Family F Input Output) : (p.mapInputs f).cost = p.cost := by
  exact Program.cost_mapInput f p.program

omit [Field F] in
theorem cost_parallel (r : ℕ) (p : Fin r → Family F Input Output) :
    (parallel r p).cost = ∑ i, (p i).cost := by
  induction r with
  | zero => simp [parallel, cost, Program.cost]
  | succ r ih =>
    change ((p 0).program.append (parallel r (fun i => p i.succ)).program).cost = _
    rw [Program.cost_append]
    change (p 0).cost + (parallel r (fun i => p i.succ)).cost = _
    rw [ih, Fin.sum_univ_succ]

omit [Field F] in
theorem cost_copies (r : ℕ) (p : Family F Input Output) :
    (copies r p).cost = r * p.cost := by
  simp [copies, cost_parallel, cost_mapInputs]

end Family

section BlockIdentities

variable {n₁ n₂ n₃ r m₁ m₂ m₃ : ℕ}

theorem rank_bilinear_identity
    (a : Fin r → Fin n₁ × Fin n₂ → F)
    (b : Fin r → Fin n₂ × Fin n₃ → F)
    (c : Fin r → Fin n₃ × Fin n₁ → F)
    (h : Tensor.matrixCoefficients (K := F) (Fin n₁) (Fin n₂) (Fin n₃) =
      fun x y z => ∑ q, Tensor.rankOne (a q) (b q) (c q) x y z)
    (left : Fin n₁ × Fin n₂ → F) (right : Fin n₂ × Fin n₃ → F)
    (i : Fin n₁) (k : Fin n₃) :
    (∑ q, c q (k, i) * (∑ x, a q x * left x) * (∑ y, b q y * right y)) =
      ∑ j, left (i, j) * right (j, k) := by
  rw [← Tensor.contract_matrixCoefficients left right i k]
  rw [h]
  simp only [Tensor.contract, Tensor.rankOne, Finset.sum_mul, Finset.mul_sum]
  calc
    (∑ q, ∑ y, ∑ x, c q (k, i) * (a q x * left x) * (b q y * right y)) =
        ∑ q, ∑ x, ∑ y, c q (k, i) * (a q x * left x) * (b q y * right y) := by
      apply Finset.sum_congr rfl
      intro q hq
      exact Finset.sum_comm
    _ = ∑ x, ∑ q, ∑ y, c q (k, i) * (a q x * left x) * (b q y * right y) :=
      Finset.sum_comm
    _ = ∑ x, ∑ y, ∑ q, a q x * b q y * c q (k, i) * left x * right y := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y hy
      apply Finset.sum_congr rfl
      intro q hq
      ring

theorem block_identity
    (a : Fin r → Fin n₁ × Fin n₂ → F)
    (b : Fin r → Fin n₂ × Fin n₃ → F)
    (c : Fin r → Fin n₃ × Fin n₁ → F)
    (h : Tensor.matrixCoefficients (K := F) (Fin n₁) (Fin n₂) (Fin n₃) =
      fun x y z => ∑ q, Tensor.rankOne (a q) (b q) (c q) x y z)
    (A : Matrix (Fin (n₁ * m₁)) (Fin (n₂ * m₂)) F)
    (B : Matrix (Fin (n₂ * m₂)) (Fin (n₃ * m₃)) F)
    (i : Fin n₁) (k : Fin n₃) (s : Fin m₁) (u : Fin m₃) :
    (∑ q, c q (k, i) * ((leftBlock a A q) * (rightBlock b B q)) s u) =
      (A * B) (join i s) (join k u) := by
  simp only [Matrix.mul_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hlocal (t : Fin m₂) := rank_bilinear_identity a b c h
    (fun x => A (join x.1 s) (join x.2 t))
    (fun y => B (join y.1 t) (join y.2 u)) i k
  simp only [leftBlock, rightBlock]
  simp_rw [← mul_assoc, hlocal]
  rw [Finset.sum_comm]
  exact (Fintype.sum_prod_type _).symm.trans
    (finProdFinEquiv.sum_comp (fun j => A (join i s) j * B j (join k u)))

end BlockIdentities

section BlockPrograms

variable {n₁ n₂ n₃ r m₁ m₂ m₃ : ℕ}

theorem inputFamily_cost (a : Fin r → Fin n₁ × Fin n₂ → F)
    (b : Fin r → Fin n₂ × Fin n₃ → F) :
    (inputFamily (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) a b).cost =
      2 * r * (n₁ * n₂ * m₁ * m₂ + n₂ * n₃ * m₂ * m₃) := by
  rw [inputFamily, Family.cost_expressions]
  simp only [Fintype.sum_prod_type, Fintype.sum_sum_type,
    inputExpressions, LinearExpression.cost_linear, Fintype.card_prod,
    Fintype.card_fin, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  ring

theorem recursiveProducts_cost (a : Fin r → Fin n₁ × Fin n₂ → F)
    (b : Fin r → Fin n₂ × Fin n₃ → F) (p : MatrixAlgorithm F m₁ m₂ m₃) :
    (recursiveProducts a b p).cost =
      2 * r * (n₁ * n₂ * m₁ * m₂ + n₂ * n₃ * m₂ * m₃) + r * p.cost := by
  rw [recursiveProducts, Family.cost_compose, inputFamily_cost,
    Family.cost_copies, Family.cost_ofMatrix]

theorem outputFamily_cost (c : Fin r → Fin n₃ × Fin n₁ → F) :
    (outputFamily (m₁ := m₁) (m₃ := m₃) c).cost = 2 * r * n₁ * n₃ * m₁ * m₃ := by
  simp only [outputFamily, Family.cost_expressions, outputExpressions,
    LinearExpression.cost_linear, Fintype.card_fin, Finset.sum_const,
    Finset.card_univ, Fintype.card_prod, smul_eq_mul]
  ring

theorem algorithm_cost (a : Fin r → Fin n₁ × Fin n₂ → F)
    (b : Fin r → Fin n₂ × Fin n₃ → F) (c : Fin r → Fin n₃ × Fin n₁ → F)
    (p : MatrixAlgorithm F m₁ m₂ m₃) :
    (algorithm a b c p).cost = r * p.cost +
      2 * r * (n₁ * n₂ * m₁ * m₂ + n₂ * n₃ * m₂ * m₃ + n₁ * n₃ * m₁ * m₃) := by
  change ((recursiveProducts a b p).compose (outputFamily c)).cost = _
  rw [Family.cost_compose, recursiveProducts_cost, outputFamily_cost]
  ring

end BlockPrograms

end MatrixMultiplication.Arithmetic.RecursiveBlock

end

end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.FinitePolyhedron.Voltage.deckAction _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MatrixMultiplication.AuxiliarySeparation

variable {I E : Type*} [AddCommGroup E] [Module ℝ E]

private theorem exists_positive_relation (A : I → E) (s : Finset I)
    (h : ¬ LinearIndependent ℝ (fun i : s ↦ A i)) :
    ∃ g : I → ℝ, (∑ i ∈ s, g i • A i) = 0 ∧ ∃ i ∈ s, 0 < g i := by
  classical
  obtain ⟨g, hg, i, hi, hgi⟩ :=
    (not_linearIndepOn_finset_iff (R := ℝ) (v := A)).mp h
  rcases lt_or_gt_of_ne hgi with hneg | hpos
  · refine ⟨fun j ↦ -g j, ?_, i, hi, neg_pos.mpr hneg⟩
    simp_rw [neg_smul, Finset.sum_neg_distrib, hg, neg_zero]
  · exact ⟨g, hg, i, hi, hpos⟩

private theorem exists_nonneg_representation_erase [DecidableEq I] (A : I → E) (s : Finset I)
    (w : I → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (h : ¬ LinearIndependent ℝ (fun i : s ↦ A i)) :
    ∃ i ∈ s, ∃ v : I → ℝ, (∀ j ∈ s.erase i, 0 ≤ v j) ∧
      (∑ j ∈ s.erase i, v j • A j) = ∑ j ∈ s, w j • A j := by
  classical
  obtain ⟨g, hg, i, hi, hgi⟩ := exists_positive_relation A s h
  let p := s.filter fun i ↦ 0 < g i
  obtain ⟨i₀, hi₀, hmin⟩ :
      ∃ i₀ ∈ p, ∀ j ∈ p, w i₀ / g i₀ ≤ w j / g j := by
    apply p.exists_min_image
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, hgi⟩⟩
  have hi₀s : i₀ ∈ s := (Finset.mem_filter.mp hi₀).1
  have hgi₀ : 0 < g i₀ := (Finset.mem_filter.mp hi₀).2
  let v : I → ℝ := fun j ↦ w j - w i₀ / g i₀ * g j
  have hvi₀ : v i₀ = 0 := by simp [v, ne_of_gt hgi₀]
  refine ⟨i₀, hi₀s, v, ?_, ?_⟩
  · intro j hj
    have hjs : j ∈ s := Finset.mem_of_mem_erase hj
    dsimp [v]
    apply sub_nonneg.mpr
    by_cases hjp : j ∈ p
    · have hgj : 0 < g j := (Finset.mem_filter.mp hjp).2
      exact (le_div_iff₀ hgj).mp (hmin j hjp)
    · have hgj : g j ≤ 0 := by
        simpa only [p, Finset.mem_filter, hjs, true_and, not_lt] using hjp
      exact (mul_nonpos_of_nonneg_of_nonpos
        (div_nonneg (hw i₀ hi₀s) hgi₀.le) hgj).trans (hw j hjs)
  · calc
      (∑ j ∈ s.erase i₀, v j • A j) = ∑ j ∈ s, v j • A j := by
        apply Finset.sum_erase
        rw [hvi₀, zero_smul]
      _ = ∑ j ∈ s, w j • A j := by
        simp only [v, sub_smul, mul_smul, Finset.sum_sub_distrib,
          ← Finset.smul_sum, hg, smul_zero, sub_zero]

theorem exists_nonneg_representation_linearIndependent (A : I → E) (s : Finset I)
    (w : I → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) :
    ∃ t : Finset I, t ⊆ s ∧ LinearIndependent ℝ (fun i : t ↦ A i) ∧
      ∃ v : I → ℝ, (∀ i ∈ t, 0 ≤ v i) ∧
        (∑ i ∈ t, v i • A i) = ∑ i ∈ s, w i • A i := by
  classical
  induction s using Finset.strongInductionOn generalizing w with
  | _ s ih =>
    by_cases hs : LinearIndependent ℝ (fun i : s ↦ A i)
    · exact ⟨s, Finset.Subset.refl _, hs, w, hw, rfl⟩
    · obtain ⟨i, hi, v, hv, heq⟩ := exists_nonneg_representation_erase A s w hw hs
      obtain ⟨t, hts, ht, z, hz, hzeq⟩ := ih (s.erase i) (Finset.erase_ssubset hi) v hv
      exact ⟨t, hts.trans (Finset.erase_subset _ _), ht, z, hz, hzeq.trans heq⟩

theorem exists_linearIndependent_subcone [Fintype I] (A : I → E) {x : E}
    (hx : x ∈ PointedCone.hull ℝ (Set.range A)) :
    ∃ s : Finset I, LinearIndependent ℝ (fun i : s ↦ A i) ∧
      x ∈ PointedCone.hull ℝ (Set.range (fun i : s ↦ A i)) := by
  classical
  obtain ⟨w, hw⟩ := (Submodule.mem_span_range_iff_exists_fun {c : ℝ // 0 ≤ c}).mp hx
  obtain ⟨s, _, hs, v, hv, heq⟩ :=
    exists_nonneg_representation_linearIndependent A Finset.univ
      (fun i ↦ (w i : ℝ)) (fun i _ ↦ (w i).property)
  refine ⟨s, hs, ?_⟩
  have hsum : (∑ i ∈ s, v i • A i) = x := by
    exact heq.trans (by simpa only [← Nonneg.coe_smul] using hw)
  rw [← hsum]
  apply Submodule.sum_mem
  intro i hi
  exact PointedCone.smul_mem _ (hv i hi)
    (PointedCone.subset_hull ⟨⟨i, hi⟩, rfl⟩)

end MatrixMultiplication.AuxiliarySeparation

end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.FinitePolyhedron.Voltage.deckAction _root_.OAI.HyperbolicObstruction.FinitePolyhedron.Voltage.totalSpace_t2 _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

open Topology

namespace MatrixMultiplication.AuxiliarySeparation

theorem mem_pointedCone_hull_range_iff {I E : Type*} [Fintype I]
    [AddCommGroup E] [Module ℝ E] (A : I → E) (x : E) :
    x ∈ PointedCone.hull ℝ (Set.range A) ↔
      ∃ c : I → ℝ, (∀ i, 0 ≤ c i) ∧ ∑ i, c i • A i = x := by
  rw [PointedCone.hull, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨fun i ↦ (c i : ℝ), fun i ↦ (c i).2, hc⟩
  · rintro ⟨c, hc, hcx⟩
    exact ⟨fun i ↦ ⟨c i, hc i⟩, hcx⟩

theorem isClosed_pointedCone_hull_range_of_linearIndependent
    {I E : Type*} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : I → E) (hA : LinearIndependent ℝ A) :
    IsClosed (PointedCone.hull ℝ (Set.range A) : Set E) := by
  let f := Fintype.linearCombination ℝ A
  have hf : IsClosedEmbedding f :=
    LinearMap.isClosedEmbedding_of_injective
      (LinearMap.ker_eq_bot.mpr hA.fintypeLinearCombination_injective)
  have hnonneg : IsClosed {c : I → ℝ | ∀ i, 0 ≤ c i} := by
    simpa only [Set.ofPred_forall] using
      isClosed_iInter fun i ↦ isClosed_le (continuous_const : Continuous fun _ : I → ℝ ↦ (0 : ℝ)) (continuous_apply i)
  have heq : (PointedCone.hull ℝ (Set.range A) : Set E) =
      f '' {c : I → ℝ | ∀ i, 0 ≤ c i} := by
    ext x
    change x ∈ PointedCone.hull ℝ (Set.range A) ↔ _
    rw [mem_pointedCone_hull_range_iff]
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    rfl
  rw [heq]
  exact hf.isClosedMap _ hnonneg

theorem isClosed_pointedCone_hull_range
    {I E : Type*} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : I → E) :
    IsClosed (PointedCone.hull ℝ (Set.range A) : Set E) := by
  classical
  let S := {s : Finset I // LinearIndependent ℝ (fun i : s ↦ A i)}
  have heq : (PointedCone.hull ℝ (Set.range A) : Set E) =
      ⋃ s : S, (PointedCone.hull ℝ (Set.range (fun i : s.1 ↦ A i)) : Set E) := by
    ext x
    constructor
    · intro hx
      obtain ⟨s, hs, hx⟩ := exists_linearIndependent_subcone A hx
      exact Set.mem_iUnion.mpr ⟨⟨s, hs⟩, hx⟩
    · intro hx
      obtain ⟨s, hs⟩ := Set.mem_iUnion.mp hx
      apply Submodule.span_mono _ hs
      rintro _ ⟨i, rfl⟩
      exact ⟨i.1, rfl⟩
  rw [heq]
  exact isClosed_iUnion_of_finite fun s : S ↦
    isClosed_pointedCone_hull_range_of_linearIndependent _ s.2

end MatrixMultiplication.AuxiliarySeparation

end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MatrixMultiplication.AuxiliarySeparation

theorem exists_nat_eq_mul_rat_of_den_dvd {q : ℚ} (hq : 0 ≤ q)
    {D : ℕ} (hD : q.den ∣ D) :
    ∃ c : ℕ, (D : ℚ) * q = (c : ℚ) := by
  obtain ⟨k, rfl⟩ := hD
  refine ⟨k * q.num.toNat, ?_⟩
  have hnum : (q.num.toNat : ℚ) = (q.num : ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq)
  push_cast
  rw [hnum]
  calc
    (q.den : ℚ) * k * q = k * ((q.den : ℚ) * q) := by ring
    _ = k * (q.num : ℚ) := by rw [Rat.den_mul_eq_num]

theorem exists_nat_mul_eq_nat {I : Type*} [Fintype I]
    (q : I → ℚ) (hq : ∀ i, 0 ≤ q i) :
    ∃ D : ℕ, 0 < D ∧ ∃ c : I → ℕ, ∀ i, (D : ℚ) * q i = (c i : ℚ) := by
  classical
  let D : ℕ := ∏ i, (q i).den
  have hD : 0 < D := Finset.prod_pos fun i _ ↦ (q i).den_pos
  have hc : ∀ i, ∃ c : ℕ, (D : ℚ) * q i = (c : ℚ) := by
    intro i
    exact exists_nat_eq_mul_rat_of_den_dvd (hq i)
      (Finset.dvd_prod_of_mem (fun j ↦ (q j).den) (Finset.mem_univ i))
  choose c hc using hc
  exact ⟨D, hD, c, hc⟩

end MatrixMultiplication.AuxiliarySeparation

end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MatrixMultiplication.AuxiliarySeparation

theorem exists_ratLinear_one :
    ∃ p : ℝ →ₗ[ℚ] ℚ, p 1 = 1 :=
  Module.Projective.exists_dual_eq_one ℚ (one_ne_zero : (1 : ℝ) ≠ 0)

theorem exists_ratLinear_retraction :
    ∃ p : ℝ →ₗ[ℚ] ℚ, ∀ q : ℚ, p (q : ℝ) = q := by
  obtain ⟨p, hp⟩ := exists_ratLinear_one
  refine ⟨p, fun q ↦ ?_⟩
  have h := p.map_smul q (1 : ℝ)
  simpa [hp] using h

end MatrixMultiplication.AuxiliarySeparation

end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MatrixMultiplication.AuxiliarySeparation

theorem exists_rat_convex_weights_of_affineIndependent
    {I J : Type*} [Fintype I] (v : I → J → ℚ) (b : J → ℚ)
    (w : I → ℝ)
    (hpos : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (heq : ∑ i, w i • rationalVectorCast (v i) = rationalVectorCast b)
    (hind : AffineIndependent ℝ (fun i ↦ rationalVectorCast (v i))) :
    ∃ q : I → ℚ, (∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1 ∧
      ∑ i, q i • v i = b := by
  classical
  obtain ⟨p, hp⟩ := exists_ratLinear_retraction
  have hpone : p 1 = 1 := by simpa using hp 1
  let q : I → ℚ := fun i ↦ p (w i)
  have hqsum : ∑ i, q i = 1 := by
    simpa only [q, map_sum, hpone] using congrArg p hsum
  have hqeq : ∑ i, q i • v i = b := by
    funext j
    have hj := congrFun heq j
    simp only [Finset.sum_apply, Pi.smul_apply, rationalVectorCast_apply,
      smul_eq_mul] at hj
    have hj' := congrArg p hj
    simp only [map_sum, hp] at hj'
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    convert hj' using 1
    all_goals try with_reducible_and_instances rfl
    apply Finset.sum_congr rfl
    intro i _
    have hm := p.map_smul (v i j) (w i)
    simpa only [q, Rat.smul_def, smul_eq_mul, mul_comm] using hm.symm
  have hqsumReal : ∑ i, (q i : ℝ) = 1 := by exact_mod_cast hqsum
  have hqeqReal :
      ∑ i, (q i : ℝ) • rationalVectorCast (v i) = rationalVectorCast b := by
    funext j
    have hj := congrFun hqeq j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hj
    simpa only [Finset.sum_apply, Pi.smul_apply, rationalVectorCast_apply,
      smul_eq_mul] using (show (∑ i, (q i : ℝ) * (v i j : ℝ)) = (b j : ℝ) by
        exact_mod_cast hj)
  have hqw : ∀ i, (q i : ℝ) = w i := by
    intro i
    exact hind.eq_of_sum_eq_sum (s := Finset.univ)
      (hqsumReal.trans hsum.symm) (hqeqReal.trans heq.symm) i (Finset.mem_univ i)
  refine ⟨q, ?_, hqsum, hqeq⟩
  intro i
  exact_mod_cast (hqw i ▸ hpos i : 0 ≤ (q i : ℝ))

theorem rationalVectorCast_mem_convexHull_descend
    {J : Type*} {s : Set (J → ℚ)} {b : J → ℚ}
    (h : rationalVectorCast b ∈ convexHull ℝ (rationalVectorCast '' s)) :
    b ∈ convexHull ℚ s := by
  classical
  obtain ⟨I, hI, z, w, hz, hind, hpos, hsum, heq⟩ :=
    eq_pos_convex_span_of_mem_convexHull h
  let : Fintype I := hI
  have hv : ∀ i, ∃ v ∈ s, rationalVectorCast v = z i := by
    intro i
    exact hz (Set.mem_range_self i)
  choose v hv hvc using hv
  obtain ⟨q, hqpos, hqsum, hqeq⟩ :=
    exists_rat_convex_weights_of_affineIndependent v b w (fun i ↦ (hpos i).le)
      hsum (by simpa only [hvc] using heq) (by simpa only [hvc] using hind)
  exact mem_convexHull_of_exists_fintype q v hqpos hqsum hv hqeq

theorem mem_rationalCone_of_nonneg_real_solution
    {I J : Type*} [Fintype I] (A : I → J → ℚ) (b : J → ℚ)
    (x : I → ℝ) (hxpos : ∀ i, 0 ≤ x i)
    (hxeq : ∀ j, ∑ i, x i * (A i j : ℝ) = (b j : ℝ)) :
    b ∈ PointedCone.hull ℚ (Set.range A) := by
  classical
  obtain ⟨N, hN⟩ := exists_nat_gt (∑ i, x i)
  have hNpos : (0 : ℝ) < N :=
    (Finset.sum_nonneg fun i _ ↦ hxpos i).trans_lt hN
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  have hNrat : (N : ℚ) ≠ 0 := by exact_mod_cast hNne
  let scaled : J → ℚ := fun j ↦ b j / N
  let v : Option I → J → ℚ := fun i ↦ match i with
    | none => 0
    | some i => A i
  let w : Option I → ℝ := fun i ↦ match i with
    | none => 1 - (∑ i, x i) / N
    | some i => x i / N
  have hwpos : ∀ i, 0 ≤ w i := by
    intro i
    cases i with
    | none =>
      change 0 ≤ 1 - (∑ i, x i) / N
      exact sub_nonneg.mpr ((div_le_one hNpos).2 hN.le)
    | some i => exact div_nonneg (hxpos i) hNpos.le
  have hwsum : ∑ i, w i = 1 := by
    simp only [Fintype.sum_option, w, ← Finset.sum_div]
    ring
  have hweq : ∑ i, w i • rationalVectorCast (v i) = rationalVectorCast scaled := by
    funext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Fintype.sum_option, w, v, rationalVectorCast_apply, Pi.zero_apply,
      Rat.cast_zero, mul_zero, zero_add, scaled, Rat.cast_div, Rat.cast_natCast]
    simp_rw [div_mul_eq_mul_div]
    rw [← Finset.sum_div, hxeq]
  let s : Set (J → ℚ) := insert 0 (Set.range A)
  have hv : ∀ i, rationalVectorCast (v i) ∈ rationalVectorCast '' s := by
    intro i
    refine ⟨v i, ?_, rfl⟩
    cases i with
    | none => exact Set.mem_insert 0 _
    | some i => exact Set.mem_insert_of_mem 0 (Set.mem_range_self i)
  have hcReal : rationalVectorCast scaled ∈
      convexHull ℝ (rationalVectorCast '' s) :=
    mem_convexHull_of_exists_fintype w (fun i ↦ rationalVectorCast (v i))
      hwpos hwsum hv hweq
  have hcRat : scaled ∈ convexHull ℚ s :=
    rationalVectorCast_mem_convexHull_descend hcReal
  have hs : s ⊆ PointedCone.hull ℚ (Set.range A) := by
    intro a ha
    rcases ha with rfl | ha
    · exact Submodule.zero_mem _
    · exact PointedCone.subset_hull ha
  have hscaled : scaled ∈ PointedCone.hull ℚ (Set.range A) :=
    convexHull_min hs (PointedCone.convex _) hcRat
  have hscale : (N : ℚ) • scaled = b := by
    funext j
    simp only [Pi.smul_apply, smul_eq_mul, scaled]
    field_simp
  rw [← hscale]
  exact PointedCone.smul_mem _ (Nat.cast_nonneg N) hscaled

theorem exists_nonneg_rat_solution_of_real
    {I J : Type*} [Fintype I] (A : I → J → ℚ) (b : J → ℚ)
    (h : ∃ x : I → ℝ, (∀ i, 0 ≤ x i) ∧
      ∀ j, ∑ i, x i * (A i j : ℝ) = (b j : ℝ)) :
    ∃ q : I → ℚ, (∀ i, 0 ≤ q i) ∧ ∀ j, ∑ i, q i * A i j = b j := by
  obtain ⟨x, hxpos, hxeq⟩ := h
  have hb := mem_rationalCone_of_nonneg_real_solution A b x hxpos hxeq
  obtain ⟨q, hq⟩ := (Submodule.mem_span_range_iff_exists_fun {c : ℚ // 0 ≤ c}).1 hb
  refine ⟨fun i ↦ (q i : ℚ), fun i ↦ (q i).property, ?_⟩
  intro j
  have hj := congrFun hq j
  simpa only [Finset.sum_apply, Pi.smul_apply, ← Nonneg.coe_smul, smul_eq_mul] using hj

theorem exists_nat_scaled_solution_of_nonneg_real
    {I J : Type*} [Fintype I] (A : I → J → ℚ) (b : J → ℚ)
    (h : ∃ x : I → ℝ, (∀ i, 0 ≤ x i) ∧
      ∀ j, ∑ i, x i * (A i j : ℝ) = (b j : ℝ)) :
    ∃ D : ℕ, 0 < D ∧ ∃ c : I → ℕ,
      ∀ j, ∑ i, (c i : ℚ) * A i j = (D : ℚ) * b j := by
  obtain ⟨q, hqpos, hqeq⟩ := exists_nonneg_rat_solution_of_real A b h
  obtain ⟨D, hDpos, c, hc⟩ := exists_nat_mul_eq_nat q hqpos
  refine ⟨D, hDpos, c, fun j ↦ ?_⟩
  calc
    ∑ i, (c i : ℚ) * A i j = ∑ i, ((D : ℚ) * q i) * A i j := by simp only [hc]
    _ = (D : ℚ) * ∑ i, q i * A i j := by rw [Finset.mul_sum]; simp only [mul_assoc]
    _ = (D : ℚ) * b j := by rw [hqeq]

theorem exists_nat_scaled_int_solution_of_nonneg_real
    {I J : Type*} [Fintype I] (A : I → J → ℤ) (b : J → ℤ)
    (h : ∃ x : I → ℝ, (∀ i, 0 ≤ x i) ∧
      ∀ j, ∑ i, x i * (A i j : ℝ) = (b j : ℝ)) :
    ∃ D : ℕ, 0 < D ∧ ∃ c : I → ℕ,
      ∀ j, ∑ i, (c i : ℤ) * A i j = (D : ℤ) * b j := by
  obtain ⟨x, hxpos, hxeq⟩ := h
  obtain ⟨D, hDpos, c, hc⟩ :=
    exists_nat_scaled_solution_of_nonneg_real
      (fun i j ↦ (A i j : ℚ)) (fun j ↦ (b j : ℚ))
      ⟨x, hxpos, by simpa using hxeq⟩
  refine ⟨D, hDpos, c, fun j ↦ ?_⟩
  exact_mod_cast hc j

end MatrixMultiplication.AuxiliarySeparation

end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.FinitePolyhedron.Voltage.deckAction _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MatrixMultiplication.AuxiliarySeparation

theorem exists_normalized_nonneg_linear_of_no_nat_certificate_of_isClosed
    {I J : Type*} [Fintype I] [Fintype J]
    (A : I → J → ℤ) (u : J → ℤ)
    (hclosed : IsClosed (PointedCone.hull ℝ
      (Set.range (fun i j ↦ (A i j : ℝ))) : Set (J → ℝ)))
    (hno : ¬ ∃ D : ℕ, 0 < D ∧ ∃ c : I → ℕ,
      ∀ j, ∑ i, (c i : ℤ) * A i j = -(D : ℤ) * u j) :
    ∃ L : (J → ℝ) →ₗ[ℝ] ℝ,
      L (fun j ↦ (u j : ℝ)) = 1 ∧
      ∀ i, 0 ≤ L (fun j ↦ (A i j : ℝ)) := by
  classical
  let C : ProperCone ℝ (J → ℝ) :=
    { toSubmodule := PointedCone.hull ℝ (Set.range (fun i j ↦ (A i j : ℝ)))
      isClosed' := hclosed }
  have houtside : -(fun j ↦ (u j : ℝ)) ∉ C := by
    intro hmem
    obtain ⟨x, hx⟩ :=
      (Submodule.mem_span_range_iff_exists_fun {c : ℝ // 0 ≤ c}).1 hmem
    have hreal : ∃ x : I → ℝ, (∀ i, 0 ≤ x i) ∧
        ∀ j, ∑ i, x i * (A i j : ℝ) = ((-u j : ℤ) : ℝ) := by
      refine ⟨fun i ↦ (x i : ℝ), fun i ↦ (x i).property, fun j ↦ ?_⟩
      have hj := congrFun hx j
      simpa only [Finset.sum_apply, Pi.smul_apply, ← Nonneg.coe_smul,
        smul_eq_mul, Pi.neg_apply, Int.cast_neg] using hj
    obtain ⟨D, hD, c, hc⟩ :=
      exists_nat_scaled_int_solution_of_nonneg_real A (fun j ↦ -u j) hreal
    exact hno ⟨D, hD, c, fun j ↦ by simpa only [mul_neg, neg_mul] using hc j⟩
  obtain ⟨f, hf, hfu⟩ := C.hyperplane_separation_point houtside
  have hpos : 0 < f (fun j ↦ (u j : ℝ)) := by
    simpa only [map_neg, neg_neg, neg_lt_zero] using hfu
  refine ⟨(f (fun j ↦ (u j : ℝ)))⁻¹ • f.toLinearMap, ?_, fun i ↦ ?_⟩
  · simp only [LinearMap.smul_apply, ContinuousLinearMap.coe_coe, smul_eq_mul]
    exact inv_mul_cancel₀ hpos.ne'
  · change 0 ≤ (f (fun j ↦ (u j : ℝ)))⁻¹ * f (fun j ↦ (A i j : ℝ))
    exact mul_nonneg (inv_nonneg.mpr hpos.le)
      (hf _ (PointedCone.subset_hull (Set.mem_range_self i)))

theorem exists_normalized_nonneg_linear_of_no_nat_certificate
    {I J : Type*} [Fintype I] [Fintype J]
    (A : I → J → ℤ) (u : J → ℤ)
    (hno : ¬ ∃ D : ℕ, 0 < D ∧ ∃ c : I → ℕ,
      ∀ j, ∑ i, (c i : ℤ) * A i j = -(D : ℤ) * u j) :
    ∃ L : (J → ℝ) →ₗ[ℝ] ℝ,
      L (fun j ↦ (u j : ℝ)) = 1 ∧
      ∀ i, 0 ≤ L (fun j ↦ (A i j : ℝ)) :=
  exists_normalized_nonneg_linear_of_no_nat_certificate_of_isClosed A u
    (isClosed_pointedCone_hull_range _) hno

end MatrixMultiplication.AuxiliarySeparation

end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open OAI

open Classical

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

lemma case_B_boundary {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I)
    (h1 : case_B SC I) : is_boundary_face SC I :=
  (Fintype.existsUnique_iff_card_one _).mpr (@case_B_parent_count SC n1 hn1 I hs h1)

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

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option backward.isDefEq.respectTransparency false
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
      first
        | exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
            ⟨Finset.mem_univ I, (hcomp I).mp (h4 ▸ h3)⟩)
        | exact (hcomp I).mp (h4 ▸ h3)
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

attribute [-instance] _root_.OAI.BinPackingGames.Foundations.PCP.InitialGraph.vertexNonempty _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.FinitePolyhedron.Voltage.deckAction _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.noncentralGrid_nonempty _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1 _root_.OAI.LinearAlgebra.SpectralBooks.UniformDecorations.instNonemptyTag
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open OAI

open Classical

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

attribute [-instance] _root_.OAI.BinPackingGames.Foundations.PCP.InitialGraph.vertexNonempty _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.FinitePolyhedron.Voltage.deckAction _root_.OAI.HyperbolicObstruction.FinitePolyhedron.Voltage.totalSpace_t2 _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.HyperbolicObstruction.PictureSwitch.PictureMap.componentDarts_nonempty _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.noncentralGrid_nonempty _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1 _root_.OAI.LinearAlgebra.SpectralBooks.UniformDecorations.instNonemptyTag
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open OAI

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

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open OAI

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

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.FinitePolyhedron.Voltage.totalSpace_t2 _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MatrixMultiplication.AuxiliarySeparation

open Set
open scoped BigOperators

private theorem weightSimplex_convex (J : Type*) [Fintype J] :
    Convex ℝ (weightSimplex J) := by
  intro x hx y hy a b ha hb hab
  constructor
  · intro j
    exact add_nonneg (mul_nonneg ha (hx.1 j)) (mul_nonneg hb (hy.1 j))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hx.2, hy.2]
    simpa using hab

private theorem weightSimplex_compact (J : Type*) [Fintype J] :
    IsCompact (weightSimplex J) := by
  have hc : IsClosed (weightSimplex J) := by
    change IsClosed ({w : J → ℝ | ∀ j, 0 ≤ w j} ∩ {w | ∑ j, w j = 1})
    have hn : IsClosed {w : J → ℝ | ∀ j, 0 ≤ w j} := by
      simp only [ofPred_forall]
      exact isClosed_iInter fun j => isClosed_le continuous_const
        (continuous_apply j : Continuous (fun w : J → ℝ => w j))
    exact hn.inter
      (isClosed_eq (continuous_finsetSum _ fun _ _ => continuous_apply _) continuous_const)
  apply isCompact_Icc.of_isClosed_subset hc
  intro w hw
  constructor
  · exact hw.1
  · intro j
    calc
      w j ≤ ∑ k, w k := Finset.single_le_sum (fun k _ => hw.1 k) (Finset.mem_univ j)
      _ = 1 := hw.2

theorem exists_approximate_fixedPoint_of_weights
    {I J : Type*} [Fintype J] [Nonempty J]
    {K : Set (I → ℝ)} (hK : Convex ℝ K) (f : C(K, K))
    (a : J → K) (w : J → C(K, ℝ))
    (hw0 : ∀ j x, 0 ≤ w j x) (hw1 : ∀ x, ∑ j, w j x = 1)
    (s : Finset I) (ε : ℝ)
    (hclose : ∀ x j, w j x ≠ 0 → ∀ i ∈ s, |(a j).val i - x.val i| ≤ ε) :
    ∃ x : K, ∀ i ∈ s, |(f x).val i - x.val i| ≤ ε := by
  classical
  let D := weightSimplex J
  let b : D → K := fun v =>
    ⟨∑ j, v.val j • (a j).val,
      hK.sum_mem (fun j _ => v.property.1 j) v.property.2 (fun j _ => (a j).property)⟩
  have hb : Continuous b := by
    apply Continuous.subtype_mk
    exact continuous_finsetSum _ fun j _ =>
      ((continuous_apply j).comp continuous_subtype_val).smul continuous_const
  let q : K → D := fun x => ⟨fun j => w j x, (fun j => hw0 j x), hw1 x⟩
  have hq : Continuous q := by
    exact (continuous_pi fun j => (w j).continuous).subtype_mk _
  let g : C(D, D) := ⟨fun v => q (f (b v)), hq.comp (f.continuous.comp hb)⟩
  have hDne : D.Nonempty := by
    let j₀ : J := Classical.choice inferInstance
    refine ⟨Pi.single j₀ 1, ?_, ?_⟩
    · intro j
      by_cases h : j = j₀ <;> simp [h]
    · simp
  obtain ⟨v, hv⟩ := brouwer_fixed_point D (weightSimplex_convex J)
    (weightSimplex_compact J) hDne g
  let x := b v
  have hwv (j : J) : w j (f x) = v.val j := congrArg (fun t : D => t.val j) hv
  refine ⟨x, fun i hi => ?_⟩
  have hx : x.val i - (f x).val i = ∑ j, v.val j * ((a j).val i - (f x).val i) := by
    change (∑ j, v.val j • (a j).val) i - (f x).val i = _
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, v.property.2, one_mul]
  rw [abs_sub_comm, hx]
  calc
    |∑ j, v.val j * ((a j).val i - (f x).val i)|
        ≤ ∑ j, |v.val j * ((a j).val i - (f x).val i)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j, v.val j * |(a j).val i - (f x).val i| := by
      apply Finset.sum_congr rfl
      intro j _
      rw [abs_mul, abs_of_nonneg (v.property.1 j)]
    _ ≤ ∑ j, v.val j * ε := by
      apply Finset.sum_le_sum
      intro j _
      by_cases hj : v.val j = 0
      · simp [hj]
      · exact mul_le_mul_of_nonneg_left
          (hclose (f x) j (by rwa [hwv]) i hi) (v.property.1 j)
    _ = ε := by rw [← Finset.sum_mul, v.property.2, one_mul]

theorem exists_finite_partition_weights {I : Type*} {K : Set (I → ℝ)}
    (hK : IsCompact K) (s : Finset I) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, ∃ a : Fin n → K, ∃ w : Fin n → C(K, ℝ),
      (∀ x j, 0 ≤ w j x) ∧ (∀ x, ∑ j, w j x = 1) ∧
      (∀ x j, w j x ≠ 0 → ∀ i ∈ s, |(a j).val i - x.val i| < ε) := by
  classical
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let U : K → Set K := fun a => {x | ∀ i ∈ s, |a.val i - x.val i| < ε}
  have hUo : ∀ a, IsOpen (U a) := by
    intro a
    have hUa : U a = ⋂ i ∈ s, {x : K | |a.val i - x.val i| < ε} := by
      ext x
      simp [U]
    rw [hUa]
    apply isOpen_biInter_finset
    intro i hi
    exact isOpen_lt (continuous_const.sub ((continuous_apply i).comp continuous_subtype_val)).abs continuous_const
  have hUc : (univ : Set K) ⊆ ⋃ a, U a := by
    intro x hx
    refine mem_iUnion.mpr ⟨x, ?_⟩
    intro i hi
    simpa using hε
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hUo hUc
  have htc : (univ : Set K) ⊆ ⋃ a : t, U a.val := by
    intro x hx
    obtain ⟨a, ha⟩ := mem_iUnion.mp (ht hx)
    obtain ⟨hat, hax⟩ := mem_iUnion.mp ha
    exact mem_iUnion.mpr ⟨⟨a, hat⟩, hax⟩
  obtain ⟨w, hw⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ
    (fun a : t => U a.val) (fun a => hUo a.val) htc
  let e : Fin (Fintype.card t) ≃ t := (Fintype.equivFin t).symm
  refine ⟨Fintype.card t, (fun j => (e j).val), (fun j => w (e j)), ?_, ?_, ?_⟩
  · intro x j
    exact w.nonneg (e j) x
  · intro x
    change ∑ j, w (e j) x = 1
    calc
      ∑ j, w (e j) x = ∑ a : t, w a x := e.sum_comp (fun a => w a x)
      _ = 1 := by simpa only [finsum_eq_sum_of_fintype] using w.sum_eq_one (mem_univ x)
  · intro x j hj i hi
    exact hw (e j) (subset_closure hj) i hi

theorem exists_finite_partition_weights_nonempty {I : Type*} {K : Set (I → ℝ)}
    (hK : IsCompact K) (hne : K.Nonempty) (s : Finset I) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ ∃ a : Fin n → K, ∃ w : Fin n → C(K, ℝ),
      (∀ x j, 0 ≤ w j x) ∧ (∀ x, ∑ j, w j x = 1) ∧
      (∀ x j, w j x ≠ 0 → ∀ i ∈ s, |(a j).val i - x.val i| < ε) := by
  obtain ⟨n, a, w, hw0, hw1, hwa⟩ := exists_finite_partition_weights hK s hε
  have hn : 0 < n := by
    by_contra hn
    have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
    subst n
    obtain ⟨x, hx⟩ := hne
    simpa using hw1 ⟨x, hx⟩
  exact ⟨n, hn, a, w, hw0, hw1, hwa⟩

theorem compact_approx_limit {I : Type*} {K : Set (I → ℝ)}
    (hK : IsCompact K) (_hne : K.Nonempty) (f : K → (I → ℝ)) (hf : Continuous f)
    (happrox : ∀ s : Finset I, ∀ ε : ℝ, 0 < ε →
      ∃ x : K, ∀ i ∈ s, |f x i - x.val i| ≤ ε) :
    ∃ x : K, f x = x.val := by
  classical
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let C : (I × {ε : ℝ // 0 < ε}) → Set K :=
    fun p => {x | |f x p.1 - x.val p.1| ≤ p.2.val}
  have hclosed (p : I × {ε : ℝ // 0 < ε}) : IsClosed (C p) := by
    exact isClosed_le
      (((continuous_apply p.1).comp hf).sub
        ((continuous_apply p.1).comp continuous_subtype_val)).abs continuous_const
  have hfinite (s : Finset (I × {ε : ℝ // 0 < ε})) :
      (⋂ p ∈ s, C p).Nonempty := by
    let es : Finset ℝ := insert 1 (s.image fun p => p.2.val)
    have hes : es.Nonempty := ⟨1, by simp [es]⟩
    have he : 0 < es.min' hes := by
      rw [Finset.lt_min'_iff]
      intro e he
      rcases Finset.mem_insert.mp he with rfl | he
      · norm_num
      · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp he
        exact p.2.property
    obtain ⟨x, hx⟩ := happrox (s.image Prod.fst) (es.min' hes) he
    refine ⟨x, ?_⟩
    simp only [Set.mem_iInter]
    intro p hp
    exact (hx p.1 (Finset.mem_image.mpr ⟨p, hp, rfl⟩)).trans
      (Finset.min'_le es p.2.val (Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨p, hp, rfl⟩)))
  obtain ⟨x, hx⟩ := CompactSpace.iInter_nonempty hclosed hfinite
  refine ⟨x, funext fun i => ?_⟩
  have hzero : |f x i - x.val i| ≤ 0 := by
    apply le_of_forall_pos_le_add
    intro ε hε
    simpa only [C, Set.mem_ofPred_eq, zero_add] using
      (Set.mem_iInter.mp hx (i, ⟨ε, hε⟩))
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hzero (abs_nonneg _)))

theorem compact_convex_fixedPoint {I : Type*} {K : Set (I → ℝ)}
    (hKcompact : IsCompact K) (hKconvex : Convex ℝ K) (hKne : K.Nonempty)
    (f : C(K, K)) : ∃ x : K, f x = x := by
  have happrox : ∀ s : Finset I, ∀ ε : ℝ, 0 < ε →
      ∃ x : K, ∀ i ∈ s, |(f x).val i - x.val i| ≤ ε := by
    intro s ε hε
    obtain ⟨n, hn, a, w, hw0, hw1, hwa⟩ :=
      exists_finite_partition_weights_nonempty hKcompact hKne s hε
    let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    exact exists_approximate_fixedPoint_of_weights hKconvex f a w
      (fun j x => hw0 x j) hw1 s ε
      (fun x j hj i hi => (hwa x j hj i hi).le)
  obtain ⟨x, hx⟩ := compact_approx_limit hKcompact hKne
    (fun x => (f x).val) (continuous_subtype_val.comp f.continuous) happrox
  exact ⟨x, Subtype.ext hx⟩

theorem compact_convex_fixedPoint_of_continuous {I : Type*} {K : Set (I → ℝ)}
    (hKcompact : IsCompact K) (hKconvex : Convex ℝ K) (hKne : K.Nonempty)
    (f : K → K) (hf : Continuous f) : ∃ x : K, f x = x :=
  compact_convex_fixedPoint hKcompact hKconvex hKne ⟨f, hf⟩

end MatrixMultiplication.AuxiliarySeparation

end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MatrixMultiplication.AuxiliarySeparation

open Algebra

variable {S : Type*} [CommSemiring S] [Preorder S]

theorem exists_catalyst_of_completion_eq
    (hadd : ∀ a b c d : S, a ≤ b → c ≤ d → a + c ≤ b + d)
    (m k : ℕ) (d X Y s : S) (hXY : X ≤ Y)
    (heq : -(m : ℤ) • GrothendieckAddGroup.of (1 : S) =
      GrothendieckAddGroup.of Y - GrothendieckAddGroup.of X +
        GrothendieckAddGroup.of (d * s) - k • GrothendieckAddGroup.of s) :
    ∃ D : S, D + (m : S) + d * s ≤ D + (k : S) * s := by
  let η : S →+ GrothendieckAddGroup S := GrothendieckAddGroup.of
  have hm : η (m : S) = m • η 1 := by
    rw [← nsmul_one m, map_nsmul]
  have hk : η ((k : S) * s) = k • η s := by
    rw [← nsmul_eq_mul, map_nsmul]
  have heq' : η ((m : S) + Y + d * s) = η (X + (k : S) * s) := by
    simp only [map_add, hm, hk]
    change -(m : ℤ) • η 1 = η Y - η X + η (d * s) - k • η s at heq
    simp only [neg_zsmul, natCast_zsmul] at heq
    calc
      m • η 1 + η Y + η (d * s) =
          m • η 1 + (η Y - η X + η (d * s) - k • η s) + η X + k • η s := by abel
      _ = m • η 1 + -(m • η 1) + η X + k • η s := by rw [← heq]
      _ = η X + k • η s := by abel
  obtain ⟨C, hC⟩ := (AddLocalization.addMonoidOf (⊤ : AddSubmonoid S)).exists_of_eq heq'
  refine ⟨(C : S) + Y, ?_⟩
  calc
    ((C : S) + Y) + (m : S) + d * s = (C : S) + ((m : S) + Y + d * s) := by ac_rfl
    _ = (C : S) + (X + (k : S) * s) := hC
    _ ≤ (C : S) + (Y + (k : S) * s) :=
      hadd _ _ _ _ le_rfl (hadd _ _ _ _ hXY le_rfl)
    _ = ((C : S) + Y) + (k : S) * s := by ac_rfl

theorem exists_catalyst_of_completion_sum_eq
    (hadd : ∀ a b c d : S, a ≤ b → c ≤ d → a + c ≤ b + d)
    {I : Type*} [Fintype I] (m k : ℕ) (d : S)
    (n : I → ℕ) (X Y Z : I → S) (hXY : ∀ i, X i ≤ Y i)
    (heq : -(m : ℤ) • GrothendieckAddGroup.of (1 : S) =
      ∑ i, n i • (GrothendieckAddGroup.of (Y i) - GrothendieckAddGroup.of (X i) +
        GrothendieckAddGroup.of (d * Z i) - k • GrothendieckAddGroup.of (Z i))) :
    ∃ D : S, D + (m : S) + d * (∑ i, n i • Z i) ≤
      D + (k : S) * (∑ i, n i • Z i) := by
  classical
  have hnsmul (a b : S) (hab : a ≤ b) (l : ℕ) : l • a ≤ l • b := by
    induction l with
    | zero => simp
    | succ l ih => simpa only [succ_nsmul] using hadd _ _ _ _ ih hab
  have hsum (t : Finset I) : ∑ i ∈ t, n i • X i ≤ ∑ i ∈ t, n i • Y i := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert i t hi ih =>
      simpa only [Finset.sum_insert hi] using
        hadd _ _ _ _ (hnsmul (X i) (Y i) (hXY i) (n i)) ih
  apply exists_catalyst_of_completion_eq hadd m k d
    (∑ i, n i • X i) (∑ i, n i • Y i) (∑ i, n i • Z i) (hsum Finset.univ)
  convert heq using 1
  all_goals try with_reducible_and_instances rfl
  simp only [smul_sub, smul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    map_sum, map_nsmul, Finset.mul_sum, mul_smul_comm, ← smul_comm k]
  rw [Finset.smul_sum]

end MatrixMultiplication.AuxiliarySeparation

end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section

namespace MatrixMultiplication.AuxiliarySeparation

theorem linearCombination_finiteCoordinateState {S : Type*}
    (H : Finset S) (L : (H → ℝ) →ₗ[ℝ] ℝ) (v : S →₀ ℤ) :
    Finsupp.linearCombination ℤ (finiteCoordinateState H L) v =
      L (fun j : H ↦ (v j : ℝ)) := by
  classical
  induction v using Finsupp.induction with
  | zero =>
    simp only [map_zero, Finsupp.zero_apply, Int.cast_zero]
    exact (L.map_zero).symm
  | single_add x n v _ _ ih =>
    rw [map_add, Finsupp.linearCombination_single, ih]
    have hsingle :
        (fun j : H ↦ ((Finsupp.single x n : S →₀ ℤ) j : ℝ)) =
          n • (fun j : H ↦ if (j : S) = x then (1 : ℝ) else 0) := by
      funext j
      by_cases hj : (j : S) = x
      · simp [hj]
      · simp [hj]
    have hadd :
        (fun j : H ↦ ((Finsupp.single x n + v) j : ℝ)) =
          (fun j : H ↦ ((Finsupp.single x n : S →₀ ℤ) j : ℝ)) +
            (fun j : H ↦ (v j : ℝ)) := by
      funext j
      simp
    rw [hadd, map_add, hsingle, map_zsmul]
    rfl

end MatrixMultiplication.AuxiliarySeparation

end

end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.FinitePolyhedron.Voltage.totalSpace_t2 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section

namespace MatrixMultiplication.AuxiliarySeparation

open Set

variable {S : Type*} [CommSemiring S] [Preorder S]

theorem normalizedStates_isClosed (R : S → ℝ) (d : S) (k : ℝ) :
    IsClosed (normalizedStates R d k) := by
  unfold normalizedStates
  have hb : IsClosed {f : S → ℝ | ∀ x, 0 ≤ f x ∧ f x ≤ R x} := by
    simp only [ofPred_forall]
    apply isClosed_iInter
    intro x
    exact (isClosed_le continuous_const (continuous_apply x)).inter
      (isClosed_le (continuous_apply x) continuous_const)
  have hn : IsClosed {f : S → ℝ | f 1 = 1} :=
    isClosed_eq (continuous_apply 1) continuous_const
  have ha : IsClosed {f : S → ℝ | ∀ x y, f (x + y) = f x + f y} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_eq (continuous_apply (x + y))
        ((continuous_apply x).add (continuous_apply y))
  have hm : IsClosed {f : S → ℝ | ∀ x y, x ≤ y → f x ≤ f y} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_iInter fun _ => isClosed_le (continuous_apply x) (continuous_apply y)
  have hd : IsClosed {f : S → ℝ | ∀ x, k * f x ≤ f (d * x)} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun x =>
      isClosed_le (continuous_const.mul (continuous_apply x)) (continuous_apply (d * x))
  exact hb.inter (hn.inter (ha.inter (hm.inter hd)))

theorem normalizedStates_isCompact (R : S → ℝ) (d : S) (k : ℝ) :
    IsCompact (normalizedStates R d k) := by
  apply (isCompact_univ_pi (fun x => isCompact_Icc (a := (0 : ℝ)) (b := R x))).of_isClosed_subset
    (normalizedStates_isClosed R d k)
  intro f hf x _
  exact hf.1 x

theorem normalizedStates_convex (R : S → ℝ) (d : S) (k : ℝ) :
    Convex ℝ (normalizedStates R d k) := by
  intro f hf g hg a b ha hb hab
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x
    change 0 ≤ a * f x + b * g x ∧ a * f x + b * g x ≤ R x
    constructor
    · exact add_nonneg (mul_nonneg ha (hf.1 x).1) (mul_nonneg hb (hg.1 x).1)
    · calc
        a * f x + b * g x ≤ a * R x + b * R x :=
          add_le_add (mul_le_mul_of_nonneg_left (hf.1 x).2 ha)
            (mul_le_mul_of_nonneg_left (hg.1 x).2 hb)
        _ = R x := by rw [← add_mul, hab, one_mul]
  · change a * f 1 + b * g 1 = 1
    rw [hf.2.1, hg.2.1, mul_one, mul_one, hab]
  · intro x y
    change a * f (x + y) + b * g (x + y) =
      (a * f x + b * g x) + (a * f y + b * g y)
    rw [hf.2.2.1, hg.2.2.1]
    ring
  · intro x y hxy
    exact add_le_add (mul_le_mul_of_nonneg_left (hf.2.2.2.1 x y hxy) ha)
      (mul_le_mul_of_nonneg_left (hg.2.2.2.1 x y hxy) hb)
  · intro x
    change k * (a * f x + b * g x) ≤ a * f (d * x) + b * g (d * x)
    calc
      k * (a * f x + b * g x) = a * (k * f x) + b * (k * g x) := by ring
      _ ≤ a * f (d * x) + b * g (d * x) :=
        add_le_add (mul_le_mul_of_nonneg_left (hf.2.2.2.2 x) ha)
          (mul_le_mul_of_nonneg_left (hg.2.2.2.2 x) hb)

theorem state_zero {R : S → ℝ} {d : S} {k : ℝ} {f : S → ℝ}
    (hf : f ∈ normalizedStates R d k) : f 0 = 0 := by
  have h := hf.2.2.1 0 0
  rw [zero_add] at h
  linarith

theorem state_nat_mul {R : S → ℝ} {d : S} {k : ℝ} {f : S → ℝ}
    (hf : f ∈ normalizedStates R d k) (n : ℕ) (x : S) :
    f ((n : S) * x) = (n : ℝ) * f x := by
  induction n with
  | zero => simp [state_zero hf]
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, hf.2.2.1, ih]
    push_cast
    ring

theorem state_one_le {R : S → ℝ} {d : S} {k : ℝ} {f : S → ℝ}
    (hf : f ∈ normalizedStates R d k) {z : S} (hz : 1 ≤ z) : 1 ≤ f z := by
  simpa only [hf.2.1] using hf.2.2.2.1 1 z hz

theorem state_rescale {R : S → ℕ} {d : S} {k : ℝ} {f : S → ℝ}
    (hf : f ∈ normalizedStates (fun x => (R x : ℝ)) d k) (z : S)
    (hz : 1 ≤ z)
    (hmulmono : ∀ x y : S, x ≤ y → z * x ≤ z * y)
    (hdom : ∀ x : S, z * x ≤ (R x : S) * z) :
    (fun x => f (z * x) / f z) ∈ normalizedStates (fun x => (R x : ℝ)) d k := by
  have hfz : 0 < f z := lt_of_lt_of_le zero_lt_one (state_one_le hf hz)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x
    refine ⟨div_nonneg (hf.1 (z * x)).1 hfz.le, ?_⟩
    apply (div_le_iff₀ hfz).mpr
    have h := hf.2.2.2.1 (z * x) ((R x : S) * z) (hdom x)
    simpa only [state_nat_mul hf] using h
  · simp [mul_one, ne_of_gt hfz]
  · intro x y
    change f (z * (x + y)) / f z = f (z * x) / f z + f (z * y) / f z
    rw [mul_add, hf.2.2.1, add_div]
  · intro x y hxy
    exact div_le_div_of_nonneg_right (hf.2.2.2.1 _ _ (hmulmono x y hxy)) hfz.le
  · intro x
    have h := hf.2.2.2.2 (z * x)
    have hc : d * (z * x) = z * (d * x) := by ring
    rw [hc] at h
    simpa only [mul_div_assoc] using div_le_div_of_nonneg_right h hfz.le

end MatrixMultiplication.AuxiliarySeparation

end

end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.FinitePolyhedron.Voltage.totalSpace_t2 _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section

namespace MatrixMultiplication.AuxiliarySeparation

open Set

variable {S : Type*} [CommSemiring S]

theorem normalizedTranslate_continuousOn {K : Set (S → ℝ)} (z : S)
    (hz : ∀ f ∈ K, f z ≠ 0) :
    Continuous (fun f : K => normalizedTranslate z f.val) := by
  apply continuous_pi
  intro x
  exact ((continuous_apply (z * x)).comp continuous_subtype_val).div
    ((continuous_apply z).comp continuous_subtype_val) (fun f => hz f.val f.property)

theorem frozenConstraint_isClosed (z : S) (c : ℝ) :
    IsClosed (frozenConstraint z c) := by
  unfold frozenConstraint
  simp only [ofPred_forall]
  exact isClosed_iInter fun x =>
    isClosed_eq (continuous_apply (z * x)) (continuous_const.mul (continuous_apply x))

theorem frozenSlice_isCompact {C : Set (S → ℝ)} (hC : IsCompact C) (z : S) (c : ℝ) :
    IsCompact (frozenSlice C z c) :=
  hC.inter_right (frozenConstraint_isClosed z c)

theorem frozenConstraint_convex (z : S) (c : ℝ) :
    Convex ℝ (frozenConstraint z c) := by
  intro f hf g hg a b _ _ _ x
  change a * f (z * x) + b * g (z * x) = c * (a * f x + b * g x)
  rw [hf x, hg x]
  ring

theorem frozenSlice_convex {C : Set (S → ℝ)} (hC : Convex ℝ C) (z : S) (c : ℝ) :
    Convex ℝ (frozenSlice C z c) :=
  hC.inter (frozenConstraint_convex z c)

theorem normalizedTranslate_mem_frozenConstraint {z w : S} {c : ℝ} {f : S → ℝ}
    (hf : f ∈ frozenConstraint z c) :
    normalizedTranslate w f ∈ frozenConstraint z c := by
  intro x
  change f (w * (z * x)) / f w = c * (f (w * x) / f w)
  rw [show w * (z * x) = z * (w * x) by ac_rfl, hf (w * x)]
  ring

theorem frozenSlice_mapsTo_normalizedTranslate {C : Set (S → ℝ)} {z w : S} {c : ℝ}
    (hC : MapsTo (normalizedTranslate w) C C) :
    MapsTo (normalizedTranslate w) (frozenSlice C z c) (frozenSlice C z c) := by
  intro f hf
  exact ⟨hC hf.1, normalizedTranslate_mem_frozenConstraint hf.2⟩

theorem frozenConstraint_value {z : S} {c : ℝ} {f : S → ℝ}
    (hf : f ∈ frozenConstraint z c) (hf1 : f 1 = 1) : f z = c := by
  simpa only [mul_one, hf1] using hf 1

theorem normalizedTranslate_eq_mem_frozenConstraint {z : S} {f : S → ℝ}
    (hfz : f z ≠ 0) (hf : normalizedTranslate z f = f) :
    f ∈ frozenConstraint z (f z) := by
  intro x
  have hx : f (z * x) / f z = f x := congrFun hf x
  exact (div_eq_iff hfz).mp hx |>.trans (mul_comm _ _)

theorem normalizedTranslate_eq_nonzero {z : S} {f : S → ℝ}
    (hf1 : f 1 = 1) (hf : normalizedTranslate z f = f) : f z ≠ 0 := by
  intro hfz
  have hx := congrFun hf 1
  simp [normalizedTranslate, hfz, hf1] at hx

theorem normalizedTranslate_eq_mem_frozenConstraint_of_normalized {z : S} {f : S → ℝ}
    (hf1 : f 1 = 1) (hf : normalizedTranslate z f = f) :
    f ∈ frozenConstraint z (f z) :=
  normalizedTranslate_eq_mem_frozenConstraint (normalizedTranslate_eq_nonzero hf1 hf) hf

theorem normalizedTranslate_eq_mem_frozenSlice {C : Set (S → ℝ)} {z : S} {f : S → ℝ}
    (hfC : f ∈ C) (hf1 : f 1 = 1) (hf : normalizedTranslate z f = f) :
    f ∈ frozenSlice C z (f z) :=
  ⟨hfC, normalizedTranslate_eq_mem_frozenConstraint_of_normalized hf1 hf⟩

theorem exists_finite_multiplicative_slice {K : Set (S → ℝ)}
    (hKcompact : IsCompact K) (hKconvex : Convex ℝ K) (hKne : K.Nonempty)
    (hKnorm : ∀ f ∈ K, f 1 = 1)
    (hKnonzero : ∀ f ∈ K, ∀ z : S, z ≠ 0 → f z ≠ 0)
    (hKmap : ∀ z : S, z ≠ 0 → MapsTo (normalizedTranslate z) K K)
    (t : Finset {z : S // z ≠ 0}) :
    ∃ C : Set (S → ℝ), C ⊆ K ∧ C.Nonempty ∧ IsCompact C ∧ Convex ℝ C ∧
      (∀ z : S, z ≠ 0 → MapsTo (normalizedTranslate z) C C) ∧
      ∀ f ∈ C, ∀ z ∈ t, ∀ x, f (z.val * x) = f z.val * f x := by
  classical
  induction t using Finset.induction_on with
  | empty =>
      exact ⟨K, Subset.rfl, hKne, hKcompact, hKconvex, hKmap, by simp⟩
  | @insert z t hzt ih =>
      obtain ⟨C, hCK, hCne, hCcompact, hCconvex, hCmap, hCt⟩ := ih
      let P : C → C := fun f =>
        ⟨normalizedTranslate z.val f.val, hCmap z.val z.property f.property⟩
      have hP : Continuous P := by
        apply Continuous.subtype_mk
        exact normalizedTranslate_continuousOn z.val
          (fun f hf => hKnonzero f (hCK hf) z.val z.property)
      obtain ⟨g, hg⟩ := compact_convex_fixedPoint_of_continuous
        hCcompact hCconvex hCne P hP
      have hg' : normalizedTranslate z.val g.val = g.val := congrArg Subtype.val hg
      let c : ℝ := g.val z.val
      let D := frozenSlice C z.val c
      have hDC : D ⊆ C := fun _ hf => hf.1
      have hDK : D ⊆ K := hDC.trans hCK
      refine ⟨D, hDK, ?_, frozenSlice_isCompact hCcompact z.val c,
        frozenSlice_convex hCconvex z.val c, ?_, ?_⟩
      · exact ⟨g.val, normalizedTranslate_eq_mem_frozenSlice g.property
          (hKnorm g.val (hCK g.property)) hg'⟩
      · intro w hw
        exact frozenSlice_mapsTo_normalizedTranslate (hCmap w hw)
      · intro f hf w hw x
        rcases Finset.mem_insert.mp hw with rfl | hwt
        · have hfc : f w.val = c := frozenConstraint_value hf.2 (hKnorm f (hDK hf))
          rw [hfc]
          exact hf.2 x
        · exact hCt f (hDC hf) w hwt x

theorem exists_multiplicative_of_invariant_states {K : Set (S → ℝ)}
    (hKcompact : IsCompact K) (hKconvex : Convex ℝ K) (hKne : K.Nonempty)
    (hKnorm : ∀ f ∈ K, f 1 = 1) (hKzero : ∀ f ∈ K, f 0 = 0)
    (hKnonzero : ∀ f ∈ K, ∀ z : S, z ≠ 0 → f z ≠ 0)
    (hKmap : ∀ z : S, z ≠ 0 → MapsTo (normalizedTranslate z) K K) :
    ∃ f ∈ K, ∀ x y, f (x * y) = f x * f y := by
  classical
  let : CompactSpace K := isCompact_iff_compactSpace.mp hKcompact
  let F : {z : S // z ≠ 0} → Set K :=
    fun z => {f | ∀ x, f.val (z.val * x) = f.val z.val * f.val x}
  have hFclosed (z : {z : S // z ≠ 0}) : IsClosed (F z) := by
    change IsClosed {f : K | ∀ x, f.val (z.val * x) = f.val z.val * f.val x}
    simp only [ofPred_forall]
    exact isClosed_iInter fun x =>
      isClosed_eq ((continuous_apply (z.val * x)).comp continuous_subtype_val)
        (((continuous_apply z.val).comp continuous_subtype_val).mul
          ((continuous_apply x).comp continuous_subtype_val))
  have hFfinite (t : Finset {z : S // z ≠ 0}) : (⋂ z ∈ t, F z).Nonempty := by
    obtain ⟨C, hCK, hCne, _, _, _, hCt⟩ := exists_finite_multiplicative_slice
      hKcompact hKconvex hKne hKnorm hKnonzero hKmap t
    obtain ⟨f, hf⟩ := hCne
    refine ⟨⟨f, hCK hf⟩, ?_⟩
    simp only [mem_iInter]
    intro z hz
    exact hCt f hf z hz
  obtain ⟨f, hf⟩ := CompactSpace.iInter_nonempty hFclosed hFfinite
  refine ⟨f.val, f.property, fun x y => ?_⟩
  by_cases hx : x = 0
  · simp [hx, hKzero f.val f.property]
  · exact mem_iInter.mp hf ⟨x, hx⟩ y

theorem normalizedStates_exists_multiplicative [Preorder S]
    (R : S → ℕ) (d : S) (k : ℝ)
    (hunit : ∀ z : S, z ≠ 0 → 1 ≤ z)
    (hmulmono : ∀ z x y : S, x ≤ y → z * x ≤ z * y)
    (hdom : ∀ z x : S, z * x ≤ (R x : S) * z)
    (hne : (normalizedStates (fun x => (R x : ℝ)) d k).Nonempty) :
    ∃ f ∈ normalizedStates (fun x => (R x : ℝ)) d k,
      ∀ x y, f (x * y) = f x * f y := by
  apply exists_multiplicative_of_invariant_states
    (normalizedStates_isCompact _ d k) (normalizedStates_convex _ d k) hne
  · exact fun _ hf => hf.2.1
  · exact fun _ hf => state_zero hf
  · intro f hf z hz
    exact ne_of_gt (lt_of_lt_of_le zero_lt_one (state_one_le hf (hunit z hz)))
  · intro z hz f hf
    exact state_rescale hf z (hunit z hz) (hmulmono z) (hdom z)

theorem exists_monotone_semiringHom_of_normalizedStates [Preorder S]
    (R : S → ℕ) (d : S) (k : ℝ)
    (hunit : ∀ z : S, z ≠ 0 → 1 ≤ z)
    (hmulmono : ∀ z x y : S, x ≤ y → z * x ≤ z * y)
    (hdom : ∀ z x : S, z * x ≤ (R x : S) * z)
    (hne : (normalizedStates (fun x => (R x : ℝ)) d k).Nonempty) :
    ∃ χ : S →+* ℝ, Monotone χ ∧ (∀ x, 0 ≤ χ x ∧ χ x ≤ R x) ∧ k ≤ χ d := by
  obtain ⟨f, hf, hfmul⟩ :=
    normalizedStates_exists_multiplicative R d k hunit hmulmono hdom hne
  let χ : S →+* ℝ :=
    { toFun := f
      map_zero' := state_zero hf
      map_one' := hf.2.1
      map_add' := hf.2.2.1
      map_mul' := hfmul }
  refine ⟨χ, ?_, hf.1, ?_⟩
  · intro x y hxy
    exact hf.2.2.2.1 x y hxy
  · simpa only [χ, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      mul_one, hf.2.1] using hf.2.2.2.2 1

end MatrixMultiplication.AuxiliarySeparation

end

end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.FinitePolyhedron.Voltage.deckAction _root_.OAI.HyperbolicObstruction.FinitePolyhedron.Voltage.totalSpace_t2 _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section

namespace MatrixMultiplication.AuxiliarySeparation

open Set

variable {S : Type*} [CommSemiring S] [Preorder S]

omit [CommSemiring S] [Preorder S] in
theorem statePairing_apply (f : S → ℝ) (v : S →₀ ℤ) :
    statePairing f v = ∑ x ∈ v.support, (v x : ℝ) * f x := by
  simp [statePairing, Finsupp.linearCombination_apply, Finsupp.sum, zsmul_eq_mul]

omit [CommSemiring S] [Preorder S] in
theorem continuous_statePairing (v : S →₀ ℤ) :
    Continuous (fun f : S → ℝ ↦ statePairing f v) := by
  simp only [statePairing_apply]
  exact continuous_finsetSum _ fun x _ ↦ continuous_const.mul (continuous_apply x)

theorem normalizedStates_iff_stateConstraint (R : S → ℕ) (d : S) (k : ℕ)
    (f : S → ℝ) :
    f ∈ normalizedStates (fun x ↦ (R x : ℝ)) d k ↔
      f 1 = 1 ∧ ∀ c : StateConstraint S, 0 ≤ statePairing f (stateConstraintVector R d k c) := by
  classical
  constructor
  · intro hf
    refine ⟨hf.2.1, ?_⟩
    intro c
    cases c with
    | lower x => simpa [stateConstraintVector] using (hf.1 x).1
    | upper x =>
      simp only [stateConstraintVector, map_sub, statePairing_single, Int.cast_natCast,
        Int.cast_one, one_mul, hf.2.1, mul_one, sub_nonneg]
      exact (hf.1 x).2
    | addPos x y => simp [stateConstraintVector, hf.2.2.1]
    | addNeg x y => simp [stateConstraintVector, hf.2.2.1]
    | order x y h => simpa [stateConstraintVector, sub_nonneg] using hf.2.2.2.1 x y h
    | detector x => simpa [stateConstraintVector, sub_nonneg] using hf.2.2.2.2 x
  · rintro ⟨hn, hc⟩
    refine ⟨?_, hn, ?_, ?_, ?_⟩
    · intro x
      constructor
      · simpa [stateConstraintVector] using hc (.lower x)
      · simpa [stateConstraintVector, hn, sub_nonneg] using hc (.upper x)
    · intro x y
      have hp := hc (.addPos x y)
      have hm := hc (.addNeg x y)
      simp [stateConstraintVector] at hp hm
      linarith
    · intro x y hxy
      simpa [stateConstraintVector, sub_nonneg] using hc (.order x y hxy)
    · intro x
      simpa [stateConstraintVector, sub_nonneg] using hc (.detector x)

theorem stateConstraintLower_le_upper (R : S → ℕ)
    (hzero : ∀ x : S, 0 ≤ x) (hbound : ∀ x : S, x ≤ (R x : S))
    (c : StateConstraint S) :
    stateConstraintLower c ≤ stateConstraintUpper R c := by
  cases c with
  | lower x => exact hzero x
  | upper x => exact hbound x
  | order _ _ h => exact h
  | addPos _ _ => exact le_rfl
  | addNeg _ _ => exact le_rfl
  | detector _ => exact le_rfl

theorem stateConstraintVector_completion (R : S → ℕ) (d : S) (k : ℕ)
    (c : StateConstraint S) :
    Finsupp.linearCombination ℤ (Algebra.GrothendieckAddGroup.of (M := S))
        (stateConstraintVector R d k c) =
      Algebra.GrothendieckAddGroup.of (stateConstraintUpper R c) -
        Algebra.GrothendieckAddGroup.of (stateConstraintLower c) +
      Algebra.GrothendieckAddGroup.of (d * stateConstraintDetector c) -
        k • Algebra.GrothendieckAddGroup.of (stateConstraintDetector c) := by
  classical
  have hcast (n : ℕ) : Algebra.GrothendieckAddGroup.of (n : S) =
      n • Algebra.GrothendieckAddGroup.of (1 : S) := by
    rw [← nsmul_one, map_nsmul]
  cases c <;>
    simp [stateConstraintVector, stateConstraintLower, stateConstraintUpper,
      stateConstraintDetector, hcast, Nat.cast_smul_eq_nsmul, map_add] <;> abel

theorem no_stateConstraint_certificate (R : S → ℕ) (d : S) (k : ℕ)
    (hzero : ∀ x : S, 0 ≤ x) (hbound : ∀ x : S, x ≤ (R x : S))
    (hadd : ∀ a b c e : S, a ≤ b → c ≤ e → a + c ≤ b + e)
    (hno : ∀ (D s : S) (m : ℕ), 0 < m →
      ¬D + (m : S) + d * s ≤ D + (k : S) * s)
    {I : Type*} [Fintype I] (cs : I → StateConstraint S) :
    ¬∃ m : ℕ, 0 < m ∧ ∃ n : I → ℕ,
      ∑ i, n i • stateConstraintVector R d k (cs i) =
        -(m : ℤ) • Finsupp.single (1 : S) (1 : ℤ) := by
  classical
  rintro ⟨m, hm, n, hn⟩
  have heq := congrArg
    (Finsupp.linearCombination ℤ (Algebra.GrothendieckAddGroup.of (M := S))) hn
  simp only [map_sum, map_nsmul, map_smul, Finsupp.linearCombination_single,
    one_smul, stateConstraintVector_completion] at heq
  obtain ⟨D, hD⟩ := exists_catalyst_of_completion_sum_eq hadd m k d n
    (fun i ↦ stateConstraintLower (cs i)) (fun i ↦ stateConstraintUpper R (cs i))
    (fun i ↦ stateConstraintDetector (cs i))
    (fun i ↦ stateConstraintLower_le_upper R hzero hbound (cs i)) heq.symm
  exact hno D _ m hm hD

theorem finite_stateConstraint_solution (R : S → ℕ) (d : S) (k : ℕ)
    (hzero : ∀ x : S, 0 ≤ x) (hbound : ∀ x : S, x ≤ (R x : S))
    (hadd : ∀ a b c e : S, a ≤ b → c ≤ e → a + c ≤ b + e)
    (hno : ∀ (D s : S) (m : ℕ), 0 < m →
      ¬D + (m : S) + d * s ≤ D + (k : S) * s)
    {I : Type*} [Fintype I] (cs : I → StateConstraint S) (H : Finset S) (hOne : (1 : S) ∈ H)
    (hH : ∀ i, (stateConstraintVector R d k (cs i)).support ⊆ H) :
    ∃ f : S → ℝ, f 1 = 1 ∧
      (∀ i, 0 ≤ statePairing f (stateConstraintVector R d k (cs i))) ∧
      ∀ x ∉ H, f x = 0 := by
  classical
  let A : I → H → ℤ := fun i j ↦ stateConstraintVector R d k (cs i) j
  let u : H → ℤ := fun j ↦ (Finsupp.single (1 : S) (1 : ℤ)) j
  have hcert : ¬∃ m : ℕ, 0 < m ∧ ∃ n : I → ℕ,
      ∀ j, ∑ i, (n i : ℤ) * A i j = -(m : ℤ) * u j := by
    rintro ⟨m, hm, n, hn⟩
    apply no_stateConstraint_certificate R d k hzero hbound hadd hno cs
    refine ⟨m, hm, n, ?_⟩
    ext x
    by_cases hx : x ∈ H
    · have heq := hn ⟨x, hx⟩
      by_cases hx1 : (1 : S) = x <;>
        simpa [A, u, Finsupp.coe_finsetSum, Finset.sum_apply,
          Finsupp.smul_apply, nsmul_eq_mul, zsmul_eq_mul, Finsupp.single_apply, hx1] using heq
    · have hz : ∀ i, stateConstraintVector R d k (cs i) x = 0 := by
        intro i
        apply Finsupp.notMem_support_iff.mp
        exact fun h ↦ hx (hH i h)
      simp only [Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
        hz, smul_zero, Finset.sum_const_zero]
      have hx1 : x ≠ 1 := by
        rintro rfl
        exact hx hOne
      simp [hx1]
  obtain ⟨L, hLu, hLA⟩ :=
    exists_normalized_nonneg_linear_of_no_nat_certificate A u hcert
  let f := finiteCoordinateState H L
  refine ⟨f, ?_, ?_, ?_⟩
  · have heq := linearCombination_finiteCoordinateState H L
      (Finsupp.single (1 : S) (1 : ℤ))
    simpa [f, u] using heq.trans hLu
  · intro i
    simpa only [statePairing, f, linearCombination_finiteCoordinateState, A] using hLA i
  · intro x hx
    exact finiteCoordinateState_eq_zero_of_not_mem H L hx

theorem bounded_finite_stateConstraint_solution (R : S → ℕ) (d : S) (k : ℕ)
    (hzero : ∀ x : S, 0 ≤ x) (hbound : ∀ x : S, x ≤ (R x : S))
    (hadd : ∀ a b c e : S, a ≤ b → c ≤ e → a + c ≤ b + e)
    (hno : ∀ (D s : S) (m : ℕ), 0 < m →
      ¬D + (m : S) + d * s ≤ D + (k : S) * s)
    (F : Finset (StateConstraint S)) :
    ∃ f : S → ℝ, (∀ x, 0 ≤ f x ∧ f x ≤ R x) ∧ f 1 = 1 ∧
      ∀ c ∈ F, 0 ≤ statePairing f (stateConstraintVector R d k c) := by
  classical
  let H : Finset S := insert 1 (F.biUnion fun c ↦ (stateConstraintVector R d k c).support)
  have hOne : (1 : S) ∈ H := Finset.mem_insert_self _ _
  let cs : F ⊕ (Bool × H) → StateConstraint S
    | .inl c => c
    | .inr (false, x) => .lower x
    | .inr (true, x) => .upper x
  have hH : ∀ i, (stateConstraintVector R d k (cs i)).support ⊆ H := by
    intro i a ha
    cases i with
    | inl c =>
      exact Finset.mem_insert_of_mem
        (Finset.mem_biUnion.mpr ⟨c, c.property, ha⟩)
    | inr i =>
      rcases i with ⟨tag, x⟩
      by_contra hnot
      have ha1 : a ≠ 1 := by
        rintro rfl
        exact hnot hOne
      have hax : a ≠ (x : S) := by
        rintro rfl
        exact hnot x.property
      have ha0 := Finsupp.mem_support_iff.mp ha
      cases tag <;>
        simp [cs, stateConstraintVector, ha1, hax] at ha0
  obtain ⟨f, hf1, hfc, hfzero⟩ :=
    finite_stateConstraint_solution R d k hzero hbound hadd hno cs H hOne hH
  refine ⟨f, ?_, hf1, ?_⟩
  · intro x
    by_cases hx : x ∈ H
    · have hlo := hfc (.inr (false, ⟨x, hx⟩))
      have hhi := hfc (.inr (true, ⟨x, hx⟩))
      constructor
      · simpa [cs, stateConstraintVector] using hlo
      · simpa [cs, stateConstraintVector, hf1, sub_nonneg] using hhi
    · rw [hfzero x hx]
      exact ⟨le_rfl, Nat.cast_nonneg _⟩
  · intro c hc
    exact hfc (.inl ⟨c, hc⟩)

theorem normalizedStates_nonempty_of_no_catalyst (R : S → ℕ) (d : S) (k : ℕ)
    (hzero : ∀ x : S, 0 ≤ x) (hbound : ∀ x : S, x ≤ (R x : S))
    (hadd : ∀ a b c e : S, a ≤ b → c ≤ e → a + c ≤ b + e)
    (hno : ∀ (D s : S) (m : ℕ), 0 < m →
      ¬D + (m : S) + d * s ≤ D + (k : S) * s) :
    (normalizedStates (fun x ↦ (R x : ℝ)) d k).Nonempty := by
  let B : Set (S → ℝ) := {f | ∀ x, 0 ≤ f x ∧ f x ≤ R x}
  let K : Set (S → ℝ) := B ∩ {f | f 1 = 1}
  let t : StateConstraint S → Set (S → ℝ) :=
    fun c ↦ {f | 0 ≤ statePairing f (stateConstraintVector R d k c)}
  have hBcompact : IsCompact B :=
    isCompact_pi_infinite (fun x ↦ isCompact_Icc (a := (0 : ℝ)) (b := (R x : ℝ)))
  have hKcompact : IsCompact K :=
    hBcompact.inter_right (isClosed_eq (continuous_apply 1) continuous_const)
  have htclosed : ∀ c, IsClosed (t c) := fun c ↦
    isClosed_le continuous_const (continuous_statePairing (stateConstraintVector R d k c))
  have hfinite : ∀ F : Finset (StateConstraint S), (K ∩ ⋂ c ∈ F, t c).Nonempty := by
    intro F
    obtain ⟨f, hfb, hf1, hfc⟩ :=
      bounded_finite_stateConstraint_solution R d k hzero hbound hadd hno F
    refine ⟨f, ⟨hfb, hf1⟩, ?_⟩
    simp only [Set.mem_iInter]
    exact hfc
  obtain ⟨f, hfK, hft⟩ := hKcompact.inter_iInter_nonempty t htclosed hfinite
  refine ⟨f, (normalizedStates_iff_stateConstraint R d k f).mpr ?_⟩
  exact ⟨hfK.2, fun c ↦ Set.mem_iInter.mp hft c⟩

end MatrixMultiplication.AuxiliarySeparation

end

end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section

namespace MatrixMultiplication.Foundation.Arithmetic

theorem exists_power_cover {b n : ℕ} (hb : 2 ≤ b) (hn : 1 ≤ n) :
    ∃ k : ℕ, n ≤ b ^ k ∧ b ^ k ≤ b * n := by
  refine ⟨Nat.log b n + 1, (Nat.lt_pow_succ_log_self (by omega) n).le, ?_⟩
  rw [pow_succ']
  exact Nat.mul_le_mul_left b (Nat.pow_log_le_self b (by omega))

theorem geometric_cost_recurrence_bound (x : ℕ → ℝ) (a b d q : ℝ)
    (hx : 0 ≤ x 0) (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (haq : a < q) (hdq : d ≤ q)
    (hstep : ∀ k, x (k + 1) ≤ a * x k + b * d ^ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ k, x k ≤ C * q ^ k := by
  let C := x 0 + b / (q - a) + 1
  have hgap : 0 < q - a := sub_pos.mpr haq
  have hfrac : 0 ≤ b / (q - a) := div_nonneg hb hgap.le
  have hC : 0 < C := by dsimp [C] <;> linarith
  have hcancel : (q - a) * (b / (q - a)) = b := by
    field_simp [ne_of_gt hgap]
  have hCfrac : b / (q - a) ≤ C := by dsimp [C] <;> linarith
  have hcoeff : a * C + b ≤ C * q := by
    have hmul := mul_le_mul_of_nonneg_left hCfrac hgap.le
    rw [hcancel] at hmul
    calc
      a * C + b ≤ a * C + (q - a) * C := add_le_add_right hmul _
      _ = C * q := by ring
  refine ⟨C, hC, ?_⟩
  intro k
  induction k with
  | zero => simp only [pow_zero, mul_one]; dsimp [C] <;> linarith
  | succ k ih =>
    calc
      x (k + 1) ≤ a * x k + b * d ^ k := hstep k
      _ ≤ a * (C * q ^ k) + b * q ^ k :=
        add_le_add (mul_le_mul_of_nonneg_left ih ha)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd hdq k) hb)
      _ = (a * C + b) * q ^ k := by ring
      _ ≤ (C * q) * q ^ k :=
        mul_le_mul_of_nonneg_right hcoeff (pow_nonneg (hd.trans hdq) k)
      _ = C * q ^ (k + 1) := by rw [pow_succ]; ring

end MatrixMultiplication.Foundation.Arithmetic

end

end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section

namespace MatrixMultiplication.Arithmetic

variable {F : Type*} [Field F]

theorem rectangularBlockCost_bound {a b R K : ℕ} (ha : 2 ≤ a)
    {τ ε : ℝ} (hε : 0 < ε)
    (hR : (R : ℝ) ≤ (a : ℝ) ^ τ)
    (hin : (a * b : ℕ) ≤ (a : ℝ) ^ τ)
    (hout : (a : ℝ) ^ (2 : ℕ) ≤ (a : ℝ) ^ τ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t,
      (rectangularBlockCost a b R K t : ℝ) ≤ C * ((a : ℝ) ^ (τ + ε)) ^ t := by
  have haone : 1 < (a : ℝ) := by exact_mod_cast (by omega : 1 < a)
  have hrate : (R : ℝ) < (a : ℝ) ^ (τ + ε) :=
    hR.trans_lt (Real.rpow_lt_rpow_of_exponent_lt haone (by linarith))
  have hlarge : (a : ℝ) ^ τ ≤ (a : ℝ) ^ (τ + ε) :=
    Real.rpow_le_rpow_of_exponent_le haone.le (by linarith)
  have hin0 : (0 : ℝ) ≤ (a * b : ℕ) := Nat.cast_nonneg _
  have hd : 0 ≤ max ((a * b : ℕ) : ℝ) ((a : ℝ) ^ (2 : ℕ)) :=
    hin0.trans (le_max_left _ _)
  apply MatrixMultiplication.Foundation.Arithmetic.geometric_cost_recurrence_bound
    (fun t => (rectangularBlockCost a b R K t : ℝ))
    (R : ℝ) (2 * K) (max ((a * b : ℕ) : ℝ) ((a : ℝ) ^ (2 : ℕ)))
    ((a : ℝ) ^ (τ + ε)) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (by positivity) hd hrate (max_le (hin.trans hlarge) (hout.trans hlarge))
  intro t
  simp only [rectangularBlockCost_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
  have h1 : ((a : ℝ) * (b : ℝ)) ^ t ≤
      max ((a * b : ℕ) : ℝ) ((a : ℝ) ^ (2 : ℕ)) ^ t := by
    apply pow_le_pow_left₀ (by positivity)
    simpa only [Nat.cast_mul] using le_max_left ((a * b : ℕ) : ℝ) ((a : ℝ) ^ (2 : ℕ))
  have h2 : ((a : ℝ) ^ (2 : ℕ)) ^ t ≤
      max ((a * b : ℕ) : ℝ) ((a : ℝ) ^ (2 : ℕ)) ^ t :=
    pow_le_pow_left₀ (sq_nonneg _) (le_max_right _ _) t
  simp only [Nat.cast_mul] at h1 h2
  nlinarith [mul_le_mul_of_nonneg_left (add_le_add h1 h2) (Nat.cast_nonneg K)]

end MatrixMultiplication.Arithmetic

end

end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section

open scoped BigOperators

namespace MatrixMultiplication.Foundation
namespace Tensor

variable {K X Y Z : Type*} [Field K]

theorem RankAtMost.card_le_of_identity {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : Tensor K X Y Z} {r : ℕ} (hT : RankAtMost T r)
    (x : ι → X) (y : ι → Y) (z : ι → Z)
    (hidentity : ∀ i j, T (x i) (y i) (z j) = if i = j then 1 else 0) :
    Fintype.card ι ≤ r := by
  rcases hT with ⟨a, b, c, heq⟩
  let L : Matrix ι (Fin r) K := fun i q => a q (x i) * b q (y i)
  let R : Matrix (Fin r) ι K := fun q j => c q (z j)
  have hmul : L * R = (1 : Matrix ι ι K) := by
    funext i j
    change (∑ q, (a q (x i) * b q (y i)) * c q (z j)) = if i = j then 1 else 0
    calc
      (∑ q, (a q (x i) * b q (y i)) * c q (z j)) = T (x i) (y i) (z j) :=
        (congrFun (congrFun (congrFun heq (x i)) (y i)) (z j)).symm
      _ = _ := hidentity i j
  have hle : (1 : Matrix ι ι K).rank ≤ r := by
    rw [← hmul]
    exact (Matrix.rank_mul_le_left L R).trans (by
      simpa only [Fintype.card_fin] using Matrix.rank_le_card_width L)
  simpa only [Matrix.rank_one] using hle

end Tensor
end MatrixMultiplication.Foundation

end

end OAI
end

section

attribute [-instance] _root_.OAI.BinPackingGames.Foundations.PCP.InitialGraph.vertexNonempty _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.noncentralGrid_nonempty _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1 _root_.OAI.LinearAlgebra.SpectralBooks.UniformDecorations.instNonemptyTag
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

open MatrixMultiplication.Foundation
open scoped BigOperators

section

section Rank

variable {F X Y Z : Type*} [Field F] [Fintype X] [Fintype Y]

theorem tensorRank_le_of_rankAtMost {T : Tensor F X Y Z} {r : ℕ}
    (h : Tensor.RankAtMost T r) : tensorRank T ≤ r := by
  classical
  exact Nat.find_min' (exists_rankAtMost T) h

theorem asymptoticRank_nonneg (T : Tensor F X Y Z) : 0 ≤ asymptoticRank T :=
  le_ciInf (fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)

end Rank

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.BinPackingGames.Foundations.PCP.InitialGraph.vertexNonempty _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.noncentralGrid_nonempty _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1 _root_.OAI.LinearAlgebra.SpectralBooks.UniformDecorations.instNonemptyTag
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

open Filter MatrixMultiplication.Foundation
open scoped Topology

section

theorem tendsto_root_of_submultiplicative (r : ℕ → ℕ)
    (hmul : ∀ m n, r (m + n) ≤ r m * r n) :
    Tendsto (fun n : ℕ => (r (n + 1) : ℝ) ^ ((n + 1 : ℝ)⁻¹)) atTop
      (𝓝 (⨅ n : ℕ, (r (n + 1) : ℝ) ^ ((n + 1 : ℝ)⁻¹))) := by
  let root (n : ℕ) := (r (n + 1) : ℝ) ^ ((n + 1 : ℝ)⁻¹)
  change Tendsto root atTop (𝓝 (⨅ n, root n))
  have hnonneg n : 0 ≤ root n := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hbdd : BddBelow (Set.range root) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact hnonneg n
  by_cases hz : ∃ k, r k = 0
  · obtain ⟨k, hk⟩ := hz
    have heq (n : ℕ) (hn : k ≤ n) : root n = 0 := by
      have h := hmul k (n + 1 - k)
      rw [show k + (n + 1 - k) = n + 1 by omega, hk, zero_mul, Nat.le_zero] at h
      simp [root, h, Real.zero_rpow (by positivity : ((n + 1 : ℝ)⁻¹) ≠ 0)]
    have hinf : (⨅ n, root n) = 0 :=
      le_antisymm ((ciInf_le hbdd k).trans_eq (heq k le_rfl)) (le_ciInf hnonneg)
    rw [hinf]
    exact tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨k, fun n hn => (heq n hn).symm⟩)
  · push Not at hz
    have hpos (n : ℕ) : (0 : ℝ) < r n := by exact_mod_cast Nat.pos_of_ne_zero (hz n)
    let u (n : ℕ) := Real.log (r n)
    have hsub : Subadditive u := by
      intro m n
      dsimp [u]
      rw [← Real.log_mul (hpos m).ne' (hpos n).ne']
      apply Real.log_le_log (hpos _)
      exact_mod_cast hmul m n
    have hu : BddBelow (Set.range fun n : ℕ => u n / n) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨n, rfl⟩
      exact div_nonneg (Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero (hz n))) (Nat.cast_nonneg _)
    have hroot n : root n = Real.exp (u (n + 1) / (n + 1)) := by
      dsimp only [root]
      rw [Real.rpow_def_of_pos (hpos _)]
      rfl
    have hlim : Tendsto root atTop (𝓝 (Real.exp hsub.lim)) := by
      have h := (Real.continuous_exp.continuousAt.tendsto.comp
        ((hsub.tendsto_lim hu).comp (tendsto_add_atTop_nat 1)))
      simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one, ← hroot] using h
    have hinf : (⨅ n, root n) = Real.exp hsub.lim := by
      refine le_antisymm (ge_of_tendsto' hlim (ciInf_le hbdd)) (le_ciInf fun n => ?_)
      rw [hroot, Real.exp_le_exp]
      simpa only [Nat.cast_succ] using
        hsub.lim_le_div hu (Nat.succ_ne_zero n)
    rwa [hinf]

variable {F X Y Z : Type*} [Field F] [Fintype X] [Fintype Y]

theorem tensorRank_power_add_le (T : Tensor F X Y Z) (m n : ℕ) :
    tensorRank (Tensor.power T (m + n)) ≤
      tensorRank (Tensor.power T m) * tensorRank (Tensor.power T n) := by
  have h := ((rankAtMost_tensorRank (Tensor.power T m)).product
    (rankAtMost_tensorRank (Tensor.power T n))).pullback
    (splitPowerWord m n) (splitPowerWord m n) (splitPowerWord m n)
  apply tensorRank_le_of_rankAtMost
  have heq : Tensor.power T (m + n) = Tensor.pullback
      (splitPowerWord m n) (splitPowerWord m n) (splitPowerWord m n)
      (Tensor.product (Tensor.power T m) (Tensor.power T n)) := by
    funext x y z
    exact Fin.prod_univ_add (fun i => T (x i) (y i) (z i))
  rw [heq]
  exact h

theorem tendsto_tensorRank_power_root (T : Tensor F X Y Z) :
    Tendsto (fun n : ℕ => (tensorRank (Tensor.power T n) : ℝ) ^ ((n : ℝ)⁻¹)) atTop
      (𝓝 (asymptoticRank T)) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  simpa only [Nat.cast_add, Nat.cast_one, asymptoticRank] using
    tendsto_root_of_submultiplicative (fun n => tensorRank (Tensor.power T n))
      (tensorRank_power_add_le T)

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.BinPackingGames.Foundations.PCP.InitialGraph.vertexNonempty _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.noncentralGrid_nonempty _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1 _root_.OAI.LinearAlgebra.SpectralBooks.UniformDecorations.instNonemptyTag
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

open MatrixMultiplication.Foundation Filter
open scoped Topology

section

variable {F K X Y Z : Type*} [Field F] [Field K] [Algebra F K]

theorem power_scalarExtension (T : Tensor F X Y Z) (n : ℕ) :
    Tensor.power (fun x y z => algebraMap F K (T x y z)) n =
      fun x y z => algebraMap F K (Tensor.power T n x y z) := by
  funext x y z
  simp [Tensor.power]

theorem rankAtMost_of_finiteExtension [FiniteDimensional F K] {T : Tensor F X Y Z}
    {r : ℕ} (h : Tensor.RankAtMost (fun x y z => algebraMap F K (T x y z)) r) :
    Tensor.RankAtMost T (r * (Module.finrank F K) ^ 2) := by
  classical
  let d := Module.finrank F K
  let b := Module.finBasis F K
  obtain ⟨P, hP⟩ := (Algebra.linearMap F K).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (FaithfulSMul.algebraMap_injective F K))
  obtain ⟨A, B, C, hABC⟩ := h
  let a (j : Fin r × Fin d × Fin d) (x : X) := b.repr (A j.1 x) j.2.1
  let a' (j : Fin r × Fin d × Fin d) (y : Y) := b.repr (B j.1 y) j.2.2
  let c (j : Fin r × Fin d × Fin d) (z : Z) := P (b j.2.1 * b j.2.2 * C j.1 z)
  have hterm (i : Fin r) (x : X) (y : Y) (z : Z) :
      P (Tensor.rankOne (A i) (B i) (C i) x y z) =
      ∑ j : Fin d, ∑ k : Fin d, Tensor.rankOne (a (i,j,k)) (a' (i,j,k)) (c (i,j,k)) x y z := by
    unfold Tensor.rankOne
    conv_lhs => rw [← b.sum_repr (A i x), ← b.sum_repr (B i y)]
    simp only [Finset.sum_mul, Finset.mul_sum, map_sum, a, a', c,
      smul_mul_assoc, mul_smul_comm, map_smul, smul_eq_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp only [mul_left_comm]
    rfl
  have heq : T = fun x y z => ∑ j, Tensor.rankOne (a j) (a' j) (c j) x y z := by
    funext x y z
    have he := LinearMap.congr_fun hP (T x y z)
    change P (algebraMap F K (T x y z)) = T x y z at he
    rw [← he, congrFun (congrFun (congrFun hABC x) y) z, map_sum]
    simp only [Fintype.sum_prod_type, hterm]
  rw [heq]
  simpa only [Fintype.card_prod, Fintype.card_fin, sq, d] using
    Tensor.rankAtMost_sum_rankOne a a' c

variable [Fintype X] [Fintype Y]

theorem asymptoticRank_le_of_power_bound (T : Tensor F X Y Z) {C r : ℕ}
    (hC : 0 < C) (h : ∀ n : ℕ, tensorRank (Tensor.power T n) ≤ C * r ^ n) :
    asymptoticRank T ≤ r := by
  have hc : Tendsto (fun n : ℕ => (C : ℝ) ^ ((n : ℝ)⁻¹)) atTop (𝓝 1) := by
    have hcont := Real.continuousAt_const_rpow (a := (C : ℝ)) (b := 0) (by positivity)
    simpa only [Real.rpow_zero, Function.comp_def] using
      hcont.tendsto.comp (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  have hlim := hc.mul_const (r : ℝ)
  rw [one_mul] at hlim
  apply le_of_tendsto_of_tendsto (tendsto_tensorRank_power_root T) hlim
  filter_upwards [eventually_ne_atTop (0 : ℕ)] with n hn
  calc
    (tensorRank (Tensor.power T n) : ℝ) ^ ((n : ℝ)⁻¹) ≤
        ((C : ℝ) * (r : ℝ) ^ n) ^ ((n : ℝ)⁻¹) :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast h n) (by positivity)
    _ = (C : ℝ) ^ ((n : ℝ)⁻¹) * r := by
      rw [Real.mul_rpow (by positivity) (by positivity), Real.pow_rpow_inv_natCast (by positivity) hn]

theorem asymptoticRank_le_of_finiteExtension [FiniteDimensional F K] {T : Tensor F X Y Z}
    {r : ℕ} (h : Tensor.RankAtMost (fun x y z => algebraMap F K (T x y z)) r) :
    asymptoticRank T ≤ r := by
  apply asymptoticRank_le_of_power_bound T (C := (Module.finrank F K) ^ 2)
    (pow_pos Module.finrank_pos 2)
  intro n
  have hpow := h.power n
  rw [power_scalarExtension] at hpow
  simpa only [mul_comm] using tensorRank_le_of_rankAtMost (rankAtMost_of_finiteExtension hpow)

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.BinPackingGames.Foundations.PCP.InitialGraph.vertexNonempty _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.FinitePolyhedron.Voltage.totalSpace_t2 _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.noncentralGrid_nonempty _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1 _root_.OAI.LinearAlgebra.SpectralBooks.UniformDecorations.instNonemptyTag
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

open Filter MatrixMultiplication.Foundation
open scoped Topology

section

variable {F X Y Z : Type*} [Field F] [Fintype X] [Fintype Y]

theorem tensorRank_power_power (T : Tensor F X Y Z) (n k : ℕ) :
    tensorRank (Tensor.power (Tensor.power T n) k) = tensorRank (Tensor.power T (k * n)) := by
  have heq : Tensor.power (Tensor.power T n) k = Tensor.pullback
      (flattenWord k n) (flattenWord k n) (flattenWord k n) (Tensor.power T (k * n)) := by
    funext x y z
    simp only [Tensor.power, Tensor.pullback]
    rw [← Fintype.prod_prod_type']
    exact finProdFinEquiv.symm.prod_comp
      (fun i : Fin k × Fin n => T (x i.1 i.2) (y i.1 i.2) (z i.1 i.2)) |>.symm
  apply le_antisymm
  · rw [heq]
    exact tensorRank_le_of_rankAtMost ((rankAtMost_tensorRank _).pullback _ _ _)
  · apply tensorRank_le_of_rankAtMost
    have h := (rankAtMost_tensorRank (Tensor.power (Tensor.power T n) k)).pullback
      (flattenWord k n).symm (flattenWord k n).symm (flattenWord k n).symm
    convert h using 1
    all_goals try with_reducible_and_instances rfl
    funext x y z
    simp [heq, Tensor.pullback]

private theorem tensorRank_power_zero (T : Tensor F X Y Z) :
    tensorRank (Tensor.power T 0) = 1 := by
  apply le_antisymm
  · apply tensorRank_le_of_rankAtMost
    convert Tensor.rankOne_rankAtMost (fun _ => (1 : F)) (fun _ => (1 : F)) (fun _ => (1 : F))
      using 1
    all_goals try with_reducible_and_instances rfl
    funext x y z
    simp [Tensor.rankOne, Tensor.power]
  · by_contra! h
    have hz := rankAtMost_tensorRank (Tensor.power T 0)
    rw [show tensorRank (Tensor.power T 0) = 0 by omega] at hz
    obtain ⟨_, _, _, hzero⟩ := hz
    have he := congrFun (congrFun (congrFun hzero Fin.elim0) Fin.elim0) Fin.elim0
    simp [Tensor.power] at he

theorem asymptoticRank_power (T : Tensor F X Y Z) (n : ℕ) :
    asymptoticRank (Tensor.power T n) = asymptoticRank T ^ n := by
  apply tendsto_nhds_unique (tendsto_tensorRank_power_root _)
  by_cases hn : n = 0
  · subst n
    simp [tensorRank_power_power, tensorRank_power_zero]
  · have hseq : Tendsto (fun k : ℕ => k * n) atTop atTop := by
      apply tendsto_atTop_mono (f := id) _ tendsto_id
      intro k
      exact Nat.le_mul_of_pos_right k (Nat.pos_of_ne_zero hn)
    apply (((tendsto_tensorRank_power_root T).comp hseq).pow n).congr
    intro k
    simp only [Function.comp_apply, tensorRank_power_power, Nat.cast_mul]
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    congr 1
    rw [mul_inv_rev]
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    field_simp

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.FinitePolyhedron.Voltage.deckAction _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open MatrixMultiplication.Foundation

section

theorem exists_finiteDimensional_rankAtMost {F K X Y Z : Type*}
    [Field F] [Field K] [Algebra F K] [Algebra.IsAlgebraic F K]
    [Finite X] [Finite Y] [Finite Z] {T : Tensor F X Y Z} {r : ℕ}
    (h : Tensor.RankAtMost (fun x y z => algebraMap F K (T x y z)) r) :
    ∃ S : IntermediateField F K, FiniteDimensional F S ∧
      Tensor.RankAtMost (fun x y z => algebraMap F S (T x y z)) r := by
  rcases h with ⟨a, b, c, h⟩
  let coeff : Fin r × (X ⊕ Y ⊕ Z) → K :=
    fun p => p.2.elim (a p.1) (Sum.elim (b p.1) (c p.1))
  let S := IntermediateField.adjoin F (Set.range coeff)
  have hmem (i : Fin r) (j : X ⊕ Y ⊕ Z) : coeff (i, j) ∈ S :=
    IntermediateField.subset_adjoin F _ ⟨(i, j), rfl⟩
  refine ⟨S, IntermediateField.finiteDimensional_adjoin
    (fun x _ => (Algebra.IsAlgebraic.isAlgebraic (R := F) x).isIntegral), ?_⟩
  refine ⟨fun i x => ⟨a i x, hmem i (.inl x)⟩,
    fun i y => ⟨b i y, hmem i (.inr (.inl y))⟩,
    fun i z => ⟨c i z, hmem i (.inr (.inr z))⟩, ?_⟩
  funext x y z
  apply Subtype.ext
  simpa [Tensor.rankOne, IntermediateField.coe_sum] using congrFun (congrFun (congrFun h x) y) z

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.FinitePolyhedron.Voltage.deckAction _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open MatrixMultiplication.Foundation

section

variable {F K X Y Z : Type*} [Field F] [Field K] [Algebra F K]

variable [Fintype X] [Fintype Y]

theorem asymptoticRank_map_le (T : Tensor F X Y Z) :
    asymptoticRank (fun x y z => algebraMap F K (T x y z)) ≤ asymptoticRank T := by
  let U := fun x y z => algebraMap F K (T x y z)
  apply le_ciInf
  intro n
  have h := tensorRank_le_of_rankAtMost
    ((rankAtMost_tensorRank (Tensor.power T (n+1))).map (algebraMap F K))
  rw [← power_scalarExtension] at h
  apply (ciInf_le (f := fun k : ℕ => (tensorRank (Tensor.power U (k+1)) : ℝ) ^ ((k+1:ℝ)⁻¹))
    ⟨0, by rintro _ ⟨k, rfl⟩; positivity⟩ n).trans
  apply Real.rpow_le_rpow (by positivity) _ (by positivity)
  exact_mod_cast h

theorem asymptoticRank_map_eq_of_isAlgebraic [Algebra.IsAlgebraic F K] [Finite Z]
    (T : Tensor F X Y Z) :
    asymptoticRank (fun x y z => algebraMap F K (T x y z)) = asymptoticRank T := by
  apply le_antisymm (asymptoticRank_map_le T)
  apply le_ciInf
  intro n
  let U := fun x y z => algebraMap F K (T x y z)
  let r := tensorRank (Tensor.power U (n+1))
  have h : Tensor.RankAtMost (fun x y z => algebraMap F K (Tensor.power T (n+1) x y z)) r := by
    rw [← power_scalarExtension]
    exact rankAtMost_tensorRank _
  obtain ⟨S, hS, hfin⟩ := exists_finiteDimensional_rankAtMost h
  have hle := asymptoticRank_le_of_finiteExtension hfin
  rw [asymptoticRank_power] at hle
  have hroot := Real.rpow_le_rpow (pow_nonneg (asymptoticRank_nonneg T) (n+1)) hle
    (inv_nonneg.mpr (Nat.cast_nonneg (n+1)))
  rw [Real.pow_rpow_inv_natCast (asymptoticRank_nonneg _) (Nat.succ_ne_zero n)] at hroot
  simpa only [Nat.cast_add, Nat.cast_one] using hroot

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open MatrixMultiplication.Foundation

section

variable {F E : Type*} [Field F] [Field E] [Algebra F E]
variable (K : Type*) [Field K] [Algebra F K] [IsAlgClosed K]

theorem exists_specialization {V : Type*} [Finite V] (a : V → E) :
    ∃ b : V → K, ∀ p : MvPolynomial V F, MvPolynomial.aeval a p = 0 →
      MvPolynomial.aeval b p = 0 := by
  let I := MvPolynomial.vanishingIdeal F {a}
  obtain ⟨J, hJ, hIJ⟩ := Ideal.exists_le_maximal I (Ideal.IsPrime.ne_top (inferInstance : I.IsPrime))
  obtain ⟨b, hb⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal K hJ
  refine ⟨b, fun p hp ↦ (MvPolynomial.mem_vanishingIdeal_singleton_iff b p).mp ?_⟩
  rw [← hb]
  exact hIJ ((MvPolynomial.mem_vanishingIdeal_singleton_iff a p).mpr hp)

theorem rankAtMost_of_extension_to_algClosed {X Y Z : Type*}
    [Finite X] [Finite Y] [Finite Z] {T : Tensor F X Y Z} {r : ℕ}
    (h : Tensor.RankAtMost (fun x y z ↦ algebraMap F E (T x y z)) r) :
    Tensor.RankAtMost (fun x y z ↦ algebraMap F K (T x y z)) r := by
  classical
  obtain ⟨A, B, C, habc⟩ := h
  let v : Fin r × (X ⊕ Y ⊕ Z) → E := fun p ↦ p.2.elim (A p.1) (Sum.elim (B p.1) (C p.1))
  obtain ⟨w, hw⟩ := exists_specialization (F := F) K v
  refine ⟨fun i x ↦ w (i, .inl x), fun i y ↦ w (i, .inr (.inl y)),
    fun i z ↦ w (i, .inr (.inr z)), ?_⟩
  funext x y z
  let p : MvPolynomial (Fin r × (X ⊕ Y ⊕ Z)) F := MvPolynomial.C (T x y z) - ∑ i,
    MvPolynomial.X (i, .inl x) * MvPolynomial.X (i, .inr (.inl y)) * MvPolynomial.X (i, .inr (.inr z))
  have hp : MvPolynomial.aeval v p = 0 := by
    simpa [p, v, Tensor.rankOne, sub_eq_zero] using congrFun (congrFun (congrFun habc x) y) z
  simpa [p, Tensor.rankOne, sub_eq_zero] using hw p hp

theorem asymptoticRank_map_eq {X Y Z : Type*} [Fintype X] [Fintype Y] [Finite Z]
    (T : Tensor F X Y Z) :
    asymptoticRank (fun x y z ↦ algebraMap F E (T x y z)) = asymptoticRank T := by
  apply le_antisymm (asymptoticRank_map_le T)
  rw [← asymptoticRank_map_eq_of_isAlgebraic (K := AlgebraicClosure F) T]
  apply le_ciInf
  intro n
  let U := fun x y z ↦ algebraMap F E (T x y z)
  let V := fun x y z ↦ algebraMap F (AlgebraicClosure F) (T x y z)
  have h : Tensor.RankAtMost (fun x y z ↦ algebraMap F E (Tensor.power T (n + 1) x y z))
      (tensorRank (Tensor.power U (n + 1))) := by
    rw [← power_scalarExtension (K := E)]
    exact rankAtMost_tensorRank _
  have hV := rankAtMost_of_extension_to_algClosed (AlgebraicClosure F) h
  have hle : tensorRank (Tensor.power V (n + 1)) ≤ tensorRank (Tensor.power U (n + 1)) := by
    apply tensorRank_le_of_rankAtMost
    rw [← power_scalarExtension (K := AlgebraicClosure F)] at hV
    exact hV
  apply (ciInf_le (f := fun k : ℕ ↦ (tensorRank (Tensor.power V (k+1)) : ℝ) ^ ((k+1:ℝ)⁻¹))
    ⟨0, by rintro _ ⟨k, rfl⟩; positivity⟩ n).trans
  exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hle) (by positivity)

theorem asymptoticRank_matrixTensor_baseChange (F E : Type*) [Field F] [Field E] [Algebra F E]
    (a b c : ℕ) : asymptoticRank (matrixTensor E a b c) = asymptoticRank (matrixTensor F a b c) := by
  convert asymptoticRank_map_eq (E := E) (matrixTensor F a b c) using 2
  all_goals try with_reducible_and_instances rfl
  funext x y z
  simp only [matrixTensor, Tensor.matrixCoefficients]
  split <;> simp

theorem asymptoticRank_matrixTensor_eq_of_ringChar_eq (F E : Type*) [Field F] [Field E]
    (hchar : ringChar F = ringChar E) (a b c : ℕ) :
    asymptoticRank (matrixTensor F a b c) = asymptoticRank (matrixTensor E a b c) := by
  by_cases hzero : ringChar F = 0
  · let : CharZero F := (CharP.ringChar_zero_iff_CharZero F).mp hzero
    let : CharZero E := (CharP.ringChar_zero_iff_CharZero E).mp (hchar.symm.trans hzero)
    exact (asymptoticRank_matrixTensor_baseChange ℚ F a b c).trans
      (asymptoticRank_matrixTensor_baseChange ℚ E a b c).symm
  · let : Fact (ringChar F).Prime := ⟨(CharP.char_is_prime_or_zero F (ringChar F)).resolve_right hzero⟩
    let : CharP E (ringChar F) := ringChar.eq_iff.mp hchar.symm
    let : Algebra (ZMod (ringChar F)) E := ZMod.algebra _ _
    let : Algebra (ZMod (ringChar F)) F := ZMod.algebra _ _
    exact (asymptoticRank_matrixTensor_baseChange (ZMod (ringChar F)) F a b c).trans
      (asymptoticRank_matrixTensor_baseChange (ZMod (ringChar F)) E a b c).symm

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.FinitePolyhedron.Voltage.deckAction _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem exists_centered_affinePatch {C : Set E} (hC : Convex ℝ C) (hne : C.Nonempty) :
    ∃ i : (affineSpan ℝ C).direction →ᵃⁱ[ℝ] E,
      C ⊆ range i ∧ (0 : (affineSpan ℝ C).direction) ∈ interior (i ⁻¹' C) := by
  let A := affineSpan ℝ C
  obtain ⟨x, hx⟩ := hne
  let : Nonempty A := ⟨⟨x, subset_affineSpan ℝ C hx⟩⟩
  obtain ⟨_, ⟨z, hz, rfl⟩⟩ := Set.Nonempty.intrinsicInterior hC (show C.Nonempty from ⟨x, hx⟩)
  let e : A.direction ≃ᵃⁱ[ℝ] A := AffineIsometryEquiv.vaddConst ℝ z
  let i := A.subtypeₐᵢ.comp e.toAffineIsometry
  refine ⟨i, ?_, ?_⟩
  · intro y hy
    let y' : A := ⟨y, subset_affineSpan ℝ C hy⟩
    obtain ⟨v, hv⟩ := e.surjective y'
    exact ⟨v, congrArg Subtype.val hv⟩
  · let B : Set A := Subtype.val ⁻¹' C
    change 0 ∈ interior (e.toHomeomorph ⁻¹' B)
    rw [← e.toHomeomorph.preimage_interior]
    change e 0 ∈ interior B
    simpa [e] using hz

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology RealInnerProductSpace Classical

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem support_insert (S : Finset E) (hS : S.Nonempty) (v u : E) :
    support (insert v S) (Finset.insert_nonempty v S) u =
      max ⟪u, v⟫ (support S hS u) :=
  Finset.sup'_insert hS _

theorem support_nonneg_of_zero_mem {S : Finset E} (h0 : 0 ∈ S) (u : E) :
    0 ≤ support S ⟨0, h0⟩ u := by
  simpa only [support, inner_zero_right] using S.le_sup' (fun x ↦ ⟪u, x⟫) h0

theorem mem_normalConeAtZero_iff {S : Finset E} (h0 : 0 ∈ S) (u : E) :
    u ∈ normalConeAtZero S ↔ support S ⟨0, h0⟩ u = 0 := by
  change (∀ x ∈ S, ⟪u, x⟫ ≤ 0) ↔ _
  rw [← Finset.sup'_le_iff ⟨0, h0⟩ (fun x ↦ ⟪u, x⟫)]
  exact ⟨(le_antisymm · (support_nonneg_of_zero_mem h0 u)), Eq.le⟩

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] in
theorem measurableSet_normalConeAtZero (S : Finset E) : MeasurableSet (normalConeAtZero S) := by
  have heq : normalConeAtZero S = ⋂ x ∈ (S : Set E), {u : E | ⟪u, x⟫ ≤ 0} := by
    ext
    simp [normalConeAtZero]
  rw [heq]
  exact .biInter S.countable_toSet fun x _ ↦
    measurableSet_le (f := fun u : E ↦ ⟪u, x⟫) (by fun_prop) measurable_const

theorem meanWidth_insert_smul_sub (S : Finset E) (hS : S.Nonempty) (v : E)
    {a : ℝ} (ha : 0 ≤ a) :
    meanWidth (insert v (S.image (a • ·))) (Finset.insert_nonempty _ _) -
      meanWidth (S.image (a • ·)) (hS.image _) =
    Real.sqrt (2 * Real.pi) *
      ∫ u, max (⟪u, v⟫ - a * support S hS u) 0 ∂stdGaussian E := by
  unfold meanWidth
  rw [← mul_sub, ← integral_sub (integrable_support _ _) (integrable_support _ _)]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  simp only [support_insert _ (hS.image _), support_smul S hS u ha]
  rcases le_total ⟪u, v⟫ (a * support S hS u) with h | h
  · simp [max_eq_right h, max_eq_right (sub_nonpos.mpr h)]
  · simp [max_eq_left h, max_eq_left (sub_nonneg.mpr h)]

private theorem tendsto_max_sub_mul (b : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun a : ℝ ↦ max (b - a * s) 0) atTop
      (𝓝 (if s = 0 then max b 0 else 0)) := by
  by_cases h : s = 0
  · simp [h]
  · simp only [h, ite_false, if_false]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (b / s)] with a ha
    exact (max_eq_right (sub_nonpos.mpr ((div_le_iff₀ (lt_of_le_of_ne hs (Ne.symm h))).mp ha))).symm

theorem tendsto_meanWidth_insert_smul_sub {S : Finset E} (h0 : 0 ∈ S) (v : E) :
    Tendsto (fun a : ℝ ↦
      meanWidth (insert v (S.image (a • ·))) (Finset.insert_nonempty _ _) -
        meanWidth (S.image (a • ·)) (Finset.Nonempty.image ⟨0, h0⟩ _)) atTop
      (𝓝 (Real.sqrt (2 * Real.pi) *
        ∫ u in normalConeAtZero S, max ⟪u, v⟫ 0 ∂stdGaussian E)) := by
  have hS : S.Nonempty := ⟨0, h0⟩
  have hv : Integrable (fun u : E ↦ ⟪u, v⟫) (stdGaussian E) :=
    (IsGaussian.integrable_fun_id (μ := stdGaussian E)).inner_const v
  rw [← integral_indicator (measurableSet_normalConeAtZero S)]
  apply Filter.Tendsto.congr' _ (tendsto_const_nhds.mul
    (tendsto_integral_filter_of_dominated_convergence (fun u : E ↦ max ⟪u, v⟫ 0)
      (μ := stdGaussian E) (F := fun (a : ℝ) u ↦ max (⟪u, v⟫ - a * support S hS u) 0)
      ?_ ?_ (hv.sup (integrable_const 0)) ?_))
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with a ha
    exact (meanWidth_insert_smul_sub S hS v ha).symm
  · exact .of_forall fun a ↦
      ((hv.sub ((integrable_support S hS).const_mul a)).sup (integrable_const 0)).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with a ha
    refine ae_of_all _ fun u ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le_max (sub_le_self _ (mul_nonneg ha (support_nonneg_of_zero_mem h0 u))) le_rfl
  · refine ae_of_all _ fun u ↦ ?_
    simpa only [Set.indicator_apply, mem_normalConeAtZero_iff h0] using
      tendsto_max_sub_mul ⟪u, v⟫ (support_nonneg_of_zero_mem h0 u)

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.FinitePolyhedron.Voltage.deckAction _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open MeasureTheory ProbabilityTheory Metric
open scoped ENNReal RealInnerProductSpace
section

open AffineBernstein
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem meanWidth_translate [DecidableEq E] (T : Finset E) (hT : T.Nonempty) (a : E) :
    meanWidth (T.image (· + a)) (hT.image _) = meanWidth T hT := by
  have heq (u : E) : support (T.image (· + a)) (hT.image _) u =
      support T hT u + ⟪u, a⟫ := by
    simp only [support, Finset.sup'_image, Function.comp_apply, inner_add_right,
      Finset.sup'_add]
  have hlin : (∫ u, ⟪u, a⟫ ∂stdGaussian E) = 0 := by
    simpa only [innerSL_apply_apply, real_inner_comm a] using
      integral_strongDual_stdGaussian (innerSL ℝ a)
  simp only [meanWidth, heq, integral_add (integrable_support T hT)
    ((IsGaussian.integrable_fun_id (μ := stdGaussian E)).inner_const a), hlin, add_zero]

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

theorem meanWidth_linearIsometry [DecidableEq F] (i : E →ₗᵢ[ℝ] F)
    (T : Finset E) (hT : T.Nonempty) :
    meanWidth (T.image i) (hT.image _) = meanWidth T hT := by
  let p := ContinuousLinearMap.adjoint i.toContinuousLinearMap
  have hmap : (stdGaussian F).map p = stdGaussian E := by
    apply Measure.ext_of_charFun
    funext t
    rw [charFun_apply, integral_map p.continuous.aemeasurable (by fun_prop)]
    simp only [p, ContinuousLinearMap.adjoint_inner_left]
    change charFun (stdGaussian F) (i t) = charFun (stdGaussian E) t
    simp [charFun_stdGaussian]
  have heq (u : F) : support (T.image i) (hT.image _) u = support T hT (p u) := by
    simp only [support, Finset.sup'_image, Function.comp_apply, p,
      ContinuousLinearMap.adjoint_inner_left, LinearIsometry.coe_toContinuousLinearMap]
  have h := integral_map p.continuous.aemeasurable
    (f := support T hT) (μ := stdGaussian F) (by
      rw [hmap]
      exact (integrable_support T hT).aestronglyMeasurable)
  rw [hmap] at h
  simp only [meanWidth, heq, h]

theorem meanWidth_affineIsometry [DecidableEq F] (i : E →ᵃⁱ[ℝ] F)
    (T : Finset E) (hT : T.Nonempty) :
    meanWidth (T.image i) (hT.image _) = meanWidth T hT := by
  have heq : T.image i = (T.image i.linearIsometry).image (· + i 0) := by
    rw [Finset.image_image]
    apply Finset.image_congr
    intro x _
    simpa using i.map_vadd (0 : E) x
  rw [show meanWidth (T.image i) (hT.image _) =
      meanWidth ((T.image i.linearIsometry).image (· + i 0)) ((hT.image _).image _) by simp only [← heq],
    meanWidth_translate _ (hT.image _) _, meanWidth_linearIsometry i.linearIsometry T hT]

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.unit_weight_loads
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter
open scoped BigOperators Topology
noncomputable section

theorem heightDenom_pos (a : Fin 3 → ℝ) : 0 < ∑ i, Real.sqrt (1 + a i ^ 2) - 1 := by
  have h i : 1 ≤ Real.sqrt (1 + a i ^ 2) := by
    exact (Real.le_sqrt (by norm_num) (by positivity)).mpr (by nlinarith [sq_nonneg (a i)])
  rw [Fin.sum_univ_three]
  linarith [h 0, h 1, h 2]

theorem HeightTest.mono {m : Fin 3 → ℝ} {L U : ℝ} (h : HeightTest m L) (hLU : L ≤ U) :
    HeightTest m U := by
  intro a ha
  exact (h a ha).trans (mul_le_mul_of_nonneg_right hLU (heightDenom_pos a).le)

private theorem le_at_right_endpoint {f g : ℝ → ℝ} {x : ℝ}
    (hf : Continuous f) (hg : Continuous g) (h : ∀ y, x < y → f y ≤ g y) : f x ≤ g x := by
  apply le_of_tendsto_of_tendsto (b := 𝓝[>] x) hf.continuousAt.continuousWithinAt
    hg.continuousAt.continuousWithinAt
  filter_upwards [self_mem_nhdsWithin] with y hy using h y hy

theorem HeightTest.nonnegHeights {m : Fin 3 → ℝ} {L : ℝ} (h : HeightTest m L)
    (a : Fin 3 → ℝ) (ha : ∀ i, 0 ≤ a i) :
    ∑ i, a i * m i ≤ L * (∑ i, Real.sqrt (1 + a i ^ 2) - 1) := by
  let f (t : ℝ) := ∑ i, (a i + t) * m i
  let g (t : ℝ) := L * (∑ i, Real.sqrt (1 + (a i + t) ^ 2) - 1)
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hg : Continuous g := by dsimp [g]; fun_prop
  have bound : f 0 ≤ g 0 := le_at_right_endpoint hf hg
    (fun t ht => h (fun i => a i + t) (fun i => add_pos_of_nonneg_of_pos (ha i) ht))
  simpa [f, g] using bound

theorem HeightTest.nonneg {m : Fin 3 → ℝ} {L : ℝ} (h : HeightTest m L) : 0 ≤ L := by
  have hzero := h.nonnegHeights (fun _ => 0) (fun _ => le_rfl)
  norm_num [Fin.sum_univ_three] at hzero
  linarith

theorem HeightTest.load_le {m : Fin 3 → ℝ} {L : ℝ} (h : HeightTest m L) (i : Fin 3) :
    m i ≤ L := by
  by_contra! hsmall
  let x := (2 * L + 1) / (m i - L)
  have hx : 0 < x := div_pos (by linarith [h.nonneg]) (sub_pos.mpr hsmall)
  have hax := h.nonnegHeights (fun j => if j = i then x else 0)
    (fun j => by split <;> positivity)
  have hbound : x * m i ≤ L * (Real.sqrt (1 + x ^ 2) + 1) := by
    fin_cases i <;> simp [Fin.sum_univ_three] at hax ⊢ <;> linarith
  have hs : Real.sqrt (1 + x ^ 2) ≤ 1 + x := by
    apply Real.sqrt_le_iff.mpr
    constructor <;> nlinarith
  have hden : x * (m i - L) = 2 * L + 1 := div_mul_cancel₀ _ (sub_ne_zero.mpr hsmall.ne')
  nlinarith [mul_le_mul_of_nonneg_left hs h.nonneg]

private theorem minimizing_height {p b : ℝ} (hb : 0 ≤ b) (hbp : b < p) :
    let r := Real.sqrt (p ^ 2 - b ^ 2)
    p * Real.sqrt (1 + (b / r) ^ 2) - (b / r) * b = r := by
  dsimp only
  let r := Real.sqrt (p ^ 2 - b ^ 2)
  have hdiff : 0 < p ^ 2 - b ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr hbp) (show 0 < p + b by linarith)]
  have hr : 0 < r := Real.sqrt_pos.2 hdiff
  have hrsq : r ^ 2 = p ^ 2 - b ^ 2 := Real.sq_sqrt hdiff.le
  have hs : Real.sqrt (1 + (b / r) ^ 2) = p / r := by
    apply (Real.sqrt_eq_iff_eq_sq (by positivity) (div_nonneg (hb.trans hbp.le) hr.le)).mpr
    field_simp
    nlinarith
  change p * Real.sqrt (1 + (b / r) ^ 2) - (b / r) * b = r
  rw [hs]
  field_simp
  nlinarith

theorem HeightTest.radicalTest {m : Fin 3 → ℝ} {L : ℝ} (h : HeightTest m L)
    (hm : ∀ i, 0 ≤ m i) : RadicalTest m L := by
  refine ⟨h.load_le, ?_⟩
  apply le_at_right_endpoint (f := id) (g := fun p => ∑ i, Real.sqrt (p ^ 2 - m i ^ 2))
    continuous_id (by fun_prop)
  intro p hp
  let a i := m i / Real.sqrt (p ^ 2 - m i ^ 2)
  have htest := (h.mono hp.le).nonnegHeights a (fun i => div_nonneg (hm i) (Real.sqrt_nonneg _))
  have hmin : ∀ i, p * Real.sqrt (1 + a i ^ 2) - a i * m i = Real.sqrt (p ^ 2 - m i ^ 2) :=
    fun i => minimizing_height (hm i) (lt_of_le_of_lt (h.load_le i) hp)
  change p ≤ _
  simp only [← hmin, Finset.sum_sub_distrib, ← Finset.mul_sum]
  linarith

theorem RadicalTest.heightTest {m : Fin 3 → ℝ} {L : ℝ} (h : RadicalTest m L)
    (hm : ∀ i, 0 ≤ m i) : HeightTest m L := by
  intro a ha
  have hL := (hm 0).trans (h.1 0)
  have hterm (i) : a i * m i + Real.sqrt (L ^ 2 - m i ^ 2) ≤
      L * Real.sqrt (1 + a i ^ 2) := by
    let r := Real.sqrt (L ^ 2 - m i ^ 2)
    have hr : r ^ 2 = L ^ 2 - m i ^ 2 := Real.sq_sqrt (by
      nlinarith [mul_nonneg (sub_nonneg.mpr (h.1 i)) (add_nonneg hL (hm i))])
    have hs : Real.sqrt (1 + a i ^ 2) ^ 2 = 1 + a i ^ 2 := Real.sq_sqrt (by positivity)
    change a i * m i + r ≤ _
    apply le_of_sq_le_sq _ (mul_nonneg hL (Real.sqrt_nonneg _))
    calc
      (a i * m i + r) ^ 2 ≤ (a i * m i + r) ^ 2 + (a i * r - m i) ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
      _ = (a i ^ 2 + 1) * (m i ^ 2 + r ^ 2) := by ring
      _ = _ := by rw [hr, mul_pow, hs]; ring
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hterm i)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  linarith [h.2]

theorem square_lower_bound {L : ℝ} (h : RadicalTest (fun _ => 2) L) :
    3 / Real.sqrt 2 ≤ L := by
  have hL : 2 ≤ L := h.1 0
  have hrad := h.2
  simp only [Fin.sum_univ_three] at hrad
  have hsq := Real.sq_sqrt (show 0 ≤ L ^ 2 - 2 ^ 2 by nlinarith [sq_nonneg (L - 2)])
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  apply (div_le_iff₀ (Real.sqrt_pos.2 (by norm_num))).mpr
  apply le_of_sq_le_sq _ (mul_nonneg (by linarith) (Real.sqrt_nonneg _))
  rw [mul_pow, h2]
  nlinarith [sq_le_sq' (by linarith [Real.sqrt_nonneg (L ^ 2 - 2 ^ 2)] :
    -(3 * Real.sqrt (L ^ 2 - 2 ^ 2)) ≤ L) (by linarith : L ≤ 3 * Real.sqrt (L ^ 2 - 2 ^ 2))]

theorem loads_nonneg {w12 w23 w31 : ℝ} (h12 : 0 ≤ w12) (h23 : 0 ≤ w23)
    (h31 : 0 ≤ w31) (i : Fin 3) : 0 ≤ loads w12 w23 w31 i := by
  fin_cases i <;> dsimp [loads] <;> positivity

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter
open scoped Topology

noncomputable section

theorem wireDimension_pos {N : ℕ} (hN : 0 < N) (w : ℝ) : 0 < wireDimension N w := by
  exact Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (by exact_mod_cast hN) _)

theorem wireDimension_log_ge {N : ℕ} (hN : 0 < N) (w : ℝ) :
    w * Real.logb 2 N ≤ Real.logb 2 (wireDimension N w) := by
  have h : 0 < (N : ℝ) := by exact_mod_cast hN
  rw [← Real.logb_rpow_eq_mul_logb_of_pos h]
  exact Real.logb_le_logb_of_le (by norm_num) (Real.rpow_pos_of_pos h w) (Nat.le_ceil _)

theorem dyadic_wireDimension_log_ge (k : ℕ) (w : ℝ) :
    (k : ℝ) * w ≤ Real.logb 2 (wireDimension (2 ^ k) w) := by
  have h := wireDimension_log_ge (N := 2 ^ k) (by positivity) w
  push_cast at h
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one, mul_comm] at h
  exact h

theorem wireDimension_le {N : ℕ} (hN : 1 ≤ N) {w : ℝ} (hw : 0 ≤ w) :
    (wireDimension N w : ℝ) ≤ 2 * (N : ℝ) ^ w := by
  have hp : 1 ≤ (N : ℝ) ^ w := Real.one_le_rpow (by exact_mod_cast hN) hw
  unfold wireDimension
  linarith [Nat.ceil_lt_add_one (zero_le_one.trans hp)]

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.unit_weight_loads
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators

noncomputable section

theorem dyadic_load_le (k : ℕ) (w12 w23 w31 : ℝ) (i : Fin 3) :
    (k : ℝ) * loads w12 w23 w31 i ≤ scaledLoads (2 ^ k) w12 w23 w31 i := by
  fin_cases i <;> dsimp [scaledLoads, loads] <;> rw [mul_add] <;>
    exact add_le_add (dyadic_wireDimension_log_ge _ _) (dyadic_wireDimension_log_ge _ _)

theorem le_of_dyadic_log_bound {u τ : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ,
      (k : ℝ) * u ≤ Real.logb 2 (C * ((2 ^ k : ℕ) : ℝ) ^ (τ + ε))) : u ≤ τ := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨C, hC, hk⟩ := h ε hε
  by_contra! hlt
  obtain ⟨k, hlarge⟩ := exists_lt_nsmul (sub_pos.mpr hlt) (Real.logb 2 C)
  rw [nsmul_eq_mul] at hlarge
  have hbound := hk k
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_mul hC.ne' (by positivity),
    Real.logb_rpow_eq_mul_logb_of_pos (by positivity), Real.logb_pow,
    Real.logb_self_eq_one (by norm_num), mul_one] at hbound
  nlinarith only [hlarge, hbound]

theorem heightTest_of_polynomial_bound {w12 w23 w31 τ : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      HeightTest (scaledLoads N w12 w23 w31) (Real.logb 2 (C * (N : ℝ) ^ (τ + ε)))) :
    HeightTest (loads w12 w23 w31) τ := by
  intro a ha
  let M := ∑ i, a i * loads w12 w23 w31 i
  let D := ∑ i, Real.sqrt (1 + a i ^ 2) - 1
  have hD : 0 < D := heightDenom_pos a
  change M ≤ τ * D
  apply (div_le_iff₀ hD).mp
  apply le_of_dyadic_log_bound
  intro ε hε
  obtain ⟨C, hC, hN⟩ := h ε hε
  refine ⟨C, hC, fun k => ?_⟩
  rw [← mul_div_assoc, div_le_iff₀ hD]
  have hstep : (k : ℝ) * M ≤ ∑ i, a i * scaledLoads (2 ^ k) w12 w23 w31 i := by
    dsimp only [M]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (dyadic_load_le k _ _ _ i) (ha i).le
  exact hstep.trans (hN (2 ^ k) (Nat.one_le_pow _ _ (by decide)) a ha)

theorem heightTest_sInf {m : Fin 3 → ℝ} {S : Set ℝ} (hS : S.Nonempty)
    (h : ∀ τ ∈ S, HeightTest m τ) : HeightTest m (sInf S) := by
  intro a ha
  have hD := heightDenom_pos a
  apply (div_le_iff₀ hD).mp
  exact le_csInf hS fun τ hτ => (div_le_iff₀ hD).mpr (h τ hτ a ha)

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.RationalMatrixAlgorithm.cost_ofDivisionFree _root_.OAI.LinearAlgebra.SpectralBooks.RationalProgram.value_ofDivisionFree _root_.OAI.MatrixMultiplication.Arithmetic.MatrixAlgorithm.pad_cost_eq _root_.OAI.MatrixMultiplication.Arithmetic.RecursiveBlock.Family.cost_ofMatrix
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Arithmetic MvPolynomial
open scoped BigOperators

noncomputable section

variable {F I : Type*} [Field F]

theorem registerPolynomial_compile (e : Expression F I) :
    registerPolynomial e.compile.program e.compile.output = expressionPolynomial e := by
  induction e <;> simp_all [Expression.compile, expressionPolynomial, gatePolynomial,
    registerPolynomial_append_old, registerPolynomial_append_new]

private theorem registerPolynomial_compileFinFamily (n : ℕ) (f : Fin n → Expression F I)
    (i : Fin n) :
    registerPolynomial (Expression.compileFinFamily n f).program
      ((Expression.compileFinFamily n f).output i) = expressionPolynomial (f i) := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [Expression.compileFinFamily, registerPolynomial_append_old, registerPolynomial_compile]
    · simp [Expression.compileFinFamily, registerPolynomial_append_new, ih]

theorem registerPolynomial_compileFamily {O : Type*} [Fintype O]
    (f : O → Expression F I) (i : O) :
    registerPolynomial (Expression.compileFamily f).program ((Expression.compileFamily f).output i)
      = expressionPolynomial (f i) := by
  simp [Expression.compileFamily, registerPolynomial_compileFinFamily]

theorem expressionPolynomial_sumFin {n : ℕ} (f : Fin n → Expression F I) :
    expressionPolynomial (Expression.sumFin f) = ∑ i, expressionPolynomial (f i) := by
  induction n with
  | zero => simp [Expression.sumFin, expressionPolynomial]
  | succ n ih => simp [Expression.sumFin, expressionPolynomial, ih, Fin.sum_univ_succ]

theorem formalCorrect_naiveAlgorithm (F : Type*) [Field F] (a b c : ℕ) :
    FormalCorrect (naiveAlgorithm (F := F) a b c) := by
  intro i k
  simp [naiveAlgorithm, registerPolynomial_compileFamily, naiveEntry, expressionPolynomial_sumFin,
    expressionPolynomial]

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.RationalProgram.cost_ofDivisionFree _root_.OAI.LinearAlgebra.SpectralBooks.RationalProgram.valid_ofDivisionFree _root_.OAI.LinearAlgebra.SpectralBooks.RationalProgram.value_ofDivisionFree _root_.OAI.MatrixMultiplication.Arithmetic.Gate.cost_mapInput _root_.OAI.MatrixMultiplication.Arithmetic.Gate.cost_mapSource _root_.OAI.MatrixMultiplication.Arithmetic.Gate.eval_mapInput _root_.OAI.MatrixMultiplication.Arithmetic.Gate.eval_mapSource _root_.OAI.MatrixMultiplication.Arithmetic.Program.cost_mapInput _root_.OAI.MatrixMultiplication.Arithmetic.Program.cost_mapSource _root_.OAI.MatrixMultiplication.Arithmetic.Program.eval_mapInput _root_.OAI.MatrixMultiplication.Arithmetic.Program.eval_mapSource
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Arithmetic Foundation MvPolynomial
open scoped BigOperators
noncomputable section

variable {F A B I R : Type*} [Field F]

omit [Field F] in
theorem multiplicationCount_le_cost {r : ℕ} (p : Program F I r) :
    multiplicationCount p ≤ p.cost := by
  induction p with
  | nil => rfl
  | step p g ih => cases g <;> simp [multiplicationCount, Gate.cost] <;> omega

private theorem mixedPart_mul (p q : InputPoly F A B) (x : A) (y : B) :
    mixedPart (p * q) x y =
      constantCoeff q * mixedPart p x y + constantCoeff p * mixedPart q x y +
        leftPart p x * rightPart q y + leftPart q x * rightPart p y := by
  simp only [mixedPart, leftPart, rightPart, pderiv_mul, map_add, map_mul]
  ring

private theorem mixedPart_X (s : A ⊕ B) (x : A) (y : B) :
    mixedPart (X s : InputPoly F A B) x y = 0 := by
  classical
  by_cases h : s = Sum.inl x
  · subst s
    simp [mixedPart]
  · simp [mixedPart, pderiv_X_of_ne h]

private theorem inProductSpan_add {r : ℕ} {a : Fin r → A → F} {b : Fin r → B → F}
    {p q : InputPoly F A B} (hp : InProductSpan a b p) (hq : InProductSpan a b q) :
    InProductSpan a b (p + q) := by
  obtain ⟨c, hc⟩ := hp
  obtain ⟨d, hd⟩ := hq
  refine ⟨c + d, fun x y => ?_⟩
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, ← hc, ← hd, mixedPart, map_add]

private theorem inProductSpan_sub {r : ℕ} {a : Fin r → A → F} {b : Fin r → B → F}
    {p q : InputPoly F A B} (hp : InProductSpan a b p) (hq : InProductSpan a b q) :
    InProductSpan a b (p - q) := by
  obtain ⟨c, hc⟩ := hp
  obtain ⟨d, hd⟩ := hq
  refine ⟨c - d, fun x y => ?_⟩
  simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, ← hc, ← hd, mixedPart, map_sub]

private theorem inProductSpan_insert {r : ℕ} {a : Fin r → A → F} {b : Fin r → B → F}
    {p : InputPoly F A B} (hp : InProductSpan a b p) (u : A → F) (v : B → F) :
    InProductSpan (Fin.cons u a) (Fin.cons v b) p := by
  obtain ⟨c, hc⟩ := hp
  refine ⟨Fin.cons 0 c, fun x y => ?_⟩
  simp [Fin.sum_univ_succ, hc]

private theorem inProductSpan_mul {r : ℕ} {a : Fin r → A → F} {b : Fin r → B → F}
    {p q : InputPoly F A B} (hp : InProductSpan a b p) (hq : InProductSpan a b q) :
    InProductSpan (Fin.cons (leftPart p) (Fin.cons (leftPart q) a))
      (Fin.cons (rightPart q) (Fin.cons (rightPart p) b)) (p * q) := by
  obtain ⟨c, hc⟩ := hp
  obtain ⟨d, hd⟩ := hq
  refine ⟨Fin.cons 1 (Fin.cons 1 (fun t => constantCoeff q * c t + constantCoeff p * d t)),
    fun x y => ?_⟩
  simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_one, mixedPart_mul,
    hc, hd, Finset.mul_sum, mul_add, Finset.sum_add_distrib]
  ring_nf

private theorem registerProducts {r : ℕ} (p : Program F (A ⊕ B) r) :
    ∃ (a : Fin (2 * multiplicationCount p) → A → F) (b : Fin (2 * multiplicationCount p) → B → F),
      ∀ i, InProductSpan a b (registerPolynomial p i) := by
  induction p with
  | nil => exact ⟨Fin.elim0, Fin.elim0, fun i => i.elim0⟩
  | step p g ih =>
    obtain ⟨a, b, hab⟩ := ih
    cases g with
    | constant z =>
      refine ⟨a, b, Fin.cases ?_ hab⟩
      refine ⟨0, fun x y => ?_⟩
      simp [gatePolynomial, mixedPart]
    | input s =>
      refine ⟨a, b, Fin.cases ?_ hab⟩
      refine ⟨0, fun x y => ?_⟩
      simp [gatePolynomial, mixedPart_X]
    | add i j => exact ⟨a, b, Fin.cases (inProductSpan_add (hab i) (hab j)) hab⟩
    | sub i j => exact ⟨a, b, Fin.cases (inProductSpan_sub (hab i) (hab j)) hab⟩
    | mul i j =>
      simp only [multiplicationCount]
      refine ⟨_, _, Fin.cases (inProductSpan_mul (hab i) (hab j)) (fun k => ?_)⟩
      exact inProductSpan_insert (inProductSpan_insert (hab k) _ _) _ _

private theorem matrixEntry_mixedPart {a b c : ℕ} (i : Fin a) (k : Fin c)
    (x : Fin a × Fin b) (y : Fin b × Fin c) :
    mixedPart (∑ j : Fin b, X (Sum.inl (i,j)) * X (Sum.inr (j,k)) : InputPoly F _ _) x y =
      matrixTensor F b c a x y (k, i) := by
  classical
  rcases x with ⟨u, v⟩
  rcases y with ⟨w, z⟩
  simp [mixedPart, map_sum, pderiv_X, Pi.single_apply, apply_ite,
    Tensor.matrixCoefficients, Prod.ext_iff, ite_and, eq_comm]
  split_ifs <;> simp_all

theorem matrixTensor_rank_le_twice_multiplicationCount {a b c : ℕ} {P : MatrixAlgorithm F a b c}
    (h : FormalCorrect P) : tensorRank (matrixTensor F b c a) ≤ 2 * multiplicationCount P.program := by
  classical
  obtain ⟨u, v, huv⟩ := registerProducts P.program
  choose w hw using huv
  apply tensorRank_le_of_rankAtMost
  refine ⟨u, v, fun t z => w (P.output z.2 z.1) t, ?_⟩
  funext x y z
  rw [← matrixEntry_mixedPart, ← h z.2 z.1]
  exact hw _ _ _

theorem matrixTensor_rank_le_twice_cost {a b c : ℕ} {P : MatrixAlgorithm F a b c}
    (h : FormalCorrect P) : tensorRank (matrixTensor F b c a) ≤ 2 * P.cost :=
  (matrixTensor_rank_le_twice_multiplicationCount h).trans
    (Nat.mul_le_mul_left 2 (multiplicationCount_le_cost _))

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Foundation.Tensor

variable {K A B C : Type*} [CommSemiring K] [DecidableEq A] [DecidableEq B] [DecidableEq C]

theorem matrixMinor₃ (j : B) :
    Matrix.of (fun z z' : C × A =>
      matrixCoefficients (K := K) A B C (z'.2, j) (j, z'.1) z) = 1 := by
  ext z z'
  simp only [Matrix.of_apply, matrixCoefficients, Matrix.one_apply, Prod.ext_iff]
  by_cases hc : z.1 = z'.1 <;> by_cases ha : z.2 = z'.2 <;> simp_all [eq_comm]

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

section

open MatrixMultiplication.Foundation

section Finite

variable {F A B C : Type*} [Field F] [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq A] [DecidableEq B] [DecidableEq C]

omit [Fintype B] in
private theorem card_last_le_rank {r : ℕ} (b : B)
    (h : Tensor.RankAtMost (Tensor.matrixCoefficients (K := F) A B C) r) :
    Fintype.card C * Fintype.card A ≤ r := by
  rw [← Fintype.card_prod]
  apply h.card_le_of_identity (fun i : C × A => (i.2, b)) (fun i => (b, i.1)) id
  intro i j
  have hh := congrFun (congrFun (matrixMinor₃ (K := F) (A := A) (C := C) b) j) i
  simpa [Matrix.one_apply, eq_comm] using hh

theorem matrixCoefficients_flattenings {r : ℕ} (a : A) (b : B) (c : C)
    (h : Tensor.RankAtMost (Tensor.matrixCoefficients (K := F) A B C) r) :
    max (Fintype.card A * Fintype.card B)
      (max (Fintype.card B * Fintype.card C) (Fintype.card C * Fintype.card A)) ≤ r := by
  exact max_le (card_last_le_rank c (Tensor.matrixCoefficients_cyclic_rank h))
    (max_le (card_last_le_rank a
      (Tensor.matrixCoefficients_cyclic_rank (Tensor.matrixCoefficients_cyclic_rank h)))
      (card_last_le_rank b h))

end Finite

variable (F : Type*) [Field F] {n12 n23 n31 : ℕ}

theorem matrix_power_rankAtMost (s : ℕ) :
    Tensor.RankAtMost (Tensor.matrixCoefficients (K := F)
      (Fin s → Fin n31) (Fin s → Fin n12) (Fin s → Fin n23))
      (tensorRank (Tensor.power (matrixTensor F n12 n23 n31) s)) := by
  have h := (rankAtMost_tensorRank (Tensor.power (matrixTensor F n12 n23 n31) s)).pullback
    (fun x : (Fin s → Fin n31) × (Fin s → Fin n12) => fun i => (x.1 i, x.2 i))
    (fun y : (Fin s → Fin n12) × (Fin s → Fin n23) => fun i => (y.1 i, y.2 i))
    (fun z : (Fin s → Fin n23) × (Fin s → Fin n31) => fun i => (z.1 i, z.2 i))
  convert h using 1
  all_goals try with_reducible_and_instances rfl
  funext x y z
  exact (Tensor.matrixCoefficients_power s x y z).symm

theorem matrix_flattening_le_tensorRank (h12 : 0 < n12) (h23 : 0 < n23) (h31 : 0 < n31) :
    max (n31 * n12) (max (n12 * n23) (n23 * n31)) ≤
      tensorRank (matrixTensor F n12 n23 n31) := by
  simpa using matrixCoefficients_flattenings
    (F := F) (⟨0, h31⟩ : Fin n31) (⟨0, h12⟩ : Fin n12) (⟨0, h23⟩ : Fin n23)
    (rankAtMost_tensorRank (matrixTensor F n12 n23 n31))

theorem matrix_flattening_le_asymptoticRank (h12 : 0 < n12) (h23 : 0 < n23) (h31 : 0 < n31) :
    (max (n31 * n12) (max (n12 * n23) (n23 * n31)) : ℕ) ≤
      asymptoticRank (matrixTensor F n12 n23 n31) := by
  apply le_ciInf
  intro s
  have h := matrixCoefficients_flattenings
    (fun _ => (⟨0, h31⟩ : Fin n31)) (fun _ => (⟨0, h12⟩ : Fin n12))
    (fun _ => (⟨0, h23⟩ : Fin n23)) (matrix_power_rankAtMost F (s + 1))
  simp only [Fintype.card_pi_const, Fintype.card_fin, ← mul_pow] at h
  apply (Real.le_rpow_inv_iff_of_pos (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (show 0 < (s : ℝ) + 1 by positivity)).mpr
  rw [← Nat.cast_succ, Real.rpow_natCast]
  have hm (a b : ℕ) : max a b ^ (s+1) = max (a ^ (s+1)) (b ^ (s+1)) :=
    (pow_left_mono (n := s+1)).map_max
  have hh : max (n31 * n12) (max (n12 * n23) (n23 * n31)) ^ (s+1) ≤
      tensorRank (Tensor.power (matrixTensor F n12 n23 n31) (s+1)) := by
    simpa only [hm] using h
  exact_mod_cast hh

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.RationalMatrixAlgorithm.cost_ofDivisionFree _root_.OAI.MatrixMultiplication.Arithmetic.MatrixAlgorithm.pad_cost_eq _root_.OAI.MatrixMultiplication.Arithmetic.RecursiveBlock.Family.cost_ofMatrix
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open MatrixMultiplication.Arithmetic

noncomputable section

theorem formalAdmissibleExponent_naive (F : Type*) [Field F] {w12 w23 w31 : ℝ}
    (h12 : 0 ≤ w12) (h23 : 0 ≤ w23) (h31 : 0 ≤ w31) :
    FormalAdmissibleExponent F w12 w23 w31 (w12 + w23 + w31) := by
  intro ε hε
  refine ⟨16, by norm_num, ?_⟩
  intro N hN
  refine ⟨Arithmetic.naiveAlgorithm _ _ _, formalCorrect_naiveAlgorithm F _ _ _, ?_⟩
  rw [Arithmetic.naiveAlgorithm_cost]
  push_cast
  have h : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  calc
    _ ≤ 2 * (2 * (N : ℝ) ^ w31) * (2 * (N : ℝ) ^ w12) * (2 * (N : ℝ) ^ w23) := by
      gcongr <;> apply wireDimension_le hN <;> assumption
    _ = 16 * (N : ℝ) ^ (w12 + w23 + w31) := by
      rw [Real.rpow_add (zero_lt_one.trans_le h), Real.rpow_add (zero_lt_one.trans_le h)]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le h (le_add_of_nonneg_right hε.le)) (by norm_num)

theorem formalOmega_admissible (F : Type*) [Field F] {w12 w23 w31 : ℝ}
    (h12 : 0 ≤ w12) (h23 : 0 ≤ w23) (h31 : 0 ≤ w31) :
    FormalAdmissibleExponent F w12 w23 w31 (formalOmega F w12 w23 w31) := by
  intro ε hε
  let S := {τ : ℝ | FormalAdmissibleExponent F w12 w23 w31 τ}
  have hS : S.Nonempty := ⟨_, formalAdmissibleExponent_naive F h12 h23 h31⟩
  obtain ⟨τ, hτ, hclose⟩ := exists_lt_of_csInf_lt hS
    (lt_add_of_pos_right (sInf S) (half_pos hε))
  obtain ⟨C, hC, hbound⟩ := hτ (ε / 2) (half_pos hε)
  refine ⟨C, hC, fun N hN => ?_⟩
  obtain ⟨P, hP, hcost⟩ := hbound N hN
  refine ⟨P, hP, hcost.trans (mul_le_mul_of_nonneg_left ?_ hC.le)⟩
  apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN)
  change τ + ε / 2 ≤ sInf S + ε
  linarith

theorem FormalAdmissibleExponent.rank_growth {F : Type*} [Field F] {w12 w23 w31 τ : ℝ}
    (hτ : FormalAdmissibleExponent F w12 w23 w31 τ) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      (tensorRank (matrixTensor F (wireDimension N w12) (wireDimension N w23)
        (wireDimension N w31)) : ℝ) ≤ C * (N : ℝ) ^ (τ + ε) := by
  obtain ⟨C, hC, hc⟩ := hτ ε hε
  refine ⟨2 * C, by positivity, ?_⟩
  intro N hN
  obtain ⟨P, hP, hcost⟩ := hc N hN
  calc
    _ ≤ (2 : ℝ) * P.cost := by exact_mod_cast matrixTensor_rank_le_twice_cost hP
    _ ≤ 2 * (C * (N : ℝ) ^ (τ + ε)) := by linarith only [hcost]
    _ = _ := by ring

theorem matrixTensor_rank_pos (F : Type*) [Field F] {x y z : ℕ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) : 0 < tensorRank (matrixTensor F x y z) :=
  (Nat.mul_pos hz hx).trans_le ((le_max_left _ _).trans (matrix_flattening_le_tensorRank F hx hy hz))

theorem matrix_load_le_log_tensorRank (F : Type*) [Field F] {x y z : ℕ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (i : Fin 3) :
    loads (Real.logb 2 x) (Real.logb 2 y) (Real.logb 2 z) i ≤
      Real.logb 2 (tensorRank (matrixTensor F x y z)) := by
  let r := tensorRank (matrixTensor F x y z)
  have hlog {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hprod : a * b ≤ r) :
      Real.logb 2 a + Real.logb 2 b ≤ Real.logb 2 r := by
    rw [← Real.logb_mul (by positivity : (a : ℝ) ≠ 0) (by positivity : (b : ℝ) ≠ 0)]
    apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
    exact_mod_cast hprod
  obtain ⟨h₁, h₂, h₃⟩ := (max_le_iff.mp (matrix_flattening_le_tensorRank F hx hy hz)).imp_right
    max_le_iff.mp
  fin_cases i
  · exact hlog hz hx h₁
  · exact hlog hx hy h₂
  · exact hlog hy hz h₃

theorem FormalAdmissibleExponent.load_le {F : Type*} [Field F] {w12 w23 w31 τ : ℝ}
    (hτ : FormalAdmissibleExponent F w12 w23 w31 τ) (i : Fin 3) : loads w12 w23 w31 i ≤ τ := by
  apply le_of_dyadic_log_bound
  intro ε hε
  obtain ⟨C, hC, hbound⟩ := hτ.rank_growth ε hε
  refine ⟨C, hC, fun k => ?_⟩
  have hdim (w : ℝ) := wireDimension_pos (N := 2 ^ k) (by positivity) w
  apply (dyadic_load_le k _ _ _ i).trans
  apply (matrix_load_le_log_tensorRank F (hdim w12) (hdim w23) (hdim w31) i).trans
  exact Real.logb_le_logb_of_le (by norm_num)
    (by exact_mod_cast matrixTensor_rank_pos F (hdim w12) (hdim w23) (hdim w31))
    (hbound _ (Nat.one_le_pow _ _ (by decide)))

private theorem loads_nonnegative {u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    ∀ i, 0 ≤ loads u v w i := by
  intro i
  fin_cases i <;> dsimp [loads] <;> positivity

section RankBound

variable {F : Type*} [Field F]
variable (hfinite : ∀ (x y z : ℕ), 0 < x → 0 < y → 0 < z →
  RadicalTest (loads (Real.logb 2 x) (Real.logb 2 y) (Real.logb 2 z))
    (Real.logb 2 (tensorRank (matrixTensor F x y z))))

include hfinite

private theorem heightTest_of_matrix_rank_growth {w12 w23 w31 τ : ℝ}
    (hgrowth : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      (tensorRank (matrixTensor F (wireDimension N w12) (wireDimension N w23)
        (wireDimension N w31)) : ℝ) ≤ C * (N : ℝ) ^ (τ + ε)) :
    HeightTest (loads w12 w23 w31) τ := by
  apply heightTest_of_polynomial_bound
  intro ε hε
  obtain ⟨C, hC, hc⟩ := hgrowth ε hε
  refine ⟨C, hC, ?_⟩
  intro N hN
  have hdim (w : ℝ) := wireDimension_pos (N := N) (by omega) w
  have hlog (w : ℝ) : 0 ≤ Real.logb 2 (wireDimension N w) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast hdim w)
  have htest := (hfinite _ _ _ (hdim w12) (hdim w23) (hdim w31)).heightTest
    (loads_nonnegative (hlog _) (hlog _) (hlog _))
  apply htest.mono
  exact Real.logb_le_logb_of_le (by norm_num)
    (by exact_mod_cast matrixTensor_rank_pos F (hdim w12) (hdim w23) (hdim w31)) (hc N hN)

theorem radicalTest_sInf_of_matrix_rank_growth {w12 w23 w31 : ℝ}
    (h12 : 0 ≤ w12) (h23 : 0 ≤ w23) (h31 : 0 ≤ w31) {S : Set ℝ} (hS : S.Nonempty)
    (hgrowth : ∀ τ ∈ S, ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      (tensorRank (matrixTensor F (wireDimension N w12) (wireDimension N w23)
        (wireDimension N w31)) : ℝ) ≤ C * (N : ℝ) ^ (τ + ε)) :
    RadicalTest (loads w12 w23 w31) (sInf S) :=
  (heightTest_sInf hS fun τ hτ => heightTest_of_matrix_rank_growth hfinite (hgrowth τ hτ)).radicalTest
    (loads_nonnegative h12 h23 h31)

theorem formalOmega_radicalTest_of_rank_bound {w12 w23 w31 : ℝ}
    (h12 : 0 ≤ w12) (h23 : 0 ≤ w23) (h31 : 0 ≤ w31) :
    RadicalTest (loads w12 w23 w31) (formalOmega F w12 w23 w31) := by
  apply radicalTest_sInf_of_matrix_rank_growth hfinite h12 h23 h31
    (S := {τ | FormalAdmissibleExponent F w12 w23 w31 τ}) ⟨_, formalAdmissibleExponent_naive F h12 h23 h31⟩
  exact fun _ hτ => hτ.rank_growth

theorem formalOmega_square_lower_bound_of_rank_bound :
    3 / Real.sqrt 2 ≤ formalOmega F 1 1 1 := by
  apply square_lower_bound
  simpa only [unit_weight_loads] using formalOmega_radicalTest_of_rank_bound hfinite
    (show (0 : ℝ) ≤ 1 by norm_num) (show (0 : ℝ) ≤ 1 by norm_num) (show (0 : ℝ) ≤ 1 by norm_num)

end RankBound
end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.FinitePolyhedron.Voltage.deckAction _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Real Filter
open scoped Topology

private theorem log_factorial_upper {n : ℕ} (hn : 0 < n) :
    log n.factorial ≤ n * log n - n + 1 + log n / 2 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have h := Stirling.log_stirlingSeq'_antitone (Nat.zero_le j)
  change log (Stirling.stirlingSeq (j+1)) ≤ log (Stirling.stirlingSeq 1) at h
  rw [Stirling.log_stirlingSeq_formula, Stirling.stirlingSeq_one,
      log_div (exp_pos 1).ne' (by positivity), log_exp, log_sqrt (by norm_num)] at h
  rw [log_div (by positivity) (exp_pos 1).ne', log_exp, log_mul (by norm_num) (by positivity)] at h
  linarith

theorem balanced_logb_lower {R k N : ℕ} (hR : 0 < R) (hk : 0 < k)
    (hN : N * k.factorial ^ R = (R * k).factorial) :
    (R : ℝ) * k * logb 2 R - R * (1 / log 2 + logb 2 k / 2) ≤ logb 2 N := by
  have hNpos : 0 < N := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at hN
    exact Nat.factorial_ne_zero _ hN.symm
  have hreal : (N : ℝ) * (k.factorial : ℝ) ^ R = ((R*k).factorial : ℝ) := by
    exact_mod_cast hN
  have hlog := congrArg log hreal
  rw [log_mul (by positivity) (by positivity), log_pow] at hlog
  have lo := Stirling.le_log_factorial_stirling (Nat.mul_pos hR hk).ne'
  have hmk : 0 ≤ log ((R*k : ℕ) : ℝ) := log_nonneg (by exact_mod_cast Nat.mul_pos hR hk)
  have hpi : 0 ≤ log (2 * π) := log_nonneg (by linarith [Real.two_le_pi])
  have a : ((R*k : ℕ) : ℝ) * log ((R*k : ℕ) : ℝ) - ((R*k : ℕ) : ℝ) ≤
      log (N : ℝ) + (R : ℝ) * log (k.factorial : ℝ) := by linarith
  have b := mul_le_mul_of_nonneg_left (log_factorial_upper hk) (Nat.cast_nonneg (α := ℝ) R)
  push_cast at a
  rw [log_mul (by positivity) (by positivity)] at a
  have hass : (R : ℝ) * k * log R - R * (1 + log k / 2) ≤ log N := by linarith
  simpa only [logb, sub_div, mul_div_assoc, add_div, div_right_comm (log k) 2 (log 2)]
    using div_le_div_of_nonneg_right hass (log_nonneg (by norm_num : (1 : ℝ) ≤ 2))

theorem tendsto_balanced_logb_div_length {R : ℕ} (hR : 0 < R) (N : ℕ → ℕ)
    (hfactorial : ∀ k, 0 < k → N k * k.factorial ^ R = (R * k).factorial)
    (hcard : ∀ k, 0 < k → N k ≤ R ^ (R * k)) :
    Tendsto (fun k : ℕ ↦ logb 2 (N k) / ((R : ℝ) * k)) atTop (𝓝 (logb 2 R)) := by
  have hlog : Tendsto (fun k : ℕ ↦ logb 2 k / k) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (tendsto_pow_logb_div_mul_add_atTop (b := 2) 1 0 1 one_ne_zero).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  have herr : Tendsto (fun k : ℕ ↦ (1 / log 2) / k + (logb 2 k / k) / 2) atTop (𝓝 0) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (1 / log 2)).add (hlog.div_const 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun k : ℕ ↦
      logb 2 R - ((1 / log 2) / k + (logb 2 k / k) / 2)) ?_ tendsto_const_nhds ?_ ?_
  · simpa using tendsto_const_nhds.sub herr
  · filter_upwards [eventually_gt_atTop 0] with k hk
    have h := balanced_logb_lower hR hk (hfactorial k hk)
    apply (le_div_iff₀ (by positivity)).mpr
    convert h using 1
    all_goals try with_reducible_and_instances rfl
    field_simp
  · filter_upwards [eventually_gt_atTop 0] with k hk
    have hN : 0 < N k := by
      have h := hfactorial k hk
      exact Nat.pos_of_mul_pos_right (h ▸ Nat.factorial_pos _)
    have hc : (N k : ℝ) ≤ (R : ℝ) ^ (R * k) := by exact_mod_cast hcard k hk
    have h := logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by exact_mod_cast hN) hc
    rw [logb_pow, Nat.cast_mul] at h
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

theorem card_balancedWords_mul_factorial (R k : ℕ) :
    Fintype.card (BalancedWords R k) * k.factorial ^ R =
      (R * k).factorial := by
  classical
  let E := Fin (R * k) ≃ Fin R × Fin k
  have hfiber (w : BalancedWords R k) : Fintype.card {e : E // firstWord e = w} = k.factorial ^ R := by
    rw [Fintype.card_congr (firstWordFiberEquiv w), Fintype.card_pi]
    have he (a : Fin R) : Fintype.card ({i // w.1 i = a} ≃ Fin k) = k.factorial := by
      rw [Fintype.card_equiv (Fintype.equivFinOfCardEq (w.2 a)), w.2 a]
    simp [he]
  calc
    _ = ∑ _w : BalancedWords R k, k.factorial ^ R := by simp
    _ = ∑ w : BalancedWords R k, Fintype.card {e : E // firstWord e = w} := Finset.sum_congr rfl fun w _ =>
      (hfiber w).symm
    _ = Fintype.card E := by
      rw [← Fintype.card_sigma]
      exact Fintype.card_congr (Equiv.sigmaFiberEquiv firstWord)
    _ = _ := by
      rw [Fintype.card_equiv finProdFinEquiv.symm, Fintype.card_fin]

theorem card_balancedWords_le (R k : ℕ) :
    Fintype.card (BalancedWords R k) ≤ R ^ (R * k) := by
  simpa using Fintype.card_le_of_injective (fun w : BalancedWords R k => w.1) (fun _ _ h => Subtype.ext h)

open Filter in
open scoped Topology in

theorem tendsto_logb_card_balancedWords_div_length {R : ℕ} (hR : 0 < R) :
    Tendsto (fun k : ℕ ↦ Real.logb 2 (Fintype.card (BalancedWords R k)) / ((R : ℝ) * k))
      atTop (𝓝 (Real.logb 2 R)) :=
  tendsto_balanced_logb_div_length hR _ (fun k _ => card_balancedWords_mul_factorial R k)
    (fun k _ => card_balancedWords_le R k)

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedAddMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instNoZeroDivisorsTensorClassOfNonempty _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instNontrivialTensorClassOfNonempty _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

universe v u w

variable {I : Type u} {K : Type w} [Fintype I] [CommSemiring K]

noncomputable section

variable [Nonempty I]

omit [Nonempty I] in

theorem mul_mono {X Y U V : TensorClass.{v} I K} (h : X ≤ Y) (g : U ≤ V) :
    X * U ≤ Y * V := by
  induction X using Quotient.inductionOn
  induction Y using Quotient.inductionOn
  induction U using Quotient.inductionOn
  induction V using Quotient.inductionOn
  exact Raw.mul_restricts h g

end
end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Real
open scoped NNReal

variable {A : Type*} [Semiring A] (v : A →* ℝ≥0)
  (hmono : ∀ {a b : ℕ}, 0 < a → a ≤ b → v (a : A) ≤ v (b : A))

include hmono in

theorem spectral_natCast_logb_nonneg (n : ℕ) (hn : 0 < n) : 0 ≤ logb 2 (v (n : A)) :=
  logb_nonneg (by norm_num) (by exact_mod_cast spectral_natCast_one_le v hmono n hn)

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Finset Set

private theorem exists_integral_cut {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (hd : 0 < d) (hab : a / b < c / d) :
    ∃ m n : ℕ, (n : ℝ) * a < m * b ∧ (m : ℝ) * d < n * c := by
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hab)
  let n := k + 1
  have hn : (0 : ℝ) < n := by dsimp [n] <;> positivity
  have hgap : 1 < (c / d - a / b) * n := by
    apply (div_lt_iff₀ hn).mp
    simpa [n] using hk
  let m := ⌊a / b * n⌋₊ + 1
  have hm₁ : a / b * n < m := by simpa [m] using Nat.lt_floor_add_one (a / b * n)
  have hm₂ : (m : ℝ) < c / d * n := by
    have hfloor := Nat.floor_le (mul_nonneg (div_nonneg ha hb.le) hn.le : 0 ≤ a / b * n)
    dsimp [m]
    push_cast
    linarith only [hfloor, hgap]
  refine ⟨m, n, ?_, ?_⟩
  · calc
      (n : ℝ) * a = (a / b * n) * b := by field_simp
      _ < m * b := mul_lt_mul_of_pos_right hm₁ hb
  · calc
      (m : ℝ) * d < (c / d * n) * d := mul_lt_mul_of_pos_right hm₂ hd
      _ = n * c := by field_simp

variable {T : Type*} [AddCommMonoid T]

private theorem local_price_separator
    (F h : T →+ ℝ) (G : AddSubmonoid T) {u : T} (hu : u ∈ G)
    (hU : 0 < h u) (hF : ∀ t, 0 ≤ F t) (hh : ∀ t, 0 ≤ h t)
    (hfull : ∃ t, 0 < F t)
    (hfail : ¬ ∃ c : ℝ, 0 < c ∧ (∀ t, c * F t ≤ h t) ∧
      ∀ t ∈ G, c * F t = h t) :
    ∃ x ∈ G, ∃ y : T, F x < F y ∧ h y < h x := by
  by_cases hzero : F u = 0
  · obtain ⟨y, hpos⟩ := hfull
    obtain ⟨n, hn⟩ := exists_nat_gt (h y / h u)
    refine ⟨n • u, G.nsmul_mem hu n, y, ?_, ?_⟩
    · simpa [hzero] using hpos
    · simpa [nsmul_eq_mul] using (div_lt_iff₀ hU).mp hn
  have hFu : 0 < F u := lt_of_le_of_ne (hF u) (Ne.symm hzero)
  by_cases hover : ∃ t, h t / h u < F t / F u
  · obtain ⟨t, ht⟩ := hover
    obtain ⟨m, n, h₁, h₂⟩ := exists_integral_cut (hh t) hU hFu ht
    refine ⟨m • u, G.nsmul_mem hu m, n • t, ?_, ?_⟩
    · simpa [nsmul_eq_mul] using h₂
    · simpa [nsmul_eq_mul] using h₁
  by_cases hunder : ∃ t ∈ G, F t / F u < h t / h u
  · obtain ⟨t, htG, ht⟩ := hunder
    obtain ⟨m, n, h₁, h₂⟩ := exists_integral_cut (hF t) hFu hU ht
    refine ⟨n • t, G.nsmul_mem htG n, m • u, ?_, ?_⟩
    · simpa [nsmul_eq_mul] using h₁
    · simpa [nsmul_eq_mul] using h₂
  push Not at hover hunder
  exfalso
  apply hfail
  refine ⟨h u / F u, div_pos hU hFu, ?_, ?_⟩
  · intro t
    have hle := (div_le_div_iff₀ hFu hU).mp (hover t)
    rw [div_mul_eq_mul_div, div_le_iff₀ hFu]
    linarith
  · intro t ht
    have heq := (div_eq_div_iff hFu.ne' hU.ne').mp
      (le_antisymm (hover t) (hunder t ht))
    rw [div_mul_eq_mul_div, div_eq_iff hFu.ne']
    linarith

theorem select_spectral_price_of_finite_comparison
    {S : Type*} [TopologicalSpace S] [CompactSpace S] [Nonempty S]
    (F : S → T →+ ℝ) (h : T →+ ℝ) (G : AddSubmonoid T) (Δ u : T)
    (hcont : ∀ t, Continuous (fun s => F s t)) (hF : ∀ s t, 0 ≤ F s t)
    (hh : ∀ t, 0 ≤ h t) (hu : u ∈ G) (hU : 0 < h u)
    (hfull : ∀ s, ∃ t, 0 < F s t)
    (hcompare : ∀ (x : T), x ∈ G → ∀ (j : ℕ) (y : Fin j → T),
      (∀ s, ∃ i, F s (Δ + x) < F s (y i)) → ∃ i, h (Δ + x) ≤ h (y i)) :
    ∃ (s : S) (c : ℝ), 0 < c ∧ (∀ t, c * F s t ≤ h t) ∧
      ∀ t ∈ G, c * F s t = h t := by
  classical
  by_contra hnone
  have hlocal (s : S) := local_price_separator (F s) h G hu hU (hF s) hh (hfull s)
    (fun he => hnone ⟨s, he⟩)
  choose x hx y hxy hyx using hlocal
  let U (s : S) := {q : S | F q (x s) < F q (y s)}
  have hcover : (univ : Set S) ⊆ ⋃ s, U s := fun q _ => mem_iUnion.mpr ⟨q, hxy q⟩
  obtain ⟨J, hJ⟩ := isCompact_univ.elim_finite_subcover U
    (fun s => isOpen_lt (hcont _) (hcont _)) hcover
  let E := Fintype.equivFin ↥J
  let X := ∑ s ∈ J, x s
  let Y (s : S) := Δ + (∑ q ∈ J.erase s, x q) + y s
  have hX : X ∈ G := G.sum_mem fun s _ => hx s
  have hrewrite (s : ↥J) : X = (∑ q ∈ J.erase s.val, x q) + x s :=
    (Finset.sum_erase_add J x s.property).symm
  have hdominates (q : S) : ∃ i, F q (Δ + X) < F q (Y ((E.symm i).val)) := by
    obtain ⟨s, hs⟩ := mem_iUnion.mp (hJ (mem_univ q))
    obtain ⟨hsJ, hqs⟩ := mem_iUnion.mp hs
    let i : ↥J := ⟨s, hsJ⟩
    refine ⟨E i, ?_⟩
    rw [Equiv.symm_apply_apply, hrewrite i]
    simpa [Y, i, add_assoc] using
      add_lt_add_left (show F q (x s) < F q (y s) from hqs)
        (F q Δ + F q (∑ a ∈ J.erase s, x a))
  obtain ⟨i, hi⟩ := hcompare X hX _ (fun i => Y (E.symm i).val) hdominates
  rw [hrewrite (E.symm i)] at hi
  exact (not_le.mpr (hyx (E.symm i).val)) (by simpa only [Y, map_add, ← add_assoc, add_le_add_iff_left] using hi)

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators

variable {T : Type*} [AddCommMonoid T]

private theorem remove_constant {a b c : ℝ}
    (h : ∀ n : ℕ, 0 < n → (n : ℝ) * a ≤ c + n * b) : a ≤ b := by
  by_contra! hab
  obtain ⟨m, hm⟩ := exists_lt_nsmul (sub_pos.mpr hab) c
  have hh := h (m + 1) (Nat.succ_pos _)
  simp only [nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at hm hh
  linarith

theorem finite_comparison_of_ordinary_sum
    {spectrum : Set (T →+ ℝ)} {restricts : T → T → Prop}
    {ordinarySum : T → (L : ℕ) → (Fin L → T) → Prop}
    (compare : ExpandedStrictComparison spectrum restricts ordinarySum)
    (h : T →+ ℝ) (mono : ∀ {x y}, restricts x y → h x ≤ h y)
    {C : ℝ} (hC : 0 ≤ C) {X : T}
    (stretch : ∀ (m L : ℕ) (Z : Fin L → T), 0 < m →
      ordinarySum (m • X) L Z → ∃ l, h (m • X) ≤ h (Z l) + C * Real.logb 2 L)
    {J : ℕ} (hJ : 0 < J) (Y : Fin J → T)
    (cover : ∀ f ∈ spectrum, ∃ i, f X < f (Y i)) : ∃ i, h X ≤ h (Y i) := by
  classical
  have : Nonempty (Fin J) := ⟨⟨0, hJ⟩⟩
  obtain ⟨i, _, hmax⟩ := Finset.univ.exists_max_image (fun j => h (Y j)) Finset.univ_nonempty
  refine ⟨i, remove_constant (c := C * Real.logb 2 J) fun k hk => ?_⟩
  have hlarge (f : T →+ ℝ) (hf : f ∈ spectrum) : ∃ j, f (k • X) < f (k • Y j) := by
    obtain ⟨j, hj⟩ := cover f hf
    refine ⟨j, ?_⟩
    simpa only [map_nsmul, nsmul_eq_mul] using
      mul_lt_mul_of_pos_left hj (show (0 : ℝ) < k by exact_mod_cast hk)
  obtain ⟨K, hK, decompose⟩ := compare (k • X) (fun j => k • Y j) hJ hlarge
  apply remove_constant (c := C * Real.logb 2 K)
  intro n hn
  obtain ⟨L, hL, hcount, Z, hZ, hword⟩ := decompose n hn
  have hsum : ordinarySum ((n * k) • X) L Z := by rwa [Nat.mul_comm, mul_nsmul]
  obtain ⟨l, hprice⟩ := stretch (n * k) L Z (Nat.mul_pos hn hk) hsum
  obtain ⟨w, hw⟩ := hword l
  have hfactor : h (Z l) ≤ n * (k * h (Y i)) := calc
    h (Z l) ≤ h (∑ t, k • Y (w t)) := mono hw
    _ = ∑ t, k * h (Y (w t)) := by simp
    _ ≤ ∑ _t : Fin n, k * h (Y i) := Finset.sum_le_sum fun t _ =>
      mul_le_mul_of_nonneg_left (hmax (w t) (Finset.mem_univ _)) (Nat.cast_nonneg _)
    _ = n * (k * h (Y i)) := by simp
  have hlog : Real.logb 2 L ≤ Real.logb 2 K + n * Real.logb 2 J := calc
    Real.logb 2 L ≤ Real.logb 2 ((K * J ^ n : ℕ) : ℝ) :=
      Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hL) (by exact_mod_cast hcount)
    _ = _ := by
      rw [Nat.cast_mul, Nat.cast_pow, Real.logb_mul (by positivity) (by positivity), Real.logb_pow]
  simp only [map_nsmul, nsmul_eq_mul, Nat.cast_mul] at hprice
  linarith only [hprice, hfactor, mul_le_mul_of_nonneg_left hlog hC]

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.coeffValue_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.pullbackSpectrum_apply _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.rawWireDistance_self
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

section
open scoped NNReal

variable {A : Type*} [CommSemiring A] {res : A → A → Prop} {P : Submonoid A}

theorem spectralLogHom_nonneg (hunit : ∀ t : P, res 1 t) (f : normalizedSpectrum res)
    (x : Additive P) : 0 ≤ spectralLogHom hunit f x := by
  apply Real.logb_nonneg (by norm_num)
  exact_mod_cast one_le_spectral_value f (hunit x.toMul)

theorem continuous_spectralLogHom (hunit : ∀ t : P, res 1 t) (x : Additive P) :
    Continuous (fun f : normalizedSpectrum res => spectralLogHom hunit f x) :=
  continuous_log_price (hunit x.toMul)

theorem spectralLogHom_two (hunit : ∀ t : P, res 1 t) (f : normalizedSpectrum res)
    (h₂ : (2 : A) ∈ P) :
    spectralLogHom hunit f (Additive.ofMul (⟨2, h₂⟩ : P)) = 1 := by
  change Real.logb 2 (f.val 2 : ℝ) = 1
  have htwo : f.val 2 = (2 : ℝ≥0) := map_ofNat (normalizedSpectrum.toRingHom f) 2
  rw [htwo]
  exact Real.logb_self_eq_one (by norm_num)

theorem IsSpectralPrice.nonneg {hunit : ∀ t : P, res 1 t} {g : Additive P →+ ℝ}
    (hg : IsSpectralPrice hunit g) (t : Additive P) : 0 ≤ g t := by
  rcases hg with rfl | ⟨f, c, hc, rfl⟩
  · rfl
  · exact mul_nonneg hc.le (spectralLogHom_nonneg hunit f t)

theorem IsSpectralPrice.mono {hunit : ∀ t : P, res 1 t} {g : Additive P →+ ℝ}
    (hg : IsSpectralPrice hunit g) {x y : Additive P} (hxy : res x.toMul.val y.toMul.val) :
    g x ≤ g y := by
  rcases hg with rfl | ⟨f, c, hc, rfl⟩
  · rfl
  · apply mul_le_mul_of_nonneg_left _ hc.le
    apply Real.logb_le_logb_of_le (by norm_num)
    · exact_mod_cast zero_lt_one.trans_le (one_le_spectral_value f (hunit x.toMul))
    · exact_mod_cast f.property.2.2.2.2 _ _ hxy

theorem spectral_price_of_permutation_stretch
    (hunit : ∀ t : P, res 1 t) (h₂ : (2 : A) ∈ P)
    (hfinite : ∀ t : A, ∃ n : ℕ, res t n)
    (hne : (normalizedSpectrum res).Nonempty)
    (ordinarySum : Additive P → (L : ℕ) → (Fin L → Additive P) → Prop)
    (compare : ExpandedStrictComparison (Set.range (spectralLogHom hunit))
      (fun x y => res x.toMul.val y.toMul.val) ordinarySum)
    (G : AddSubmonoid (Additive P)) (Δ u : Additive P) (hu : u ∈ G)
    (a b c : Additive P →+ ℝ) (ha : IsSpectralPrice hunit a)
    (hb : IsSpectralPrice hunit b) (hc : IsSpectralPrice hunit c)
    (lam C : ℝ) (hlam : 0 ≤ lam) (hC : 0 ≤ C)
    (hU : 0 < (lam • a + b + c) u)
    (stretch : ∀ x ∈ G, ∀ (m L : ℕ) (Z : Fin L → Additive P), 0 < m →
      ordinarySum (m • (Δ + x)) L Z → ∃ l,
        (lam • a + b + c) (m • (Δ + x)) ≤
          (lam • a + b + c) (Z l) + C * Real.logb 2 L) :
    ∃ g : Additive P →+ ℝ, IsSpectralPrice hunit g ∧
      (∀ t, g t ≤ (lam • a + b + c) t) ∧ ∀ t ∈ G, g t = (lam • a + b + c) t := by
  classical
  let h := lam • a + b + c
  let : CompactSpace (normalizedSpectrum res) :=
    isCompact_iff_compactSpace.mp (isCompact_normalizedSpectrum res hfinite)
  let : Nonempty (normalizedSpectrum res) := hne.to_subtype
  have hh (t : Additive P) : 0 ≤ h t :=
    add_nonneg (add_nonneg (mul_nonneg hlam (ha.nonneg t)) (hb.nonneg t)) (hc.nonneg t)
  have hmono {x y : Additive P} (hxy : res x.toMul.val y.toMul.val) : h x ≤ h y :=
    add_le_add (add_le_add (mul_le_mul_of_nonneg_left (ha.mono hxy) hlam) (hb.mono hxy))
      (hc.mono hxy)
  have hfull (f : normalizedSpectrum res) : ∃ t, 0 < spectralLogHom hunit f t := by
    refine ⟨Additive.ofMul (⟨2,h₂⟩ : P), ?_⟩
    rw [spectralLogHom_two]
    norm_num
  obtain ⟨f, d, hd, hle, heq⟩ := select_spectral_price_of_finite_comparison
    (spectralLogHom hunit) h G Δ u (continuous_spectralLogHom hunit)
    (spectralLogHom_nonneg hunit) hh hu hU hfull (by
      intro x hx J Y hcover
      obtain ⟨i₀, _⟩ := hcover (Classical.choice inferInstance)
      apply finite_comparison_of_ordinary_sum compare h hmono hC (stretch x hx) (Fin.pos i₀) Y
      rintro _ ⟨q, rfl⟩
      exact hcover q)
  exact ⟨d • spectralLogHom hunit f, Or.inr ⟨f, d, hd, rfl⟩, hle, heq⟩

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.BinPackingGames.Foundations.PCP.InitialGraph.vertexNonempty _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedAddMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instNoZeroDivisorsTensorClassOfNonempty _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instNontrivialTensorClassOfNonempty _root_.OAI.LinearAlgebra.SpectralBooks.noncentralGrid_nonempty _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1 _root_.OAI.LinearAlgebra.SpectralBooks.UniformDecorations.instNonemptyTag
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical
section

open SiteTensor

namespace SpectralPlacementPrices

variable {K X : Type*} [Field K] [PseudoMetricSpace X]

theorem diagonal_pos {Y : Type*} [MetricSpace Y] (P : SpectralPlacementPrices K Y)
    {I : Type} [Fintype I] [Nontrivial I] (x : I ↪ Y) :
    0 < P.price (Raw.diagonal I K (Fin 2)) x := by
  obtain ⟨i, j, hne⟩ := exists_pair_ne I
  exact (dist_pos.mpr (x.injective.ne hne)).trans_le (P.dist_le_diagonal x i j)

theorem normalized_group {Y : Type*} [MetricSpace Y] (P : SpectralPlacementPrices K Y)
    {J : Type} [Fintype J] [Nontrivial J] (y : J ↪ Y) :
    ∃ φ : normalizedSpectrum (fun a b : TensorClass.{0} J K => a ≤ b),
      0 < P.price (Raw.diagonal J K (Fin 2)) y ∧
      ∀ {I : Type} [Fintype I] (σ : I → J) (T : Raw.{0} I K), T.coeff ≠ 0 →
        P.price T (y ∘ σ) = P.price (Raw.diagonal J K (Fin 2)) y *
          Real.logb 2 (φ.val (ofRaw (T.group σ)) : ℝ) := by
  obtain ⟨φ, hφ⟩ := P.normalized y
  refine ⟨φ, P.diagonal_pos y, ?_⟩
  intro I _ σ T hT
  exact (P.group T σ y).trans (hφ _ ((T.group_ne_zero_iff σ).2 hT))

end SpectralPlacementPrices

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

open scoped BigOperators Classical
open MatrixMultiplication.Foundation

section

variable {K B C : Type*} [CommSemiring K]

theorem siteRestriction_pullback [Fintype B] [Fintype C]
    {U U' : Type*} {X X' : B → Type*} {Y Y' : C → Type*}
    [Fintype U] [∀ b, Fintype (X b)] [∀ c, Fintype (Y c)]
    (a : U' → U) (l : ∀ b, X' b → X b) (r : ∀ c, Y' c → Y c)
    (T : Tensor K U (∀ b, X b) (∀ c, Y c)) :
    SiteRestriction (Tensor.pullback a (fun x b => l b (x b)) (fun y c => r c (y c)) T) T := by
  classical
  refine ⟨fun u' u => if u = a u' then 1 else 0,
    fun b x' x => if x = l b x' then 1 else 0,
    fun c y' y => if y = r c y' then 1 else 0, ?_⟩
  rw [Tensor.pullback_eq_restrict]
  simp_rw [Fintype.prod_boole, ← funext_iff]

namespace PermutationStretch

variable {M R W Tag UB UC : Type*} {X : B → Type*} {Y : C → Type*}

theorem privatePower_perm [Fintype M] (P : UB → (∀ b, X b) → K)
    (π : Equiv.Perm M) (u : M → UB) (x : ∀ b, M → X b) :
    privatePower P (u ∘ π) (fun b => x b ∘ π) = privatePower P u x :=
  Equiv.prod_comp π (fun t => P (u t) (fun b => x b t))

private theorem diagonalCoeff_power [Fintype M] (w : M → R) (x : B → M → R) :
    (∏ t, diagonalCoeff (K := K) (w t) (fun b => x b t)) = diagonalCoeff w x := by
  classical
  have h : (∀ t b, x b t = w t) ↔ ∀ b, x b = w :=
    ⟨fun h b => funext (fun t => h t b), fun h t b => congrFun (h b) t⟩
  simp only [diagonalCoeff, Fintype.prod_boole, h]

theorem sharedPower_eq_prod [Fintype M] (P : UB → (∀ b, X b) → K) (Q : UC → (∀ c, Y c) → K)
    (w : M → R) (u : M → UB) (v : M → UC)
    (x : ∀ b, (M → R) × (M → X b)) (y : ∀ c, (M → R) × (M → Y c)) :
    sharedPower P Q (w, u, v) x y =
      ∏ t, diagonalCoeff (w t) (fun b => (x b).1 t) * diagonalCoeff (w t) (fun c => (y c).1 t) *
        P (u t) (fun b => (x b).2 t) * Q (v t) (fun c => (y c).2 t) := by
  simp only [sharedPower, privatePower, Finset.prod_mul_distrib, diagonalCoeff_power]

theorem independent_restriction [Fintype B] [Fintype C] [Fintype M] [DecidableEq M] [Fintype R]
    [Fintype Tag] [Fintype UB] [Fintype UC] [∀ b, Fintype (X b)] [∀ c, Fintype (Y c)]
    (word : W ↪ (M → R)) (π : Tag → Equiv.Perm M)
    (cover : ∀ i j, ∃ k, word j ∘ π k = word i)
    (P : UB → (∀ b, X b) → K) (Q : UC → (∀ c, Y c) → K) :
    SiteRestriction (independent (M := M) (W := W) P Q) (tagged (R := R) π P Q) := by
  classical
  choose k hk using cover
  let center : W × W × (M → UB) × (M → UC) → Tag × (M → R) × (M → UB) × (M → UC) :=
    fun ⟨i, j, u, v⟩ => (k i j, word i, u, v ∘ π (k i j))
  let left : ∀ b, W × (M → X b) → (M → R) × (M → X b) := fun _ x => (word x.1, x.2)
  let right : ∀ c, W × (M → Y c) → (M → R) × (M → Y c) := fun _ y => (word y.1, y.2)
  have e : independent (M := M) (W := W) P Q = Tensor.pullback center
      (fun x b => left b (x b)) (fun y c => right c (y c)) (tagged π P Q) := by
    funext ⟨i, j, u, v⟩ x y
    have hpair (z : W) : word z ∘ π (k i j) = word i ↔ z = j := by
      rw [← hk i j]
      constructor
      · exact fun h => word.injective (funext (fun t => by simpa using congrFun h ((π (k i j)).symm t)))
      · rintro rfl; rfl
    simp only [independent, Tensor.pullback, center, left, right, tagged, sharedPower,
      diagonalCoeff, Function.Embedding.apply_eq_iff_eq, hpair, privatePower_perm]
    split_ifs <;> rfl
  rw [e]
  exact siteRestriction_pullback center left right _

end PermutationStretch
end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

namespace PermutationControl

open MatrixMultiplication.Foundation
open scoped BigOperators Classical

noncomputable section

variable {K U B C Tag : Type*} [CommSemiring K]

section LocalControl

variable {I : Type*} {V : I → Type*} [Fintype I] [DecidableEq I]
  [∀ i, Fintype (V i)] [Fintype Tag] [Fintype U] [Fintype B]

private theorem tagged_eq_restrict_diagonal (T : Tensor K U B (∀ i, V i))
    (read : Tag → ∀ i, V i → V i) :
    ∃ (A : (Tag × U) → (Tag × U) → K) (M : B → B → K)
      (P : ∀ i, V i → (Tag × V i) → K),
    tagged (fun t c i => read t i (c i)) T =
      Tensor.restrict A M (fun c d => ∏ i, P i (c i) (d i)) (diagonalControl T) ∧
      ∀ b d, M b d = (by classical exact if d = b then 1 else 0) := by
  classical
  refine ⟨fun x d => if d = x then 1 else 0, fun b d => if d = b then 1 else 0,
    fun i c d => if d.2 = read d.1 i c then 1 else 0, ?_, fun _ _ => rfl⟩
  funext x b c
  symm
  unfold Tensor.restrict
  rw [Finset.sum_eq_single x]
  · rw [Finset.sum_eq_single b]
    · rw [Finset.sum_eq_single (fun i => (x.1, read x.1 i (c i)))]
      · simp [diagonalControl, tagged]
      · intro d _ hd
        by_cases h : ∀ i, (d i).1 = x.1
        · have hn : ¬ ∀ i, (d i).2 = read (d i).1 i (c i) := by
            intro he
            exact hd (funext fun i => Prod.ext (h i) ((he i).trans (by rw [h i])))
          simp [Fintype.prod_boole, hn]
        · simp [diagonalControl, h]
      · simp
    · intro d _ hd
      simp [hd]
    · simp
  · intro d _ hd
    simp [hd]
  · simp

theorem tagged_siteRestriction_diagonal {H : Type*} [Fintype H] {X : H → Type*}
    [∀ h, Fintype (X h)] (T : Tensor K U (∀ h, X h) (∀ i, V i))
    (read : Tag → ∀ i, V i → V i) :
    SiteRestriction (tagged (fun t c i => read t i (c i)) T) (diagonalControl (Tag := Tag) T) := by
  classical
  obtain ⟨A, M, P, eq, hM⟩ := tagged_eq_restrict_diagonal T read
  refine ⟨A, fun _ b d => if d = b then 1 else 0, P, ?_⟩
  convert eq using 2
  all_goals try with_reducible_and_instances rfl
  funext b d
  simp only [Fintype.prod_boole, ← funext_iff, hM]
  split_ifs <;> rfl

end LocalControl

section Product

variable {J L H I : Type*} [Fintype J] {X : H → Type*} {Y : I → Type*}

theorem wordProduct_ne_zero [Nontrivial K] [NoZeroDivisors K]
    (T : L → Tensor K U (∀ h, X h) (∀ i, Y i)) (hT : ∀ l, T l ≠ 0) (s : J → L) :
    wordProduct T s ≠ 0 := by
  classical
  have witness (j : J) : ∃ u b c, T (s j) u b c ≠ 0 := by
    by_contra! hn
    exact hT (s j) (funext fun u => funext fun b => funext fun c => hn u b c)
  choose u b c hn using witness
  intro hz
  have hzero := congrFun (congrFun (congrFun hz u) (fun h j => b j h)) (fun i j => c j i)
  exact (Finset.prod_ne_zero_iff.mpr (fun j _ => hn j)) hzero

omit [Fintype J] in

theorem tagged_permutations_ne_zero [Nonempty Tag]
    (perm : Tag → Equiv.Perm J) (T : Tensor K U B (∀ i, J → Y i)) (hT : T ≠ 0) :
    tagged (fun t d i => d i ∘ perm t) T ≠ 0 := by
  classical
  obtain ⟨t⟩ := ‹Nonempty Tag›
  intro hzero
  apply hT
  funext u b c
  have h := congrFun (congrFun (congrFun hzero (t, u)) b) (fun i => c i ∘ (perm t).symm)
  simpa [tagged, Function.comp_assoc] using h

theorem tagged_sharedPower_eq_sum_wordProduct [Fintype L] [DecidableEq J]
    {R UB UC : Type*} (perm : Tag → Equiv.Perm J)
    (P : UB → (∀ h, X h) → K) (Q : UC → (∀ i, Y i) → K)
    (T : L → Tensor K (R × UB × UC) (∀ h, R × X h) (∀ i, R × Y i))
    (hsum : ∀ w u v (b : ∀ h, R × X h) (c : ∀ i, R × Y i),
      PermutationStretch.diagonalCoeff w (fun h => (b h).1) *
        PermutationStretch.diagonalCoeff w (fun i => (c i).1) *
        P u (fun h => (b h).2) * Q v (fun i => (c i).2) = ∑ l, T l (w, u, v) b c)
    (a : Tag × (J → R) × (J → UB) × (J → UC))
    (b : ∀ h, (J → R) × (J → X h)) (c : ∀ i, (J → R) × (J → Y i)) :
    PermutationStretch.tagged perm P Q a b c =
      ∑ s : J → L, tagged (fun t d i => d i ∘ perm t) (wordProduct T s)
        (a.1, fun j => (a.2.1 j, a.2.2.1 j, a.2.2.2 j))
        (fun h j => ((b h).1 j, (b h).2 j)) (fun i j => ((c i).1 j, (c i).2 j)) := by
  rcases a with ⟨tag, w, u, v⟩
  simp only [PermutationStretch.tagged, PermutationStretch.sharedPower_eq_prod, tagged,
    wordProduct, Function.comp_apply]
  let f (j : J) (l : L) := T l (w j, u j, v j) (fun h => ((b h).1 j, (b h).2 j))
    (fun i => ((c i).1 (perm tag j), (c i).2 (perm tag j)))
  refine Eq.trans ?_ (Fintype.prod_sum f)
  apply Finset.prod_congr rfl
  intro j _
  exact hsum _ _ _ (fun h => ((b h).1 j, (b h).2 j))
    (fun i => ((c i).1 (perm tag j), (c i).2 (perm tag j)))

theorem wordProduct_permuteC (T : L → Tensor K U (∀ h, X h) (∀ i, Y i)) (s : J → L)
    (π : Equiv.Perm J) (u : J → U) (b : ∀ h, J → X h) (c : ∀ i, J → Y i) :
    wordProduct T s u b (fun i => c i ∘ π) =
      wordProduct T (s ∘ π.symm) (u ∘ π.symm) (fun h => b h ∘ π.symm) c := by
  simpa [wordProduct, Function.comp_def] using
    Equiv.prod_comp π (fun j => T (s (π.symm j)) (u (π.symm j))
      (fun h => b h (π.symm j)) (fun i => c i j))

theorem wordProduct_reorder_restriction [DecidableEq J] [Fintype H] [Fintype I] [Fintype U]
    [∀ h, Fintype (X h)] [∀ i, Fintype (Y i)]
    (T : L → Tensor K U (∀ h, X h) (∀ i, Y i)) (s : J → L) (π : Equiv.Perm J) :
    SiteRestriction (wordProduct T (s ∘ π.symm)) (wordProduct T s) := by
  classical
  let a (u : J → U) := u ∘ π
  let l (h : H) (b : J → X h) := b ∘ π
  let r (i : I) (c : J → Y i) := c ∘ π
  have heq : wordProduct T (s ∘ π.symm) =
      Tensor.pullback a (fun b h => l h (b h)) (fun c i => r i (c i)) (wordProduct T s) := by
    funext u b c
    symm
    simpa only [Tensor.pullback, a, l, r, wordProduct, Function.comp_apply,
      Equiv.symm_apply_apply] using
      Equiv.prod_comp π (fun j => T (s (π.symm j)) (u j) (fun h => b h j) (fun i => c i j))
  rw [heq]
  exact siteRestriction_pullback a l r _

theorem tagged_wordProduct_eq_groupedB_sum [Fintype L] [DecidableEq J]
    (T : L → Tensor K U (∀ h, X h) (∀ i, Y i)) (s : J → L) (perm : Tag → Equiv.Perm J)
    (x : Tag × (J → U)) (b : ∀ h, J → X h) (c : ∀ i, J → Y i) :
    tagged (fun t d i => d i ∘ perm t) (wordProduct T s) x b c =
      ∑ q : J → L, groupedBMap perm s q
        (fun v => wordProduct T q v.1 v.2 c) (x, b) := by
  classical
  simp [tagged, groupedBMap, wordProduct_permuteC T s (perm x.1) x.2 b c]

end Product
end
end PermutationControl

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

open MatrixMultiplication.Foundation
open scoped Classical BigOperators

section

variable {K : Type*} [Field K] {B C : Type} [Fintype B] [Fintype C]

namespace SitePriceEval

theorem value_reindex (p : SitePriceEval K B C)
    {U V : Type} {X X' : B → Type} {Y Y' : C → Type} [Fintype U] [Fintype V]
    [∀ b, Fintype (X b)] [∀ b, Fintype (X' b)] [∀ c, Fintype (Y c)] [∀ c, Fintype (Y' c)]
    {A : Tensor K U (∀ b, X b) (∀ c, Y c)} {S : Tensor K V (∀ b, X' b) (∀ c, Y' c)}
    (e : U ≃ V) (l : ∀ b, X b ≃ X' b) (r : ∀ c, Y c ≃ Y' c)
    (h : ∀ u x y, A u x y = S (e u) (fun b => l b (x b)) (fun c => r c (y c))) :
    p.value A = p.value S := by
  apply le_antisymm
  · apply p.mono
    have ha : A = Tensor.pullback e (fun x b => l b (x b)) (fun y c => r c (y c)) S :=
      funext fun u => funext fun x => funext fun y => h u x y
    rw [ha]
    exact siteRestriction_pullback _ (fun b => l b) (fun c => r c) _
  · apply p.mono
    have hs : S = Tensor.pullback e.symm (fun x b => (l b).symm (x b))
        (fun y c => (r c).symm (y c)) A := by
      funext v x y
      simpa only [Tensor.pullback, Equiv.apply_symm_apply] using
        (h (e.symm v) (fun b => (l b).symm (x b)) (fun c => (r c).symm (y c))).symm
    rw [hs]
    exact siteRestriction_pullback _ (fun b => (l b).symm) (fun c => (r c).symm) _

end SitePriceEval

namespace PermutationStretch

variable {R W M UB UC : Type} {X : B → Type} {Y : C → Type}

omit [Fintype B] [Fintype C] in
private theorem placeB_ne_zero {P : UB → (∀ b, X b) → K} (hP : P ≠ 0) :
    placeB C P ≠ 0 := by
  intro h
  exact hP (funext fun u => funext fun x => congrFun (congrFun (congrFun h u) x) (fun _ => ()))

omit [Fintype B] [Fintype C] in
private theorem placeC_ne_zero {Q : UC → (∀ c, Y c) → K} (hQ : Q ≠ 0) :
    placeC B Q ≠ 0 := by
  intro h
  exact hQ (funext fun u => funext fun y => congrFun (congrFun (congrFun h u) (fun _ => ())) y)

omit [Fintype B] in
private theorem diagonalCoeff_ne_zero [Nonempty W] :
    diagonalCoeff (K := K) (B := B) (W := W) ≠ 0 := by
  intro h
  obtain ⟨w⟩ := ‹Nonempty W›
  simpa [diagonalCoeff] using congrFun (congrFun h w) (fun _ => w)

omit [Fintype B] [Fintype C] in
private theorem diagAll_ne_zero [Nonempty W] : diagAll (K := K) B C W ≠ 0 := by
  intro h
  obtain ⟨w⟩ := ‹Nonempty W›
  simpa [diagAll, diagonalCoeff] using congrFun (congrFun (congrFun h w) (fun _ => w)) (fun _ => w)

omit [Fintype B] [Fintype C] in
theorem diagC_ne_zero [Nonempty W] : diagC (K := K) B C W ≠ 0 :=
  placeC_ne_zero diagonalCoeff_ne_zero

omit [Fintype B] in
private theorem privatePower_ne_zero [Fintype M]
    {P : UB → (∀ b, X b) → K} (hP : P ≠ 0) :
    privatePower (M := M) P ≠ 0 := by
  obtain ⟨u, x, hx⟩ : ∃ u x, P u x ≠ 0 := by
    by_contra! hn
    exact hP (funext fun u => funext (hn u))
  intro hz
  have h := congrFun (congrFun hz (fun _ => u)) (fun b _ => x b)
  exact (Finset.prod_ne_zero_iff.mpr (fun j _ => hx)) h

variable [Fintype UB] [Fintype UC] [∀ b, Fintype (X b)] [∀ c, Fintype (Y c)]

theorem value_joinedPrivate (p : SitePriceEval K B C) (hmul : p.BinaryProductAdditive)
    (P : UB → (∀ b, X b) → K) (Q : UC → (∀ c, Y c) → K) (hP : P ≠ 0) (hQ : Q ≠ 0) :
    p.value (joinedPrivate P Q) = p.value (placeB C P) + p.value (placeC B Q) := by
  rw [← hmul (placeB C P) (placeC B Q) (placeB_ne_zero hP) (placeC_ne_zero hQ)]
  apply p.value_reindex (Equiv.refl _) (fun b => (Equiv.prodUnique (X b) Unit).symm)
    (fun c => (Equiv.uniqueProd (Y c) Unit).symm)
  intros
  rfl

theorem value_sharedTarget [Fintype R] [Nonempty R] (p : SitePriceEval K B C)
    (hmul : p.BinaryProductAdditive) (P : UB → (∀ b, X b) → K)
    (Q : UC → (∀ c, Y c) → K) (hP : P ≠ 0) (hQ : Q ≠ 0) :
    p.value (sharedTarget (R := R) P Q) =
      p.value (diagAll (K := K) B C R) + (p.value (placeB C P) + p.value (placeC B Q)) := by
  rw [← value_joinedPrivate p hmul P Q hP hQ,
    ← hmul _ _ diagAll_ne_zero (joinedPrivate_ne_zero hP hQ)]
  congr 1
  funext u x y
  simp only [sharedTarget, SitePriceEval.splitProduct, diagAll, joinedPrivate, mul_assoc]

theorem value_privatePowers [Fintype M] [DecidableEq M] (p : SitePriceEval K B C)
    (hword : p.WordProductAdditive) (P : UB → (∀ b, X b) → K)
    (Q : UC → (∀ c, Y c) → K) (hP : P ≠ 0) (hQ : Q ≠ 0) :
    p.value (joinedPrivate (privatePower (M := M) P) (privatePower (M := M) Q)) =
      Fintype.card M * p.value (joinedPrivate P Q) := by
  let A (_ : Unit) := joinedPrivate P Q
  let s (_ : M) := ()
  calc
    _ = p.value (PermutationControl.wordProduct A s) := by
      apply p.value_reindex (Equiv.arrowProdEquivProdArrow M (fun _ => UB) (fun _ => UC)).symm
        (fun _ => Equiv.refl _) (fun _ => Equiv.refl _)
      intro u x y
      simp only [joinedPrivate, privatePower, PermutationControl.wordProduct, A, s,
        Equiv.arrowProdEquivProdArrow_symm_apply, Equiv.refl_apply, Finset.prod_mul_distrib]
    _ = _ := by
      rw [hword A (fun _ => joinedPrivate_ne_zero hP hQ) s]
      simp [A]

theorem value_independent [Fintype M] [DecidableEq M] [Fintype W] [Nonempty W]
    (p : SitePriceEval K B C) (hmul : p.BinaryProductAdditive) (hword : p.WordProductAdditive)
    (P : UB → (∀ b, X b) → K) (Q : UC → (∀ c, Y c) → K) (hP : P ≠ 0) (hQ : Q ≠ 0) :
    p.value (independent (M := M) (W := W) P Q) =
      Fintype.card M * p.value (joinedPrivate P Q) +
        (p.value (diagB (K := K) B C W) + p.value (diagC (K := K) B C W)) := by
  let dB := diagonalCoeff (K := K) (W := W) (B := B)
  let dC := diagonalCoeff (K := K) (W := W) (B := C)
  let P' := privatePower (M := M) P
  let Q' := privatePower (M := M) Q
  calc
    _ = p.value (SitePriceEval.splitProduct (joinedPrivate dB dC) (joinedPrivate P' Q')) := by
      apply p.value_reindex (Equiv.prodAssoc _ _ _).symm
        (fun _ => Equiv.refl _) (fun _ => Equiv.refl _)
      intro u x y
      simp only [SitePriceEval.splitProduct, joinedPrivate, independent, P', Q', dB, dC,
        Equiv.prodAssoc_symm_apply, Equiv.refl_apply, mul_assoc]
    _ = _ := by
      rw [hmul _ _ (joinedPrivate_ne_zero diagonalCoeff_ne_zero diagonalCoeff_ne_zero)
        (joinedPrivate_ne_zero (privatePower_ne_zero hP) (privatePower_ne_zero hQ)),
        value_privatePowers p hword P Q hP hQ,
        value_joinedPrivate p hmul dB dC diagonalCoeff_ne_zero diagonalCoeff_ne_zero]
      exact add_comm _ _

theorem value_independent_eq_sharedTarget_sub [Fintype M] [DecidableEq M] [Fintype W] [Nonempty W]
    [Fintype R] [Nonempty R] (p : SitePriceEval K B C)
    (hmul : p.BinaryProductAdditive) (hword : p.WordProductAdditive)
    (P : UB → (∀ b, X b) → K) (Q : UC → (∀ c, Y c) → K) (hP : P ≠ 0) (hQ : Q ≠ 0)
    {D E : ℝ} (hd : p.value (diagAll (K := K) B C R) = D * Real.logb 2 (Fintype.card R))
    (hdB : p.value (diagB (K := K) B C W) = D * Real.logb 2 (Fintype.card W))
    (hdC : p.value (diagC (K := K) B C W) = E * Real.logb 2 (Fintype.card W)) :
    p.value (independent (M := M) (W := W) P Q) =
      Fintype.card M * (p.value (sharedTarget (R := R) P Q) - D * Real.logb 2 (Fintype.card R)) +
        (D + E) * Real.logb 2 (Fintype.card W) := by
  rw [value_independent p hmul hword P Q hP hQ, value_sharedTarget p hmul P Q hP hQ,
    value_joinedPrivate p hmul P Q hP hQ, hd, hdB, hdC]
  ring

theorem sharedTarget_increment [Fintype R] [Nonempty R] (a b c : SitePriceEval K B C)
    (ha : a.BinaryProductAdditive) (hb : b.BinaryProductAdditive) (hc : c.BinaryProductAdditive)
    (P : UB → (∀ i, X i) → K) (Q : UC → (∀ i, Y i) → K) (hP : P ≠ 0) (hQ : Q ≠ 0)
    {D E : ℝ} (had : a.value (diagAll (K := K) B C R) = D * Real.logb 2 (Fintype.card R))
    (hbd : b.value (diagAll (K := K) B C R) = D * Real.logb 2 (Fintype.card R))
    (hcd : c.value (diagAll (K := K) B C R) = E * Real.logb 2 (Fintype.card R))
    (hbP : b.value (placeB C P) = a.value (placeB C P)) (hbQ : b.value (placeC B Q) = 0)
    (hcP : c.value (placeB C P) = 0) (hcQ : c.value (placeC B Q) = a.value (placeC B Q)) :
    b.value (sharedTarget (R := R) P Q) + c.value (sharedTarget (R := R) P Q) =
      a.value (sharedTarget (R := R) P Q) + E * Real.logb 2 (Fintype.card R) := by
  rw [value_sharedTarget a ha P Q hP hQ, value_sharedTarget b hb P Q hP hQ,
    value_sharedTarget c hc P Q hP hQ, had, hbd, hcd, hbP, hbQ, hcP, hcQ]
  ring

end PermutationStretch
end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedAddMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instNoZeroDivisorsTensorClassOfNonempty _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instNontrivialTensorClassOfNonempty _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open scoped Classical
open MatrixMultiplication.Foundation

section

open PermutationStretch SiteTensor

variable {K : Type*} [Field K]

theorem bookRaw_diagAll_equivalent {B C W : Type} [Fintype B] [Fintype C] [Fintype W] :
    (bookRaw (diagAll (K := K) B C W)).Equivalent (Raw.diagonal (BookSite B C) K W) := by
  let e : ∀ i, bookLeg W (fun _ : B => W) (fun _ : C => W) i ≃ W
    | .inl _ => Equiv.refl _
    | .inr (.inl _) => Equiv.refl _
    | .inr (.inr _) => Equiv.refl _
  apply Raw.reindex_equivalent e
  intro (x : ∀ i, bookLeg W (fun _ : B => W) (fun _ : C => W) i)
  refine Eq.trans ?_ (Raw.diagonal_coeff_at (K := K) (Sum.inl () : BookSite B C)
    (fun i => e i (x i))).symm
  obtain ⟨⟨u, l, r⟩, rfl⟩ := bookCoordinates.symm.surjective x
  let a := bookCoordinates.symm (u, l, r)
  have h : (∀ i : BookSite B C, e i (a i) = e (.inl ()) (a (.inl ()))) ↔
      (∀ b, l b = u) ∧ (∀ c, r c = u) := by
    constructor
    · exact fun h => ⟨fun b => h (.inr (.inl b)), fun c => h (.inr (.inr c))⟩
    · rintro ⟨hb, hc⟩ (⟨⟩ | b | c)
      · rfl
      · exact hb b
      · exact hc c
  have hb : (bookRaw (diagAll (K := K) B C W)).coeff a =
      diagonalCoeff u l * diagonalCoeff u r := rfl
  dsimp only [a] at hb h
  rw [hb]
  simp only [h, diagonalCoeff, ite_and, ite_mul, one_mul, zero_mul]
  split_ifs <;> rfl

theorem ofRaw_bookRaw_diagAll {B C W : Type} [Fintype B] [Fintype C] [Fintype W] :
    ofRaw (bookRaw (diagAll (K := K) B C W)) = ofRaw (Raw.diagonal (BookSite B C) K W) :=
  ofRaw_eq_iff.mpr bookRaw_diagAll_equivalent

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace ComparisonExpansion

open scoped BigOperators Classical
open Crossing

noncomputable section

variable {F I : Type*} [CommSemiring F] [Fintype I]

theorem nonzero_terms_of_sum {P M : Type*} [Fintype P] [AddCommMonoid M]
    {x : M} (hx : x ≠ 0) (z : P → M) (hsum : x = ∑ p, z p) :
    ∃ L : ℕ, 0 < L ∧ L ≤ Fintype.card P ∧ ∃ idx : Fin L → P,
      (∀ l, z (idx l) ≠ 0) ∧ x = ∑ l, z (idx l) := by
  let S := {p : P // z p ≠ 0}
  let e := Fintype.equivFin S
  have hex : ∃ p, z p ≠ 0 := by
    by_contra! hz
    exact hx (hsum.trans (by simp [hz]))
  obtain ⟨p, hp⟩ := hex
  refine ⟨Fintype.card S, Fintype.card_pos_iff.mpr ⟨⟨p, hp⟩⟩, Fintype.card_subtype_le _,
    fun l => (e.symm l).1, fun l => (e.symm l).2, ?_⟩
  calc
    x = ∑ p, z p := hsum
    _ = ∑ p ∈ Finset.univ.filter (fun p => z p ≠ 0), z p := (Finset.sum_filter_ne_zero _).symm
    _ = ∑ p : S, z p.1 := Finset.sum_subtype _ (by simp) _
    _ = _ := Fintype.sum_equiv e _ _ fun p => by simp

end
end ComparisonExpansion

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedAddMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_add _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_nsmul _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_single _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_unitChord _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.left_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.left_unit _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.right_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.right_unit _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_coeff_ne_zero_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_restricts_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Relocation.MovingTensor.ofPower_grouped _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Relocation.MovingTensor.ofRaw_grouped _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_embedOldProduct _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_intervalWire _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_eq _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.coeffValue_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.contractNew_coeff_sum _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutRank_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_le_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_one _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.groupClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofCoeffs_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_diagonal_eq_natCast _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_diagonal_fin_eq_natCast _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.pullbackSpectrum_apply _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.rawWireDistance_self _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.withTrivialHom_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace SiteTensor

open scoped BigOperators NNReal Classical

universe v u w

variable (I : Type u) (K : Type w) [Fintype I] [Nonempty I] [Field K]

variable {I K}

theorem ClassOrdinarySum.in_format {X : NonzeroProduct.{v} I K} {L : ℕ} {Z : Fin L → _}
    (hs : ClassOrdinarySum X L Z) (R : Raw.{v} I K) (hR : ofRaw R = classOfProduct X) :
    ∃ t : Fin L → (∀ i, R.Leg i) → K, R.coeff = ∑ l, t l ∧
      ∀ l, ofRaw { R with coeff := t l } ≤ classOfProduct (Z l) := by
  obtain ⟨U, z, hU, hz, hclass⟩ := hs
  obtain ⟨M, hM⟩ := (ofRaw_le_iff.mp (hR.trans hU.symm).le)
  let t (l : Fin L) (x : ∀ i, R.Leg i) := ∑ a, z l a * ∏ i, M i (x i) (a i)
  refine ⟨t, ?_, fun l => ?_⟩
  · funext x
    rw [hM, hz, Finset.sum_apply]
    simp only [Finset.sum_apply, Finset.sum_mul]
    exact Finset.sum_comm
  · rw [← hclass l]
    exact ⟨M, fun _ => rfl⟩

theorem ClassOrdinarySum.nonzero_in_format {X : NonzeroProduct.{v} I K} {L : ℕ} {Z : Fin L → _}
    (hs : ClassOrdinarySum X L Z) (R : Raw.{v} I K) (hR : ofRaw R = classOfProduct X) :
    ∃ N : ℕ, 0 < N ∧ N ≤ L ∧ ∃ t : Fin N → (∀ i, R.Leg i) → K,
      R.coeff = ∑ j, t j ∧
      ∀ j, t j ≠ 0 ∧ ∃ l, ofRaw { R with coeff := t j } ≤ classOfProduct (Z l) := by
  obtain ⟨z, hsum, hle⟩ := hs.in_format R hR
  have hn : R.coeff ≠ 0 := fun h => X.toMul.property (hR.symm.trans ((ofRaw_eq_zero_iff _).mpr h))
  obtain ⟨N, hN, hcount, idx, hnz, heq⟩ := ComparisonExpansion.nonzero_terms_of_sum hn z hsum
  exact ⟨N, hN, hcount.trans_eq (Fintype.card_fin L), z ∘ idx, heq,
    fun j => ⟨hnz j, idx j, hle _⟩⟩

omit [Nonempty I] in
private theorem split_add (R : Raw.{v} I K) (Y V : TensorClass.{v} I K)
    (h : ofRaw R ≤ Y + V) :
    ∃ A B : (∀ i, R.Leg i) → K, R.coeff = A + B ∧
      ofRaw { R with coeff := A } ≤ Y ∧ ofRaw { R with coeff := B } ≤ V := by
  induction Y using Quotient.inductionOn with | h Y =>
  induction V using Quotient.inductionOn with | h V =>
  obtain ⟨M, hM⟩ := h
  let image {B : I → Type v} [∀ i, Fintype (B i)] (T : (∀ i, B i) → K)
      (N : ∀ i, R.Leg i → B i → K) (x : ∀ i, R.Leg i) := ∑ a, T a * ∏ i, N i (x i) (a i)
  let left := fun i x a => M i x (Sum.inl a)
  let right := fun i x a => M i x (Sum.inr a)
  refine ⟨image Y.coeff left, image V.coeff right, ?_, ⟨left, fun _ => rfl⟩, ⟨right, fun _ => rfl⟩⟩
  funext x
  have hh := hM x
  change R.coeff x = ∑ a, sumCoeff Y.coeff V.coeff a * ∏ i, M i (x i) (a i) at hh
  simpa [sumCoeff, add_mul, Finset.sum_add_distrib, sum_pushCoeff_mul, image, left, right] using hh

theorem images_of_le_sum {J : Type*} [Fintype J] (R : Raw.{v} I K)
    (Y : J → TensorClass.{v} I K) (h : ofRaw R ≤ ∑ j, Y j) :
    ∃ Z : J → (∀ i, R.Leg i) → K, R.coeff = ∑ j, Z j ∧
      ∀ j, ofRaw { R with coeff := Z j } ≤ Y j := by
  have aux (s : Finset J) (x : (∀ i, R.Leg i) → K)
      (hx : ofRaw { R with coeff := x } ≤ ∑ j ∈ s, Y j) :
      ∃ Z : J → (∀ i, R.Leg i) → K, x = ∑ j ∈ s, Z j ∧
        ∀ j ∈ s, ofRaw { R with coeff := Z j } ≤ Y j := by
    induction s using Finset.induction_on generalizing x with
    | empty =>
      have hx' : ofRaw { R with coeff := x } = 0 :=
        le_antisymm (by simpa using hx) (zero_le_tensor _)
      exact ⟨0, by simpa using (ofRaw_eq_zero_iff _).mp hx', by simp⟩
    | @insert j s hj ih =>
      rw [Finset.sum_insert hj] at hx
      obtain ⟨a, b, heq, ha, hb⟩ := split_add {R with coeff := x} _ _ hx
      obtain ⟨Z, hZ, hle⟩ := ih b hb
      refine ⟨Function.update Z j a, ?_, ?_⟩
      · rw [Finset.sum_insert hj, Function.update_self]
        rw [show ∑ l ∈ s, Function.update Z j a l = ∑ l ∈ s, Z l from
          Finset.sum_congr rfl fun l hl => Function.update_of_ne (show l ≠ j from fun h => hj (h ▸ hl)) ..]
        exact heq.trans (congrArg (a + ·) hZ)
      · intro l hl
        rcases Finset.mem_insert.mp hl with rfl | hs
        · simpa using ha
        · simpa [Function.update_of_ne (show l ≠ j from fun e => hj (e ▸ hs))] using hle l hs
  obtain ⟨Z, hsum, hle⟩ := aux Finset.univ R.coeff h
  exact ⟨Z, hsum, fun j => hle j (Finset.mem_univ _)⟩

theorem expandedStrictComparison_of_strict (strict : StrictSpectralComparison.{v} I K) :
    ExpandedStrictComparison (Set.range (logPoint.{v} (I := I) (K := K)))
      (fun x y => classOfProduct x ≤ classOfProduct y) ClassOrdinarySum := by
  intro J X Y hJ hlog
  let y := fun i => classOfProduct (Y i)
  have summand_le (j : Fin J) : y j ≤ ∑ i, y i := by
    rw [← Finset.sum_erase_add Finset.univ y (Finset.mem_univ j)]
    simpa using add_mono (zero_le_tensor (∑ i ∈ Finset.univ.erase j, y i)) (le_refl (y j))
  have hnonzero : ∑ i, y i ≠ 0 := by
    let j : Fin J := ⟨0, hJ⟩
    intro hz
    exact (Y j).toMul.property (le_antisymm ((summand_le j).trans_eq hz) (zero_le_tensor _))
  have greater (f : normalizedSpectrum ((· ≤ ·) : TensorClass.{v} I K → _ → Prop)) :
      f.val (classOfProduct X) < f.val (∑ i, y i) := by
    obtain ⟨i, hi⟩ := hlog (logPoint f) ⟨f, rfl⟩
    apply lt_of_lt_of_le _ (f.property.2.2.2.2 _ _ (summand_le i))
    by_contra! hh
    apply hi.not_ge
    apply Real.logb_le_logb_of_le (by norm_num)
    · exact_mod_cast zero_lt_one.trans_le (one_le_spectral_value f (unit_le_nonzeroClass (Y i).toMul))
    · exact_mod_cast hh
  obtain ⟨C, hC, hx⟩ := strict _ _ X.toMul.property hnonzero greater
  refine ⟨C, hC, fun n hn => ?_⟩
  let P := Fin C × (Fin n → Fin J)
  let W (p : P) := ∑ t, Y (p.2 t)
  have prod (w : Fin n → Fin J) : classOfProduct (∑ t, Y (w t)) = ∏ t, y (w t) := by
    simp [classOfProduct, toMul_sum, y]
  have distrib : C • (∑ j, y j)^n = ∑ p : P, classOfProduct (W p) := by
    change _ = ∑ p : Fin C × (Fin n → Fin J), classOfProduct (∑ t, Y (p.2 t))
    rw [Fintype.sum_prod_type]
    simp only [prod, ← Fintype.prod_sum, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.sum_const]
  obtain ⟨R, hR⟩ := Quotient.exists_rep (classOfProduct (n • X))
  change ofRaw R = classOfProduct (n • X) at hR
  have hr : ofRaw R ≤ ∑ p : P, classOfProduct (W p) := by
    rw [hR, ← distrib]
    simpa [classOfProduct, y] using hx n hn
  obtain ⟨z, hsum, hle⟩ := images_of_le_sum R _ hr
  have hnz : R.coeff ≠ 0 := fun heq => (n • X).toMul.property
    (hR.symm.trans ((ofRaw_eq_zero_iff _).mpr heq))
  obtain ⟨L, hL, hcount, idx, hnz', heq⟩ := ComparisonExpansion.nonzero_terms_of_sum hnz z hsum
  let images (l : Fin L) : NonzeroProduct.{v} I K :=
    Additive.ofMul ⟨ofRaw { R with coeff := z (idx l) },
      fun h => hnz' l ((ofRaw_eq_zero_iff _).mp h)⟩
  exact ⟨L, hL, hcount.trans_eq (by simp [P]), images,
    ⟨R, z ∘ idx, hR, heq, fun _ => rfl⟩, fun l => ⟨(idx l).2, hle _⟩⟩

end SiteTensor

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedAddMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instNoZeroDivisorsTensorClassOfNonempty _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instNontrivialTensorClassOfNonempty _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_add _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_nsmul _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_single _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_unitChord _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.left_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.left_unit _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.right_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.right_unit _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_coeff_ne_zero_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_restricts_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Relocation.MovingTensor.ofPower_grouped _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Relocation.MovingTensor.ofRaw_grouped _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_embedOldProduct _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_intervalWire _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_eq _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.contractNew_coeff_sum _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutRank_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_le_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_one _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.groupClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_diagonal_eq_natCast _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_diagonal_fin_eq_natCast _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.pullbackSpectrum_apply _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.rawWireDistance_self _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.withTrivialHom_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators NNReal

private theorem exists_logb_summand {L : Type*} [Fintype L] {v : ℝ≥0} (f : L → ℝ≥0)
    (hv : 0 < v) (hs : v ≤ ∑ j, f j) {c : ℝ} (hc : 0 ≤ c) :
    ∃ j, 0 < f j ∧ c * Real.logb 2 v ≤ c * Real.logb 2 (f j) + c * Real.logb 2 (Fintype.card L) := by
  classical
  cases isEmpty_or_nonempty L with
  | inl h => simp at hs; exact False.elim (hv.ne' hs)
  | inr h =>
    obtain ⟨j, hj⟩ := Finite.exists_max f
    have hsum : v ≤ (Fintype.card L : ℝ≥0) * f j := calc
      _ ≤ ∑ l, f l := hs
      _ ≤ ∑ _l : L, f j := Finset.sum_le_sum fun l _ => hj l
      _ = _ := by simp
    have hp : 0 < (f j : ℝ) := by exact_mod_cast pos_of_mul_pos_right (hv.trans_le hsum) (by positivity)
    have hn : 0 < (Fintype.card L : ℝ) := by exact_mod_cast (Fintype.card_pos (α := L))
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (by exact_mod_cast hv : 0 < (v : ℝ)) (show (v : ℝ) ≤ (Fintype.card L : ℝ) * f j by exact_mod_cast hsum)
    rw [Real.logb_mul hn.ne' hp.ne'] at hlog
    exact ⟨j, by exact_mod_cast hp, by linarith [mul_le_mul_of_nonneg_left hlog hc]⟩

namespace SiteTensor

universe v
noncomputable section

variable {I K : Type*} [Fintype I] [Nonempty I] [Field K]
variable {A : I → Type v} [∀ i, Fintype (A i)]

variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{v} I K → _ → Prop))

theorem coeffValue_one_le {T : (∀ i, A i) → K} (h : T ≠ 0) : 1 ≤ coeffValue φ T := by
  have hle : (1 : TensorClass.{v} I K) ≤ ofCoeffs T :=
    ofRaw_le_iff.mpr (Crossing.unit_restricts_of_nonzero h)
  simpa [coeffValue, φ.2.2.1] using φ.2.2.2.2.2 _ _ hle

theorem ordinary_sum_logb_le {J : Type*} [Fintype J] (T : J → (∀ i, A i) → K)
    (hT : ∑ j, T j ≠ 0) {c : ℝ} (hc : 0 ≤ c) :
    ∃ j, T j ≠ 0 ∧ c * Real.logb 2 (coeffValue φ (∑ k, T k)) ≤
      c * Real.logb 2 (coeffValue φ (T j)) + c * Real.logb 2 (Fintype.card J) := by
  obtain ⟨j, hj, h⟩ := exists_logb_summand _ (zero_lt_one.trans_le (coeffValue_one_le φ hT))
    (ordinary_sum_value_le φ T) hc
  exact ⟨j, fun h0 => by simp [h0] at hj, h⟩

end
end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open MatrixMultiplication.Foundation
open scoped Classical BigOperators

namespace SitePriceEval
open PermutationControl

variable {K : Type*} [Field K] {B C : Type} [Fintype B] [Fintype C]
  (p : SitePriceEval K B C) (hmul : p.BinaryProductAdditive)

include hmul

private theorem value_finWordProduct {U L : Type} {X : B → Type} {Y : C → Type}
    [Fintype U] [∀ b, Fintype (X b)] [∀ c, Fintype (Y c)]
    (T : L → Tensor K U (∀ b, X b) (∀ c, Y c)) (hT : ∀ l, T l ≠ 0)
    (n : ℕ) (s : Fin n → L) :
    p.value (wordProduct T s) = ∑ j, p.value (T (s j)) := by
  induction n with
  | zero =>
    let W := wordProduct T s
    let e (V : Type) : (Fin 0 → V) ≃ (Fin 0 → V) × (Fin 0 → V) :=
      (Equiv.prodUnique _ _).symm
    have hW := wordProduct_ne_zero T hT s
    have hself : p.value W = p.value (splitProduct W W) := by
      apply p.value_reindex (e U) (fun b => e (X b)) (fun c => e (Y c))
      intros
      simp [splitProduct, W, wordProduct]
    rw [hmul W W hW hW] at hself
    simpa [W] using (show p.value W = 0 by linarith only [hself])
  | succ n ih =>
    let tail : Fin n → L := s ∘ Fin.succ
    let e (V : Type) := (Fin.consEquiv (fun _ : Fin (n + 1) => V)).symm
    have he : p.value (wordProduct T s) =
        p.value (splitProduct (T (s 0)) (wordProduct T tail)) := by
      apply p.value_reindex (e U) (fun b => e (X b)) (fun c => e (Y c))
      intro u x y
      exact Fin.prod_univ_succ (fun j => T (s j) (u j) (fun b => x b j) (fun c => y c j))
    rw [he, hmul _ _ (hT _) (wordProduct_ne_zero T hT _), ih, Fin.sum_univ_succ]
    rfl

theorem wordProductAdditive_of_binaryProductAdditive : p.WordProductAdditive := by
  intro J L U X Y _ _ _ _ _ T hT s
  let e := Fintype.equivFin J
  let read (V : Type) := e.arrowCongr (Equiv.refl V)
  have he : p.value (wordProduct T s) = p.value (wordProduct T (s ∘ e.symm)) := by
    apply p.value_reindex (read U) (fun b => read (X b)) (fun c => read (Y c))
    intro u x y
    exact (Equiv.prod_comp e.symm (fun j => T (s j) (u j) (fun b => x b j) (fun c => y c j))).symm
  rw [he, value_finWordProduct p hmul T hT]
  exact Equiv.sum_comp e.symm (fun j => p.value (T (s j)))

end SitePriceEval

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedAddMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

open MatrixMultiplication.Foundation
open scoped BigOperators Classical NNReal

namespace SitePriceEval

open SiteTensor

variable {K : Type*} [Field K] {B C : Type} [Fintype B] [Fintype C]
variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (BookSite B C) K → _ → _))

variable {U V : Type} {X X' : B → Type} {Y Y' : C → Type}
  [Fintype U] [Fintype V] [∀ b, Fintype (X b)] [∀ b, Fintype (X' b)]
  [∀ c, Fintype (Y c)] [∀ c, Fintype (Y' c)]

theorem bookRaw_splitProduct
    (T : Tensor K U (∀ b, X b) (∀ c, Y c)) (S : Tensor K V (∀ b, X' b) (∀ c, Y' c)) :
    ofRaw (bookRaw (splitProduct T S)) = ofRaw ((bookRaw T).mul (bookRaw S)) := by
  apply ofRaw_eq_iff.mpr
  let e : ∀ i, (bookRaw (splitProduct T S)).Leg i ≃ ((bookRaw T).mul (bookRaw S)).Leg i
    | .inl _ => Equiv.refl _
    | .inr (.inl _) => Equiv.refl _
    | .inr (.inr _) => Equiv.refl _
  exact Raw.reindex_equivalent e (fun _ => rfl)

end SitePriceEval

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedAddMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped NNReal

namespace SiteTensor

universe v
variable {I K : Type*} [Fintype I] [Nonempty I] [Field K]

theorem isCompact_spectrum :
    IsCompact (normalizedSpectrum (S := TensorClass.{v} I K) (· ≤ ·)) :=
  isCompact_normalizedSpectrum _ exists_le_natCast

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem multinomial_le_wordCount {m : ℕ} {k : ι → ℕ}
    (hk : k ∈ piAntidiag univ m) :
    Nat.multinomial univ k ≤ Fintype.card ι ^ m := by
  have htotal : Fintype.card ι ^ m = ∑ q ∈ piAntidiag (univ : Finset ι) m,
      Nat.multinomial univ q := by
    simpa using sum_pow_eq_sum_piAntidiag (univ : Finset ι) (fun _ ↦ (1 : ℕ)) m
  rw [htotal]
  exact single_le_sum (fun _ _ ↦ Nat.zero_le _) hk

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Finset
open scoped NNReal

variable {A ι : Type*} [CommSemiring A] [Fintype ι] [Nonempty ι]
variable (v : A →* ℝ≥0) {p : ℝ} (hp : 0 ≤ p)
  (hadd : ∀ x y, v (x + y) ≤ v x + v y)
  (hnat : ∀ n : ℕ, 0 < n → v (n : A) ≤ (n : ℝ≥0) ^ p)

omit [Nonempty ι] in
include hp hnat in
private theorem spectralMonomial_le (x : ι → A) {B : ℝ≥0} (hx : ∀ i, v (x i) ≤ B)
    {m : ℕ} {k : ι → ℕ} (hdeg : ∑ i, k i = m)
    (hcoeff : Nat.multinomial univ k ≤ Fintype.card ι ^ m) :
    v ((Nat.multinomial univ k : A) * ∏ i, (x i) ^ k i) ≤
      ((Fintype.card ι : ℝ≥0) ^ p * B) ^ m := by
  have hc := hnat _ (Nat.multinomial_pos univ k)
  have hcoef' : (Nat.multinomial univ k : ℝ≥0) ≤ (Fintype.card ι : ℝ≥0) ^ m := by
    exact_mod_cast hcoeff
  have hpow : ((Fintype.card ι : ℝ≥0) ^ m) ^ p = ((Fintype.card ι : ℝ≥0) ^ p)^m := by
    rw [← NNReal.rpow_natCast_mul, mul_comm (m : ℝ) p, NNReal.rpow_mul_natCast]
  have hprod : ∏ i, (v (x i)) ^ k i ≤ B ^ m := calc
    _ ≤ ∏ i, B ^ k i := Finset.prod_le_prod' fun i _ => by gcongr; exact hx i
    _ = _ := by rw [Finset.prod_pow_eq_pow_sum, hdeg]
  simp only [map_mul, map_prod, map_pow, mul_pow]
  exact mul_le_mul' (hc.trans ((NNReal.rpow_le_rpow hcoef' hp).trans_eq hpow)) hprod

include hp hadd hnat in

theorem subadditiveSpectral_sum_le (x : ι → A) {B : ℝ≥0} (hx : ∀ i, v (x i) ≤ B) :
    v (∑ i, x i) ≤ (Fintype.card ι : ℝ≥0) ^ p * B := by
  classical
  apply nnreal_le_of_pow_le_polynomial_mul_pow (Fintype.card ι)
  intro m _
  let profiles := (univ : Finset ι).piAntidiag m
  let term (k : ι → ℕ) := (Nat.multinomial univ k : A) * ∏ i, (x i)^k i
  have hcard : (profiles.card : ℝ≥0) ≤ ((m : ℝ≥0) + 1) ^ Fintype.card ι := by
    exact_mod_cast degreeProfiles_card_le (ι := ι) m
  calc
    v (∑ i, x i) ^ m = v (∑ k ∈ profiles, term k) := by
      rw [← map_pow, Finset.sum_pow_eq_sum_piAntidiag]
    _ ≤ ∑ k ∈ profiles, v (term k) :=
      Finset.le_sum_nonempty_of_subadditive v hadd (degreeProfiles_nonempty (ι := ι) m) term
    _ ≤ ∑ _k ∈ profiles, ((Fintype.card ι : ℝ≥0) ^ p * B) ^ m := by
      apply Finset.sum_le_sum
      intro k hk
      exact spectralMonomial_le v hp hnat x hx (Finset.mem_piAntidiag.mp hk).1
        (multinomial_le_wordCount hk)
    _ = (profiles.card : ℝ≥0) * ((Fintype.card ι : ℝ≥0) ^ p * B) ^ m := by simp
    _ ≤ _ := by gcongr

include hp hadd hnat in

theorem subadditiveSpectral_exists_logb_summand (x : ι → A) (hs : 0 < v (∑ i, x i)) :
    ∃ i, 0 < v (x i) ∧ Real.logb 2 (v (∑ j, x j)) ≤
      Real.logb 2 (v (x i)) + p * Real.logb 2 (Fintype.card ι) := by
  classical
  obtain ⟨i, hi⟩ := Finite.exists_max fun j => v (x j)
  have h := subadditiveSpectral_sum_le v hp hadd hnat x hi
  have hi' : 0 < v (x i) := pos_of_mul_pos_right (hs.trans_le h) (by positivity)
  have hcard : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos (α := ι)
  have h' : (v (∑ j, x j) : ℝ) ≤ (Fintype.card ι : ℝ) ^ p * (v (x i) : ℝ) := by
    exact_mod_cast h
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by exact_mod_cast hs) h'
  rw [Real.logb_mul (Real.rpow_pos_of_pos hcard _).ne' (by exact_mod_cast hi'.ne'),
    Real.logb_rpow_eq_mul_logb_of_pos hcard, add_comm] at hlog
  exact ⟨i, hi', hlog⟩

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.BinPackingGames.Foundations.PCP.InitialGraph.vertexNonempty _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedAddMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.noncentralGrid_nonempty _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1 _root_.OAI.LinearAlgebra.SpectralBooks.UniformDecorations.instNonemptyTag
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_add _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_nsmul _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_single _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_unitChord _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.left_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.left_unit _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.right_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.right_unit _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_coeff_ne_zero_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_restricts_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Relocation.MovingTensor.ofPower_grouped _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Relocation.MovingTensor.ofRaw_grouped _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_embedOldProduct _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_intervalWire _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_eq _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.contractNew_coeff_sum _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutRank_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_le_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_one _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.groupClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.pullbackSpectrum_apply _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.rawWireDistance_self
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped BigOperators NNReal

namespace SiteTensor

universe v
variable {S O K : Type*} [Fintype S] [Fintype O] [Nonempty S] [CommSemiring K]

section Field
variable {F : Type*} [Field F]
variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (S ⊕ O) F → _ → Prop))
variable {A : S → Type} [∀ s, Fintype (A s)]

theorem subset_ordinary_sum_logb_le {J : Type*} [Fintype J] (T : J → (∀ s, A s) → F)
    (hsum : ∑ j, T j ≠ 0) {c : ℝ} (hc : 0 ≤ c) :
    let H := fun X : TensorClass.{0} (S ⊕ O) F => c * Real.logb 2 (φ.val X)
    ∃ j, T j ≠ 0 ∧ H (withTrivialHom O (ofCoeffs (∑ k, T k))) ≤
      H (withTrivialHom O (ofCoeffs (T j))) +
        H (ofRaw (Raw.supportDiagonal S O F (Fin 2))) * Real.logb 2 (Fintype.card J) := by
  classical
  cases isEmpty_or_nonempty J with
  | inl _ => simp at hsum
  | inr _ =>
    let v := (normalizedSpectrum.toRingHom φ).toMonoidHom.comp (withTrivialHom (S := S) O)
    have hmono : Monotone v := fun _ _ h => φ.2.2.2.2.2 _ _ (withTrivialHom_mono h)
    have hadd (x y : TensorClass.{0} S F) : v (x + y) ≤ v x + v y := by
      change φ.val (withTrivialHom O (x + y)) ≤ _
      exact (φ.2.2.2.2.2 _ _ (withTrivialHom_add_le x y)).trans_eq (φ.2.2.2.1 _ _)
    have hnat {a b : ℕ} (_ : 0 < a) (h : a ≤ b) : v (a : TensorClass.{0} S F) ≤ v b := by
      change φ.val (withTrivialHom O _) ≤ φ.val (withTrivialHom O _)
      rw [withTrivialHom_natCast, withTrivialHom_natCast]
      exact φ.2.2.2.2.2 _ _ (supportDiagonalHom_mono S O F h)
    have hpos : 0 < v (ofCoeffs (∑ j, T j)) := by
      have h := hmono (show (1 : TensorClass.{0} S F) ≤ ofCoeffs (∑ j, T j) from
        ofRaw_le_iff.mpr (Crossing.unit_restricts_of_nonzero hsum))
      exact zero_lt_one.trans_le ((map_one v) ▸ h)
    have hs := hmono (ordinary_sum_le T)
    obtain ⟨j, hj, hbound⟩ := subadditiveSpectral_exists_logb_summand v
      (spectral_natCast_logb_nonneg v hnat 2 (by norm_num)) hadd
      (fun n hn => (spectral_natCast_eq_rpow v hnat n hn).le) (fun k => ofCoeffs (T k)) (hpos.trans_le hs)
    have hbj := (Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (by exact_mod_cast hpos) (by exact_mod_cast hs)).trans hbound
    have hdiag : v ((2 : ℕ) : TensorClass S F) = φ.val (ofRaw (Raw.supportDiagonal S O F (Fin 2))) :=
      congrArg φ.val (withTrivialHom_natCast (S := S) (O := O) (K := F) 2)
    rw [hdiag] at hbj
    refine ⟨j, ?_, ?_⟩
    · intro hz
      rw [hz, ofCoeffs_zero] at hj
      have hv0 : v 0 = 0 := (congrArg φ.val withTrivialHom_zero).trans φ.2.1
      simp [hv0] at hj
    · exact (mul_le_mul_of_nonneg_left hbj hc).trans_eq (by rw [mul_add, ← mul_assoc]; rfl)

end Field
end SiteTensor

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.BinPackingGames.Foundations.PCP.InitialGraph.vertexNonempty _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedAddMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.noncentralGrid_nonempty _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1 _root_.OAI.LinearAlgebra.SpectralBooks.UniformDecorations.instNonemptyTag
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_add _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_nsmul _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_single _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_unitChord _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.left_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.left_unit _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.right_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.right_unit _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_coeff_ne_zero_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_restricts_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Relocation.MovingTensor.ofPower_grouped _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Relocation.MovingTensor.ofRaw_grouped _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_embedOldProduct _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_intervalWire _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_eq _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.contractNew_coeff_sum _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutRank_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_le_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_one _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.groupClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.pullbackSpectrum_apply _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.rawWireDistance_self _root_.OAI.LinearAlgebra.SpectralBooks.gridPlacement_aux _root_.OAI.LinearAlgebra.SpectralBooks.gridPlacement_left _root_.OAI.LinearAlgebra.SpectralBooks.gridPlacement_right
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

open MatrixMultiplication.Foundation
open scoped BigOperators Classical NNReal

section

open SiteTensor

theorem SiteTensor.Raw.withTrivial_coeff_ne_zero_iff {I K : Type*} [Zero K] (O : Type*)
    (T : Raw I K) : (Raw.withTrivial O T).coeff ≠ 0 ↔ T.coeff ≠ 0 := by
  apply not_congr
  constructor
  · intro h
    funext x
    exact congrFun h ((Raw.withTrivialIndex O T).symm x)
  · intro h
    funext x
    exact congrFun h ((Raw.withTrivialIndex O T) x)

namespace SitePriceEval

variable {K : Type*} [Field K] {B C O : Type} [Fintype B] [Fintype C] [Fintype O]
variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (BookSite B C ⊕ O) K → _ → _))

theorem ofSupportedSpectralPoint_binaryProductAdditive (c : ℝ) (hc : 0 ≤ c) :
    (ofSupportedSpectralPoint φ c hc).BinaryProductAdditive := by
  intro U V X X' Y Y' _ _ _ _ _ _ T S hT hS
  have he := congrArg (withTrivialHom O) (bookRaw_splitProduct T S)
  have hl := ofRaw_eq_iff.mpr (Raw.withTrivial_mul_equivalent O (bookRaw T) (bookRaw S))
  change rawLogPrice φ c (Raw.withTrivial O (bookRaw (splitProduct T S))) = _
  calc
    _ = rawLogPrice φ c ((Raw.withTrivial O (bookRaw T)).mul (Raw.withTrivial O (bookRaw S))) :=
      congrArg (fun x => c * Real.logb 2 (φ.val x : ℝ)) (he.trans hl)
    _ = _ := rawLogPrice_mul φ c _ _
      ((Raw.withTrivial_coeff_ne_zero_iff O _).mpr ((bookRaw_coeff_ne_zero_iff _).mpr hT))
      ((Raw.withTrivial_coeff_ne_zero_iff O _).mpr ((bookRaw_coeff_ne_zero_iff _).mpr hS))

theorem ofSupportedSpectralPoint_ordinarySumBound (c : ℝ) (hc : 0 ≤ c) :
    (ofSupportedSpectralPoint φ c hc).OrdinarySumBound
      (rawLogPrice φ c (Raw.supportDiagonal (BookSite B C) O K (Fin 2))) := by
  intro L U X Y _ _ _ _ _ T
  let S : Tensor K U (∀ b, X b) (∀ i, Y i) := fun u x y => ∑ l, T l u x y
  let t : L → (∀ i, bookLeg U X Y i) → K := fun l => (bookRaw (T l)).coeff
  have he : (bookRaw S).coeff = ∑ l, t l := by
    funext a
    exact (Finset.sum_apply a Finset.univ t).symm
  change ∃ i, rawLogPrice φ c (Raw.withTrivial O (bookRaw S)) ≤
    rawLogPrice φ c (Raw.withTrivial O (bookRaw (T i))) + _
  by_cases hS : (bookRaw S).coeff = 0
  · refine ⟨Classical.arbitrary L, ?_⟩
    have hz : (Raw.withTrivial O (bookRaw S)).coeff = 0 :=
      not_iff_not.mp (Raw.withTrivial_coeff_ne_zero_iff O _) |>.mpr hS
    rw [rawLogPrice_zero φ c _ hz]
    apply add_nonneg (rawLogPrice_nonneg φ hc _) (mul_nonneg (rawLogPrice_nonneg φ hc _) _)
    apply Real.logb_nonneg (by norm_num)
    exact_mod_cast Nat.succ_le_of_lt Fintype.card_pos
  · have ht : ∑ l, t l ≠ 0 := he ▸ hS
    obtain ⟨i, _, hi⟩ := subset_ordinary_sum_logb_le φ t ht hc
    refine ⟨i, ?_⟩
    change c * Real.logb 2 (φ.val (withTrivialHom O (ofCoeffs (bookRaw S).coeff)) : ℝ) ≤ _
    rw [he]
    exact hi

end SitePriceEval
end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.BinPackingGames.Foundations.PCP.InitialGraph.vertexNonempty _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedAddMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.noncentralGrid_nonempty _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1 _root_.OAI.LinearAlgebra.SpectralBooks.UniformDecorations.instNonemptyTag
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_add _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_nsmul _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_single _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_unitChord _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.left_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.left_unit _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.right_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.right_unit _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_embedOldProduct _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_intervalWire _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutRank_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_le_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_one _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.groupClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.pullbackSpectrum_apply _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.rawWireDistance_self _root_.OAI.LinearAlgebra.SpectralBooks.gridPlacement_aux _root_.OAI.LinearAlgebra.SpectralBooks.gridPlacement_left _root_.OAI.LinearAlgebra.SpectralBooks.gridPlacement_right
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open MatrixMultiplication.Foundation
open scoped Classical BigOperators NNReal

section
open SiteTensor

namespace SitePriceEval

variable {K : Type*} [Field K] {B C O : Type} [Fintype B] [Fintype C] [Fintype O]
variable (g : NonzeroProduct.{0} (BookSite B C ⊕ O) K →+ ℝ)
variable (hg : IsSpectralPrice unit_le_nonzeroClass g)

theorem ofSupportedClassPrice_agrees {U : Type} {X : B → Type} {Y : C → Type}
    [Fintype U] [∀ b, Fintype (X b)] [∀ c, Fintype (Y c)]
    (T : Tensor K U (∀ b, X b) (∀ c, Y c))
    (t : NonzeroProduct.{0} (BookSite B C ⊕ O) K)
    (ht : ofRaw (Raw.withTrivial O (bookRaw T)) = classOfProduct t) :
    (ofSupportedClassPrice g hg).value T = g t := by
  simp [ofSupportedClassPrice, ht]

theorem ofSupportedClassPrice_binaryProductAdditive :
    (ofSupportedClassPrice g hg).BinaryProductAdditive := by
  rcases hg with rfl | ⟨φ, c, hc, rfl⟩
  · intro U V X X' Y Y' _ _ _ _ _ _ T S hT hS
    simp [ofSupportedClassPrice]
  · intro U V X X' Y Y' _ _ _ _ _ _ T S hT hS
    simp only [ofSupportedClassPrice, classPrice_scaled_log]
    exact ofSupportedSpectralPoint_binaryProductAdditive φ c hc.le T S hT hS

theorem ofSupportedClassPrice_ordinarySumBound :
    (ofSupportedClassPrice g hg).OrdinarySumBound
      (classPrice g (ofRaw (Raw.supportDiagonal (BookSite B C) O K (Fin 2)))) := by
  rcases hg with rfl | ⟨φ, c, hc, rfl⟩
  · intro L U X Y _ _ _ _ _ T
    exact ⟨Classical.arbitrary L, by simp [ofSupportedClassPrice]⟩
  · intro L U X Y _ _ _ _ _ T
    simp only [ofSupportedClassPrice, classPrice_scaled_log]
    exact ofSupportedSpectralPoint_ordinarySumBound φ c hc.le T

theorem ofSupportedClassPrice_diagAll (W : Type) [Fintype W] :
    (ofSupportedClassPrice g hg).value (PermutationStretch.diagAll B C W) =
      classPrice g (ofRaw (Raw.supportDiagonal (BookSite B C) O K W)) :=
  congrArg (classPrice g) (congrArg (withTrivialHom O) (ofRaw_bookRaw_diagAll (W := W)))

theorem ofSupportedClassPrice_ordinarySumBound_diagAll :
    let p := ofSupportedClassPrice g hg
    p.OrdinarySumBound (p.value (PermutationStretch.diagAll B C (Fin 2))) := by
  dsimp only
  rw [ofSupportedClassPrice_diagAll]
  exact ofSupportedClassPrice_ordinarySumBound g hg

end SitePriceEval
end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.BinPackingGames.Foundations.PCP.InitialGraph.vertexNonempty _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedAddMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.noncentralGrid_nonempty _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1 _root_.OAI.LinearAlgebra.SpectralBooks.UniformDecorations.instNonemptyTag
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_add _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_nsmul _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_single _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_unitChord _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.left_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.left_unit _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.right_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.right_unit _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_coeff_ne_zero_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_restricts_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Relocation.MovingTensor.ofPower_grouped _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Relocation.MovingTensor.ofRaw_grouped _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_embedOldProduct _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_intervalWire _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.contractNew_coeff_sum _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutRank_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_le_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_one _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.pullbackSpectrum_apply _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.rawWireDistance_self _root_.OAI.LinearAlgebra.SpectralBooks.SpectralPlacementPrices.diagonal_empty _root_.OAI.LinearAlgebra.SpectralBooks.SpectralPlacementPrices.diagonal_singleton
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

namespace SpectralPlacementPrices

open SiteTensor

variable {I : Type} [Fintype I] [Nonempty I] {X K : Type*} [MetricSpace X] [Field K]

theorem exists_spectralPrice_of_placement (P : SpectralPlacementPrices K X) (σ : I → X) :
    ∃ g : NonzeroProduct.{0} I K →+ ℝ, IsSpectralPrice unit_le_nonzeroClass g ∧
      ∀ T : Raw.{0} I K, P.price T σ = classPrice g (ofRaw T) := by
  classical
  let A := Set.range σ
  let : Fintype A := Fintype.ofFinite A
  let J := Fin (Fintype.card A)
  let e : A ≃ J := Fintype.equivFin A
  let v : J ↪ X := e.symm.toEmbedding.trans (Function.Embedding.subtype _)
  let q : I → J := e ∘ Set.rangeFactorization σ
  have hq : Function.Surjective q := e.surjective.comp Set.rangeFactorization_surjective
  have hvq : v ∘ q = σ := funext fun i => congrArg Subtype.val (e.symm_apply_apply _)
  let : Nonempty J := ⟨q (Classical.arbitrary I)⟩
  rcases subsingleton_or_nontrivial J with hJ | hJ
  · let i := Classical.arbitrary I
    have hs : σ = fun _ => σ i := by
      rw [← hvq]
      exact funext fun j => congrArg v (Subsingleton.elim (q j) (q i))
    refine ⟨0, Or.inl rfl, fun T => ?_⟩
    exact (congrArg (P.price T) hs).trans <|
      (P.collapsed T (σ i)).trans (classPrice_zero _).symm
  · obtain ⟨φ, hpos, hφ⟩ := P.normalized_group v
    let ψ := groupSpectralPoint q hq φ
    let d := P.price (Raw.diagonal J K (Fin 2)) v
    refine ⟨d • logPoint ψ, Or.inr ⟨ψ, d, hpos, rfl⟩, fun T => ?_⟩
    by_cases hT : T.coeff = 0
    · rw [P.zero_tensor T hT σ, (ofRaw_eq_zero_iff T).mpr hT]
      simp [classPrice]
    rw [← hvq, hφ q T hT, classPrice_scaled_log]
    rfl

end SpectralPlacementPrices

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedAddMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_add _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_nsmul _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_single _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_unitChord _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.left_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.left_unit _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.right_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.right_unit _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_coeff_ne_zero_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_restricts_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Relocation.MovingTensor.ofPower_grouped _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Relocation.MovingTensor.ofRaw_grouped _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_embedOldProduct _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_intervalWire _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_eq _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.coeffValue_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.contractNew_coeff_sum _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutRank_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_le_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_one _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofCoeffs_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.pullbackSpectrum_apply _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.withTrivialHom_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

noncomputable section
open scoped NNReal

variable {I J : Type} {K : Type*} [Fintype I] [Fintype J] [Nonempty J] [Field K]
variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop)) (c : ℝ)

theorem rawLogPrice_eq_of_collapsed (hc : 0 ≤ c) (T : Raw.{0} I K) (x y : I → J)
    (h : ∀ i, rawWireDistance φ c (x i) (y i) = 0) :
    rawLogPrice φ c (T.group x) = rawLogPrice φ c (T.group y) := by
  have ht := rawLogPrice_transport φ c hc T x y
  simpa [h, sub_eq_zero] using ht

end
end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedAddMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_add _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_nsmul _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_single _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_unitChord _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.left_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.left_unit _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.right_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.right_unit _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_coeff_ne_zero_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_restricts_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Relocation.MovingTensor.ofPower_grouped _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Relocation.MovingTensor.ofRaw_grouped _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_embedOldProduct _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_intervalWire _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.contractNew_coeff_sum _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutRank_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_le_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_one _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.pullbackSpectrum_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

section
namespace SiteTensor

variable {I J : Type} [Fintype I] [Fintype J] {K : Type*} [Field K]

variable [Nonempty I] [Nonempty J]
variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop)) (c : ℝ)

theorem rawLogPrice_group_powerTensor (T : Raw.{0} I K) (σ : I → J) (n : ℕ) :
    rawLogPrice φ c ((T.powerTensor n).group σ) = n * rawLogPrice φ c (T.group σ) := by
  let v := (normalizedSpectrum.toRingHom φ).toMonoidHom.comp (groupMulHom (K := K) σ)
  have he (S : Raw.{0} I K) : φ.val (ofRaw (S.group σ)) = v (ofRaw S) := rfl
  simp only [rawLogPrice, he, Raw.powerTensor, ofRaw_groupedPower, map_pow, NNReal.coe_pow,
    Real.logb_pow]
  ring

theorem rawLogPrice_add_select (hc : 0 ≤ c) {A : J → Type} [∀ j, Fintype (A j)]
    (U V : (∀ j, A j) → K) (hne : U + V ≠ 0) :
    (U ≠ 0 ∧ rawLogPrice φ c ⟨A, inferInstance, U + V⟩ ≤
      rawLogPrice φ c ⟨A, inferInstance, U⟩ + c) ∨
    (V ≠ 0 ∧ rawLogPrice φ c ⟨A, inferInstance, U + V⟩ ≤
      rawLogPrice φ c ⟨A, inferInstance, V⟩ + c) := by
  classical
  let T : Fin 2 → (∀ j, A j) → K := ![U,V]
  have hsum : ∑ i, T i = U + V := by simp [T, Fin.sum_univ_two]
  obtain ⟨i, hi, hp⟩ := ordinary_sum_logb_le φ T (hsum ▸ hne) hc
  rw [hsum] at hp
  fin_cases i
  · left
    exact ⟨hi, by simpa [rawLogPrice, coeffValue, ofCoeffs, T,
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using hp⟩
  · right
    exact ⟨hi, by simpa [rawLogPrice, coeffValue, ofCoeffs, T,
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using hp⟩

end SiteTensor

namespace SpectralPlacementPrices
open SiteTensor

variable {K X : Type*} [Field K] [MetricSpace X] (P : SpectralPlacementPrices K X)

theorem zero_or_common_group_price {J : Type} [Fintype J] [Nonempty J] (p : J → X) :
    (∀ {I : Type} [Fintype I] (T : Raw.{0} I K) (σ : I → J), P.price T (p ∘ σ) = 0) ∨
    ∃ (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop)) (c : ℝ),
      0 < c ∧ ∀ {I : Type} [Fintype I] (T : Raw.{0} I K) (σ : I → J),
        P.price T (p ∘ σ) = rawLogPrice φ c (T.group σ) := by
  obtain ⟨g, hg, hprice⟩ := P.exists_spectralPrice_of_placement p
  rcases hg with rfl | ⟨φ, c, hc, rfl⟩
  · left
    intro I _ T σ
    simp only [P.group, hprice, classPrice_zero]
  · refine Or.inr ⟨φ, c, hc, ?_⟩
    intro I _ T σ
    rw [P.group, hprice, classPrice_scaled_log]
    rfl

end SpectralPlacementPrices
end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.FinitePolyhedron.Voltage.deckAction _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped Pointwise

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]

theorem price_add_le_of_jointConvex (δ : Finset E → ℝ) (hjoint : JointlyConvexPrice δ)
    (hscale : ∀ (S : Finset E), S.Nonempty → ∀ r : ℝ, 0 < r →
      δ (S.image (r • ·)) = r * δ S) (S T : Finset E) (hS : S.Nonempty) (hT : T.Nonempty) :
    δ (S + T) ≤ δ S + δ T := by
  let r : ℝ := 1 / 2
  have hr : 0 < r := by norm_num [r]
  have h := hjoint (S ×ˢ T) (hS.product hT) r r hr.le hr.le (by norm_num [r])
  have himage : (S ×ˢ T).image (fun p ↦ r • p.1 + r • p.2) = (S + T).image (r • ·) := by
    simp only [Finset.add_def, Finset.image_image, Function.comp_def, smul_add]
  rw [himage, hscale _ (hS.add hT) r hr, Finset.product_image_fst hT,
    Finset.product_image_snd hS] at h
  dsimp [r] at h
  linarith

omit [Module ℝ E] in

theorem price_translate_of_add_le (δ : Finset E → ℝ)
    (hsubadd : ∀ (S T : Finset E), S.Nonempty → T.Nonempty → δ (S + T) ≤ δ S + δ T)
    (hsingle : ∀ x : E, δ {x} = 0) (S : Finset E) (hS : S.Nonempty) (v : E) :
    δ (S + {v}) = δ S := by
  apply le_antisymm
  · simpa [hsingle] using hsubadd S {v} hS (Finset.singleton_nonempty _)
  · have h := hsubadd (S + {v}) {-v} (hS.add (Finset.singleton_nonempty _))
        (Finset.singleton_nonempty _)
    simpa only [add_assoc, Finset.singleton_add_singleton, add_neg_cancel, hsingle, add_zero,
      show ({0} : Finset E) = 0 by rfl] using h

theorem price_insert_of_mem_convexHull (δ : Finset E → ℝ) (hjoint : JointlyConvexPrice δ)
    (hmono : ∀ ⦃S T : Finset E⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T)
    (S : Finset E) (hS : S.Nonempty) {z : E} (hz : z ∈ convexHull ℝ (S : Set E)) :
    δ (insert z S) = δ S := by
  refine le_antisymm (?_ : z ∈ {w : E | δ (insert w S) ≤ δ S})
    (hmono hS (Finset.subset_insert _ _))
  apply convexHull_min (t := {w : E | δ (insert w S) ≤ δ S}) _ _ hz
  · intro x hx
    simp [Finset.insert_eq_of_mem hx]
  · intro x hx y hy a b ha hb hab
    let P := S.image (fun s ↦ (s, s))
    have h := hjoint (insert (x, y) P) (Finset.insert_nonempty _ _) a b ha hb hab
    have hid (s : E) : a • s + b • s = s := by rw [← add_smul, hab, one_smul]
    simp [P, Finset.image_image, Function.comp_def, hid] at h
    change δ (insert (a • x + b • y) S) ≤ δ S
    change δ (insert x S) ≤ δ S at hx
    change δ (insert y S) ≤ δ S at hy
    calc
      _ ≤ a * δ (insert x S) + b * δ (insert y S) := h
      _ ≤ a * δ S + b * δ S := add_le_add
        (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
      _ = _ := by rw [← add_mul, hab, one_mul]

theorem price_union_of_subset_convexHull (δ : Finset E → ℝ) (hjoint : JointlyConvexPrice δ)
    (hmono : ∀ ⦃S T : Finset E⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T)
    (S T : Finset E) (hS : S.Nonempty) (hT : (T : Set E) ⊆ convexHull ℝ (S : Set E)) :
    δ (S ∪ T) = δ S := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert z T hz ih =>
    have hzS := hT (Finset.mem_insert_self z T)
    have hT' := fun y (hy : y ∈ T) ↦ hT (Finset.mem_insert_of_mem hy)
    have hsub : (S : Set E) ⊆ ↑(S ∪ T) := Finset.subset_union_left
    rw [Finset.union_insert, price_insert_of_mem_convexHull δ hjoint hmono _
      (hS.mono Finset.subset_union_left) (convexHull_mono hsub hzS), ih hT']

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter Set
open scoped Topology

theorem exists_tangentPrice {f : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hconv : ConvexOn ℝ (Icc 0 R) f) (hzero : f 0 = 0)
    (hnonneg : ∀ h ∈ Icc 0 R, 0 ≤ f h) :
    ∃ D : ℝ, 0 ≤ D ∧ Tendsto (fun h ↦ f h / h) (𝓝[>] 0) (𝓝 D) := by
  have hm : MonotoneOn (slope f 0) (Ioo 0 R) :=
    (hconv.monotoneOn_slope_gt ⟨le_rfl, hR.le⟩).mono
      (fun _ hh ↦ ⟨Ioo_subset_Icc_self hh, hh.1⟩)
  have hl : 0 ∈ lowerBounds (slope f 0 '' Ioo 0 R) := by
    rintro _ ⟨h, hh, rfl⟩
    simpa only [slope_def_field, hzero, sub_zero] using
      div_nonneg (hnonneg _ (Ioo_subset_Icc_self hh)) hh.1.le
  have hne : (Ioo 0 R).Nonempty := nonempty_Ioo.mpr hR
  refine ⟨_, le_csInf (hne.image _) hl, ?_⟩
  simpa only [slope_fun_def_field, hzero, sub_zero] using
    hm.tendsto_nhdsWithin_Ioo_right hne ⟨0, hl⟩

theorem tangentPrice_rescale {f : ℝ → ℝ} {D t : ℝ}
    (hf : Tendsto (fun h ↦ f h / h) (𝓝[>] 0) (𝓝 D)) (ht : 0 < t) :
    Tendsto (fun h ↦ f (t * h) / h) (𝓝[>] 0) (𝓝 (t * D)) := by
  have hscale : Tendsto (fun h ↦ t * h) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_iff_comap.mpr (comap_mulLeft_nhdsGT_zero ht).ge
  apply ((hf.comp hscale).const_mul t).congr'
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  dsimp
  field_simp

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.FinitePolyhedron.Voltage.deckAction _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

open Filter Set
open scoped Classical Topology

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem eventually_patch_image_subset {C : Set E} {y : E} (hy : y ∈ interior C) (S : Finset E) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), (S.image (fun w ↦ y + h • w) : Set E) ⊆ C := by
  have hx (x : E) : Tendsto (fun h : ℝ ↦ y + h • x) (𝓝[>] (0 : ℝ)) (𝓝 y) := by
    have hc : Continuous (fun h : ℝ ↦ y + h • x) := by fun_prop
    simpa using (hc.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  filter_upwards [(eventually_all_finset S).mpr fun x _ ↦ (hx x) (mem_interior_iff_mem_nhds.mp hy)]
    with h hh
  intro z hz
  obtain ⟨x, hx', rfl⟩ := Finset.mem_image.mp hz
  exact hh x hx'

theorem JointlyConvexPriceOn.convexOn_dilation {C : Set E} {δ : Finset E → ℝ}
    (hc : JointlyConvexPriceOn C δ) (S : Finset E) (hS : S.Nonempty) (y : E) {I : Set ℝ}
    (hI : Convex ℝ I) (hloc : ∀ t ∈ I, ∀ x ∈ S, y + t • x ∈ C) :
    ConvexOn ℝ I (fun t ↦ δ (S.image (fun x ↦ y + t • x))) := by
  refine ⟨hI, ?_⟩
  intro t ht s hs a b ha hb hab
  let P := S.image (fun x ↦ (y + t • x, y + s • x))
  have hP : ∀ p ∈ P, p.1 ∈ C ∧ p.2 ∈ C := by
    intro p hp
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
    exact ⟨hloc t ht x hx, hloc s hs x hx⟩
  have h := hc P (hS.image _) hP a b ha hb hab
  have haff (x : E) : a • (y + t • x) + b • (y + s • x) = y + (a * t + b * s) • x := by
    rw [smul_add, smul_add, smul_smul, smul_smul, add_add_add_comm, ← add_smul,
      hab, one_smul, add_smul]
  simpa only [P, Finset.image_image, Function.comp_def, haff, smul_eq_mul] using h

theorem exists_tangentPriceAt {C : Set E} {δ : Finset E → ℝ} (hc : JointlyConvexPriceOn C δ)
    {y : E} (hy : y ∈ interior C) (hy0 : δ {y} = 0)
    (hnonneg : ∀ (S : Finset E), S.Nonempty → (S : Set E) ⊆ C → 0 ≤ δ S) :
    ∃ D : Finset E → ℝ, IsTangentPriceAt δ y D := by
  have hex (S : Finset E) (hS : S.Nonempty) :
      ∃ l : ℝ, 0 ≤ l ∧ Tendsto (fun h : ℝ ↦ δ (S.image (fun w ↦ y + h • w)) / h)
        (𝓝[>] 0) (𝓝 l) := by
    obtain ⟨R, hR, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (eventually_patch_image_subset hy S)
    have hI (t : ℝ) (ht : t ∈ Icc 0 R) : (S.image (fun x ↦ y + t • x) : Set E) ⊆ C := by
      rcases ht.1.eq_or_lt with h | h
      · subst t
        simpa [Finset.image_const hS] using interior_subset hy
      · exact hsub ⟨h, ht.2⟩
    apply exists_tangentPrice hR (hc.convexOn_dilation S hS y (convex_Icc _ _)
      (fun t ht x hx ↦ hI t ht (Finset.mem_image_of_mem _ hx)))
    · simpa [Finset.image_const hS] using hy0
    · exact fun t ht ↦ hnonneg _ (hS.image _) (hI t ht)
  refine ⟨fun S ↦ if hS : S.Nonempty then (hex S hS).choose else 0, ?_⟩
  intro S hS
  simpa [hS] using (hex S hS).choose_spec.2

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

open scoped Classical

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace DiagonalPriceLawsOn

variable {C : Set E} {δ : Finset E → ℝ} (H : DiagonalPriceLawsOn C δ)

include H

theorem singleton {a : E} (ha : a ∈ C) : δ {a} = 0 := by
  simpa using H.wire a ha a ha

theorem pair {a b : E} (ha : a ∈ C) (hb : b ∈ C) : δ {a,b} = dist a b := by
  exact H.wire a ha b hb

theorem nonneg (S : Finset E) (hS : S.Nonempty) (hSC : (S : Set E) ⊆ C) : 0 ≤ δ S := by
  obtain ⟨x, hx⟩ := hS
  exact (H.singleton (hSC hx)).symm.le.trans (H.monotone (Finset.singleton_subset_iff.mpr hx))

end DiagonalPriceLawsOn

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.FinitePolyhedron.Voltage.totalSpace_t2 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Set Filter
open scoped Topology

private theorem convexPatch_tendsto_increment {f : ℝ → ℝ} {t : ℝ}
    (hconv : ConvexOn ℝ (Icc 0 1) f) (ht : t ∈ Ioo 0 1) :
    Tendsto (fun h ↦ (f (t + h) - f t) / h) (𝓝[>] 0) (𝓝 (derivWithin f (Ioi t) t)) := by
  have hti : t ∈ interior (Icc (0 : ℝ) 1) := by simpa only [interior_Icc] using ht
  have hd := hconv.hasDerivWithinAt_rightDeriv_of_mem_interior hti
  have hshift : Tendsto (fun h : ℝ ↦ t + h) (𝓝[>] 0) (𝓝[>] t) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · simpa using (tendsto_const_nhds (x := t)).add
        (tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0))
    · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
      exact lt_add_of_pos_right t hh
  simpa only [Function.comp_def, slope_def_field, add_sub_cancel_left] using
    ((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1 hd).comp hshift

theorem convexPatch_price_eq_of_increment_limsup {f : ℝ → ℝ} {W : ℝ}
    (hconv : ConvexOn ℝ (Icc 0 1) f) (hcont : ContinuousOn f (Icc 0 1)) (hzero : f 0 = 0)
    (htangent : Tendsto (fun h ↦ f h / h) (𝓝[>] 0) (𝓝 W))
    (hinc : ∀ t ∈ Ioo 0 1,
      limsup (fun h ↦ (f (t + h) - f t) / h) (𝓝[>] 0) ≤ W) :
    f 1 = W := by
  have hderiv₀ : HasDerivWithinAt f W (Ioi 0) 0 := by
    apply (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).2
    change Tendsto (fun h ↦ slope f 0 h) _ _
    simpa only [slope_def_field, hzero, sub_zero] using htangent
  have hline : EqOn f (fun t ↦ W * t) (Ioo 0 1) := by
    intro t ht
    have hti : t ∈ interior (Icc (0 : ℝ) 1) := by simpa only [interior_Icc] using ht
    have hlim := convexPatch_tendsto_increment hconv ht
    have hupper := hinc t ht
    rw [hlim.limsup_eq] at hupper
    have h₀ : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
    have hlo := hconv.le_slope_of_hasDerivWithinAt_Ioi h₀ (interior_subset hti) ht.1 hderiv₀
    have hhi := (hconv.slope_le_leftDeriv_of_mem_interior h₀ hti ht.1).trans
      ((hconv.leftDeriv_le_rightDeriv_of_mem_interior hti).trans hupper)
    have heq := le_antisymm hhi hlo
    simp only [slope_def_field, hzero, sub_zero] at heq
    exact (div_eq_iff ht.1.ne').mp heq
  have hclosed := hline.of_subset_closure hcont (continuous_const.mul continuous_id).continuousOn
    Ioo_subset_Icc_self (by rw [closure_Ioo (zero_ne_one : (0 : ℝ) ≠ 1)])
  simpa using hclosed (right_mem_Icc.mpr zero_le_one)

theorem convexPatch_price_eq_of_eventually_increment_le {f : ℝ → ℝ} {W : ℝ}
    (hconv : ConvexOn ℝ (Icc 0 1) f) (hcont : ContinuousOn f (Icc 0 1)) (hzero : f 0 = 0)
    (htangent : Tendsto (fun h ↦ f h / h) (𝓝[>] 0) (𝓝 W))
    (hinc : ∀ t ∈ Ioo 0 1, ∀ ε > 0,
      ∀ᶠ h in 𝓝[>] (0 : ℝ), (f (t + h) - f t) / h ≤ W + ε) :
    f 1 = W := by
  apply convexPatch_price_eq_of_increment_limsup hconv hcont hzero htangent
  intro t ht
  have hlim := convexPatch_tendsto_increment hconv ht
  rw [hlim.limsup_eq]
  exact le_of_forall_pos_le_add fun ε hε ↦ le_of_tendsto hlim (hinc t ht ε hε)

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped Classical

theorem price_increment_le_of_subset {α : Type*} (δ : Finset α → ℝ)
    (hmono : ∀ ⦃S T : Finset α⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T)
    (hsub : IntersectingSubmodular δ) {I A : Finset α}
    (hI : I.Nonempty) (hIA : I ⊆ A) (z : α) :
    δ (insert z A) - δ A ≤ δ (insert z I) - δ I := by
  by_cases hz : z ∈ A
  · rw [Finset.insert_eq_of_mem hz, sub_self, sub_nonneg]
    exact hmono hI (Finset.subset_insert z I)
  · exact intersectingSubmodular_iff_diminishingIncrements.mp hsub hI hIA hz

theorem price_increment_le_of_hull_patch {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (δ : Finset E → ℝ)
    (hmono : ∀ ⦃S T : Finset E⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T)
    (hsub : IntersectingSubmodular δ)
    {S P : Finset E}
    (hhull : ∀ T : Finset E, (T : Set E) ⊆ convexHull ℝ (S : Set E) → δ (S ∪ T) = δ S)
    (hP : P.Nonempty)
    (hPS : (P : Set E) ⊆ convexHull ℝ (S : Set E)) (z : E) :
    δ (insert z S) - δ S ≤ δ (insert z P) - δ P := by
  have h := price_increment_le_of_subset δ hmono hsub hP (Finset.subset_union_right (s₁ := S)) z
  rw [hhull P hPS] at h
  exact (sub_le_sub_right (hmono (Finset.insert_nonempty z S)
    (Finset.insert_subset_insert z Finset.subset_union_left)) _).trans h

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem measure_projection_tie_eq_zero {x y : E} (hxy : x ≠ y) :
    stdGaussian E {u : E | ⟪u, x⟫ = ⟪u, y⟫} = 0 := by
  let L : StrongDual ℝ E := innerSL ℝ (x - y)
  have hnorm : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have : NullSingletonClass ((stdGaussian E).map L) := by
    rw [IsGaussian.map_eq_gaussianReal]
    apply nullSingletonClass_gaussianReal
    rw [variance_dual_stdGaussian, ne_eq, Real.toNNReal_eq_zero, not_le]
    simpa only [L, innerSL_apply_norm] using sq_pos_of_pos hnorm
  have hzero := measure_singleton (μ := (stdGaussian E).map L) (0 : ℝ)
  rw [Measure.map_apply L.continuous.measurable (measurableSet_singleton _)] at hzero
  convert hzero using 2
  all_goals try with_reducible_and_instances rfl
  ext u
  change ⟪u, x⟫ = ⟪u, y⟫ ↔ ⟪x - y, u⟫ = 0
  rw [real_inner_comm u (x - y), inner_sub_right, sub_eq_zero]

theorem ae_no_ties (S : Finset E) :
    ∀ᵐ u ∂stdGaussian E, ∀ x ∈ S, ∀ y ∈ S, ⟪u, x⟫ = ⟪u, y⟫ → x = y := by
  apply (ae_ball_iff S.countable_toSet).2
  intro x _
  apply (ae_ball_iff S.countable_toSet).2
  intro y _
  by_cases hxy : x = y
  · exact Filter.Eventually.of_forall fun _ _ ↦ hxy
  have h : ∀ᵐ u ∂stdGaussian E, ⟪u, x⟫ ≠ ⟪u, y⟫ := by
    simpa only [ae_iff, not_not] using measure_projection_tie_eq_zero hxy
  filter_upwards [h] with u hu heq using False.elim (hu heq)

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology RealInnerProductSpace Classical

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem mem_normalConeAtZero_centeredSites (S : Finset E) (v u : E) :
    u ∈ normalConeAtZero (centeredSites S v) ↔ ∀ w ∈ S, ⟪u, w⟫ ≤ ⟪u, v⟫ := by
  simp [normalConeAtZero, centeredSites, inner_sub_right]

theorem sum_normalCone_indicators {S : Finset E} (h0 : 0 ∈ S) (u : E)
    (htie : ∀ x ∈ S, ∀ y ∈ S, ⟪u, x⟫ = ⟪u, y⟫ → x = y) :
    ∑ v ∈ S, (normalConeAtZero (centeredSites S v)).indicator (fun g ↦ max ⟪g, v⟫ 0) u =
      support S ⟨0, h0⟩ u := by
  obtain ⟨v, hv, hmax⟩ := Finset.exists_mem_eq_sup' (s := S) ⟨0, h0⟩ (fun x ↦ ⟪u, x⟫)
  change support S ⟨0, h0⟩ u = ⟪u, v⟫ at hmax
  have hu : ∀ w ∈ S, ⟪u, w⟫ ≤ ⟪u, v⟫ := fun w hw ↦
    (S.le_sup' (fun x ↦ ⟪u, x⟫) hw).trans_eq hmax
  rw [Finset.sum_eq_single_of_mem v hv]
  · rw [Set.indicator_of_mem ((mem_normalConeAtZero_centeredSites S v u).mpr hu)]
    exact (max_eq_left ((support_nonneg_of_zero_mem h0 u).trans_eq hmax)).trans hmax.symm
  · intro w hw hne
    apply Set.indicator_of_notMem
    intro h
    have hle := (mem_normalConeAtZero_centeredSites S w u).mp h v hv
    exact hne (htie w hw v hv (le_antisymm (hu w hw) hle))

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem sum_normalCone_marginals {S : Finset E} (h0 : 0 ∈ S) :
    ∑ v ∈ S, Real.sqrt (2 * Real.pi) *
      ∫ u in normalConeAtZero (centeredSites S v), max ⟪u, v⟫ 0 ∂stdGaussian E =
      meanWidth S ⟨0, h0⟩ := by
  rw [← Finset.mul_sum]
  unfold meanWidth
  congr 1
  simp_rw [← integral_indicator (measurableSet_normalConeAtZero _)]
  rw [← integral_finsetSum]
  · exact integral_congr_ae ((ae_no_ties S).mono fun u hu ↦ sum_normalCone_indicators h0 u hu)
  · intro v _
    exact ((IsGaussian.integrable_fun_id (μ := stdGaussian E)).inner_const (𝕜 := ℝ) v |>.sup
      (integrable_const 0)).indicator (measurableSet_normalConeAtZero _)

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.BinPackingGames.Foundations.PCP.InitialGraph.vertexNonempty _root_.OAI.HyperbolicObstruction.FinitePolyhedron.Voltage.deckAction _root_.OAI.LinearAlgebra.SpectralBooks.noncentralGrid_nonempty _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1 _root_.OAI.LinearAlgebra.SpectralBooks.UniformDecorations.instNonemptyTag
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology RealInnerProductSpace Classical

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable (δ : Finset E → ℝ)
  (hmono : ∀ ⦃S T : Finset E⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T)
  (hsub : IntersectingSubmodular δ)
  {S : Finset E}
  (hhull : ∀ T : Finset E, (T : Set E) ⊆ convexHull ℝ (S : Set E) →
    δ (S ∪ T) = δ S)

include hmono hsub hhull

omit [BorelSpace E] in

theorem eventually_price_increment_div_le_dilated {y : E} (hy : y ∈ S) (v : E)
    (htangent : HasTangentMeanWidth δ y) {M : ℝ} (hM : 0 < M) {ε : ℝ} (hε : 0 < ε) :
    let U := (centeredSites S y).image (M • ·)
    ∀ᶠ h in 𝓝[>] (0 : ℝ), (δ (insert (y + h • v) S) - δ S) / h ≤
      meanWidth (insert v U) (Finset.insert_nonempty _ _) -
      meanWidth U ((Finset.Nonempty.image (⟨y, hy⟩ : S.Nonempty) _).image _) + ε := by
  let U := (centeredSites S y).image (M • ·)
  have hU : U.Nonempty := (Finset.Nonempty.image (⟨y, hy⟩ : S.Nonempty) _).image _
  have hlim := (htangent (insert v U) (Finset.insert_nonempty _ _)).sub (htangent U hU)
  have happ := hlim.eventually_lt_const (lt_add_of_pos_right _ hε)
  filter_upwards [Ioo_mem_nhdsGT (one_div_pos.mpr hM), happ] with h hh hbound
  let P := U.image (fun w ↦ y + h • w)
  have hPS : (P : Set E) ⊆ convexHull ℝ (S : Set E) := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨w, hw, rfl⟩
    rcases Finset.mem_image.mp hw with ⟨z, hz, rfl⟩
    rcases Finset.mem_image.mp hz with ⟨a, ha, rfl⟩
    rw [smul_smul]
    apply segment_subset_convexHull (s := (S : Set E)) hy ha
    rw [segment_eq_image']
    exact Set.mem_image_of_mem _ ⟨mul_nonneg hh.1.le hM.le, ((lt_div_iff₀ hM).mp hh.2).le⟩
  have hinc := price_increment_le_of_hull_patch δ hmono hsub hhull (hU.image _) hPS
    (y + h • v)
  simp only [Finset.image_insert, ← sub_div] at hbound
  exact (div_le_div_of_nonneg_right hinc hh.1.le).trans hbound.le

theorem eventually_price_increment_div_le_normalCone {y : E} (hy : y ∈ S)
    (v : E) (htangent : HasTangentMeanWidth δ y) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), (δ (insert (y + h • v) S) - δ S) / h ≤
      Real.sqrt (2 * Real.pi) *
        (∫ u in normalConeAtZero (centeredSites S y), max ⟪u, v⟫ 0 ∂stdGaussian E) + ε := by
  have h0 : 0 ∈ centeredSites S y := Finset.mem_image.mpr ⟨y, hy, sub_self y⟩
  have hlim := tendsto_meanWidth_insert_smul_sub h0 v
  have happ := hlim.eventually_lt_const (lt_add_of_pos_right _ (half_pos hε))
  obtain ⟨M, hM, hnear⟩ := ((eventually_gt_atTop (0 : ℝ)).and happ).exists
  filter_upwards [eventually_price_increment_div_le_dilated δ hmono hsub hhull hy v htangent
    hM (half_pos hε)] with h hbound
  linarith

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

variable {α ι : Type*} [DecidableEq α] {δ : Finset α → ℝ}

theorem conditioning_union_image_le_of_nonempty
    (hmono : ∀ ⦃S T : Finset α⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T)
    (hsub : IntersectingSubmodular δ) {B : Finset α} (hB : B.Nonempty)
    (s : Finset ι) (tip : ι → α) :
    δ (B ∪ s.image tip) ≤ δ B + ∑ i ∈ s, (δ (insert (tip i) B) - δ B) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.image_insert, Finset.union_insert, Finset.sum_insert hi]
    by_cases hx : tip i ∈ B ∪ s.image tip
    · rw [Finset.insert_eq_of_mem hx]
      have hinc : δ B ≤ δ (insert (tip i) B) := hmono hB (Finset.subset_insert _ _)
      linarith
    · have hinc := intersectingSubmodular_iff_diminishingIncrements.mp hsub
          (I := B) (A := B ∪ s.image tip) hB Finset.subset_union_left hx
      linarith

theorem conditioning_union_image_le (hmono : Monotone δ)
    (hsub : IntersectingSubmodular δ) {B : Finset α} (hB : B.Nonempty)
    (s : Finset ι) (tip : ι → α) :
    δ (B ∪ s.image tip) ≤ δ B + ∑ i ∈ s, (δ (insert (tip i) B) - δ B) :=
  conditioning_union_image_le_of_nonempty (fun _ _ _ h => hmono h) hsub hB s tip

theorem conditioning_image_le (hmono : Monotone δ)
    (hsub : IntersectingSubmodular δ) {B : Finset α} (hB : B.Nonempty)
    (s : Finset ι) (tip : ι → α) :
    δ (s.image tip) ≤ δ B + ∑ i ∈ s, (δ (insert (tip i) B) - δ B) :=
  (hmono Finset.subset_union_right).trans (conditioning_union_image_le hmono hsub hB s tip)

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology RealInnerProductSpace Classical

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem normalConeAtZero_centeredSites_smul (S : Finset E) (v : E) {t : ℝ} (ht : 0 < t) :
    normalConeAtZero (centeredSites (S.image (t • ·)) (t • v)) =
      normalConeAtZero (centeredSites S v) := by
  ext u
  simp [mem_normalConeAtZero_centeredSites, real_inner_smul_right, ht]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem eventually_dilation_increment_div_le
    (δ : Finset E → ℝ) (hmono : Monotone δ) (hsub : IntersectingSubmodular δ)
    {S : Finset E} (h0 : 0 ∈ S) (t : ℝ)
    (hlocal : ∀ v ∈ S, ∀ ε > (0 : ℝ), ∀ᶠ h in 𝓝[>] (0 : ℝ),
      (δ (insert (t • v + h • v) (S.image (t • ·))) - δ (S.image (t • ·))) / h ≤
        marginal S v + ε) :
    ∀ ε > (0 : ℝ), ∀ᶠ h in 𝓝[>] (0 : ℝ),
      (δ (S.image ((t + h) • ·)) - δ (S.image (t • ·))) / h ≤ meanWidth S ⟨0, h0⟩ + ε := by
  intro ε hε
  have hS : S.Nonempty := ⟨0, h0⟩
  have hcard : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  filter_upwards [self_mem_nhdsWithin, (eventually_all_finset S).mpr
    (fun v hv ↦ hlocal v hv (ε / S.card) (div_pos hε hcard))]
    with h (hh : 0 < h) hbound
  have hc := conditioning_image_le hmono hsub (hS.image (t • ·)) S ((t + h) • ·)
  calc
    _ ≤ (∑ v ∈ S, (δ (insert ((t + h) • v) (S.image (t • ·))) - δ (S.image (t • ·)))) / h :=
      div_le_div_of_nonneg_right (by linarith only [hc]) hh.le
    _ = ∑ v ∈ S, (δ (insert (t • v + h • v) (S.image (t • ·))) -
        δ (S.image (t • ·))) / h := by rw [Finset.sum_div]; simp_rw [add_smul]
    _ ≤ ∑ v ∈ S, (marginal S v + ε / S.card) := Finset.sum_le_sum hbound
    _ = meanWidth S ⟨0, h0⟩ + ε := by
      rw [Finset.sum_add_distrib, show ∑ v ∈ S, marginal S v = meanWidth S ⟨0, h0⟩ from
        sum_normalCone_marginals h0, Finset.sum_const, nsmul_eq_mul]
      field_simp

theorem flatDiagonalLaw_of_tangentMeanWidth
    (δ : Finset E → ℝ) (hmono : Monotone δ) (hsub : IntersectingSubmodular δ)
    {S : Finset E} (h0 : 0 ∈ S) (hzero : δ {0} = 0)
    (hhull : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ T : Finset E,
      (T : Set E) ⊆ convexHull ℝ (S.image (t • ·) : Set E) →
      δ (S.image (t • ·) ∪ T) = δ (S.image (t • ·)))
    (hconv : ConvexOn ℝ (Icc (0 : ℝ) 1) (fun t ↦ δ (S.image (t • ·))))
    (hcont : ContinuousOn (fun t : ℝ ↦ δ (S.image (t • ·))) (Icc 0 1))
    (htan : ∀ t ∈ Ico (0 : ℝ) 1, ∀ v ∈ S, HasTangentMeanWidth δ (t • v)) :
    δ S = meanWidth S ⟨0, h0⟩ := by
  have hS : S.Nonempty := ⟨0, h0⟩
  have htan₀ : HasTangentMeanWidth δ 0 := by simpa using htan 0 ⟨le_rfl, zero_lt_one⟩ 0 h0
  have h := convexPatch_price_eq_of_eventually_increment_le hconv hcont
    (by simpa [Finset.image_const hS] using hzero) (by simpa using htan₀ S hS) ?_
  · simpa using h
  · intro t ht
    apply eventually_dilation_increment_div_le δ hmono hsub h0 t
    intro v hv ε hε
    have hy := Finset.mem_image_of_mem (t • ·) hv
    have hlocal := eventually_price_increment_div_le_normalCone δ
      (fun _ _ _ h ↦ hmono h) hsub (hhull t ht) hy v
      (htan t ⟨ht.1.le, ht.2⟩ v hv) hε
    simpa only [marginal, normalConeAtZero_centeredSites_smul S v ht.1] using hlocal

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.FinitePolyhedron.Voltage.totalSpace_t2 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

section

open scoped RealInnerProductSpace Classical Pointwise
open Metric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem mem_hull_of_forall_unit (T : Finset E) (hT : T.Nonempty) (x : E)
    (h : ∀ u : E, ‖u‖ = 1 → ∃ y ∈ convexHull ℝ (T : Set E), ⟪u, x⟫ ≤ ⟪u, y⟫) :
    x ∈ convexHull ℝ (T : Set E) := by
  by_contra hx
  obtain ⟨f, c, hf, hfx⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _)
    (T.finite_toSet.isClosed_convexHull ℝ) hx
  let w := (InnerProductSpace.toDual ℝ E).symm f
  have hw (y : E) : ⟪w, y⟫ = f y := InnerProductSpace.toDual_symm_apply
  have hpos : 0 < ‖w‖ := by
    by_contra! hn
    have hw0 := norm_eq_zero.mp (le_antisymm hn (norm_nonneg _))
    have hz (y : E) : f y = 0 := by simpa [hw0] using (hw y).symm
    obtain ⟨t, ht⟩ := hT
    exact (lt_irrefl (0 : ℝ)) (by simpa [hz] using (hf t (subset_convexHull ℝ _ ht)).trans hfx)
  obtain ⟨y, hy, hxy⟩ := h (‖w‖⁻¹ • w) (by simp [norm_smul, hpos.ne'])
  simp only [real_inner_smul_left, hw] at hxy
  exact (not_le.mpr ((hf y hy).trans hfx)) (le_of_mul_le_mul_left hxy (inv_pos.mpr hpos))

private theorem subset_hull_add_of_support_le (S T Q : Finset E) (hS : S.Nonempty)
    (hT : T.Nonempty) (hQ : Q.Nonempty)
    (hball : closedBall (0 : E) 1 ⊆ convexHull ℝ (Q : Set E))
    (ε : ℝ)
    (h : ∀ u ∈ sphere (0 : E) 1, support S hS u ≤ support T hT u + ε) :
    (S : Set E) ⊆ convexHull ℝ ((T + Q.image (ε • ·) : Finset E) : Set E) := by
  intro x hx
  apply mem_hull_of_forall_unit _ (hT.add (hQ.image _))
  intro u hu
  have hus : u ∈ sphere (0 : E) 1 := by simpa using hu
  obtain ⟨y, hy, hsup⟩ := T.exists_mem_eq_sup' hT (fun y ↦ ⟪u, y⟫)
  refine ⟨y + ε • u, ?_, ?_⟩
  · rw [Finset.coe_add, Finset.coe_image, convexHull_add]
    have hscale : ε • u ∈ convexHull ℝ ((fun y : E ↦ ε • y) '' (Q : Set E)) := by
      change ε • u ∈ convexHull ℝ (ε • (Q : Set E))
      rw [convexHull_smul]
      exact Set.smul_mem_smul_set (hball (sphere_subset_closedBall hus))
    exact Set.add_mem_add (subset_convexHull ℝ (T : Set E) hy) hscale
  · have hl : ⟪u, x⟫ ≤ support S hS u := S.le_sup' _ hx
    have hr : support T hT u = ⟪u, y⟫ := hsup
    simpa only [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu,
      one_pow, mul_one, hr] using hl.trans (h u hus)

theorem exists_price_lipschitz_of_jointConvex (δ : Finset E → ℝ)
    (hjoint : JointlyConvexPrice δ)
    (hmono : ∀ ⦃S T : Finset E⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T)
    (hscale : ∀ (S : Finset E), S.Nonempty → ∀ r : ℝ, 0 < r →
      δ (S.image (r • ·)) = r * δ S) :
    ∃ C : ℝ, ∀ ε > 0, ∀ S T : Finset E, ∀ hS : S.Nonempty, ∀ hT : T.Nonempty,
      (∀ u ∈ sphere (0 : E) 1, |support S hS u - support T hT u| ≤ ε) →
          |δ S - δ T| ≤ C * ε := by
  obtain ⟨Q, hQball, _⟩ := (convex_closedBall (0 : E) 1).exists_subset_interior_convexHull_finset_of_isCompact
    (isCompact_closedBall _ _) (t := Set.univ) Filter.univ_mem
  have hball := hQball.trans interior_subset
  have hQ : Q.Nonempty := by
    by_contra! h
    subst Q
    simpa using hball (show (0 : E) ∈ closedBall 0 1 by simp)
  refine ⟨δ Q, ?_⟩
  intro ε he S T hS hT h
  have hdir (A B : Finset E) (hA : A.Nonempty) (hB : B.Nonempty)
      (hAB : ∀ u ∈ sphere (0 : E) 1, support A hA u ≤ support B hB u + ε) :
      δ A ≤ δ B + ε * δ Q := by
    let P := B + Q.image (ε • ·)
    have hP : P.Nonempty := hB.add (hQ.image _)
    have hsub := subset_hull_add_of_support_le A B Q hA hB hQ hball ε hAB
    calc
      δ A ≤ δ (P ∪ A) := hmono hA Finset.subset_union_right
      _ = δ P := price_union_of_subset_convexHull δ hjoint hmono P A hP hsub
      _ ≤ δ B + δ (Q.image (ε • ·)) := price_add_le_of_jointConvex δ hjoint hscale
        B _ hB (hQ.image _)
      _ = _ := by rw [hscale Q hQ ε he]
  have hST := hdir S T hS hT (fun u hu ↦ by linarith [(abs_le.mp (h u hu)).2])
  have hTS := hdir T S hT hS (fun u hu ↦ by linarith [(abs_le.mp (h u hu)).1])
  rw [mul_comm]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped Pointwise

variable {E : Type*} [NormedAddCommGroup E] [DecidableEq E]

private theorem subset_translates (S : Finset E) (v : E) (n : ℕ) :
    S ⊆ translates S v n := by
  cases n with
  | zero => rfl
  | succ n => exact Finset.subset_union_left

private theorem mem_lastTranslate {S : Finset E} {x : E} (hx : x ∈ S) (v : E) (n : ℕ) :
    x + n • v ∈ translates S v n := by
  induction n with
  | zero => simpa [translates] using hx
  | succ n ih =>
    apply Finset.mem_union_right
    rw [succ_nsmul, ← add_assoc]
    exact Finset.add_mem_add ih (Finset.mem_singleton_self _)

private theorem price_translates_le (δ : Finset E → ℝ)
    (hmono : ∀ ⦃S T : Finset E⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T)
    (htrans : ∀ (S : Finset E), S.Nonempty → ∀ v : E, δ (S + {v}) = δ S)
    (hsubmod : IntersectingSubmodular δ) (S : Finset E) (hS : S.Nonempty) (v : E) (n : ℕ) :
    δ (translates S v n) ≤ δ S + n * (δ (S ∪ (S + {v})) - δ S) := by
  induction n with
  | zero => simp [translates]
  | succ n ih =>
    let P := translates S v n
    have hSP : S ⊆ P := subset_translates S v n
    have hP := hS.mono hSP
    let X := P + {v}
    let B := S ∪ (S + {v})
    have hSX : S + {v} ⊆ X := Finset.add_subset_add_right hSP
    have hSB : S + {v} ⊆ B := Finset.subset_union_right
    have hSI : S + {v} ⊆ X ∩ B := Finset.subset_inter hSX hSB
    have hS' : (S + {v}).Nonempty := hS.add (Finset.singleton_nonempty _)
    have hU : X ∪ B = translates S v (n+1) := by
      change X ∪ (S ∪ (S + {v})) = S ∪ X
      ext x
      simp only [Finset.mem_union]
      grind
    have hstep := hsubmod (A := X) (B := B) (hS'.mono hSI)
    have hinter := hmono hS' hSI
    have hX : δ X = δ P := htrans P hP v
    rw [hU, hX] at hstep
    rw [htrans S hS v] at hinter
    dsimp [B, P] at hstep
    push_cast
    linarith

variable [NormedSpace ℝ E]

theorem price_add_segment (δ : Finset E → ℝ)
    (hmono : ∀ ⦃S T : Finset E⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T)
    (htrans : ∀ (S : Finset E), S.Nonempty → ∀ v : E, δ (S + {v}) = δ S)
    (hsubmod : IntersectingSubmodular δ)
    (hsubadd : ∀ (S T : Finset E), S.Nonempty → T.Nonempty → δ (S + T) ≤ δ S + δ T)
    (hpair : ∀ x y : E, δ {x, y} = dist x y)
    (S : Finset E) (hS : S.Nonempty) (v : E) :
    δ (S + {0, v}) = δ S + ‖v‖ := by
  have hseg : S + {0, v} = S ∪ (S + {v}) := by
    rw [show ({0, v} : Finset E) = {0} ∪ {v} by simp, Finset.add_union]
    change S + 0 ∪ (S + {v}) = _
    rw [add_zero]
  apply le_antisymm
  · simpa [hpair] using hsubadd S {0, v} hS (Finset.insert_nonempty _ _)
  rw [hseg]
  obtain ⟨x, hx⟩ := hS
  by_contra! hlt
  have hgap : 0 < ‖v‖ - (δ (S ∪ (S + {v})) - δ S) := by linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (δ S / (‖v‖ - (δ (S ∪ (S + {v})) - δ S)))
  have hlarge := (div_lt_iff₀ hgap).mp hn
  have hupper := price_translates_le δ hmono htrans hsubmod S ⟨x, hx⟩ v n
  have hmem : ({x, x + n • v} : Finset E) ⊆ translates S v n := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨subset_translates S v n hx, mem_lastTranslate hx v n⟩
  have hlower := hmono (Finset.insert_nonempty _ _) hmem
  rw [hpair, dist_eq_norm', add_sub_cancel_left, ← Nat.cast_smul_eq_nsmul ℝ, norm_smul,
    Real.norm_natCast] at hlower
  linarith

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped Pointwise

variable {E : Type*} [NormedAddCommGroup E] [DecidableEq E]

theorem triangle_add_neg_eq_segments (x y z : E) :
    ({x, y, z} : Finset E) + {-x, -y, -z} =
      ({0, y - x} : Finset E) + {0, z - y} + {0, x - z} := by
  ext t
  simp only [Finset.mem_add, Finset.mem_insert, Finset.mem_singleton,
    exists_eq_or_imp, exists_eq_left, zero_add, add_zero]
  simp only [or_and_right, exists_or, exists_eq_left']
  abel_nf
  tauto

theorem price_add_triangle (δ : Finset E → ℝ)
    (hsubadd : ∀ (S T : Finset E), S.Nonempty → T.Nonempty → δ (S + T) ≤ δ S + δ T)
    (hsegment : ∀ (S : Finset E), S.Nonempty → ∀ v : E, δ (S + {0, v}) = δ S + ‖v‖)
    (htriangle : ∀ x y z : E, δ {x, y, z} = (dist x y + dist y z + dist z x) / 2)
    (S : Finset E) (hS : S.Nonempty) (x y z : E) :
    δ (S + {x, y, z}) = δ S + δ {x, y, z} := by
  let T : Finset E := {x, y, z}
  let U : Finset E := {-x, -y, -z}
  have hT : T.Nonempty := Finset.insert_nonempty _ _
  have hU : U.Nonempty := Finset.insert_nonempty _ _
  have hsum : δ ((S + T) + U) = δ S + (dist x y + dist y z + dist z x) := by
    rw [add_assoc, triangle_add_neg_eq_segments, ← add_assoc, ← add_assoc]
    repeat rw [hsegment _ _ _]
    · simp only [dist_eq_norm']
      ring
    all_goals repeat first | apply Finset.Nonempty.add | exact Finset.insert_nonempty _ _ | exact hS
  have h₂ := hsubadd (S + T) U (hS.add hT) hU
  rw [hsum] at h₂
  have hpriceT := htriangle x y z
  have hpriceU := htriangle (-x) (-y) (-z)
  simp only [dist_neg_neg] at hpriceU
  change δ (S + T) = δ S + δ T
  change δ T = _ at hpriceT
  change δ U = _ at hpriceU
  exact le_antisymm (hsubadd S T hS hT) (by linarith)

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open MeasureTheory ProbabilityTheory Metric Filter
open scoped RealInnerProductSpace Pointwise Classical

noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem support_add (S T : Finset E) (hS : S.Nonempty) (hT : T.Nonempty) (u : E) :
    support (S + T) (hS.add hT) u = support S hS u + support T hT u := by
  unfold support
  apply le_antisymm
  · apply Finset.sup'_le
    intro z hz
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp hz
    rw [inner_add_right]
    exact add_le_add (S.le_sup' (fun v ↦ ⟪u, v⟫) hx) (T.le_sup' (fun v ↦ ⟪u, v⟫) hy)
  · obtain ⟨x, hx, ex⟩ := Finset.exists_mem_eq_sup' hS (fun v ↦ ⟪u, v⟫)
    obtain ⟨y, hy, ey⟩ := Finset.exists_mem_eq_sup' hT (fun v ↦ ⟪u, v⟫)
    rw [ex, ey, ← inner_add_right]
    exact (S + T).le_sup' (fun v ↦ ⟪u, v⟫) (Finset.add_mem_add hx hy)

theorem sphereSupport_add (S T : Finset E) (hS : S.Nonempty) (hT : T.Nonempty) :
    sphereSupport (S + T) (hS.add hT) = sphereSupport S hS + sphereSupport T hT := by
  ext u
  exact support_add S T hS hT u

theorem sphereSupport_zero : sphereSupport ({0} : Finset E) (Finset.singleton_nonempty _) = 0 := by
  ext u
  simp [sphereSupport, support]

theorem support_smul_direction (S : Finset E) (hS : S.Nonempty) (u : E) {a : ℝ} (ha : 0 ≤ a) :
    support S hS (a • u) = a * support S hS u := by
  unfold support
  simpa only [real_inner_smul_left, Function.comp_def] using
    (Finset.apply_sup'_eq_sup'_comp hS (a * ·)
      (fun b c ↦ mul_max_of_nonneg b c ha) (f := fun x ↦ ⟪u, x⟫)).symm

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem meanWidth_add (S T : Finset E) (hS : S.Nonempty) (hT : T.Nonempty) :
    meanWidth (S + T) (hS.add hT) = meanWidth S hS + meanWidth T hT := by
  simp only [meanWidth, support_add S T hS hT, integral_add (integrable_support S hS) (integrable_support T hT),
    mul_add]

theorem abs_meanWidth_sub_le (S T : Finset E) (hS : S.Nonempty) (hT : T.Nonempty) {ε : ℝ}
    (hclose : ∀ u ∈ sphere (0 : E) 1, |support S hS u - support T hT u| ≤ ε) :
    |meanWidth S hS - meanWidth T hT| ≤
      (Real.sqrt (2 * Real.pi) * ∫ u : E, ‖u‖ ∂stdGaussian E) * ε := by
  have pointwise (u : E) : |support S hS u - support T hT u| ≤ ε * ‖u‖ := by
    by_cases hu : u = 0
    · simp [hu, support]
    let w := NormedSpace.normalize u
    have hw : w ∈ sphere (0 : E) 1 := by simp [w, NormedSpace.norm_normalize hu]
    have heq : ‖u‖ • w = u := NormedSpace.norm_smul_normalize u
    calc
      _ = ‖u‖ * |support S hS w - support T hT w| := by
        conv_lhs => rw [← heq]
        rw [support_smul_direction _ _ _ (norm_nonneg u), support_smul_direction _ _ _ (norm_nonneg u),
          ← mul_sub, abs_mul, abs_norm]
      _ ≤ ε * ‖u‖ := (mul_le_mul_of_nonneg_left (hclose w hw) (norm_nonneg u)).trans_eq (mul_comm _ _)
  have integralBound := norm_integral_le_of_norm_le
    (f := fun u ↦ support S hS u - support T hT u)
    ((IsGaussian.integrable_fun_id (μ := stdGaussian E)).norm.const_mul ε)
    (Eventually.of_forall pointwise)
  simp only [Real.norm_eq_abs, integral_const_mul] at integralBound
  rw [meanWidth, meanWidth, ← mul_sub, ← integral_sub (integrable_support S hS) (integrable_support T hT),
    abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact (mul_le_mul_of_nonneg_left integralBound (Real.sqrt_nonneg _)).trans_eq (by ring)

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

private theorem norm_sup_zero_add_le (f g : C(X, ℝ)) :
    ‖(f + g) ⊔ 0‖ ≤ ‖f ⊔ 0‖ + ‖g ⊔ 0‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).2
  intro x
  change |max (f x + g x) 0| ≤ _
  rw [abs_of_nonneg (le_max_right _ _)]
  apply max_le
  · have hf := (f ⊔ 0).apply_le_norm x
    have hg := (g ⊔ 0).apply_le_norm x
    change max (f x) 0 ≤ _ at hf
    change max (g x) 0 ≤ _ at hg
    exact add_le_add ((le_max_left _ _).trans hf) ((le_max_left _ _).trans hg)
  · positivity

private theorem norm_sup_zero_smul (c : ℝ) (hc : 0 ≤ c) (f : C(X, ℝ)) :
    ‖(c • f) ⊔ 0‖ = c * ‖f ⊔ 0‖ := by
  have h : (c • f) ⊔ 0 = c • (f ⊔ 0) := by
    ext x
    change max (c * f x) 0 = c * max (f x) 0
    rw [mul_max_of_nonneg _ _ hc, mul_zero]
  rw [h, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]

private theorem norm_le_parts (f : C(X, ℝ)) : ‖f‖ ≤ ‖f ⊔ 0‖ + ‖(-f) ⊔ 0‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).2
  intro x
  have hf := (f ⊔ 0).apply_le_norm x
  have hn := ((-f) ⊔ 0).apply_le_norm x
  change max (f x) 0 ≤ _ at hf
  change max (-f x) 0 ≤ _ at hn
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · linarith [le_max_left (-f x) 0, norm_nonneg (f ⊔ 0)]
  · linarith [le_max_left (f x) 0, norm_nonneg ((-f) ⊔ 0)]

theorem exists_positiveLinearMap_sub (L : C(X, ℝ) →L[ℝ] ℝ) :
    ∃ P N : C(X, ℝ) →ₚ[ℝ] ℝ, ∀ f, L f = P f - N f := by
  let D : Submodule ℝ (C(X, ℝ) × C(X, ℝ)) :=
    { carrier := {p | p.1 = p.2}
      zero_mem' := rfl
      add_mem' := fun {a b} ha hb ↦ congrArg₂ (· + ·) ha hb
      smul_mem' := fun c _ ha ↦ congrArg (c • ·) ha }
  let F : (C(X, ℝ) × C(X, ℝ)) →ₗ.[ℝ] ℝ :=
    ⟨D, L.toLinearMap.comp ((LinearMap.fst ℝ _ _).comp D.subtype)⟩
  let B (p : C(X, ℝ) × C(X, ℝ)) := ‖L‖ * (‖p.1 ⊔ 0‖ + ‖(-p.2) ⊔ 0‖)
  obtain ⟨G, hdiag, hG⟩ := exists_extension_of_le_sublinear F B
    (by
      intro c hc p
      change ‖L‖ * (‖(c • p.1) ⊔ 0‖ + ‖(-(c • p.2)) ⊔ 0‖) = c * B p
      rw [← smul_neg, norm_sup_zero_smul c hc.le, norm_sup_zero_smul c hc.le]
      dsimp [B]
      ring)
    (by
      intro p q
      change ‖L‖ * (‖(p.1 + q.1) ⊔ 0‖ + ‖(-(p.2 + q.2)) ⊔ 0‖) ≤ B p + B q
      rw [neg_add]
      dsimp [B]
      rw [← mul_add]
      apply mul_le_mul_of_nonneg_left _ L.opNorm_nonneg
      linarith [norm_sup_zero_add_le p.1 q.1, norm_sup_zero_add_le (-p.2) (-q.2)])
    (by
      intro p
      have hp : p.val.1 = p.val.2 := p.property
      change L p.val.1 ≤ ‖L‖ * (‖p.val.1 ⊔ 0‖ + ‖(-p.val.2) ⊔ 0‖)
      rw [← hp]
      exact (le_abs_self _).trans <| (L.le_opNorm _).trans <|
        mul_le_mul_of_nonneg_left (norm_le_parts _) L.opNorm_nonneg)
  let P := G.comp (LinearMap.inl ℝ C(X, ℝ) C(X, ℝ))
  let N := -G.comp (LinearMap.inr ℝ C(X, ℝ) C(X, ℝ))
  have hP (f : C(X, ℝ)) (hf : 0 ≤ f) : 0 ≤ P f := by
    have h := hG (-f, 0)
    have hf' : -f ≤ 0 := fun x ↦ neg_nonpos.mpr (hf x)
    have hneg : (-f, (0 : C(X, ℝ))) = -(f, 0) := by simp
    have hbound : B (-f, 0) = 0 := by simp [B, sup_eq_right.mpr hf']
    rw [hbound, hneg, map_neg, neg_nonpos] at h
    exact h
  have hN (f : C(X, ℝ)) (hf : 0 ≤ f) : 0 ≤ N f := by
    have h := hG (0, f)
    have hf' : -f ≤ 0 := fun x ↦ neg_nonpos.mpr (hf x)
    simpa [B, sup_eq_right.mpr hf', N] using h
  refine ⟨{ P with monotone' := fun a b h ↦ ?_ }, { N with monotone' := fun a b h ↦ ?_ }, ?_⟩
  · simpa using hP (b - a) (fun x ↦ sub_nonneg.mpr (h x))
  · simpa using hN (b - a) (fun x ↦ sub_nonneg.mpr (h x))
  · intro f
    have h := (hdiag ⟨(f, f), rfl⟩).symm
    change L f = G (f, 0) - -G (0, f)
    change L f = G (f, f) at h
    rw [h, sub_neg_eq_add, ← map_add]
    simp

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.FinitePolyhedron.Voltage.totalSpace_t2 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

theorem measure_eq_of_moments_of_mem_Icc {μ ν : Measure ℝ} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {a b : ℝ} (hμ : ∀ᵐ x ∂μ, x ∈ Icc a b)
    (hν : ∀ᵐ x ∂ν, x ∈ Icc a b)
    (hm : ∀ n : ℕ, (∫ x, x ^ n ∂μ) = ∫ x, x ^ n ∂ν) : μ = ν := by
  have hdom (ξ : Measure ℝ) [IsFiniteMeasure ξ] (hξ : ∀ᵐ x ∂ξ, x ∈ Icc a b) :
      integrableExpSet id ξ = univ :=
    eq_univ_of_forall fun _ ↦ integrable_exp_mul_of_mem_Icc aemeasurable_id hξ
  have hhol (ξ : Measure ℝ) [IsFiniteMeasure ξ] (hξ : ∀ᵐ x ∂ξ, x ∈ Icc a b) :
      AnalyticOnNhd ℂ (complexMGF id ξ) univ := by
    simpa [hdom ξ hξ] using (analyticOnNhd_complexMGF (X := id) (μ := ξ))
  have hder (ξ : Measure ℝ) [IsFiniteMeasure ξ] (hξ : ∀ᵐ x ∂ξ, x ∈ Icc a b) (n : ℕ) :
      iteratedDeriv n (complexMGF id ξ) 0 = ((∫ x, x ^ n ∂ξ : ℝ) : ℂ) := by
    rw [iteratedDeriv_complexMGF (by simp [hdom ξ hξ])]
    simp only [id_eq, zero_mul, Complex.exp_zero, mul_one, ← Complex.ofReal_pow,
      integral_complex_ofReal]
  apply Measure.ext_of_complexMGF_id_eq
  apply (hhol μ hμ).eq_of_eventuallyEq (hhol ν hν) (z₀ := 0)
  have hμseries := ((hhol μ hμ) 0 (mem_univ _)).hasFPowerSeriesAt
  have hνseries := ((hhol ν hν) 0 (mem_univ _)).hasFPowerSeriesAt
  simp_rw [hder μ hμ, hm] at hμseries
  simp_rw [hder ν hν] at hνseries
  filter_upwards [hμseries.eventually_hasSum_sub, hνseries.eventually_hasSum_sub] with z hz hz'
  exact hz.unique hz'

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open MeasureTheory Metric Set
open scoped InnerProductSpace

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "S" => sphere (0 : E) 1

theorem sphereMeasure_eq_of_negative_projection (ξ η : Measure S)
    [IsFiniteMeasure ξ] [IsFiniteMeasure η]
    (h : ∀ z : E, (ξ.restrict {x : S | ⟪(x : E), z⟫_ℝ ≤ 0}).map (fun x : S ↦ ⟪(x : E), z⟫_ℝ)
      = (η.restrict {x : S | ⟪(x : E), z⟫_ℝ ≤ 0}).map (fun x : S ↦ ⟪(x : E), z⟫_ℝ)) :
    ξ = η := by
  let p (z : E) (x : S) := ⟪(x : E), z⟫_ℝ
  have hp (z : E) : Measurable (p z) := (continuous_subtype_val.inner continuous_const).measurable
  have hneg (z : E) : (ξ.map (p z)).restrict (Iic 0) = (η.map (p z)).restrict (Iic 0) := by
    rw [Measure.restrict_map (hp z) measurableSet_Iic, Measure.restrict_map (hp z) measurableSet_Iic]
    simpa [p, preimage, Iic] using h z
  have hpos (z : E) : (ξ.map (p z)).restrict (Ici 0) = (η.map (p z)).restrict (Ici 0) := by
    have H := congrArg (Measure.map (fun t : ℝ ↦ -t)) (h (-z))
    rw [Measure.map_map measurable_neg (hp (-z)), Measure.map_map measurable_neg (hp (-z))] at H
    rw [Measure.restrict_map (hp z) measurableSet_Ici, Measure.restrict_map (hp z) measurableSet_Ici]
    simpa [p, Function.comp_def, preimage, Ici] using H
  have hproj (z : E) : ξ.map (p z) = η.map (p z) := by
    have H := Measure.restrict_union_congr.mpr ⟨hneg z, hpos z⟩
    simpa using H
  apply (MeasurableEmbedding.subtype_coe (isClosed_sphere (x := (0 : E)) (ε := 1)).measurableSet).map_injective
  apply Measure.ext_of_charFun
  funext z
  rw [ProbabilityTheory.charFun_map_eq_charFun_map_inner_one measurable_subtype_coe.aemeasurable,
    ProbabilityTheory.charFun_map_eq_charFun_map_inner_one (μ := η) measurable_subtype_coe.aemeasurable]
  exact congrArg (fun μ : Measure ℝ ↦ charFun μ 1) (hproj z)

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open MeasureTheory Set
open scoped RealInnerProductSpace

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem negativeProjection_eq_of_even_moments
    (ξ η : Measure (Metric.sphere (0 : E) 1)) [IsFiniteMeasure ξ] [IsFiniteMeasure η] (z : E)
    (hmom : ∀ j : ℕ,
      (∫ x in {x : Metric.sphere (0 : E) 1 | ⟪(x : E), z⟫ ≤ 0}, ⟪(x : E), z⟫ ^ (2 * j) ∂ξ) =
      ∫ x in {x : Metric.sphere (0 : E) 1 | ⟪(x : E), z⟫ ≤ 0}, ⟪(x : E), z⟫ ^ (2 * j) ∂η) :
    (ξ.restrict {x : Metric.sphere (0 : E) 1 | ⟪(x : E), z⟫ ≤ 0}).map (fun x : Metric.sphere (0 : E) 1 ↦ ⟪(x : E), z⟫) =
    (η.restrict {x : Metric.sphere (0 : E) 1 | ⟪(x : E), z⟫ ≤ 0}).map (fun x : Metric.sphere (0 : E) 1 ↦ ⟪(x : E), z⟫) := by
  let p (x : Metric.sphere (0 : E) 1) := ⟪(x : E), z⟫
  let H := {x | p x ≤ 0}
  let q := fun x ↦ p x ^ 2
  have hp : Measurable p := by dsimp [p]; fun_prop
  have hH : MeasurableSet H := measurableSet_le hp measurable_const
  have hq : Measurable q := hp.pow_const 2
  have hbound (μ : Measure (Metric.sphere (0 : E) 1)) :
      ∀ᵐ s ∂μ.map q, s ∈ Icc 0 (‖z‖ ^ 2) := by
    apply (ae_map_iff hq.aemeasurable measurableSet_Icc).2
    refine ae_of_all _ fun x ↦ ⟨sq_nonneg _, ?_⟩
    have hpx : |p x| ≤ ‖z‖ := by simpa [p] using abs_real_inner_le_norm (x : E) z
    simpa only [q, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hpx 2
  have heq : (ξ.restrict H).map q = (η.restrict H).map q := by
    apply measure_eq_of_moments_of_mem_Icc (hbound _) (hbound _)
    intro j
    rw [integral_map hq.aemeasurable (by fun_prop), integral_map hq.aemeasurable (by fun_prop)]
    simpa only [q, p, H, ← pow_mul] using hmom j
  have hrecover (μ : Measure (Metric.sphere (0 : E) 1)) :
      ((μ.restrict H).map q).map (fun t : ℝ ↦ - Real.sqrt t) = (μ.restrict H).map p := by
    rw [Measure.map_map (by fun_prop) hq]
    refine Measure.map_congr ((ae_restrict_mem hH).mono fun x hx ↦ ?_)
    change -Real.sqrt (p x ^ 2) = p x
    rw [Real.sqrt_sq_eq_abs, abs_of_nonpos hx, neg_neg]
  exact (hrecover ξ).symm.trans ((congrArg (Measure.map (fun t : ℝ ↦ -Real.sqrt t)) heq).trans
    (hrecover η))

theorem sphereMeasure_eq_of_hemisphere_even_moments [FiniteDimensional ℝ E]
    (ξ η : Measure (Metric.sphere (0 : E) 1)) [IsFiniteMeasure ξ] [IsFiniteMeasure η]
    (hmom : ∀ (z v : E) (j : ℕ),
      (∫ x in {x : Metric.sphere (0 : E) 1 | ⟪(x : E), v⟫ ≤ 0}, ⟪(x : E), z⟫ ^ (2 * j) ∂ξ) =
      ∫ x in {x : Metric.sphere (0 : E) 1 | ⟪(x : E), v⟫ ≤ 0}, ⟪(x : E), z⟫ ^ (2 * j) ∂η) :
    ξ = η := by
  apply sphereMeasure_eq_of_negative_projection
  intro z
  exact negativeProjection_eq_of_even_moments ξ η z (hmom z z)

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.BinPackingGames.Foundations.PCP.InitialGraph.vertexNonempty _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.LinearAlgebra.SpectralBooks.noncentralGrid_nonempty _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1 _root_.OAI.LinearAlgebra.SpectralBooks.UniformDecorations.instNonemptyTag
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ContDiff

section

private theorem gaussianAbsProfile_hasDerivAt (a : ℝ) :
    HasDerivAt gaussianAbsProfile (1 - 2 * (gaussianReal 0 1).real (Iic (-a))) a := by
  let μ := gaussianReal 0 1
  let s := Iic (-a)
  let q := s.indicator (fun _ => (2 : ℝ))
  have hms : MeasurableSet s := measurableSet_Iic
  have hq : Integrable q μ := (integrable_const (2 : ℝ)).indicator hms
  have hqint : ∫ x, (1 - q x) ∂μ = 1 - 2 * μ.real s := by
    rw [integral_sub (integrable_const _) hq, integral_indicator hms]
    simp [mul_comm]
  rw [← hqint]
  apply (hasDerivAt_integral_of_dominated_loc_of_lip (μ := μ) (F := fun t x : ℝ => |x + t|)
    (F' := fun x => 1 - q x) (bound := fun _ => (1 : ℝ)) (s := univ)
    univ_mem ?_ ?_ ?_ ?_ (integrable_const 1) ?_).2
  · exact Eventually.of_forall fun t => by fun_prop
  · exact (IsGaussian.integrable_id.add (integrable_const a)).abs
  · exact (integrable_const (1 : ℝ) |>.sub hq).aestronglyMeasurable
  · refine ae_of_all _ fun x => LipschitzOnWith.of_dist_le_mul ?_
    intro t ht u hu
    simpa [Real.dist_eq] using abs_abs_sub_abs_le_abs_sub (x + t) (x + u)
  · let : NullSingletonClass μ := nullSingletonClass_gaussianReal one_ne_zero
    filter_upwards [μ.ae_ne (-a)] with x hx
    have H := (hasDerivAt_id a).const_add x
    rcases lt_or_gt_of_ne hx with hl | hl
    · have hmem : x ∈ s := hl.le
      norm_num [q, hmem]
      simpa [Function.comp_def] using
        (hasDerivAt_abs_neg (show x + a < 0 by linarith)).comp a H
    · have hmem : x ∉ s := not_le_of_gt hl
      norm_num [q, hmem]
      simpa [Function.comp_def] using
        (hasDerivAt_abs_pos (show 0 < x + a by linarith)).comp a H

private theorem stdGaussian_cdf_hasDerivAt (a : ℝ) :
    HasDerivAt (fun t => (gaussianReal 0 1).real (Iic t)) (gaussianPDFReal 0 1 a) a := by
  let p := gaussianPDFReal 0 1
  have hp : Continuous p := by unfold p gaussianPDFReal; fun_prop
  have hpint : Integrable p := integrable_gaussianPDFReal 0 1
  have heq : (fun t => (gaussianReal 0 1).real (Iic t)) =
      fun t => (∫ x in Iic 0, p x) + ∫ x in (0 : ℝ)..t, p x := by
    funext t
    rw [measureReal_def, gaussianReal_apply_eq_integral _ one_ne_zero,
      ENNReal.toReal_ofReal (integral_nonneg fun x => gaussianPDFReal_nonneg _ _ x),
      ← intervalIntegral.integral_Iic_sub_Iic hpint.integrableOn hpint.integrableOn]
    ring
  rw [heq]
  exact (intervalIntegral.integral_hasDerivAt_right (hp.intervalIntegrable _ _)
    hp.aestronglyMeasurable.stronglyMeasurableAtFilter hp.continuousAt).const_add _

theorem gaussianAbsProfile_hasDerivAt_deriv (a : ℝ) :
    HasDerivAt (deriv gaussianAbsProfile) (2 * gaussianPDFReal 0 1 a) a := by
  have hdf := funext fun t => (gaussianAbsProfile_hasDerivAt t).deriv
  rw [hdf]
  have h := (hasDerivAt_const a (1 : ℝ)).sub
    (((stdGaussian_cdf_hasDerivAt (-a)).comp a (hasDerivAt_id a).neg).const_mul 2)
  simpa [Function.comp_def, gaussianPDFReal] using! h

theorem gaussianAbsProfile_smooth : ContDiff ℝ ∞ gaussianAbsProfile := by
  refine contDiff_infty_iff_deriv.mpr ⟨fun a => (gaussianAbsProfile_hasDerivAt a).differentiableAt, ?_⟩
  refine contDiff_infty_iff_deriv.mpr
    ⟨fun a => (gaussianAbsProfile_hasDerivAt_deriv a).differentiableAt, ?_⟩
  rw [funext fun a => (gaussianAbsProfile_hasDerivAt_deriv a).deriv]
  unfold gaussianPDFReal
  fun_prop

theorem gaussianAbsProfile_even_deriv_ne_zero (j : ℕ) :
    iteratedDeriv (2 * j) gaussianAbsProfile 0 ≠ 0 := by
  cases j with
  | zero =>
    simp only [Nat.mul_zero, iteratedDeriv_zero, gaussianAbsProfile, add_zero]
    let : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
    apply ne_of_gt
    rw [integral_pos_iff_support_of_nonneg (fun x => abs_nonneg x) IsGaussian.integrable_id.abs]
    have hs : Function.support (fun x : ℝ => |x|) = ({0} : Set ℝ)ᶜ := by ext x; simp
    simp [hs, measure_compl]
  | succ k =>
    rw [show 2 * (k+1) = 2 * k + 1 + 1 by omega,
      iteratedDeriv_succ', iteratedDeriv_succ',
      funext fun a => (gaussianAbsProfile_hasDerivAt_deriv a).deriv]
    have hp : (fun a => 2 * gaussianPDFReal 0 1 a) =
        fun a : ℝ => (2 / Real.sqrt (2 * Real.pi)) * Real.exp (-(a^2 / 2)) := by
      funext a
      simp [gaussianPDFReal, div_eq_mul_inv, mul_assoc]
    rw [hp, iteratedDeriv_const_mul_field, iteratedDeriv_eq_iterate,
      Polynomial.deriv_gaussian_eq_hermite_mul_gaussian,
      ← Polynomial.coeff_zero_eq_aeval_zero']
    have hc := Polynomial.coeff_hermite_explicit k 0
    simp at hc
    rw [hc]
    simp [Nat.doubleFactorial_pos _ |>.ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']

private theorem integral_weightedKernel_hasDerivAt {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} {w : X → ℝ} (hw : Integrable w μ) (K K' : ℝ × X → ℝ)
    (hK : Continuous K) (hK' : Continuous K')
    (hd : ∀ t x, HasDerivAt (fun s => K (s,x)) (K' (t,x)) t) (a : ℝ) :
    HasDerivAt (fun t => ∫ x, w x * K (t,x) ∂μ) (∫ x, w x * K' (a,x) ∂μ) a := by
  let s := Icc (a - 1) (a + 1)
  have hs : s ∈ 𝓝 a := Icc_mem_nhds (by linarith) (by linarith)
  obtain ⟨M, hM⟩ := ((isCompact_Icc (a := a - 1) (b := a + 1)).prod (isCompact_univ (X := X))).bddAbove_image
    (f := fun p : ℝ × X => |K' p|) hK'.abs.continuousOn
  obtain ⟨N, hN⟩ := (isCompact_univ (X := X)).bddAbove_image
    (f := fun x : X => |K (a,x)|) (hK.comp (continuous_const.prodMk continuous_id)).abs.continuousOn
  have hm (t : ℝ) : AEStronglyMeasurable (fun x => w x * K (t,x)) μ :=
    hw.aestronglyMeasurable.mul (hK.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := fun t x => w x * K (t,x)) (F' := fun t x => w x * K' (t,x))
    (bound := fun x => |w x| * M) hs (.of_forall hm) ?_ ?_ ?_ (hw.abs.mul_const M) ?_).2
  · apply (hw.abs.mul_const N).mono' (hm a)
    refine ae_of_all _ fun x => ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hN ⟨x, mem_univ _, rfl⟩) (abs_nonneg _)
  · exact hw.aestronglyMeasurable.mul
      (hK'.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · refine ae_of_all _ fun x t ht => ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hM ⟨(t,x), ⟨ht, mem_univ _⟩, rfl⟩) (abs_nonneg _)
  · exact ae_of_all _ fun x t _ => (hd t x).const_mul (w x)

theorem even_moments_zero_of_gaussianAbsProfile {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} {w : X → ℝ} (hw : Integrable w μ) {u : X → ℝ} (hu : Continuous u)
    (hann : ∀ t : ℝ, ∫ x, w x * gaussianAbsProfile (t * u x) ∂μ = 0) (j : ℕ) :
    ∫ x, w x * u x ^ (2 * j) ∂μ = 0 := by
  let K (n : ℕ) (p : ℝ × X) :=
    u p.2 ^ n * iteratedDeriv n gaussianAbsProfile (p.1 * u p.2)
  have hc (n : ℕ) : Continuous (K n) :=
    ((hu.comp continuous_snd).pow n).mul
      ((gaussianAbsProfile_smooth.continuous_iteratedDeriv n (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)).comp
        (continuous_fst.mul (hu.comp continuous_snd)))
  have hz (n : ℕ) : ∀ t : ℝ, ∫ x, w x * K n (t,x) ∂μ = 0 := by
    induction n with
    | zero => simpa [K] using hann
    | succ n ih =>
      intro t
      have hd (a : ℝ) (x : X) : HasDerivAt (fun s => K n (s,x)) (K (n+1) (a,x)) a := by
        have hl := (gaussianAbsProfile_smooth.differentiable_iteratedDeriv n (by exact_mod_cast ENat.natCast_lt_top n)
          (a * u x)).hasDerivAt
        convert! ((hl.comp a ((hasDerivAt_id a).mul_const (u x))).const_mul (u x ^ n)) using 1
        all_goals try with_reducible_and_instances rfl
        simp [K, iteratedDeriv_succ, pow_succ]
        ring
      have H := integral_weightedKernel_hasDerivAt hw (K n) (K (n+1)) (hc n) (hc (n+1)) hd t
      rw [funext ih] at H
      simpa using H.deriv.symm
  have H := hz (2 * j) 0
  simp only [K, zero_mul, ← mul_assoc, integral_mul_const, mul_eq_zero] at H
  exact H.resolve_right (gaussianAbsProfile_even_deriv_ne_zero j)

open scoped RealInnerProductSpace

theorem even_moments_zero_of_abs_projections {E X : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {w : X → ℝ} (hw : Integrable w μ) {u : X → E} (hu : Continuous u)
    (hunit : ∀ x, ‖u x‖ = 1) (hann : ∀ g : E, ∫ x, w x * |⟪u x, g⟫| ∂μ = 0)
    (z : E) (j : ℕ) : ∫ x, w x * ⟪u x, z⟫ ^ (2 * j) ∂μ = 0 := by
  apply even_moments_zero_of_gaussianAbsProfile hw (hu.inner continuous_const) _ j
  intro t
  let γ := stdGaussian E
  let F (x : X) (g : E) := w x * |⟪u x, g + t • z⟫|
  have hdist (x : X) : γ.map (innerSL ℝ (u x)) = gaussianReal 0 1 := by
    rw [IsGaussian.map_eq_gaussianReal]
    simp only [γ, integral_strongDual_stdGaussian, variance_dual_stdGaussian,
      innerSL_apply_norm, hunit, one_pow, Real.toNNReal_one]
  have hinner (x : X) : w x * gaussianAbsProfile (t * ⟪u x, z⟫) = ∫ g, F x g ∂γ := by
    unfold F gaussianAbsProfile
    rw [← hdist x, integral_map (by fun_prop) (by fun_prop), integral_const_mul]
    simp [inner_add_right, real_inner_smul_right, innerSL_apply_apply ℝ]
  simp_rw [hinner]
  have hFi : Integrable (Function.uncurry F) (μ.prod γ) := by
    refine (hw.abs.mul_prod ((IsGaussian.integrable_id (μ := γ)).norm.add
      (integrable_const ‖t • z‖))).mono' ?_ ?_
    · apply hw.aestronglyMeasurable.comp_fst.mul
      exact ((hu.comp continuous_fst).inner
        (continuous_snd.add continuous_const) (𝕜 := ℝ)).abs.aestronglyMeasurable
    · refine ae_of_all _ fun p => ?_
      change ‖w p.1 * |⟪u p.1, p.2 + t • z⟫|‖ ≤ |w p.1| * (‖p.2‖ + ‖t • z‖)
      rw [Real.norm_eq_abs, abs_mul, abs_abs]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      calc
        _ ≤ ‖u p.1‖ * ‖p.2 + t • z‖ := abs_real_inner_le_norm _ _
        _ = ‖p.2 + t • z‖ := by rw [hunit, one_mul]
        _ ≤ _ := norm_add_le _ _
  rw [integral_integral_swap hFi]
  simp only [F, hann, integral_zero]

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.BinPackingGames.Foundations.PCP.InitialGraph.vertexNonempty _root_.OAI.HyperbolicObstruction.FinitePolyhedron.Voltage.totalSpace_t2 _root_.OAI.LinearAlgebra.SpectralBooks.noncentralGrid_nonempty _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1 _root_.OAI.LinearAlgebra.SpectralBooks.UniformDecorations.instNonemptyTag
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open MeasureTheory Filter Set
open scoped Topology RealInnerProductSpace
section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
local notation "Sph" => Metric.sphere (0 : E) 1

private theorem integrable_sphere {ρ : Measure Sph} [IsFiniteMeasure ρ]
    {f : Sph → ℝ} (hf : Continuous f) : Integrable f ρ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem hemisphere_hinge_limit (ρ : Measure Sph) [IsFiniteMeasure ρ] (v w : E) :
    Tendsto (fun a : ℝ => ∫ x : Sph, max (max 0 (a * ⟪(x:E), v⟫)) ⟪(x:E), w⟫ -
      max 0 (a * ⟪(x:E), v⟫) ∂ρ) atTop
      (𝓝 (∫ x in {x : Sph | ⟪(x:E), v⟫ ≤ 0}, max 0 ⟪(x:E), w⟫ ∂ρ)) := by
  let H := {x : Sph | ⟪(x:E), v⟫ ≤ 0}
  have hH : MeasurableSet H := measurableSet_le (by fun_prop) measurable_const
  rw [← integral_indicator hH]
  apply tendsto_integral_filter_of_dominated_convergence (fun x : Sph => |⟪(x:E), w⟫|)
  · exact .of_forall fun a => by fun_prop
  · refine .of_forall fun a => ae_of_all _ fun x => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (le_max_left _ _))]
    calc
      _ ≤ max 0 ⟪(x:E), w⟫ := by grind
      _ ≤ _ := max_le (abs_nonneg _) (le_abs_self _)
  · exact integrable_sphere (by fun_prop)
  · refine ae_of_all _ fun x => ?_
    by_cases hx : ⟪(x:E), v⟫ ≤ 0
    · rw [indicator_of_mem (show x ∈ H from hx)]
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop (0:ℝ)] with a ha
      simp [max_eq_left (mul_nonpos_of_nonneg_of_nonpos ha hx)]
    · rw [indicator_of_notMem (show x ∉ H from hx)]
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop (⟪(x:E), w⟫ / ⟪(x:E), v⟫)] with a ha
      have hle := (div_le_iff₀ (lt_of_not_ge hx)).mp ha
      simp [max_eq_left (hle.trans (le_max_right 0 _))]

private theorem abs_projection_hemisphere_eq {μ ν : Measure Sph}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ v w : E, (∫ x : Sph, max (max 0 ⟪(x:E), v⟫) ⟪(x:E), w⟫ ∂μ) =
      ∫ x : Sph, max (max 0 ⟪(x:E), v⟫) ⟪(x:E), w⟫ ∂ν)
    (v w : E) : (∫ x in {x : Sph | ⟪(x:E), v⟫ ≤ 0}, |⟪(x:E), w⟫| ∂μ) =
      ∫ x in {x : Sph | ⟪(x:E), v⟫ ≤ 0}, |⟪(x:E), w⟫| ∂ν := by
  have hinge (b : E) : (∫ x in {x : Sph | ⟪(x:E), v⟫ ≤ 0}, max 0 ⟪(x:E), b⟫ ∂μ) =
      ∫ x in {x : Sph | ⟪(x:E), v⟫ ≤ 0}, max 0 ⟪(x:E), b⟫ ∂ν := by
    refine tendsto_nhds_unique (hemisphere_hinge_limit μ v b)
      ((hemisphere_hinge_limit ν v b).congr fun a => ?_)
    rw [integral_sub (integrable_sphere (by fun_prop)) (integrable_sphere (by fun_prop)),
      integral_sub (integrable_sphere (by fun_prop)) (integrable_sphere (by fun_prop))]
    have h0 := h (a • v) 0
    simp only [inner_zero_right, max_eq_left (le_max_left _ _), real_inner_smul_right] at h0
    simpa only [real_inner_smul_right, h0] using congrArg
      (· - ∫ x : Sph, max 0 (a * ⟪(x:E), v⟫) ∂ν) (h (a • v) b).symm
  have ha (x : Sph) : |⟪(x:E), w⟫| = max 0 ⟪(x:E), w⟫ + max 0 ⟪(x:E), -w⟫ := by
    rw [inner_neg_right]
    rcases le_total 0 ⟪(x:E), w⟫ with h | h <;> simp [h, neg_nonpos.mpr, neg_nonneg.mpr, abs_of_nonpos, abs_of_nonneg]
  simp_rw [ha]
  rw [integral_add (integrable_sphere (by fun_prop)) (integrable_sphere (by fun_prop)),
      integral_add (integrable_sphere (by fun_prop)) (integrable_sphere (by fun_prop)), hinge, hinge]

theorem hemisphere_moments_eq_of_triangle_integrals {μ ν : Measure Sph}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ v w : E, (∫ x : Sph, max (max 0 ⟪(x:E), v⟫) ⟪(x:E), w⟫ ∂μ) =
      ∫ x : Sph, max (max 0 ⟪(x:E), v⟫) ⟪(x:E), w⟫ ∂ν)
    (z v : E) (j : ℕ) :
    (∫ x in {x : Sph | ⟪(x:E), v⟫ ≤ 0}, ⟪(x:E), z⟫ ^ (2*j) ∂μ) =
    ∫ x in {x : Sph | ⟪(x:E), v⟫ ≤ 0}, ⟪(x:E), z⟫ ^ (2*j) ∂ν := by
  let H := {x : Sph | ⟪(x:E), v⟫ ≤ 0}
  let α := μ.restrict H
  let β := ν.restrict H
  let ρ := α + β
  let : IsFiniteMeasure α := inferInstanceAs (IsFiniteMeasure (μ.restrict H))
  let : IsFiniteMeasure β := inferInstanceAs (IsFiniteMeasure (ν.restrict H))
  let : IsFiniteMeasure ρ := inferInstanceAs (IsFiniteMeasure (α + β))
  let : α.HaveLebesgueDecomposition ρ := Measure.haveLebesgueDecomposition_of_sigmaFinite α ρ
  let : β.HaveLebesgueDecomposition ρ := Measure.haveLebesgueDecomposition_of_sigmaFinite β ρ
  let w (x : Sph) := (α.rnDeriv ρ x).toReal - (β.rnDeriv ρ x).toReal
  have hα : α ≪ ρ := Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)
  have hβ : β ≪ ρ := Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)
  have hw : Integrable w ρ := by
    have ha := (integrable_toReal_rnDeriv_mul_iff hα).mpr (integrable_const (1:ℝ))
    have hb := (integrable_toReal_rnDeriv_mul_iff hβ).mpr (integrable_const (1:ℝ))
    simpa [w, Pi.sub_def] using ha.sub hb
  have hd {f : Sph → ℝ} (hf : Continuous f) :
      (∫ x, w x * f x ∂ρ) = (∫ x, f x ∂α) - ∫ x, f x ∂β := by
    simp only [w, sub_mul]
    rw [integral_sub ((integrable_toReal_rnDeriv_mul_iff hα).mpr (integrable_sphere hf))
      ((integrable_toReal_rnDeriv_mul_iff hβ).mpr (integrable_sphere hf)),
      integral_toReal_rnDeriv_mul hα, integral_toReal_rnDeriv_mul hβ]
  have he := even_moments_zero_of_abs_projections (u := fun x : Sph => (x:E)) hw
    continuous_subtype_val (fun x => by simp) (fun g => ?_) z j
  · rw [hd (by fun_prop)] at he
    exact sub_eq_zero.mp he
  · rw [hd (by fun_prop)]
    exact sub_eq_zero.mpr (abs_projection_hemisphere_eq h v g)

theorem eq_of_triangle_integrals (μ ν : Measure Sph)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ v w : E, (∫ x : Sph, max (max 0 ⟪(x:E), v⟫) ⟪(x:E), w⟫ ∂μ) =
      ∫ x : Sph, max (max 0 ⟪(x:E), v⟫) ⟪(x:E), w⟫ ∂ν) : μ = ν :=
  sphereMeasure_eq_of_hemisphere_even_moments μ ν (hemisphere_moments_eq_of_triangle_integrals h)

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.FinitePolyhedron.Voltage.deckAction _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Set MeasureTheory
open scoped CompactlySupported

section

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X]

private theorem exists_measure_of_positiveLinearMap (P : C(X, ℝ) →ₚ[ℝ] ℝ) :
    ∃ μ : Measure X, IsFiniteMeasure μ ∧ ∀ f : C(X, ℝ), ∫ x, f x ∂μ = P f := by
  let Λ : C_c(X, ℝ) →ₚ[ℝ] ℝ :=
    { toFun := fun f ↦ P f.toContinuousMap
      map_add' := fun f g ↦ P.map_add _ _
      map_smul' := fun c f ↦ P.map_smul _ _
      monotone' := fun _ _ h ↦ P.monotone h }
  refine ⟨RealRMK.rieszMeasure Λ, inferInstance, fun f ↦ ?_⟩
  let fc : C_c(X, ℝ) := ⟨f, HasCompactSupport.of_compactSpace _⟩
  exact RealRMK.integral_rieszMeasure Λ fc

theorem dense_span_of_separates_measures (S : Set C(X, ℝ))
    (hsep : ∀ (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν],
      (∀ f ∈ S, ∫ x, f x ∂μ = ∫ x, f x ∂ν) → μ = ν) :
    Dense (Submodule.span ℝ S : Set C(X, ℝ)) := by
  intro f
  by_contra hf
  let M := (Submodule.span ℝ S).topologicalClosure
  have hf' : f ∉ M := hf
  obtain ⟨L, c, hM, hfc⟩ := geometric_hahn_banach_closed_point M.convex
    (Submodule.isClosed_topologicalClosure _) hf'
  have hzero (g : C(X, ℝ)) (hg : g ∈ M) : L g = 0 := by
    by_contra h
    have hc := hM ((c / L g) • g) (M.smul_mem _ hg)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ h] at hc
    exact hc.false
  obtain ⟨P, N, hL⟩ := exists_positiveLinearMap_sub L
  obtain ⟨μ, hμ, hP⟩ := exists_measure_of_positiveLinearMap P
  obtain ⟨ν, hν, hN⟩ := exists_measure_of_positiveLinearMap N
  have heq := hsep μ ν fun g hg ↦ by
    rw [hP, hN]
    exact sub_eq_zero.mp ((hL g).symm.trans
      (hzero g ((Submodule.span ℝ S).le_topologicalClosure (Submodule.subset_span hg))))
  have hLf : L f = 0 := by rw [hL, ← hP, ← hN, heq, sub_self]
  have h0 := hM 0 M.zero_mem
  simp only [map_zero] at h0
  exact (h0.trans hfc).ne' hLf

section

open scoped RealInnerProductSpace Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem dense_span_triangleSupports :
    Dense (Submodule.span ℝ (triangleSupports E) : Set C(Metric.sphere (0 : E) 1, ℝ)) := by
  apply dense_span_of_separates_measures
  intro μ ν _ _ h
  apply eq_of_triangle_integrals μ ν
  intro v w
  have htri := h _ ⟨0, v, w, rfl⟩
  simpa only [sphereSupport, ContinuousMap.coe_mk, support,
    Finset.sup'_insert (Finset.insert_nonempty _ _), Finset.sup'_insert (Finset.singleton_nonempty _),
    Finset.sup'_singleton, inner_zero_right, max_assoc] using htri

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Metric MeasureTheory ProbabilityTheory Filter
open scoped Pointwise Classical Topology

noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] in
private theorem invariantUnder_zero (D : (S : Finset E) → S.Nonempty → ℝ) :
    InvariantUnder D {0} (Finset.singleton_nonempty _) := by
  intro S hS
  simp [show ({0} : Finset E) = 0 from rfl]

omit [InnerProductSpace ℝ E] in
private theorem invariantUnder_add {D : (S : Finset E) → S.Nonempty → ℝ}
    {P Q : Finset E} {hP : P.Nonempty} {hQ : Q.Nonempty}
    (hp : InvariantUnder D P hP) (hq : InvariantUnder D Q hQ) :
    InvariantUnder D (P + Q) (hP.add hQ) := by
  intro S hS
  simpa only [add_assoc] using (hq (S + P) (hS.add hP)).trans (hp S hS)

private theorem span_difference_of_triangles (D : (S : Finset E) → S.Nonempty → ℝ)
    (htri : ∀ a b c : E, InvariantUnder D {a, b, c} (Finset.insert_nonempty _ _))
    {f : C(sphere (0 : E) 1, ℝ)} (hf : f ∈ Submodule.span ℝ (triangleSupports E)) :
    ∃ (P M : Finset E) (hP : P.Nonempty) (hM : M.Nonempty),
      InvariantUnder D P hP ∧ InvariantUnder D M hM ∧
        f = sphereSupport P hP - sphereSupport M hM := by
  induction hf using Submodule.closure_induction with
  | zero =>
    refine ⟨{0}, {0}, _, _, invariantUnder_zero D, invariantUnder_zero D, ?_⟩
    simp
  | add x y _ _ hx hy =>
    obtain ⟨P, M, hP, hM, p, m, rfl⟩ := hx
    obtain ⟨Q, N, hQ, hN, q, n, rfl⟩ := hy
    refine ⟨P + Q, M + N, hP.add hQ, hM.add hN, invariantUnder_add p q, invariantUnder_add m n, ?_⟩
    rw [sphereSupport_add P Q hP hQ, sphereSupport_add M N hM hN]
    abel
  | smul_mem r g hg =>
    obtain ⟨a, b, c, rfl⟩ := hg
    let T : Finset E := {a, b, c}
    have hT : T.Nonempty := Finset.insert_nonempty _ _
    have scaled (s : ℝ) (hs : 0 ≤ s) :
        s • sphereSupport T hT =
          sphereSupport {s • a, s • b, s • c} (Finset.insert_nonempty _ _) := by
      ext u
      have h := support_smul T hT (u : E) hs
      change s * support T hT (u : E) = support {s • a, s • b, s • c} (Finset.insert_nonempty _ _) (u : E)
      simpa [T, Finset.image_insert] using h.symm
    by_cases hr : 0 ≤ r
    · refine ⟨{r • a, r • b, r • c}, {0}, _, _, htri _ _ _, invariantUnder_zero D, ?_⟩
      rw [sphereSupport_zero, sub_zero]
      exact scaled r hr
    · refine ⟨{0}, {-r • a, -r • b, -r • c}, _, _, invariantUnder_zero D, htri _ _ _, ?_⟩
      rw [sphereSupport_zero, zero_sub, ← scaled (-r) (by linarith)]
      simp [T]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem price_eq_meanWidth_of_dense_triangleSupports
    (hdense : Dense (Submodule.span ℝ (triangleSupports E) : Set C(sphere (0 : E) 1, ℝ)))
    (δ : Finset E → ℝ)
    (htriangle : ∀ a b c : E, δ {a, b, c} = (dist a b + dist b c + dist c a) / 2)
    (hadd : ∀ (S : Finset E), S.Nonempty → ∀ a b c : E,
      δ (S + {a, b, c}) = δ S + δ {a, b, c})
    (hL : ∃ C : ℝ, ∀ ε > 0, ∀ S T : Finset E, ∀ hS : S.Nonempty, ∀ hT : T.Nonempty,
      (∀ u ∈ sphere (0 : E) 1, |support S hS u - support T hT u| ≤ ε) →
        |δ S - δ T| ≤ C * ε)
    (S : Finset E) (hS : S.Nonempty) :
    δ S = meanWidth S hS := by
  let D (P : Finset E) (hP : P.Nonempty) := δ P - meanWidth P hP
  have tri (a b c : E) : InvariantUnder D {a, b, c} (Finset.insert_nonempty _ _) := by
    intro Q hQ
    simp only [D, hadd Q hQ, htriangle, meanWidth_add Q _ hQ (Finset.insert_nonempty _ _),
      meanWidth_triangle]
    ring
  have h0 : D {0} (Finset.singleton_nonempty _) = 0 := by
    have hp := htriangle (0 : E) 0 0
    have hw := meanWidth_triangle (0 : E) 0 0
    simp at hp hw
    simp [D, hp, hw]
  obtain ⟨C, hC⟩ := hL
  let A := Real.sqrt (2 * Real.pi) * ∫ u : E, ‖u‖ ∂stdGaussian E
  have hbound (ε : ℝ) (hε : 0 < ε) : |D S hS| ≤ (C + A) * ε := by
    obtain ⟨g, hg, hd⟩ := Metric.mem_closure_iff.mp (hdense (sphereSupport S hS)) ε hε
    obtain ⟨P, M, hP, hM, p, m, rfl⟩ := span_difference_of_triangles D tri hg
    have hclose (u : E) (hu : u ∈ sphere (0 : E) 1) :
        |support (S + M) (hS.add hM) u - support P hP u| ≤ ε := by
      let v : sphere (0 : E) 1 := ⟨u, hu⟩
      rw [dist_eq_norm] at hd
      have h := ((sphereSupport S hS - (sphereSupport P hP - sphereSupport M hM)).norm_coe_le_norm v).trans hd.le
      change |support S hS u - (support P hP u - support M hM u)| ≤ ε at h
      rw [support_add S M hS hM]
      convert h using 2
      all_goals try with_reducible_and_instances rfl
      ring
    have hp : D P hP = 0 := by
      have h := (p {0} (Finset.singleton_nonempty _)).trans h0
      simpa only [show ({0} : Finset E) = 0 from rfl, zero_add] using h
    have hm := m S hS
    have hpclose := hC ε hε (S + M) P (hS.add hM) hP hclose
    have hwclose := abs_meanWidth_sub_le (S + M) P (hS.add hM) hP hclose
    calc
      |D S hS| = |(δ (S + M) - δ P) -
          (meanWidth (S + M) (hS.add hM) - meanWidth P hP)| := by
        rw [← hm]
        unfold D at hp ⊢
        congr 1
        linarith
      _ ≤ _ := by
        rw [add_mul]
        exact (abs_sub _ _).trans (add_le_add hpclose hwclose)
  have hz : |D S hS| ≤ 0 := by
    apply ge_of_tendsto (x := 𝓝[>] (0 : ℝ)) (f := fun ε ↦ (C + A) * ε)
    · simpa using (tendsto_const_nhds (x := C + A)).mul
        (tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0))
    · exact Filter.Eventually.mono self_mem_nhdsWithin fun ε hε ↦ hbound ε hε
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hz)

theorem homogeneousFlatLaw_of_triangle_le
    (δ : Finset E → ℝ) (hjoint : JointlyConvexPrice δ)
    (hmono : ∀ ⦃S T : Finset E⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T)
    (hsubmod : IntersectingSubmodular δ)
    (hscale : ∀ (S : Finset E), S.Nonempty → ∀ r : ℝ, 0 < r →
      δ (S.image (r • ·)) = r * δ S)
    (hpair : ∀ a b : E, δ {a, b} = dist a b)
    (hupper : ∀ a b c : E, δ {a, b, c} ≤ (dist a b + dist b c + dist c a) / 2)
    (S : Finset E) (hS : S.Nonempty) :
    δ S = meanWidth S hS := by
  have hsingle (x : E) : δ {x} = 0 := by simpa using hpair x x
  have hsum := price_add_le_of_jointConvex δ hjoint hscale
  have htrans := price_translate_of_add_le δ hsum hsingle
  have hseg := price_add_segment δ hmono htrans hsubmod hsum hpair
  have htriangle (a b c : E) : δ {a, b, c} = (dist a b + dist b c + dist c a) / 2 := by
    apply le_antisymm (hupper a b c)
    have hab : ({0, b - a} : Finset E).Nonempty := Finset.insert_nonempty _ _
    have hbc : ({0, c - b} : Finset E).Nonempty := Finset.insert_nonempty _ _
    have hbody : δ (({a, b, c} : Finset E) + {-a, -b, -c}) =
        dist a b + dist b c + dist c a := by
      rw [triangle_add_neg_eq_segments, hseg _ (hab.add hbc), hseg _ hab, hpair]
      simp [dist_eq_norm']
    have hbound := hsum {a, b, c} {-a, -b, -c} (Finset.insert_nonempty _ _) (Finset.insert_nonempty _ _)
    rw [hbody] at hbound
    have hneg := hupper (-a) (-b) (-c)
    simp only [dist_neg_neg] at hneg
    linarith
  exact price_eq_meanWidth_of_dense_triangleSupports dense_span_triangleSupports δ htriangle
    (price_add_triangle δ hsum hseg htriangle)
    (exists_price_lipschitz_of_jointConvex δ hjoint hmono hscale) S hS

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter Set
open scoped Classical Topology
section

variable {E ι : Type*} [PseudoMetricSpace E] {C : Set E}

private theorem patchPrice_sub_le (δ : Finset E → ℝ)
    (hmono : ∀ ⦃S T : Finset E⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T)
    (hsub : IntersectingSubmodular δ)
    (hpair : ∀ x ∈ C, ∀ y ∈ C, δ {x, y} = dist x y)
    (S : Finset ι) (hS : S.Nonempty) (x y : ι → E)
    (hx : ∀ i ∈ S, x i ∈ C) (hy : ∀ i ∈ S, y i ∈ C) :
    δ (S.image y) - δ (S.image x) ≤ ∑ i ∈ S, dist (x i) (y i) := by
  let B := S.image x
  have he : S.image y ⊆ B ∪ S.image y := Finset.subset_union_right
  have hupper := (hmono (hS.image _) he).trans
    (conditioning_union_image_le_of_nonempty hmono hsub (hS.image x) S y)
  refine (sub_le_iff_le_add'.mpr hupper).trans (Finset.sum_le_sum fun i hi => ?_)
  have hxi : {x i} ⊆ B := Finset.singleton_subset_iff.mpr (Finset.mem_image_of_mem _ hi)
  have hsingle : δ {x i} = 0 := by simpa using hpair _ (hx i hi) _ (hx i hi)
  have h := price_increment_le_of_subset δ hmono hsub (Finset.singleton_nonempty _) hxi (y i)
  simpa only [hpair _ (hy i hi) _ (hx i hi), hsingle, sub_zero, dist_comm (y i)] using h

theorem patchPrice_dist_le (δ : Finset E → ℝ)
    (hmono : ∀ ⦃S T : Finset E⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T)
    (hsub : IntersectingSubmodular δ)
    (hpair : ∀ x ∈ C, ∀ y ∈ C, δ {x, y} = dist x y)
    (S : Finset ι) (hS : S.Nonempty) (x y : ι → E)
    (hx : ∀ i ∈ S, x i ∈ C) (hy : ∀ i ∈ S, y i ∈ C) :
    dist (δ (S.image x)) (δ (S.image y)) ≤ ∑ i ∈ S, dist (x i) (y i) := by
  rw [Real.dist_eq, abs_le]
  constructor
  · linarith [patchPrice_sub_le δ hmono hsub hpair S hS x y hx hy]
  · simpa only [dist_comm] using patchPrice_sub_le δ hmono hsub hpair S hS y x hy hx

theorem continuousOn_price_image {A : Type*} [TopologicalSpace A] {I : Set A}
    (δ : Finset E → ℝ)
    (hmono : ∀ ⦃S T : Finset E⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T)
    (hsub : IntersectingSubmodular δ)
    (hpair : ∀ x ∈ C, ∀ y ∈ C, δ {x, y} = dist x y)
    (S : Finset ι) (hS : S.Nonempty) (f : ι → A → E)
    (hC : ∀ i ∈ S, ∀ t ∈ I, f i t ∈ C) (hf : ∀ i ∈ S, ContinuousOn (f i) I) :
    ContinuousOn (fun t => δ (S.image fun i => f i t)) I := by
  intro t ht
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (g := fun s => ∑ i ∈ S, dist (f i s) (f i t))
    (.of_forall fun _ => dist_nonneg)
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact patchPrice_dist_le δ hmono hsub hpair S hS (fun i => f i s) (fun i => f i t)
      (fun i hi => hC i hi s hs) (fun i hi => hC i hi t ht)
  · simpa using tendsto_finsetSum S (fun i hi => tendsto_iff_dist_tendsto_zero.mp (hf i hi t ht))

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.FinitePolyhedron.Voltage.deckAction _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

section

open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Set E}
    {δ : Finset E → ℝ}

theorem JointlyConvexPriceOn.price_insert_of_mem_convexHull (hj : JointlyConvexPriceOn C δ)
    (hc : Convex ℝ C)
    (hmono : ∀ ⦃S T : Finset E⦄, S.Nonempty → S ⊆ T → (T : Set E) ⊆ C → δ S ≤ δ T)
    (S : Finset E) (hS : S.Nonempty) (hSC : (S : Set E) ⊆ C)
    {z : E} (hz : z ∈ convexHull ℝ (S : Set E)) : δ (insert z S) = δ S := by
  have hzC := convexHull_min hSC hc hz
  have hsub : (↑(insert z S) : Set E) ⊆ C := by
    rw [Finset.coe_insert]
    exact Set.insert_subset hzC hSC
  refine le_antisymm ?_ (hmono hS (Finset.subset_insert _ _) hsub)
  let L := {w : E | δ (insert w S) ≤ δ S}
  have hSL : (S : Set E) ⊆ C ∩ L := fun x hx ↦ ⟨hSC hx, by simp [L, Finset.insert_eq_of_mem hx]⟩
  suffices hCL : Convex ℝ (C ∩ L) from (convexHull_min hSL hCL hz).2
  intro x hx y hy a b ha hb hab
  refine ⟨hc hx.1 hy.1 ha hb hab, ?_⟩
  let P := S.image (fun s ↦ (s, s))
  have hin : ∀ p ∈ insert (x,y) P, p.1 ∈ C ∧ p.2 ∈ C := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact ⟨hx.1, hy.1⟩
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hp
      exact ⟨hSC hs, hSC hs⟩
  have h := hj (insert (x,y) P) (Finset.insert_nonempty _ _) hin a b ha hb hab
  have hid (s : E) : a • s + b • s = s := by rw [← add_smul, hab, one_smul]
  simp [P, Finset.image_image, Function.comp_def, hid] at h
  change δ (insert (a • x + b • y) S) ≤ δ S
  calc
    _ ≤ a * δ (insert x S) + b * δ (insert y S) := h
    _ ≤ a * δ S + b * δ S := add_le_add
      (mul_le_mul_of_nonneg_left hx.2 ha) (mul_le_mul_of_nonneg_left hy.2 hb)
    _ = _ := by rw [← add_mul, hab, one_mul]

theorem JointlyConvexPriceOn.price_union_of_subset_convexHull (hj : JointlyConvexPriceOn C δ)
    (hc : Convex ℝ C)
    (hmono : ∀ ⦃S T : Finset E⦄, S.Nonempty → S ⊆ T → (T : Set E) ⊆ C → δ S ≤ δ T)
    (S T : Finset E) (hS : S.Nonempty) (hSC : (S : Set E) ⊆ C)
    (hT : (T : Set E) ⊆ convexHull ℝ (S : Set E)) : δ (S ∪ T) = δ S := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert z T hz ih =>
    have hT' : (T : Set E) ⊆ convexHull ℝ (S : Set E) :=
      fun _ hy ↦ hT (Finset.mem_insert_of_mem hy)
    have hsub : (S : Set E) ⊆ ↑(S ∪ T) := Finset.subset_union_left
    have hUC : (↑(S ∪ T) : Set E) ⊆ C := by
      simpa only [Finset.coe_union] using Set.union_subset hSC (hT'.trans (convexHull_min hSC hc))
    rw [Finset.union_insert, hj.price_insert_of_mem_convexHull hc hmono _
      (hS.mono Finset.subset_union_left) hUC (convexHull_mono hsub (hT (Finset.mem_insert_self z T))),
      ih hT']

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.FinitePolyhedron.Voltage.deckAction _root_.OAI.HyperbolicObstruction.FinitePolyhedron.Voltage.totalSpace_t2 _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

section

open Filter
open scoped Topology Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Set E}
    {δ D : Finset E → ℝ} {y : E}

theorem IsTangentPriceAt.monotone (ht : IsTangentPriceAt δ y D) (hy : y ∈ interior C)
    (hmono : ∀ ⦃S T : Finset E⦄, S.Nonempty → S ⊆ T → (T : Set E) ⊆ C → δ S ≤ δ T)
    ⦃S T : Finset E⦄ (hS : S.Nonempty) (hST : S ⊆ T) : D S ≤ D T := by
  apply le_of_tendsto_of_tendsto (ht S hS) (ht T (hS.mono hST))
  filter_upwards [self_mem_nhdsWithin, eventually_patch_image_subset hy T] with h (hh : 0 < h) hTC
  apply div_le_div_of_nonneg_right _ hh.le
  exact hmono (hS.image _) (Finset.image_subset_image hST) hTC

theorem IsTangentPriceAt.intersectingSubmodular (ht : IsTangentPriceAt δ y D)
    (hy : y ∈ interior C)
    (hsubmod : ∀ ⦃A B : Finset E⦄, (A : Set E) ⊆ C → (B : Set E) ⊆ C → (A ∩ B).Nonempty →
      δ (A ∪ B) + δ (A ∩ B) ≤ δ A + δ B) :
    IntersectingSubmodular D := by
  intro A B hI
  have hA := hI.mono Finset.inter_subset_left
  have hB := hI.mono Finset.inter_subset_right
  have hU := hA.mono (Finset.subset_union_left (s₂ := B))
  apply le_of_tendsto_of_tendsto ((ht _ hU).add (ht _ hI)) ((ht _ hA).add (ht _ hB))
  filter_upwards [self_mem_nhdsWithin, eventually_patch_image_subset hy A,
    eventually_patch_image_subset hy B] with h (hh : 0 < h) hAC hBC
  let g := fun x : E ↦ y + h • x
  have hinj : Function.Injective g := (add_right_injective y).comp (smul_right_injective E hh.ne')
  have heq := Finset.image_inter A B hinj
  have hsub := hsubmod hAC hBC (heq ▸ hI.image g)
  simp only [← add_div]
  apply div_le_div_of_nonneg_right _ hh.le
  change δ ((A ∪ B).image g) + δ ((A ∩ B).image g) ≤ _
  rw [Finset.image_union, heq]
  exact hsub

theorem IsTangentPriceAt.jointlyConvex (ht : IsTangentPriceAt δ y D)
    (hy : y ∈ interior C) (hj : JointlyConvexPriceOn C δ) : JointlyConvexPrice D := by
  intro P hP a b ha hb hab
  let M (p : E × E) := a • p.1 + b • p.2
  apply le_of_tendsto_of_tendsto (ht (P.image M) (hP.image _))
    (((ht (P.image Prod.fst) (hP.image _)).const_mul a).add
      ((ht (P.image Prod.snd) (hP.image _)).const_mul b))
  filter_upwards [self_mem_nhdsWithin, eventually_patch_image_subset hy (P.image Prod.fst),
    eventually_patch_image_subset hy (P.image Prod.snd)] with h (hh : 0 < h) h₁ h₂
  let g := fun x : E ↦ y + h • x
  let mapPair := fun p : E × E ↦ (g p.1, g p.2)
  have hin : ∀ p ∈ P.image mapPair, p.1 ∈ C ∧ p.2 ∈ C := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    exact ⟨h₁ (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hq)),
      h₂ (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hq))⟩
  have hineq := hj (P.image mapPair) (hP.image _) hin a b ha hb hab
  have hmap (p : E × E) : a • (g p.1) + b • (g p.2) = g (M p) := by
    dsimp [g, M]
    rw [smul_add, smul_add, smul_add, smul_comm a h, smul_comm b h]
    calc
      _ = (a • y + b • y) + (h • a • p.1 + h • b • p.2) := by abel
      _ = _ := by rw [← add_smul, hab, one_smul]
  simp only [Finset.image_image, Function.comp_def, mapPair, hmap] at hineq
  change δ ((P.image M).image g) / _ ≤ a * (δ ((P.image Prod.fst).image g) / _) +
    b * (δ ((P.image Prod.snd).image g) / _)
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  apply div_le_div_of_nonneg_right _ hh.le
  simpa only [Finset.image_image, Function.comp_def] using hineq

theorem IsTangentPriceAt.homogeneous (ht : IsTangentPriceAt δ y D)
    (S : Finset E) (hS : S.Nonempty) (t : ℝ) (htpos : 0 < t) :
    D (S.image (t • ·)) = t * D S := by
  have hlim := tangentPrice_rescale (f := fun h : ℝ ↦ δ (S.image fun x ↦ y + h • x))
    (ht S hS) htpos
  apply tendsto_nhds_unique (ht _ (hS.image _))
  simpa only [Finset.image_image, Function.comp_def, smul_smul, mul_comm t] using hlim

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.FinitePolyhedron.Voltage.totalSpace_t2 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

open Filter Set
open scoped Topology Classical

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {C : Set E} {δ : Finset E → ℝ}

theorem DiagonalPriceLawsOn.hasTangentMeanWidth (H : DiagonalPriceLawsOn C δ) {y : E}
    (hy : y ∈ interior C) : HasTangentMeanWidth δ y := by
  obtain ⟨D, hD⟩ := exists_tangentPriceAt H.jointlyConvex hy (H.singleton (interior_subset hy))
    H.nonneg
  have hpair (a b : E) : D {a,b} = dist a b := by
    have hAB : ({a,b} : Finset E).Nonempty := Finset.insert_nonempty _ _
    apply tendsto_nhds_unique (hD _ hAB)
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin, eventually_patch_image_subset hy {a,b}]
      with h (hh : 0 < h) hsub
    have hmem (x : E) (hx : x ∈ ({a,b} : Finset E)) := hsub (Finset.mem_image_of_mem _ hx)
    simp only [Finset.image_insert, Finset.image_singleton, H.wire _ (hmem a (by simp)) _ (hmem b (by simp)),
      dist_add_left, dist_smul₀, Real.norm_eq_abs, abs_of_pos hh]
    field_simp
  have htriangle (a b c : E) : D {a,b,c} ≤ (dist a b + dist b c + dist c a) / 2 := by
    have hABC : ({a,b,c} : Finset E).Nonempty := Finset.insert_nonempty _ _
    apply le_of_tendsto (hD _ hABC)
    filter_upwards [self_mem_nhdsWithin, eventually_patch_image_subset hy {a,b,c}]
      with h (hh : 0 < h) hsub
    have hmem (x : E) (hx : x ∈ ({a,b,c} : Finset E)) := hsub (Finset.mem_image_of_mem _ hx)
    have htri := H.triangle_le _ (hmem a (by simp)) _ (hmem b (by simp)) _ (hmem c (by simp))
    simp only [dist_add_left, dist_smul₀, Real.norm_eq_abs, abs_of_pos hh] at htri
    simp only [Finset.image_insert, Finset.image_singleton, div_le_iff₀ hh]
    linarith only [htri]
  intro S hS
  have hflat := homogeneousFlatLaw_of_triangle_le D (hD.jointlyConvex hy H.jointlyConvex)
    (fun _ _ hne hst ↦ hD.monotone hy (fun _ _ _ h _ ↦ H.monotone h) hne hst)
    (hD.intersectingSubmodular hy (fun _ _ _ _ hab ↦ H.submodular hab)) hD.homogeneous hpair htriangle S hS
  rw [← hflat]
  exact hD S hS

theorem centeredFlatDiagonalLaw (H : DiagonalPriceLawsOn C δ) (hC : Convex ℝ C)
    (h0int : (0 : E) ∈ interior C) (S : Finset E) (hS0 : 0 ∈ S) (hSC : (S : Set E) ⊆ C) :
    δ S = meanWidth S ⟨0,hS0⟩ := by
  have hS : S.Nonempty := ⟨0, hS0⟩
  have hl (t : ℝ) (ht : t ∈ Icc 0 1) (x : E) (hx : x ∈ S) : t • x ∈ C := by
    simpa using hC (interior_subset h0int) (hSC hx)
      (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  apply flatDiagonalLaw_of_tangentMeanWidth δ H.monotone H.submodular hS0
    (H.singleton (interior_subset h0int))
  · intro t ht T hT
    refine H.jointlyConvex.price_union_of_subset_convexHull hC (fun _ _ _ h _ ↦ H.monotone h)
      _ T (hS.image _) ?_ hT
    intro p hp
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
    exact hl t (Ioo_subset_Icc_self ht) x hx
  · simpa using H.jointlyConvex.convexOn_dilation S hS 0 (convex_Icc (0 : ℝ) 1)
      (fun t ht x hx ↦ by simpa using hl t ht x hx)
  · exact continuousOn_price_image δ (fun _ _ _ h ↦ H.monotone h) H.submodular
      (fun _ hx _ hy ↦ H.pair hx hy) S hS (fun x t ↦ t • x)
      (fun x hx t ht ↦ hl t ht x hx) (by fun_prop)
  · intro t ht v hv
    apply H.hasTangentMeanWidth
    simpa using hC.combo_interior_self_mem_interior h0int (hSC hv)
      (sub_pos.mpr ht.2) ht.1 (sub_add_cancel 1 t)

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

section

open scoped Classical

theorem IntersectingSubmodular.pullback {E F : Type*} [DecidableEq E] [DecidableEq F]
    {δ : Finset F → ℝ} (h : IntersectingSubmodular δ) (f : E → F) (hf : Function.Injective f) :
    IntersectingSubmodular (fun S ↦ δ (S.image f)) := by
  intro A B hI
  simpa only [Finset.image_union, Finset.image_inter A B hf] using
    h (A := A.image f) (B := B.image f) (Finset.image_inter A B hf ▸ hI.image f)

theorem monotone_price_image {E F : Type*} [DecidableEq F] {δ : Finset F → ℝ}
    (h : Monotone δ) (f : E → F) : Monotone (fun S : Finset E ↦ δ (S.image f)) :=
  fun _ _ hST ↦ h (Finset.image_subset_image hST)

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem JointlyConvexPriceOn.pullback {C : Set E} {C' : Set F} {δ : Finset F → ℝ}
    (hj : JointlyConvexPriceOn C' δ) (f : E →ᵃ[ℝ] F) (hf : Set.MapsTo f C C') :
    JointlyConvexPriceOn C (fun S ↦ δ (S.image f)) := by
  intro P hP hPC a b ha hb hab
  let pair := fun p : E × E ↦ (f p.1, f p.2)
  have hmap : ∀ p ∈ P.image pair, p.1 ∈ C' ∧ p.2 ∈ C' := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    exact ⟨hf (hPC q hq).1, hf (hPC q hq).2⟩
  have h := hj (P.image pair) (hP.image _) hmap a b ha hb hab
  have hcomb (p : E × E) : f (a • p.1 + b • p.2) = a • f p.1 + b • f p.2 := by
    rw [show a = 1-b by linarith, ← AffineMap.lineMap_apply_module, ← AffineMap.lineMap_apply_module]
    exact f.apply_lineMap _ _ _
  simpa only [pair, Finset.image_image, Function.comp_def, hcomb] using h

theorem DiagonalPriceLawsOn.comp_affineIsometry {C : Set F} {δ : Finset F → ℝ}
    (H : DiagonalPriceLawsOn C δ) (f : E →ᵃⁱ[ℝ] F) :
    DiagonalPriceLawsOn (f ⁻¹' C) (fun S ↦ δ (S.image f)) where
  monotone := monotone_price_image H.monotone f
  submodular := H.submodular.pullback f f.injective
  jointlyConvex := H.jointlyConvex.pullback f.toAffineMap (fun _ hx ↦ hx)
  wire a ha b hb := by simpa using H.wire (f a) ha (f b) hb
  triangle_le := by
    intro a ha b hb c hc
    simpa using H.triangle_le (f a) ha (f b) hb (f c) hc

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.FinitePolyhedron.Voltage.deckAction _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Set
open scoped Classical RealInnerProductSpace
noncomputable section

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem flatDiagonalLaw {C : Set E} {δ : Finset E → ℝ} (H : DiagonalPriceLawsOn C δ)
    (hC : Convex ℝ C) (S : Finset E) (hS : S.Nonempty) (hSC : (S : Set E) ⊆ C) :
    δ S = meanWidth S hS := by
  let K := convexHull ℝ (S : Set E)
  have hSK : (S : Set E) ⊆ K := subset_convexHull ℝ (S : Set E)
  have hKC : K ⊆ C := convexHull_min hSC hC
  obtain ⟨i, hrange, hint⟩ := exists_centered_affinePatch (convex_convexHull ℝ (S : Set E))
    (hS.to_set.mono hSK)
  let P := S.preimage i i.injective.injOn
  have himage : P.image i = S := by
    rw [Finset.image_preimage]
    exact Finset.filter_eq_self.mpr fun _ hx ↦ hrange (hSK hx)
  have h0K : (0 : (affineSpan ℝ K).direction) ∈ i ⁻¹' K := interior_subset hint
  have hup : (↑(insert 0 P) : Set (affineSpan ℝ K).direction) ⊆ i ⁻¹' C := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hKC h0K
    · exact hSC (Finset.mem_preimage.mp hx)
  have hh := centeredFlatDiagonalLaw (H.comp_affineIsometry i) (hC.affine_preimage i.toAffineMap)
    (interior_mono (Set.preimage_mono hKC) hint) (insert 0 P) (Finset.mem_insert_self _ _) hup
  have hi : (insert 0 P).image i = insert (i 0) S := by rw [Finset.image_insert, himage]
  have hprice := H.jointlyConvex.price_insert_of_mem_convexHull hC
    (fun _ _ _ h _ ↦ H.monotone h) S hS hSC h0K
  calc
    δ S = δ ((insert 0 P).image i) := by rw [hi, hprice]
    _ = meanWidth (insert 0 P) (Finset.insert_nonempty _ _) := hh
    _ = meanWidth ((insert 0 P).image i) ((Finset.insert_nonempty _ _).image _) :=
      (meanWidth_affineIsometry i _ (Finset.insert_nonempty _ _)).symm
    _ = meanWidth S hS := by
      have hmem : (({i 0} : Finset E) : Set E) ⊆ K := by
        simp only [Finset.coe_singleton, Set.singleton_subset_iff]
        exact h0K
      simpa only [hi, Finset.union_singleton] using meanWidth_union_of_subset_convexHull hS hmem

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

section

open WithLp
open scoped NNReal

theorem tripodPoint_zero (i j : Fin 3) : tripodPoint i 0 = tripodPoint j 0 := by
  apply Subtype.ext
  change PiLp.single (β := fun _ : Fin 3 => ℝ) 1 i (0 : ℝ) = PiLp.single (β := fun _ : Fin 3 => ℝ) 1 j (0 : ℝ)
  apply PiLp.ext
  intro k
  simp [PiLp.single_apply]

theorem bookPoint_zero {E : Type*} (i j : Fin 3) (p : E) :
    bookPoint i 0 p = bookPoint j 0 p := by
  simp only [bookPoint, tripodPoint_zero i j]

theorem book_triangle_half_perimeter (i : Fin 3) (r : ℝ≥0) :
    (dist (bookPoint i 0 (-1 : ℝ)) (bookPoint i 0 1) +
      dist (bookPoint i 0 (1 : ℝ)) (bookPoint i r 0) +
      dist (bookPoint i r (0 : ℝ)) (bookPoint i 0 (-1))) / 2 =
      1 + Real.sqrt (1 + (r : ℝ) ^ 2) := by
  simp only [book_dist, ite_true, if_true, eq_self, NNReal.coe_zero, sub_zero, zero_sub, abs_neg,
    NNReal.abs_eq, Real.dist_eq]
  norm_num [add_comm]
  ring

theorem bookTip_price_le_of_triangle_le {δ : Finset (Book ℝ) → ℝ} (hmono : Monotone δ)
    (hsub : IntersectingSubmodular δ) (r : Fin 3 → ℝ≥0) (hbase : δ bookBase = 2)
    (htri : ∀ i, δ (insert (bookTip r i) bookBase) ≤
      (dist (bookSpine (-1)) (bookSpine 1) + dist (bookSpine 1) (bookTip r i) +
        dist (bookTip r i) (bookSpine (-1))) / 2) :
    δ (Finset.univ.image (bookTip r)) ≤ ∑ i, Real.sqrt (1 + (r i : ℝ) ^ 2) - 1 := by
  have hB : bookBase.Nonempty := ⟨bookSpine (-1), by simp [bookBase]⟩
  have h := conditioning_image_le hmono hsub hB Finset.univ (bookTip r)
  have htriangle (i : Fin 3) : δ (insert (bookTip r i) bookBase) ≤
      1 + Real.sqrt (1 + (r i : ℝ) ^ 2) := by
    apply (htri i).trans_eq
    simpa only [bookSpine, bookTip, bookPoint_zero i 0] using book_triangle_half_perimeter i (r i)
  simp only [hbase, Fin.sum_univ_three] at h ⊢
  linarith [htriangle 0, htriangle 1, htriangle 2]

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Foundation

noncomputable section

variable {F X Y Z : Type*} [Field F]

variable [Fintype X] [Fintype Y]

theorem geometricBorderRankAtMost_geometricBorderRank (T : Tensor F X Y Z) :
    GeometricBorderRankAtMost T (geometricBorderRank T) := by
  classical
  exact Nat.find_spec (exists_geometricBorderRankAtMost T)

theorem geometricBorderRank_le_of_atMost {T : Tensor F X Y Z} {r : ℕ}
    (h : GeometricBorderRankAtMost T r) : geometricBorderRank T ≤ r := by
  classical
  exact Nat.find_min' (exists_geometricBorderRankAtMost T) h

theorem geometricBorderRank_le_tensorRank (T : Tensor F X Y Z) :
    geometricBorderRank T ≤ tensorRank T :=
  geometricBorderRank_le_of_atMost (geometricBorderRankAtMost_of_rankAtMost (rankAtMost_tensorRank T))

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Foundation

variable {K X Y Z : Type*} [Field K] [Fintype X] [Fintype Y] [Fintype Z]

private theorem power_dual_is_polynomial (n : ℕ)
    (f : Module.Dual K (Tensor K (Fin n → X) (Fin n → Y) (Fin n → Z))) :
    ∃ p : MvPolynomial (X × Y × Z) K, ∀ S : Tensor K X Y Z,
      tensorEval S p = f (Tensor.power S n) := by
  classical
  let e (x : Fin n → X) (y : Fin n → Y) (z : Fin n → Z) :
      Tensor K (Fin n → X) (Fin n → Y) (Fin n → Z) :=
    fun x' y' z' => if x = x' ∧ y = y' ∧ z = z' then 1 else 0
  refine ⟨∑ x, ∑ y, ∑ z, MvPolynomial.C (f (e x y z)) *
    ∏ i : Fin n, MvPolynomial.X (x i, y i, z i), ?_⟩
  intro S
  have he : Tensor.power S n =
      ∑ x, ∑ y, ∑ z, (Tensor.power S n x y z) • e x y z := by
    funext x' y' z'
    simp [e, Finset.sum_apply, Pi.smul_apply, ite_and]
  rw [he]
  simp [tensorEval, Tensor.power, mul_comm]

theorem power_mem_span_of_closure {ι : Type*} {r n : ℕ} {T : Tensor K X Y Z}
    (hT : ∀ p : MvPolynomial (X × Y × Z) K,
      (∀ S : Tensor K X Y Z, S.RankAtMost r → tensorEval S p = 0) → tensorEval T p = 0)
    (W : ι → Tensor K (Fin n → X) (Fin n → Y) (Fin n → Z))
    (hW : ∀ S : Tensor K X Y Z, S.RankAtMost r →
      Tensor.power S n ∈ Submodule.span K (Set.range W)) :
    Tensor.power T n ∈ Submodule.span K (Set.range W) := by
  by_contra hn
  obtain ⟨f, hf, hker⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
  obtain ⟨p, hp⟩ := power_dual_is_polynomial n f
  apply hf
  rw [← hp]
  apply hT
  intro S hS
  rw [hp, ← Submodule.mem_bot K, ← hker]
  exact ⟨_, hW S hS, rfl⟩

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.BinPackingGames.Foundations.PCP.InitialGraph.vertexNonempty _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.noncentralGrid_nonempty _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1 _root_.OAI.LinearAlgebra.SpectralBooks.UniformDecorations.instNonemptyTag
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

open Filter MatrixMultiplication.Foundation
open scoped Topology

section

variable {F X Y Z : Type*} [Field F] [Fintype X] [Fintype Y]

theorem asymptoticRank_le_of_polynomial_power_bound (T : Tensor F X Y Z) (r D : ℕ)
    (h : ∀ n : ℕ, tensorRank (Tensor.power T n) ≤ (n + 1)^D * r^n) :
    asymptoticRank T ≤ r := by
  have hbase : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop := by
    simpa [Function.comp_def] using (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
  have hpoly : Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ ((D : ℝ) / n)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using
      (tendsto_rpow_div_mul_add D 1 (-1) zero_ne_one).comp hbase
  have hlim := hpoly.mul_const (r : ℝ)
  rw [one_mul] at hlim
  apply le_of_tendsto_of_tendsto (tendsto_tensorRank_power_root T) hlim
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hcast : (tensorRank (Tensor.power T n) : ℝ) ≤ ((n : ℝ) + 1)^D * (r : ℝ)^n := by
    exact_mod_cast h n
  calc
    _ ≤ (((n : ℝ) + 1)^D * (r : ℝ)^n) ^ (n : ℝ)⁻¹ :=
      Real.rpow_le_rpow (by positivity) hcast (by positivity)
    _ = _ := by
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.pow_rpow_inv_natCast (by positivity) hn.ne',
        ← Real.rpow_natCast_mul (by positivity), div_eq_mul_inv]

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators

theorem rankProfileWeight_histogram {F X : Type*} [CommMonoid F] [Fintype X] {r n : ℕ}
    (L : Fin r → X → F) (s : Fin n → Fin r) (x : Fin n → X) :
    rankProfileWeight L (rankProfileHistogram s x) = ∏ k, L (s k) (x k) := by
  classical
  simpa only [rankProfileWeight, rankProfileHistogram, Finset.prod_const] using
    Finset.prod_fiberwise' Finset.univ (fun k => (s k, x k)) (fun p => L p.1 p.2)

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open MatrixMultiplication.Foundation
open scoped BigOperators Classical

section

noncomputable section

variable {F X Y Z : Type*} [Field F] {r n : ℕ}

theorem rankProfileTensor_rankAtMost (a : RankProfile r n X) (b : RankProfile r n Y)
    (c : RankProfile r n Z) : Tensor.RankAtMost (rankProfileTensor (F := F) a b c) (r ^ n) := by
  unfold rankProfileTensor
  simpa only [rankProfileTensor, Fintype.card_pi_const, Fintype.card_fin] using Tensor.rankAtMost_sum_rankOne
    (fun s => rankProfileIndicator (F := F) s a) (fun s => rankProfileIndicator s b)
    (fun s => rankProfileIndicator s c)

variable [Fintype X] [Fintype Y] [Fintype Z]

theorem power_eq_sum_rankProfileTensors (n : ℕ) (L : Fin r → X → F) (M : Fin r → Y → F)
    (N : Fin r → Z → F) :
    Tensor.power (fun x y z => ∑ i, Tensor.rankOne (L i) (M i) (N i) x y z) n =
      ∑ p : TripleRankProfile r n X Y Z,
        (rankProfileWeight L p.1 * rankProfileWeight M p.2.1 * rankProfileWeight N p.2.2) •
          rankProfileTensor p.1 p.2.1 p.2.2 := by
  classical
  funext x y z
  simp only [Tensor.power, Fintype.prod_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    rankProfileTensor, Finset.mul_sum]
  rw [Finset.sum_comm (f := fun (p : TripleRankProfile r n X Y Z) (s : Fin n → Fin r) => _)]
  apply Finset.sum_congr rfl
  intro s _
  let p : TripleRankProfile r n X Y Z :=
    (rankProfileHistogram s x, rankProfileHistogram s y, rankProfileHistogram s z)
  rw [Finset.sum_eq_single p]
  · simp [p, rankProfileWeight_histogram, Tensor.rankOne, rankProfileIndicator,
      Finset.prod_mul_distrib]
  · rintro ⟨a, b, c⟩ _ hne
    by_cases ha : rankProfileHistogram s x = a <;> by_cases hb : rankProfileHistogram s y = b
    · have hc : rankProfileHistogram s z ≠ c := fun hc => hne (by simp [p, ha, hb, hc])
      simp [Tensor.rankOne, rankProfileIndicator, hc]
    all_goals simp [Tensor.rankOne, rankProfileIndicator, *]
  · simp

theorem power_mem_span_rankProfileTensors {U : Tensor F X Y Z} {r : ℕ}
    (hU : Tensor.RankAtMost U r) (n : ℕ) : Tensor.power U n ∈ Submodule.span F
      (Set.range (fun p : TripleRankProfile r n X Y Z =>
        rankProfileTensor (F := F) p.1 p.2.1 p.2.2)) := by
  classical
  rcases hU with ⟨L, M, N, rfl⟩
  rw [power_eq_sum_rankProfileTensors]
  exact Submodule.sum_mem _ (fun p _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩))

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Foundation

theorem rankAtMost_of_mem_span {F X Y Z I : Type*} [CommSemiring F] [Fintype I]
    (W : I → Tensor F X Y Z) {s : ℕ} (hW : ∀ i, (W i).RankAtMost s)
    {T : Tensor F X Y Z} (hT : T ∈ Submodule.span F (Set.range W)) :
    T.RankAtMost (Fintype.card I * s) := by
  obtain ⟨d, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hT
  choose a b c h using fun i => (hW i).scale (d i)
  let A (p : I × Fin s) := a p.1 p.2
  let B (p : I × Fin s) := b p.1 p.2
  let C (p : I × Fin s) := c p.1 p.2
  have heq : ∑ i, d i • W i = fun x y z =>
      ∑ p, Tensor.rankOne (A p) (B p) (C p) x y z := by
    funext x y z
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl (fun i _ => congrFun (congrFun (congrFun (h i) x) y) z)
  rw [heq]
  simpa using Tensor.rankAtMost_sum_rankOne A B C

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.FinitePolyhedron.Voltage.deckAction _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Foundation

variable {F X Y Z I : Type*} [Field F] [Fintype I]

theorem mem_span_of_toAlgebraicClosure_mem_span (T : Tensor F X Y Z)
    (W : I → Tensor F X Y Z)
    (h : toAlgebraicClosure T ∈
      Submodule.span (AlgebraicClosure F) (Set.range (fun i => toAlgebraicClosure (W i)))) :
    T ∈ Submodule.span F (Set.range W) := by
  obtain ⟨l, hl⟩ := (Algebra.linearMap F (AlgebraicClosure F)).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap F (AlgebraicClosure F)).injective)
  have retract (t : F) : l (algebraMap F (AlgebraicClosure F) t) = t :=
    LinearMap.congr_fun hl t
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp h
  refine (Submodule.mem_span_range_iff_exists_fun _).mpr ⟨fun i => l (a i), ?_⟩
  funext x y z
  have ha' := congrArg (fun S : Tensor (AlgebraicClosure F) X Y Z => S x y z) ha
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, toAlgebraicClosure] at ha' ⊢
  obtain he := congrArg l ha'
  rw [map_sum, retract] at he
  convert he using 1
  all_goals try with_reducible_and_instances rfl
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm (a i), ← Algebra.smul_def, l.map_smul]
  exact mul_comm _ _

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Foundation

variable {F X Y Z : Type*} [Field F]

private theorem scalarExtension_rankProfileTensor {n r : ℕ}
    (a : RankProfile r n X) (b : RankProfile r n Y) (c : RankProfile r n Z) :
    toAlgebraicClosure (rankProfileTensor (F := F) a b c) =
      rankProfileTensor (F := AlgebraicClosure F) a b c := by
  classical
  funext x y z
  simp [toAlgebraicClosure, rankProfileTensor, Tensor.rankOne, rankProfileIndicator,
    apply_ite (algebraMap F (AlgebraicClosure F))]

private theorem scalarExtension_power (T : Tensor F X Y Z) (n : ℕ) :
    toAlgebraicClosure (Tensor.power T n) = Tensor.power (toAlgebraicClosure T) n := by
  funext x y z
  simp [toAlgebraicClosure, Tensor.power]

variable [Fintype X] [Fintype Y] [Fintype Z]

theorem tensorRank_power_le_of_geometricBorderRankAtMost {T : Tensor F X Y Z} {r : ℕ}
    (hT : GeometricBorderRankAtMost T r) (n : ℕ) :
    tensorRank (Tensor.power T n) ≤
      (n + 1) ^ (r * Fintype.card X + r * Fintype.card Y + r * Fintype.card Z) * r ^ n := by
  classical
  let W := fun p : TripleRankProfile r n X Y Z => rankProfileTensor (F := F) p.1 p.2.1 p.2.2
  have hW : Tensor.power T n ∈ Submodule.span F (Set.range W) := by
    apply mem_span_of_toAlgebraicClosure_mem_span
    simp only [W, scalarExtension_power, scalarExtension_rankProfileTensor]
    exact power_mem_span_of_closure hT _ (fun _ hS => power_mem_span_rankProfileTensors hS n)
  have hbound := tensorRank_le_of_rankAtMost (rankAtMost_of_mem_span W
    (fun p => rankProfileTensor_rankAtMost p.1 p.2.1 p.2.2) hW)
  simpa only [TripleRankProfile, RankProfile, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fin, pow_add, Nat.mul_assoc] using hbound

theorem asymptoticRank_le_geometricBorderRank (T : Tensor F X Y Z) :
    asymptoticRank T ≤ geometricBorderRank T :=
  asymptoticRank_le_of_polynomial_power_bound T (geometricBorderRank T) _
    (tensorRank_power_le_of_geometricBorderRankAtMost (geometricBorderRankAtMost_geometricBorderRank T))

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

open MatrixMultiplication.Foundation
open scoped NNReal

section

namespace RankFunctional

variable {F : Type*} [Field F] (φ : RankFunctional F)
variable {X Y Z U V W : Type} [Fintype X] [Fintype Y] [Fintype Z]
  [Fintype U] [Fintype V] [Fintype W]

theorem le_of_rankAtMost {T : Tensor F X Y Z} {r : ℕ} (hr : Tensor.RankAtMost T r) :
    φ.value T ≤ r := by
  obtain ⟨a,b,c,ht⟩ := hr
  have heq : Tensor.restrict (fun x i => a i x) (fun y j => b j y)
      (fun z k => c k z) (Tensor.diagonal (K := F) (Fin r)) = T := by
    rw [ht]
    funext x y z
    simp [Tensor.restrict, Tensor.diagonal, Tensor.rankOne, mul_ite, ite_and]
  rw [← φ.diagonal, ← heq]
  apply φ.restrict_le

theorem le_tensorRank (T : Tensor F X Y Z) : φ.value T ≤ tensorRank T :=
  φ.le_of_rankAtMost (rankAtMost_tensorRank T)

theorem one_le_of_entry_one {T : Tensor F X Y Z} {x : X} {y : Y} {z : Z}
    (h : T x y z = 1) : 1 ≤ φ.value T := by
  have heq : Tensor.pullback (fun _ : Fin 1 => x) (fun _ : Fin 1 => y) (fun _ : Fin 1 => z) T =
      Tensor.diagonal (K := F) (Fin 1) := by
    funext i j k
    simp [Tensor.pullback, Tensor.diagonal, h, Subsingleton.elim i j, Subsingleton.elim j k]
  have hh := φ.pullback_le T (fun _ : Fin 1 => x) (fun _ : Fin 1 => y) (fun _ : Fin 1 => z)
  simpa only [heq, φ.diagonal, Nat.cast_one] using hh

theorem power_succ (T : Tensor F X Y Z) (n : ℕ) :
    φ.value (Tensor.power T (n + 1)) = φ.value T ^ (n + 1) := by
  induction n with
  | zero =>
    let e (A : Type) : (Fin 1 → A) ≃ A := Equiv.funUnique (Fin 1) A
    have ht : Tensor.power T 1 = Tensor.pullback (e X) (e Y) (e Z) T := by
      funext x y z
      simp [Tensor.power, Tensor.pullback, e, Equiv.funUnique, Subsingleton.elim (default : Fin 1) 0]
    rw [ht, φ.pullback_equiv, pow_one]
  | succ n ih =>
    have ht : Tensor.power T (n + 1 + 1) =
        Tensor.pullback (uncons (n + 1)) (uncons (n + 1)) (uncons (n + 1))
          (Tensor.product T (Tensor.power T (n + 1))) := by
      funext x y z
      exact Fin.prod_univ_succ _
    rw [ht, φ.pullback_equiv, φ.product, ih, pow_succ' _ (n + 1)]

theorem le_asymptoticRank (T : Tensor F X Y Z) : (φ.value T : ℝ) ≤ asymptoticRank T := by
  apply le_ciInf
  intro n
  have h := φ.le_tensorRank (Tensor.power T (n + 1))
  rw [φ.power_succ] at h
  have hr : (φ.value T : ℝ) ^ (n + 1) ≤ tensorRank (Tensor.power T (n + 1)) := by
    exact_mod_cast h
  have hroot := Real.rpow_le_rpow (by positivity) hr (by positivity : 0 ≤ ((n + 1 : ℝ)⁻¹))
  rwa [← Real.rpow_natCast, ← Real.rpow_mul (NNReal.coe_nonneg _), Nat.cast_succ,
    mul_inv_cancel₀ (by positivity : (n + 1 : ℝ) ≠ 0), Real.rpow_one] at hroot

end RankFunctional
end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

open MatrixMultiplication.Foundation
open scoped NNReal

section

theorem PlacedWires.wireSum_le {F : Type*} [Field F] {X : Type*} [PseudoMetricSpace X]
    {p : Fin 3 → X} {d : ℝ} (w : PlacedWires F p d)
    {x y z : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    dist (p 0) (p 1) * Real.logb 2 x + dist (p 1) (p 2) * Real.logb 2 y +
        dist (p 2) (p 0) * Real.logb 2 z ≤
      d * Real.logb 2 (asymptoticRank (matrixTensor F x y z)) := by
  let φ := w.point
  let T := matrixTensor F x y z
  have e : φ.value T = φ.value (wire12 F x) * φ.value (wire23 F y) * φ.value (wire31 F z) := by
    dsimp only [T]
    rw [matrixTensor_eq_wireProduct, φ.pullback_equiv, φ.product, φ.product]
  have hreal {a : ℝ≥0} (h : 1 ≤ a) : 0 < (a : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one h)
  have h12 : 0 < (φ.value (wire12 F x) : ℝ) := hreal (φ.one_le_of_entry_one
    (x := (⟨0,hx⟩ : Fin x)) (y := ⟨0,hx⟩) (z := ()) (by simp [wire12]))
  have h23 : 0 < (φ.value (wire23 F y) : ℝ) := hreal (φ.one_le_of_entry_one
    (x := ()) (y := (⟨0,hy⟩ : Fin y)) (z := ⟨0,hy⟩) (by simp [wire23]))
  have h31 : 0 < (φ.value (wire31 F z) : ℝ) := hreal (φ.one_le_of_entry_one
    (x := (⟨0,hz⟩ : Fin z)) (y := ()) (z := ⟨0,hz⟩) (by simp [wire31]))
  have hT : 0 < (φ.value T : ℝ) := by rw [e]; push_cast <;> positivity
  have h := mul_le_mul_of_nonneg_left
    (Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hT (φ.le_asymptoticRank T)) w.nonneg
  rw [e, NNReal.coe_mul, NNReal.coe_mul, Real.logb_mul (mul_pos h12 h23).ne' h31.ne',
    Real.logb_mul h12.ne' h23.ne', mul_add, mul_add] at h
  exact (show _ from (w.price12 x hx ▸ w.price23 y hy ▸ w.price31 z hz ▸ h))

variable {F : Type*} [Field F]

theorem PlanarBookPrices.heightTest (B : PlanarBookPrices F) {x y z : ℕ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    HeightTest (loads (Real.logb 2 x) (Real.logb 2 y) (Real.logb 2 z))
      (Real.logb 2 (asymptoticRank (matrixTensor F x y z))) := by
  classical
  intro a ha
  let r (i : Fin 3) : ℝ≥0 := ⟨a i, (ha i).le⟩
  let w := B.wires r (fun i => ha i)
  have h := w.wireSum_le hx hy hz
  rw [bookTip_dist r (by decide : (0 : Fin 3) ≠ 1),
    bookTip_dist r (by decide : (1 : Fin 3) ≠ 2),
    bookTip_dist r (by decide : (2 : Fin 3) ≠ 0)] at h
  have hb := bookTip_price_le_of_triangle_le B.monotone B.submodular r B.base (B.triangle r)
  have hflat := matrix_flattening_le_asymptoticRank F hx hy hz
  have hone : 1 ≤ max (z * x) (max (x * y) (y * z)) :=
    le_trans (Nat.mul_pos hz hx) (le_max_left _ _)
  have hL := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
    ((Nat.one_le_cast.mpr hone).trans hflat)
  calc
    _ = ((r 0 : ℝ) + r 1) * Real.logb 2 x + ((r 1 : ℝ) + r 2) * Real.logb 2 y +
          ((r 2 : ℝ) + r 0) * Real.logb 2 z := by
      change _ = (a 0 + a 1) * Real.logb 2 x + (a 1 + a 2) * Real.logb 2 y +
        (a 2 + a 0) * Real.logb 2 z
      simp [Fin.sum_univ_three, loads]
      ring
    _ ≤ _ := h
    _ ≤ _ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hb hL

theorem PlanarBookPrices.rectangularRankBound (B : PlanarBookPrices F) : RectangularRankBound F := by
  intro x y z hx hy hz
  dsimp only
  have h := B.heightTest hx hy hz
  have hlog (q : ℕ) (hq : 0 < q) := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
    (Nat.one_le_cast.mpr hq)
  have hm := loads_nonneg (hlog x hx) (hlog y hy) (hlog z hz)
  have hl := matrix_flattening_le_asymptoticRank F hx hy hz
  have hn : 0 < max (z * x) (max (x * y) (y * z)) :=
    lt_of_lt_of_le (Nat.mul_pos hz hx) (le_max_left _ _)
  have hpos := lt_of_lt_of_le (Nat.cast_pos.mpr hn) hl
  have cmp := asymptoticRank_le_geometricBorderRank (matrixTensor F x y z)
  have hborder := h.mono (Real.logb_le_logb_of_le (by norm_num) hpos cmp)
  exact ⟨h.radicalTest hm, hborder.radicalTest hm, (hborder.mono
    (Real.logb_le_logb_of_le (by norm_num) (hpos.trans_le cmp)
      (Nat.cast_le.mpr (geometricBorderRank_le_tensorRank _)))).radicalTest hm⟩

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.HyperbolicObstruction.TangentRay.instPseudoMetricSpace _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.HyperbolicObstruction.CATZero.tangentDist_zero_left _root_.OAI.HyperbolicObstruction.CATZero.tangentDist_zero_right _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_intervalWire
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

open HyperbolicObstruction Set
open scoped Classical

section

theorem IntersectingSubmodular.image_of_monotone {A B : Type*} {δ : Finset B → ℝ}
    (h : IntersectingSubmodular δ) (hmono : Monotone δ) (f : A → B) :
    IntersectingSubmodular (fun S : Finset A ↦ δ (S.image f)) := by
  intro S T hST
  have hsub := Finset.image_inter_subset f S T
  have hi := h (A := S.image f) (B := T.image f) ((hST.image f).mono hsub)
  dsimp only
  rw [Finset.image_union]
  exact (add_le_add_right (hmono hsub) _).trans hi

namespace SpectralPlacementPrices

open SiteTensor

variable {K : Type*} {X : Type} [Field K] [MetricSpace X] (P : SpectralPlacementPrices K X)
  (hX : CATZero X)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem jointlyConvexPriceOn_chart (hjoint : P.JointlyConvexDiagonal hX) {C : Set E}
    (hc : Convex ℝ C) {e : E → X} (he : ∀ x ∈ C, ∀ y ∈ C, dist (e x) (e y) = dist x y) :
    JointlyConvexPriceOn C (fun S ↦ P.diagonal (S.image e)) := by
  intro T hT hTC a b ha hb hab
  let : Nonempty T := hT.to_subtype
  have ht : b ∈ Icc (0 : ℝ) 1 := ⟨hb, by linarith⟩
  have hba : 1-b = a := by linarith
  have hcomb (p : T) : CATZero.segment hX (e p.val.1) (e p.val.2) b = e (a • p.val.1 + b • p.val.2) := by
    obtain ⟨hx,hy⟩ := hTC _ p.property
    rw [← hba, ← AffineMap.lineMap_apply_module]
    have hz := hc.lineMap_mem hx hy ht
    symm
    apply CATZero.eq_segment_of_dist hX ht
    · rw [he _ hx _ hz, he _ hx _ hy, dist_left_lineMap, Real.norm_eq_abs, abs_of_nonneg hb]
    · rw [he _ hz _ hy, he _ hx _ hy, dist_comm (AffineMap.lineMap _ _ _), dist_right_lineMap,
        Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.2)]
  have h := hjoint (I := T) (fun p ↦ e p.val.1) (fun p ↦ e p.val.2) b ht
  simp only [hcomb, P.price_binaryDiagonal_eq, hba] at h
  have him (f : E × E → E) :
      Finset.univ.image (fun p : T ↦ e (f p.val)) = (T.image f).image e := by
    ext x
    simp
  simpa only [him (fun p ↦ a • p.1 + b • p.2), him Prod.fst, him Prod.snd] using h

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem flatDiagonalLaw_chart (hjoint : P.JointlyConvexDiagonal hX)
    {C : Set E} (hc : Convex ℝ C) {e : E → X}
    (he : ∀ x ∈ C, ∀ y ∈ C, dist (e x) (e y) = dist x y)
    (S : Finset E) (hS : S.Nonempty) (hSC : (S : Set E) ⊆ C) :
    P.diagonal (S.image e) = meanWidth S hS := by
  apply flatDiagonalLaw (C := C) (δ := fun T ↦ P.diagonal (T.image e)) _ hc S hS hSC
  exact ⟨fun _ _ h ↦ P.diagonal_mono (Finset.image_subset_image h),
    P.intersectingSubmodular.image_of_monotone P.diagonal_mono e,
    P.jointlyConvexPriceOn_chart hX hjoint hc he,
    fun a ha b hb ↦ by simpa [he a ha b hb] using P.diagonal_pair (e a) (e b),
    fun a ha b hb c hc ↦ by
      simpa [he a ha b hb, he b hb c hc, he c hc a ha] using
        P.diagonal_triangle_le_half_perimeter (e a) (e b) (e c)⟩

theorem flatDiagonalLaw_isometry (hjoint : P.JointlyConvexDiagonal hX)
    {e : E → X} (he : Isometry e) (S : Finset E) (hS : S.Nonempty) :
    P.diagonal (S.image e) = meanWidth S hS :=
  P.flatDiagonalLaw_chart hX hjoint convex_univ (fun x _ y _ ↦ he.dist_eq x y)
    S hS (subset_univ _)

end SpectralPlacementPrices

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.BinPackingGames.Foundations.PCP.InitialGraph.vertexNonempty _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.HyperbolicObstruction.TangentRay.instPseudoMetricSpace _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedAddMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.noncentralGrid_nonempty _root_.OAI.LinearAlgebra.SpectralBooks.UniformDecorations.instNonemptyTag
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open HyperbolicObstruction Set
open scoped Classical

section

namespace SpectralPlacementPrices

open SiteTensor

variable {K : Type*} {X : Type} [Field K] [MetricSpace X]

theorem price_binaryDiagonal_le_of_fraction (P : SpectralPlacementPrices K X)
    (hraw : RawDiagonalJointConvexity K) {I : Type} [Fintype I] [Nonempty I] (p m q : I → X)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1)
    (hp : ∀ i, dist (m i) (p i) = t * dist (p i) (q i))
    (hq : ∀ i, dist (m i) (q i) = (1-t) * dist (p i) (q i)) :
    P.price (Raw.diagonal I K (Fin 2)) m ≤
      (1-t) * P.price (Raw.diagonal I K (Fin 2)) p + t * P.price (Raw.diagonal I K (Fin 2)) q := by
  let r := Fintype.card I
  let : NeZero r := ⟨Fintype.card_ne_zero⟩
  let e : Fin r ≃ I := (Fintype.equivFin I).symm
  let points (v : Fin r × Fin 3) := ![p (e v.1), m (e v.1), q (e v.1)] v.2
  let atLabel (k : Fin 3) (j : Fin r) : Fin r × Fin 3 := (j, k)
  let T := Raw.diagonal (Fin r) K (Fin 2)
  have hrelabel (v : I → X) : P.price T (v ∘ e) = P.price (Raw.diagonal I K (Fin 2)) v := by
    rw [P.price_binaryDiagonal_eq, P.price_binaryDiagonal_eq,
      ← Finset.image_image, Finset.image_univ_equiv]
  rw [← hrelabel m, ← hrelabel p, ← hrelabel q]
  change P.price T (points ∘ atLabel 1) ≤
    (1-t) * P.price T (points ∘ atLabel 0) + t * P.price T (points ∘ atLabel 2)
  rcases P.zero_or_common_group_price points with hzero | ⟨φ, c, hc, hprice⟩
  · simp only [hzero, mul_zero, add_zero, le_refl]
  · have hd (x y : Fin r × Fin 3) : rawWireDistance φ c x y = dist (points x) (points y) :=
      (hprice (Raw.diagonal (Fin 2) K (Fin 2)) ![x,y]).symm.trans (P.wire _)
    simp only [hprice]
    apply hraw φ c hc r (atLabel 0) (atLabel 1) (atLabel 2) t ht
    · intro i
      rw [hd, hd]
      change dist (m (e i)) (p (e i)) = t * dist (p (e i)) (q (e i))
      exact hp (e i)
    · intro i
      rw [hd, hd]
      exact hq (e i)

theorem jointlyConvexDiagonal_of_raw (P : SpectralPlacementPrices K X) (hX : CATZero X)
    (hraw : RawDiagonalJointConvexity K) : P.JointlyConvexDiagonal hX := by
  intro I _ _ p q t ht
  apply P.price_binaryDiagonal_le_of_fraction hraw p _ q t ht
  · intro i
    rw [dist_comm]
    exact CATZero.segment_left hX _ _ ht
  · exact fun i ↦ CATZero.segment_right hX _ _ ht

end SpectralPlacementPrices
end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace CubeTable

open Finset Function Set
noncomputable section
variable {r : ℕ}

theorem gap_mem (N : CubeTable r) (i : Fin r) (x : Fin r → Bool) :
    gap N i x ∈ Icc (lower N i) (upper N i) :=
  ⟨univ.inf'_le _ (mem_univ x), univ.le_sup' _ (mem_univ x)⟩

theorem lower_le_upper (N : CubeTable r) (i : Fin r) : lower N i ≤ upper N i :=
  let h := gap_mem N i (fun _ ↦ false)
  h.1.trans h.2

theorem lower_ge_of_forall (N : CubeTable r) (i : Fin r) {l : ℝ}
    (h : ∀ x, l ≤ gap N i x) : l ≤ lower N i :=
  Finset.le_inf' _ _ (fun x _ ↦ h x)

theorem upper_le_of_forall (N : CubeTable r) (i : Fin r) {u : ℝ}
    (h : ∀ x, gap N i x ≤ u) : upper N i ≤ u :=
  Finset.sup'_le _ _ (fun x _ ↦ h x)

theorem midpoint_mem (N : CubeTable r) (i : Fin r) : midpoint N i ∈ Icc (lower N i) (upper N i) := by
  unfold midpoint
  constructor <;> linarith [lower_le_upper N i]

theorem abs_gap_sub_gap_le_width (N : CubeTable r) (i : Fin r) (x y : Fin r → Bool) :
    |gap N i x - gap N i y| ≤ width N i := by
  have hx := gap_mem N i x
  have hy := gap_mem N i y
  rw [width, abs_le]
  constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

theorem child_le (N : CubeTable r) (i : Fin r) (b : Bool) : child N i b ≤ N := by
  intro x
  unfold child
  split_ifs <;> first | exact min_le_left _ _ | rfl

theorem gap_plus (N : CubeTable r) (i : Fin r) (x : Fin r → Bool) :
    gap (plus N i) i x = min (gap N i x) (midpoint N i) := by
  simp [gap, plus, child, ← min_sub_sub_right]

theorem gap_minus (N : CubeTable r) (i : Fin r) (x : Fin r → Bool) :
    gap (minus N i) i x = max (gap N i x) (midpoint N i) := by
  simp [gap, minus, child, ← max_sub_sub_left]

private theorem gap_child_other_mem (N : CubeTable r) (i j : Fin r) (b : Bool)
    (hji : j ≠ i) (x : Fin r → Bool) :
    gap (child N i b) j x ∈ Icc (lower N j) (upper N j) := by
  have h := gap_mem N j x
  have h' := gap_mem N j (update x i (!b))
  simp only [gap, Set.mem_Icc] at h h'
  simp only [gap, child, update_of_ne hji.symm, update_comm hji]
  split_ifs <;> grind

theorem gap_child_mem (N : CubeTable r) (i j : Fin r) (b : Bool) (x : Fin r → Bool) :
    gap (child N i b) j x ∈ Icc (lower N j) (upper N j) := by
  by_cases hji : j = i
  · subst j
    have h := gap_mem N i x
    have hc := midpoint_mem N i
    cases b
    · rw [show child N i false = plus N i from rfl, gap_plus]
      exact ⟨le_min h.1 hc.1, (min_le_left _ _).trans h.2⟩
    · rw [show child N i true = minus N i from rfl, gap_minus]
      exact ⟨h.1.trans (le_max_left _ _), max_le h.2 hc.2⟩
  · exact gap_child_other_mem N i j b hji x

theorem lower_le_child (N : CubeTable r) (i j : Fin r) (b : Bool) :
    lower N j ≤ lower (child N i b) j :=
  lower_ge_of_forall _ _ (fun x ↦ (gap_child_mem N i j b x).1)

theorem upper_child_le (N : CubeTable r) (i j : Fin r) (b : Bool) :
    upper (child N i b) j ≤ upper N j :=
  upper_le_of_forall _ _ (fun x ↦ (gap_child_mem N i j b x).2)

theorem width_child_le (N : CubeTable r) (i j : Fin r) (b : Bool) :
    width (child N i b) j ≤ width N j :=
  sub_le_sub (upper_child_le N i j b) (lower_le_child N i j b)

theorem width_child (N : CubeTable r) (i : Fin r) (b : Bool) :
    width (child N i b) i ≤ width N i / 2 := by
  cases b
  · have h := upper_le_of_forall (plus N i) i (u := midpoint N i)
      (fun x ↦ by rw [gap_plus]; exact min_le_right _ _)
    dsimp [plus] at h
    unfold width
    linarith [lower_le_child N i i false, show 2 * midpoint N i = upper N i + lower N i by unfold midpoint; ring]
  · have h := lower_ge_of_forall (minus N i) i (l := midpoint N i)
      (fun x ↦ by rw [gap_minus]; exact le_max_right _ _)
    dsimp [minus] at h
    unfold width
    linarith [upper_child_le N i i true, show 2 * midpoint N i = upper N i + lower N i by unfold midpoint; ring]

end
end CubeTable

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace CubeTable

open Finset Function
noncomputable section

variable {r : ℕ}

theorem independent_isCoupling {t : Fin r → ℝ} (ht : ∀ i, t i ∈ Set.Icc 0 1) :
    IsCoupling (independent t) t := by
  let p (i : Fin r) (b : Bool) := if b then t i else 1 - t i
  have htotal (i : Fin r) : ∑ b : Bool, p i b = 1 := by simp [p]
  constructor
  · intro x
    exact Finset.prod_nonneg (fun i _ ↦ by
      change 0 ≤ if x i then t i else 1 - t i
      split <;> first | exact (ht i).1 | exact sub_nonneg.mpr (ht i).2)
  · change (∑ x : Fin r → Bool, ∏ i, p i (x i)) = 1
    rw [← Fintype.prod_sum]
    simp only [htotal, Finset.prod_const_one]
  · intro i
    let q (j : Fin r) (b : Bool) := if j = i ∧ b = false then 0 else p j b
    have hq (x : Fin r → Bool) : (if x i then independent t x else 0) = ∏ j, q j (x j) := by
      cases hi : x i with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [q, hi])).symm
      | true =>
        simp only [↓reduceIte]
        apply Finset.prod_congr rfl
        intro j _
        by_cases hj : j = i
        · subst j
          simp [q, p, hi]
        · simp [q, p, hj]
    simp only [hq, ← Fintype.prod_sum]
    have hj (j : Fin r) : (∑ b : Bool, q j b) = if j = i then t j else 1 := by
      by_cases h : j = i <;> simp [q, p, h]
    simp only [hj, Fintype.prod_ite_eq']

theorem cost_mono {w : CubeTable r} {t : Fin r → ℝ} (hw : IsCoupling w t)
    {N M : CubeTable r} (h : N ≤ M) : cost w N ≤ cost w M :=
  Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (h x) (hw.nonneg x)

theorem abs_sub_additiveApprox (N : CubeTable r) {ε : ℝ} (hε : 0 ≤ ε)
    (hwid : ∀ i, width N i ≤ ε) (x : Fin r → Bool) : |N x - additiveApprox N x| ≤ r * ε := by
  let o : Fin r → Bool := fun _ ↦ false
  let d (i : Fin r) := if x i then -gap N i o else 0
  have h (s : Finset (Fin r)) :
      |N (s.piecewise x o) - (N o + ∑ i ∈ s, d i)| ≤ s.card * ε := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      let y := s.piecewise x o
      have hy : update y i false = y := update_eq_self_iff.mpr (by simp [y, hi, o])
      have hstep : |N (update y i (x i)) - N y - d i| ≤ ε := by
        cases hx : x i with
        | false => simpa [d, hx, hy] using hε
        | true =>
          have hb := (abs_gap_sub_gap_le_width N i o y).trans (hwid i)
          simp only [gap, hy] at hb
          simp only [d, hx, ↓reduceIte, sub_neg_eq_add, gap]
          convert hb using 2
          all_goals try with_reducible_and_instances rfl
          ring
      rw [piecewise_insert, sum_insert hi, card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
      calc
        _ = |(N (update y i (x i)) - N y - d i) + (N y - (N o + ∑ j ∈ s, d j))| := by
          congr 1
          change N (update y i (x i)) - _ = _
          ring
        _ ≤ _ := (abs_add_le _ _).trans ((add_le_add hstep ih).trans_eq (by ring))
  simpa [additiveApprox, o, d] using h univ

private theorem cost_additiveApprox {w : CubeTable r} {t : Fin r → ℝ}
    (hw : IsCoupling w t) (N : CubeTable r) :
    cost w (additiveApprox N) = N (fun _ ↦ false) + ∑ i, t i * (-gap N i (fun _ ↦ false)) := by
  simp only [cost, additiveApprox, mul_add, mul_sum, sum_add_distrib, ← sum_mul, hw.total, one_mul]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← hw.marginal i, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : x i <;> simp [hx]

private theorem abs_cost_sub_of_uniform {w N M : CubeTable r} {t : Fin r → ℝ}
    (hw : IsCoupling w t) {d : ℝ} (h : ∀ x, |N x - M x| ≤ d) :
    |cost w N - cost w M| ≤ d := by
  simp only [cost, ← Finset.sum_sub_distrib, ← mul_sub]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ x, w x * d := Finset.sum_le_sum fun x _ ↦ by
      rw [abs_mul, abs_of_nonneg (hw.nonneg x)]
      exact mul_le_mul_of_nonneg_left (h x) (hw.nonneg x)
    _ = d := by rw [← sum_mul, hw.total, one_mul]

theorem cost_le_cost_of_width {w π : CubeTable r} {t : Fin r → ℝ}
    (hw : IsCoupling w t) (hπ : IsCoupling π t) (N : CubeTable r)
    {ε : ℝ} (hε : 0 ≤ ε) (hwid : ∀ i, width N i ≤ ε) :
    cost w N ≤ cost π N + 2 * (r : ℝ) * ε := by
  have hA := abs_sub_additiveApprox N hε hwid
  have hwA := (abs_le.mp (abs_cost_sub_of_uniform hw hA)).2
  have hπA := (abs_le.mp (abs_cost_sub_of_uniform hπ hA)).1
  rw [cost_additiveApprox hw] at hwA
  rw [cost_additiveApprox hπ] at hπA
  linarith

end
end CubeTable

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Finset Function

theorem independent_relocation {I X : Type*} [DecidableEq I] (H : (I → X) → ℝ)
    (a b z : I → X) (t : I → ℝ) (s : Finset I) (p : I → X)
    (ht : ∀ i ∈ s, t i ∈ Set.Icc 0 1)
    (hmove : ∀ i ∈ s, ∀ q : I → X, H (update q i (z i)) ≤
      (1 - t i) * H (update q i (a i)) + t i * H (update q i (b i))) :
    H (s.piecewise z p) ≤ ∑ U ∈ s.powerset,
      (∏ i ∈ s, if i ∈ U then t i else 1 - t i) *
        H (s.piecewise (U.piecewise b a) p) := by
  induction s using Finset.induction_on generalizing p with
  | empty => simp
  | @insert i s hi ih =>
    have ht' := fun j (hj : j ∈ s) ↦ ht j (mem_insert_of_mem hj)
    have hmove' := fun j (hj : j ∈ s) ↦ hmove j (mem_insert_of_mem hj)
    rw [piecewise_insert, sum_powerset_insert hi]
    refine (hmove i (mem_insert_self ..) _).trans ?_
    simp only [update_piecewise_of_notMem _ _ _ hi]
    apply (add_le_add
      (mul_le_mul_of_nonneg_left (ih (update p i (a i)) ht' hmove')
        (sub_nonneg.mpr (ht i (mem_insert_self ..)).2))
      (mul_le_mul_of_nonneg_left (ih (update p i (b i)) ht' hmove')
        (ht i (mem_insert_self ..)).1)).trans_eq
    simp only [mul_sum]
    congr 1
    · apply sum_congr rfl
      intro U hU
      have hiU := notMem_mono (mem_powerset.mp hU) hi
      rw [prod_insert hi, ite_eq_right hiU, piecewise_insert,
        U.piecewise_eq_of_notMem b a hiU, update_piecewise_of_notMem _ _ _ hi, mul_assoc]
    · apply sum_congr rfl
      intro U _
      have hprod : (∏ j ∈ s, if j ∈ insert i U then t j else 1 - t j) =
          ∏ j ∈ s, if j ∈ U then t j else 1 - t j := by
        apply prod_congr rfl
        intro j hj
        simp [ne_of_mem_of_not_mem hj hi]
      have hcorner : s.piecewise ((insert i U).piecewise b a) p =
          s.piecewise (U.piecewise b a) p := by
        apply s.piecewise_congr _ (fun _ _ ↦ rfl)
        intro j hj
        exact piecewise_insert_of_ne _ _ _ (ne_of_mem_of_not_mem hj hi)
      rw [prod_insert hi, ite_eq_left (mem_insert_self ..), hprod, piecewise_insert,
        piecewise_insert_self, hcorner, update_piecewise_of_notMem _ _ _ hi, mul_assoc]

theorem independent_relocation_cube {I X : Type*} [Fintype I] [DecidableEq I]
    (H : (I → X) → ℝ) (a b z : I → X) (t : I → ℝ)
    (ht : ∀ i, t i ∈ Set.Icc 0 1)
    (hmove : ∀ i, ∀ q : I → X, H (update q i (z i)) ≤
      (1 - t i) * H (update q i (a i)) + t i * H (update q i (b i))) :
    H z ≤ ∑ e : I → Bool, (∏ i, if e i then t i else 1 - t i) *
      H (fun i ↦ if e i then b i else a i) := by
  classical
  have h := independent_relocation H a b z t univ z (fun i _ ↦ ht i) (fun i _ ↦ hmove i)
  simp only [piecewise_univ, powerset_univ] at h
  let e : Finset I ≃ (I → Bool) :=
    { toFun := fun U i ↦ decide (i ∈ U)
      invFun := fun v ↦ univ.filter fun i ↦ v i
      left_inv := fun U ↦ by ext i; simp
      right_inv := fun v ↦ by ext i; simp }
  exact h.trans_eq (Fintype.sum_equiv e _ _ (fun U ↦ by simp [e]; exact Or.inl rfl))

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_coeff_ne_zero_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_restricts_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Relocation.MovingTensor.ofPower_grouped _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Relocation.MovingTensor.ofRaw_grouped _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_intervalWire _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.contractNew_coeff_sum _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutRank_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.groupClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical BigOperators

namespace SiteTensor.Relocation

variable {I J Q H M : Type} {K : Type*} {A : I → Type}
variable [Fintype I] [Fintype J] [∀ i, Fintype (A i)]
variable [Fintype Q] [Fintype H] [Fintype M] [CommSemiring K]

theorem restricts_contraction (T : (∀ i, A i) → Q → K) (σ : I → J)
    (p q : J) (S : Raw J K) (readBg : ∀ i, S.Leg (σ i) → A i)
    (P : S.Leg p → M → K) (R : S.Leg q → Q → M → K)
    (hs : ∀ x, S.coeff x = ∑ j, ∑ m, T (fun i => readBg i (x (σ i))) j *
        P (x p) m * R (x q) j m) :
    S.Restricts (((marked A Q T).group (placeMark σ q)).mul (wire K M p q)) := by
  classical
  let U := (marked A Q T).group (placeMark σ q)
  let W := wire K M p q
  let V := U.mul W
  let E : (((∀ i, A i) × Q) × (Fin 2 → M)) ≃ (∀ k, V.Leg k) :=
    ((markTupleEquiv A Q).trans (groupIndexEquiv (placeMark σ q) (marked A Q T).Leg)).prodCongr
      (groupIndexEquiv ![p,q] (fun _ => M)) |>.trans
      (Equiv.arrowProdEquivProdArrow J U.Leg W.Leg).symm
  let ok (k : J) (x : S.Leg k) (y : V.Leg k) :=
    ∀ (i : I) (h : σ i = k), y.1 ⟨.inl i, h⟩ = readBg i (h ▸ x)
  let F (k : J) (x : S.Leg k) (y : V.Leg k) : K :=
    (if ok k x y then 1 else 0) *
      (if hp : p = k then P (hp ▸ x) (y.2 ⟨0,hp⟩) else 1) *
      (if hq : q = k then R (hq ▸ x) (y.1 ⟨.inr (),hq⟩) (y.2 ⟨1,hq⟩) else 1)
  refine ⟨F, fun x => ?_⟩
  rw [← E.sum_comp]
  let b (i : I) := readBg i (x (σ i))
  have term (s : ((∀ i, A i) × Q) × (Fin 2 → M)) :
      V.coeff (E s) * ∏ k, F k (x k) (E s k) =
        ∑ m : M, if s.1.1 = b ∧ s.2 = fun _ => m then
          T b s.1.2 * P (x p) m * R (x q) s.1.2 m else 0 := by
    have hok : (∀ k, ok k (x k) (E s k)) ↔ s.1.1 = b := by
      constructor
      · intro h
        exact funext fun i => h (σ i) i rfl
      · intro h k i hi
        subst k
        exact congrFun h i
    have hp : (∏ k, if hp : p = k then
        P (hp ▸ x k) ((E s k).2 ⟨0,hp⟩) else 1) = P (x p) (s.2 0) := by
      rw [Finset.prod_eq_single p]
      · simp only; rfl
      · intro k _ hk; simp [Ne.symm hk]
      · simp
    have hq : (∏ k, if hq : q = k then
        R (hq ▸ x k) ((E s k).1 ⟨.inr (),hq⟩) ((E s k).2 ⟨1,hq⟩) else 1) =
        R (x q) s.1.2 (s.2 1) := by
      rw [Finset.prod_eq_single q]
      · simp only; rfl
      · intro k _ hk; simp [Ne.symm hk]
      · simp
    have hcoeff : V.coeff (E s) = T s.1.1 s.1.2 * (∑ m : M, if s.2 = fun _ => m then 1 else 0) := by
      change _ * _ = _ * _
      congr 1
      apply Finset.sum_congr rfl
      intro m _
      congr 1
    rw [hcoeff]
    change (T s.1.1 s.1.2 * (∑ m : M, if s.2 = fun _ => m then 1 else 0)) * _ = _
    have hbprod : (∏ k, if ok k (x k) (E s k) then (1 : K) else 0) =
        if s.1.1 = b then 1 else 0 := Fintype.prod_boole.trans (if_congr hok rfl rfl)
    simp only [F, Finset.prod_mul_distrib, hbprod, hp, hq]
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro m _
    by_cases hb : s.1.1 = b <;> by_cases hm : s.2 = fun _ => m <;>
      simp [hb, hm, mul_assoc]
  change S.coeff x = ∑ s, V.coeff (E s) * ∏ k, F k (x k) (E s k)
  simp_rw [term]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  rw [hs]
  symm
  rw [Finset.sum_eq_single b]
  · simp [Finset.sum_comm (f := fun (z : Fin 2 → M) (m : M) => _), b]
  · intro a _ ha; simp [ha]
  · simp

theorem plus_restricts_opposite (T : (∀ i, A i) → Q → K)
    (L : Q → M → H → K) (D : Q → H → M → K) (σ : I → J) (c b : J) :
    ((split A Q H (plusCoeff T L D)).group (placeSplit σ c c b)).Restricts
      (((marked A Q T).group (placeMark σ b)).mul (wire K M c b)) :=
  restricts_contraction T σ c b _ (fun i x => x ⟨.inl i, rfl⟩)
    (fun x m => L (x ⟨.inr 0,rfl⟩) m (x ⟨.inr 1,rfl⟩))
    (fun x j m => D j (x ⟨.inr 2,rfl⟩) m) (fun _ => rfl)

theorem minus_restricts_opposite (T : (∀ i, A i) → Q → K)
    (D : Q → M → H → K) (L : Q → H → M → K) (σ : I → J) (c a : J) :
    ((split A Q H (minusCoeff T D L)).group (placeSplit σ c a c)).Restricts
      (((marked A Q T).group (placeMark σ a)).mul (wire K M c a)) := by
  refine restricts_contraction T σ c a _ (fun i x => x ⟨.inl i, rfl⟩)
    (fun x m => L (x ⟨.inr 0,rfl⟩) (x ⟨.inr 2,rfl⟩) m)
    (fun x j m => D j m (x ⟨.inr 1,rfl⟩)) ?_
  intro x
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro m _
  exact mul_right_comm _ _ _

theorem plus_restricts (T : (∀ i, A i) → Q → K)
    (L : Q → M → H → K) (D : Q → H → M → K) (σ : I → J) (c a b : J) :
    ((split A Q H (plusCoeff T L D)).group (placeSplit σ c a b)).Restricts
      ((((marked A Q T).group (placeMark σ b)).mul (wire K M c b)).mul (wire K H c a)) := by
  let S := split A Q H (plusCoeff T L D)
  have h := Raw.move_restricts_with_wire S (placeSplit σ c c b) (placeSplit σ c a b)
    (.inr 1) (by
      intro t ht
      rcases t with i | t
      · rfl
      · fin_cases t <;> first | rfl | exact (ht rfl).elim)
  exact restrict_trans h (Raw.mul_restricts (plus_restricts_opposite T L D σ c b) (restrict_refl _))

theorem minus_restricts (T : (∀ i, A i) → Q → K)
    (D : Q → M → H → K) (L : Q → H → M → K) (σ : I → J) (c a b : J) :
    ((split A Q H (minusCoeff T D L)).group (placeSplit σ c a b)).Restricts
      ((((marked A Q T).group (placeMark σ a)).mul (wire K M c a)).mul (wire K H c b)) := by
  let S := split A Q H (minusCoeff T D L)
  have h := Raw.move_restricts_with_wire S (placeSplit σ c a c) (placeSplit σ c a b)
    (.inr 2) (by
      intro t ht
      rcases t with i | t
      · rfl
      · fin_cases t <;> first | rfl | exact (ht rfl).elim)
  exact restrict_trans h (Raw.mul_restricts (minus_restricts_opposite T D L σ c a) (restrict_refl _))

end SiteTensor.Relocation

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.BinPackingGames.Foundations.PCP.InitialGraph.vertexNonempty _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedAddMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.noncentralGrid_nonempty _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1 _root_.OAI.LinearAlgebra.SpectralBooks.UniformDecorations.instNonemptyTag
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical

namespace SiteTensor.Relocation

variable {I J Q : Type} {A : I → Type} [Fintype I] [Fintype J] [Fintype Q]
variable [∀ i, Fintype (A i)] {K : Type*} [Field K]

variable (n : ℕ) (T : (∀ i, A i) → Q → K)

theorem marked_power_equivalent {D : Type} [Fintype D] (e : D ≃ (Fin n → Q)) :
    (marked (fun i => Fin n → A i) D (fun x q => powerCoeff n T x (e q))).Equivalent
      ((marked A Q T).powerTensor n) := by
  let f (i : I ⊕ Unit) :
      (marked (fun i => Fin n → A i) D (fun x q => powerCoeff n T x (e q))).Leg i ≃
        ((marked A Q T).powerTensor n).Leg i := by
    rcases i with i | ⟨⟩
    · exact Equiv.refl _
    · exact e
  apply Raw.reindex_equivalent f
  intro x
  rfl

variable [Nonempty J] (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop)) (c : ℝ)

private theorem price_power_basis {D : Type} [Fintype D] (e : D ≃ (Fin n → Q)) (σ : I ⊕ Unit → J) :
    rawLogPrice φ c ((marked (fun i => Fin n → A i) D (fun x q => powerCoeff n T x (e q))).group σ) =
      n * rawLogPrice φ c ((marked A Q T).group σ) := by
  have h := congrArg (groupClass (K := K) σ) (ofRaw_eq_iff.mpr (marked_power_equivalent n T e))
  change ofRaw _ = ofRaw _ at h
  rw [← rawLogPrice_group_powerTensor φ c (marked A Q T) σ n]
  exact congrArg (fun S => c * Real.logb 2 (φ.val S : ℝ)) h

theorem rawLogPrice_marked_finPower (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop))
    (c : ℝ) (n : ℕ) (T : (∀ i, A i) → Q → K) (σ : I ⊕ Unit → J) :
    rawLogPrice φ c ((marked (fun i => Fin n → A i) (Fin ((Fintype.card Q)^n))
      (finPowerCoeff n T)).group σ) = n * rawLogPrice φ c ((marked A Q T).group σ) :=
  price_power_basis n T φ c (powerMarkEquiv Q n) σ

theorem marked_finPower_ne_zero (hT : (marked A Q T).coeff ≠ 0) :
    (marked (fun i => Fin n → A i) (Fin ((Fintype.card Q)^n)) (finPowerCoeff n T)).coeff ≠ 0 := by
  have h := ofRaw_eq_iff.mpr (marked_power_equivalent n T (powerMarkEquiv Q n))
  intro hz
  have he := (ofRaw_eq_zero_iff _).mpr hz
  exact (Raw.powerTensor_ne_zero _ hT n) ((ofRaw_eq_zero_iff _).mp (h.symm.trans he))

end SiteTensor.Relocation

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor.Raw

universe u v
variable {I J : Type u} {D K : Type*} [Fintype I] [Fintype J] [Fintype D] [CommSemiring K]

theorem group_id_equivalent (T : Raw.{max u v} I K) : (T.group id).Equivalent T := by
  apply reindex_equivalent (X := T.group id) (Y := T) (fun i => {
    toFun := fun f => f ⟨i, rfl⟩
    invFun := fun x j => cast (congrArg T.Leg (show i = j.1 from j.2.symm)) x
    left_inv := by
      intro f
      funext ⟨j, hj⟩
      change j = i at hj
      subst j
      rfl
    right_inv := fun _ => rfl })
  intro x
  rfl

end SiteTensor.Raw

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedAddMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical

namespace SiteTensor.Relocation

variable {I J : Type} {K : Type*} [Fintype I] [Fintype J]

theorem ofRaw_update_eq_mark [DecidableEq I] [Field K] (T : Raw.{0} I K) (i : I)
    (σ : I → J) (p : J) :
    ofRaw (T.group (Function.update σ i p)) =
      ofRaw ((marked (fun j : {j // j ≠ i} => T.Leg j.1) (T.Leg i) (markCoeff T i)).group
        (placeMark (σ ∘ Subtype.val) p)) := by
  classical
  let U := marked (fun j : {j // j ≠ i} => T.Leg j.1) (T.Leg i) (markCoeff T i)
  let q := placeMark (Subtype.val : {j // j ≠ i} → I) i
  have hp : (Function.update σ i p) ∘ q = placeMark (σ ∘ Subtype.val) p := by
    funext j
    rcases j with ⟨j,h⟩ | ⟨⟩
    · exact Function.update_of_ne h _ _
    · exact Function.update_self ..
  let f := groupClass (K := K) (Function.update σ i p)
  have h : f (ofRaw (U.group q)) = f (ofRaw T) := congrArg f
    (ofRaw_eq_iff.mpr (marked_group_equivalent T i))
  calc
    _ = f (ofRaw (U.group q)) := h.symm
    _ = ofRaw (U.group ((Function.update σ i p) ∘ q)) :=
      ofRaw_eq_iff.mpr (Raw.group_group_equivalent U q (Function.update σ i p))
    _ = _ := congrArg (fun s => ofRaw (U.group s)) hp

theorem rawLogPrice_update_eq_mark [DecidableEq I] [Nonempty J] [Field K]
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop)) (c : ℝ)
    (T : Raw.{0} I K) (i : I) (σ : I → J) (p : J) :
    rawLogPrice φ c (T.group (Function.update σ i p)) =
      rawLogPrice φ c ((marked (fun j : {j // j ≠ i} => T.Leg j.1) (T.Leg i)
        (markCoeff T i)).group (placeMark (σ ∘ Subtype.val) p)) := by
  simp only [rawLogPrice, ofRaw_update_eq_mark T i σ p]

theorem marked_reindex {A : I → Type} [∀ j, Fintype (A j)] {Q D : Type}
    [Fintype Q] [Fintype D] [CommSemiring K] (T : (∀ j, A j) → Q → K) (e : Q ≃ D) :
    (marked A Q T).Equivalent (marked A D (fun x d => T x (e.symm d))) := by
  let f (k : I ⊕ Unit) : (marked A Q T).Leg k ≃ (marked A D (fun x d => T x (e.symm d))).Leg k := by
    rcases k with k | ⟨⟩
    · exact Equiv.refl _
    · exact e
  apply Raw.reindex_equivalent f
  intro x
  exact congrArg (T (fun j => x (.inl j))) (e.symm_apply_apply _).symm

theorem ofRaw_group_eq_markFin [DecidableEq I] [Field K] (T : Raw.{0} I K) (i : I)
    {n : ℕ} (e : T.Leg i ≃ Fin n) (σ : I → J) :
    ofRaw (T.group σ) =
      ofRaw ((marked (fun j : {j // j ≠ i} => T.Leg j.1) (Fin n)
        (fun x q => markCoeff T i x (e.symm q))).group (placeMark (σ ∘ Subtype.val) (σ i))) := by
  have h := ofRaw_update_eq_mark T i σ (σ i)
  rw [Function.update_eq_self] at h
  exact h.trans (congrArg (groupClass (K := K) (placeMark (σ ∘ Subtype.val) (σ i)))
    (ofRaw_eq_iff.mpr (marked_reindex (markCoeff T i) e)))

theorem marked_fin_ne_zero [DecidableEq I] [Field K] (T : Raw.{0} I K) (i : I) {n : ℕ}
    (e : T.Leg i ≃ Fin n) (hT : T.coeff ≠ 0) :
    (marked (fun j : {j // j ≠ i} => T.Leg j.1) (Fin n)
      (fun x q => markCoeff T i x (e.symm q))).coeff ≠ 0 := by
  intro hz
  exact marked_ne_zero T i hT ((ofRaw_eq_zero_iff _).mp
    ((ofRaw_eq_iff.mpr (marked_reindex (markCoeff T i) e)).trans ((ofRaw_eq_zero_iff _).mpr hz)))

theorem exists_finPower_update [DecidableEq I] [Nonempty J] [Field K]
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop)) (c : ℝ)
    (T : Raw.{0} I K) (hT : T.coeff ≠ 0) (i : I) (x : I → J) (n : ℕ) :
    ∃ S : (∀ j : {j // j ≠ i}, Fin n → T.Leg j.1) → Fin ((Fintype.card (T.Leg i))^n) → K,
      (marked _ _ S).coeff ≠ 0 ∧ ∀ p : J,
        rawLogPrice φ c ((marked _ _ S).group (placeMark (x ∘ Subtype.val) p)) =
          n * rawLogPrice φ c (T.group (Function.update x i p)) := by
  refine ⟨finPowerCoeff n (markCoeff T i), marked_finPower_ne_zero n _ (marked_ne_zero T i hT), ?_⟩
  intro p
  rw [rawLogPrice_marked_finPower, rawLogPrice_update_eq_mark φ c T i x p]

end SiteTensor.Relocation

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedAddMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical

namespace SiteTensor.Relocation

namespace MovingTensor

variable {r : ℕ} {q : Fin r → ℕ} {J : Type} {K : Type*}

variable (s : MovingTensor J K q)

theorem ofRaw_grouped_eq_marked [Fintype J] [Field K] (i : Fin r) (p : Fin r → J) :
    SiteTensor.ofRaw (s.grouped p) =
      SiteTensor.ofRaw ((marked (s.backgroundLeg i) (Fin (q i)) (s.markedCoeff i)).group
        (placeMark (s.background i p) (p i))) := by
  rw [← s.placement_mark p i]
  exact ofRaw_group_eq_markFin s.T (s.mark i) (s.markEquiv i) (s.placement p)

theorem marked_ne_zero [Field K] (i : Fin r) (hs : s.T.coeff ≠ 0) :
    (marked (s.backgroundLeg i) (Fin (q i)) (s.markedCoeff i)).coeff ≠ 0 :=
  marked_fin_ne_zero s.T (s.mark i) (s.markEquiv i) hs

theorem grouped_child (i : Fin r) (H : Type) [Fintype H] (a b : J)
    (S : (∀ k, s.backgroundLeg i k) → Fin (q i) → H → H → K) (p : Fin r → J) :
    (s.child i H a b S).grouped p =
      (split (s.backgroundLeg i) (Fin (q i)) H S).group (placeSplit (s.background i p) (p i) a b) := by
  apply congrArg ((split (s.backgroundLeg i) (Fin (q i)) H S).group)
  funext k
  rcases k with _ | k
  · rfl
  · fin_cases k <;> rfl

end MovingTensor
end SiteTensor.Relocation

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical

namespace SiteTensor.Relocation

variable {r : ℕ} {J : Type} {K : Type*} {q : Fin r → ℕ}

theorem cornerAt_update (a b : Fin r → J) (x : Fin r → Bool) (i : Fin r) (k : Bool) :
    cornerAt a b (Function.update x i k) =
      Function.update (cornerAt a b x) i (if k then b i else a i) := by
  funext j
  by_cases h : j = i
  · subst j
    simp [cornerAt]
  · simp [cornerAt, Function.update_of_ne h]

end SiteTensor.Relocation

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.FinitePolyhedron.Voltage.deckAction _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Real

private theorem interior_floor {Q : ℕ} (hQ : 2 ≤ Q) {x : ℝ} (h₁ : 1 ≤ x) (h₂ : x ≤ Q) :
    ∃ b : ℕ, b + 2 ≤ Q ∧ (b : ℝ) + 1 ≤ x ∧ x ≤ (b : ℝ) + 2 := by
  by_cases htop : ⌊x⌋₊ < Q
  · have hb := (Nat.one_le_floor_iff x).mpr h₁
    obtain ⟨b, hb'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ⌊x⌋₊ ≠ 0)
    refine ⟨b, by omega, ?_, ?_⟩
    · simpa [hb'] using Nat.floor_le (by linarith : 0 ≤ x)
    · have := Nat.lt_floor_add_one x
      rw [hb', Nat.cast_succ] at this
      linarith
  · have hb : Q - 2 + 2 = Q := by omega
    refine ⟨Q - 2, hb.le, ?_, ?_⟩
    · have hx := Nat.floor_le (by linarith : 0 ≤ x)
      have h : Q ≤ ⌊x⌋₊ := by omega
      have : (Q : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast h
      rw [Nat.cast_sub hQ]
      push_cast
      linarith
    · rw [Nat.cast_sub hQ]
      push_cast
      linarith

private theorem choose_adjacent {Q : ℕ} (b : ℕ) (hb : b + 1 ≤ Q) :
    (Q.choose (b + 1) : ℝ) / Q.choose b = ((Q : ℝ) - b) / ((b : ℝ) + 1) := by
  have hc : (0 : ℝ) < Q.choose b := by exact_mod_cast Nat.choose_pos (by omega : b ≤ Q)
  apply (div_eq_div_iff hc.ne' (by positivity)).mpr
  have h := congrArg (Nat.cast (R := ℝ)) (Nat.choose_succ_right_eq Q b)
  push_cast [Nat.cast_sub (by omega : b ≤ Q)] at h
  linarith only [h]

theorem relocation_level_bounds {Q : ℕ} (hQ : 2 ≤ Q) {s : ℝ} (hs : s ∈ Set.Icc (-1) 1) :
    ∃ b : ℕ, b + 2 ≤ Q ∧
      logb 2 (Q.choose (b + 2)) - logb 2 (Q.choose (b + 1)) ∈
        Set.Icc (s * logb 2 Q - 2) (s * logb 2 Q) ∧
      logb 2 (Q.choose b) - logb 2 (Q.choose (b + 1)) ∈
        Set.Icc (-(s * logb 2 Q) - 2) (-(s * logb 2 Q)) := by
  have hQ' : (2 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hQ₀ : (0 : ℝ) < Q := by linarith
  let r := (Q : ℝ) ^ s
  have hr : 0 < r := Real.rpow_pos_of_pos hQ₀ _
  have hr₁ : (Q : ℝ)⁻¹ ≤ r := by
    simpa [r, Real.rpow_neg_one] using Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ Q) hs.1
  have hr₂ : r ≤ Q := by
    simpa [r, Real.rpow_neg_one] using Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ Q) hs.2
  have hQr : 1 ≤ (Q : ℝ) * r := by simpa [mul_comm] using (inv_le_iff_one_le_mul₀ hQ₀).mp hr₁
  have hden : 0 < 1 + r := by linarith
  obtain ⟨b, hb, hbx, hxb⟩ := interior_floor hQ
    ((le_div_iff₀ hden).mpr (by linarith : 1 * (1 + r) ≤ (Q : ℝ) + 1))
    ((div_le_iff₀ hden).mpr (by linarith))
  have hbx' := (le_div_iff₀ hden).mp hbx
  have hxb' := (div_le_iff₀ hden).mp hxb
  let A := (Q : ℝ) - b - 1
  let B := (b : ℝ) + 1
  have hA : 1 ≤ A := by
    have : (b : ℝ) + 2 ≤ Q := by exact_mod_cast hb
    dsimp [A]
    linarith
  have hB : 1 ≤ B := by dsimp [B] <;> linarith [Nat.cast_nonneg (α := ℝ) b]
  let p := A / (B + 1)
  let m := B / (A + 1)
  have hp : 0 < p := div_pos (by linarith) (by linarith)
  have hm : 0 < m := div_pos (by linarith) (by linarith)
  have hPu : p ≤ r := by
    apply (div_le_iff₀ (by linarith : 0 < B + 1)).mpr
    dsimp [A, B]
    linarith only [hxb']
  have hMu : m ≤ r⁻¹ := by
    rw [← one_div, div_le_div_iff₀ (by linarith : 0 < A + 1) hr]
    dsimp [A, B]
    linarith only [hbx']
  have hprod : 1 / 4 ≤ p * m := by
    dsimp [p, m]
    rw [div_mul_div_comm]
    apply (le_div_iff₀ (mul_pos (by linarith) (by linarith))).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hA) (sub_nonneg.mpr hB)]
  have hlprod := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (by norm_num : (0 : ℝ) < 1 / 4) hprod
  have hlog : logb 2 (1 / 4) = -2 := by
    rw [show (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℝ) by norm_num, Real.logb_rpow (by norm_num) (by norm_num)]
  rw [hlog, Real.logb_mul hp.ne' hm.ne'] at hlprod
  have hpl := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hp hPu
  have hml := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hm hMu
  have hlr : logb 2 r = s * logb 2 Q := Real.logb_rpow_eq_mul_logb_of_pos hQ₀
  rw [hlr] at hpl
  rw [Real.logb_inv, hlr] at hml
  have hc (k : ℕ) (hk : k ≤ Q) : (0 : ℝ) < Q.choose k := by exact_mod_cast Nat.choose_pos hk
  have hp' : (Q.choose (b+2) : ℝ) / Q.choose (b+1) = p := by
    convert choose_adjacent (b + 1) hb using 1
    all_goals try with_reducible_and_instances rfl
    dsimp [p, A, B]
    push_cast
    ring
  have hm' : (Q.choose b : ℝ) / Q.choose (b+1) = m := by
    rw [← inv_div, choose_adjacent b (by omega), inv_div]
    dsimp [m, A, B]
    ring
  refine ⟨b, hb, ?_, ?_⟩
  · rw [← Real.logb_div (hc _ hb).ne' (hc _ (by omega)).ne', hp']
    exact ⟨by linarith, hpl⟩
  · rw [← Real.logb_div (hc _ (by omega)).ne' (hc _ (by omega)).ne', hm']
    exact ⟨by linarith, hml⟩

theorem relocation_level_bounds_for_threshold {n : ℕ} (hn : 0 < n) {t c : ℝ}
    (ht : 0 ≤ t) (hc : |c| ≤ n * t) :
    ∃ b : ℕ, b + 2 ≤ 2^n ∧
      t * (logb 2 ((2^n : ℕ).choose (b + 2)) - logb 2 ((2^n : ℕ).choose (b + 1))) ≤ c ∧
      t * (logb 2 ((2^n : ℕ).choose b) - logb 2 ((2^n : ℕ).choose (b + 1))) ≤ -c := by
  have hQ : 2 ≤ (2 : ℕ)^n := Nat.le_pow hn
  have hlog : logb 2 ((2^n : ℕ) : ℝ) = n := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  obtain ⟨s, hs, hcs⟩ : ∃ s ∈ Set.Icc (-1 : ℝ) 1, t * (s * n) = c := by
    rcases ht.eq_or_lt with rfl | ht'
    · have hc' : c = 0 := by simpa using hc
      exact ⟨0, by constructor <;> norm_num, by simp [hc']⟩
    have hnt : 0 < (n : ℝ) * t := by positivity
    refine ⟨c / (n * t), ⟨(le_div_iff₀ hnt).mpr ?_, (div_le_iff₀ hnt).mpr ?_⟩, ?_⟩
    · linarith [(abs_le.mp hc).1]
    · linarith [(abs_le.mp hc).2]
    · field_simp
  obtain ⟨b, hb, hp, hm⟩ := relocation_level_bounds hQ hs
  rw [hlog] at hp hm
  refine ⟨b, hb, (mul_le_mul_of_nonneg_left hp.2 ht).trans_eq hcs, ?_⟩
  exact (mul_le_mul_of_nonneg_left hm.2 ht).trans_eq (by rw [mul_neg, hcs])

open Filter
open scoped Topology

private theorem ratio_slope_limit {f : ℕ → ℝ} {a : ℝ}
    (h : ∀ᶠ n : ℕ in atTop, f n ∈ Set.Icc (n * a - 2) (n * a)) :
    Tendsto (fun n : ℕ ↦ f n / n) atTop (𝓝 a) := by
  have hl : Tendsto (fun n : ℕ ↦ a - 2 / (n : ℝ)) atTop (𝓝 a) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop 0, h] with n hn h
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    apply (le_div_iff₀ hn').mpr
    rw [sub_mul, div_mul_cancel₀ _ hn'.ne']
    linarith only [h.1]
  · filter_upwards [eventually_gt_atTop 0, h] with n hn h
    exact (div_le_iff₀ (by exact_mod_cast hn : (0 : ℝ) < n)).mpr (by linarith only [h.2])

theorem relocation_level_limits {q : ℕ} (hq : 2 ≤ q) {s : ℝ} (hs : s ∈ Set.Icc (-1) 1) :
    ∃ b : ℕ → ℕ, (∀ᶠ n : ℕ in atTop, b n + 2 ≤ q^n) ∧
      Tendsto (fun n : ℕ ↦ (logb 2 ((q^n).choose (b n + 2)) -
        logb 2 ((q^n).choose (b n + 1))) / n) atTop (𝓝 (logb 2 q * s)) ∧
      Tendsto (fun n : ℕ ↦ (logb 2 ((q^n).choose (b n)) -
        logb 2 ((q^n).choose (b n + 1))) / n) atTop (𝓝 (-(logb 2 q * s))) := by
  classical
  choose f hf using fun (n : ℕ) (hn : 0 < n) ↦ relocation_level_bounds (hq.trans (Nat.le_pow hn)) hs
  let b (n : ℕ) := if hn : 0 < n then f n hn else 0
  refine ⟨b, ?_, ratio_slope_limit ?_, ratio_slope_limit ?_⟩
  · filter_upwards [eventually_gt_atTop 0] with n hn
    simpa [b, hn] using (hf n hn).1
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have h := (hf n hn).2.1
    rw [Nat.cast_pow, Real.logb_pow] at h
    simpa [b, hn, mul_comm, mul_left_comm, mul_assoc] using h
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have h := (hf n hn).2.2
    rw [Nat.cast_pow, Real.logb_pow] at h
    simpa [b, hn, mul_comm, mul_left_comm, mul_assoc] using h

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.BinPackingGames.Foundations.PCP.InitialGraph.vertexNonempty _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.FinitePolyhedron.Voltage.deckAction _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.LinearAlgebra.SpectralBooks.noncentralGrid_nonempty _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1 _root_.OAI.LinearAlgebra.SpectralBooks.UniformDecorations.instNonemptyTag
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter Real
open scoped Topology

theorem relocation_le_of_ratio_limits {wA wB wC u d c slope : ℝ}
    (plus minus : ℕ → ℝ)
    (hplus : Tendsto (fun n : ℕ ↦ plus n / n) atTop (𝓝 slope))
    (hminus : Tendsto (fun n : ℕ ↦ minus n / n) atTop (𝓝 (-slope)))
    (hbound : ∀ᶠ n : ℕ in atTop, (n : ℝ) * wC ≤ c +
      max (n * wB + ((1 - u) * d) * plus n) (n * wA + (u * d) * minus n)) :
    wC ≤ max (wB + ((1 - u) * d) * slope) (wA + (u * d) * (-slope)) := by
  have hl := (tendsto_const_div_atTop_nhds_zero_nat c).add <|
    ((hplus.const_mul ((1 - u) * d)).const_add wB).max
      ((hminus.const_mul (u * d)).const_add wA)
  rw [zero_add] at hl
  refine ge_of_tendsto hl ?_
  filter_upwards [eventually_gt_atTop 0, hbound] with n hn h
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  change wC ≤ c / n + max (wB + ((1 - u) * d) * (plus n / n)) (wA + (u * d) * (minus n / n))
  apply (mul_le_mul_iff_of_pos_right hn').mp
  rw [add_mul, max_mul_of_nonneg _ _ hn'.le]
  convert h using 1 <;> first | (with_reducible_and_instances rfl) | (field_simp)

theorem relocation_le_of_two_bounds {wA wB wC u d c : ℝ} {q : ℕ}
    (hd : 0 < d) (hq : 2 ≤ q)
    (hmove : |wA - wB| ≤ d * logb 2 q)
    (hbranches : ∀ s : ℝ, s ∈ Set.Icc (-1) 1 → ∃ plus minus : ℕ → ℝ,
      Tendsto (fun n : ℕ ↦ plus n / n) atTop (𝓝 (logb 2 q * s)) ∧
      Tendsto (fun n : ℕ ↦ minus n / n) atTop (𝓝 (-(logb 2 q * s))) ∧
      ∀ᶠ n : ℕ in atTop, (n : ℝ) * wC ≤ c +
        max (n * wB + ((1 - u) * d) * plus n) (n * wA + (u * d) * minus n)) :
    wC ≤ (1 - u) * wA + u * wB := by
  have hlog : 0 < logb 2 q := Real.logb_pos (by norm_num) (by exact_mod_cast lt_of_lt_of_le Nat.one_lt_two hq)
  have hden := mul_pos hd hlog
  let s := (wA - wB) / (d * logb 2 q)
  have hs : s ∈ Set.Icc (-1) 1 := by
    have h := abs_le.mp hmove
    exact ⟨(le_div_iff₀ hden).mpr (by linarith), (div_le_iff₀ hden).mpr (by linarith)⟩
  obtain ⟨plus, minus, hplus, hminus, h⟩ := hbranches s hs
  have hbal : d * logb 2 q * s = wA - wB := by
    rw [mul_comm]
    exact div_mul_cancel₀ _ hden.ne'
  apply (relocation_le_of_ratio_limits plus minus hplus hminus h).trans
  apply max_le <;> linarith only [hbal, congrArg (u * ·) hbal]

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace Exterior

variable (K : Type*) [CommRing K] {Q : ℕ}

theorem sign_insert (i j : Fin Q) (S : Finset (Fin Q)) (hi : i ∉ S) :
    sign K j (insert i S) = if i < j then -sign K j S else sign K j S := by
  by_cases h : i < j <;> simp [sign, Finset.filter_insert, h, hi, pow_succ]

theorem sign_cancel {i j : Fin Q} {S : Finset (Fin Q)} (hij : i ≠ j)
    (hi : i ∉ S) (hj : j ∈ S) :
    sign K i S * sign K j (insert i S) + sign K j S * sign K i (S.erase j) = 0 := by
  have he := sign_insert K j i (S.erase j) (Finset.notMem_erase j S)
  rw [Finset.insert_erase hj] at he
  rw [sign_insert K i j S hi]
  rcases lt_or_gt_of_ne hij with h | h
  · simp only [h, not_lt_of_gt h, ite_true, if_true, ite_false, if_false] at he ⊢
    rw [he]
    ring
  · simp only [h, not_lt_of_gt h, ite_true, if_true, ite_false, if_false] at he ⊢
    rw [he]
    ring

end Exterior

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace Exterior

open scoped BigOperators

theorem card_level (Q b : ℕ) : Fintype.card (Level Q b) = Q.choose b := by
  simp [Level, Fintype.card_finset_len]

variable (K : Type*) [CommRing K] {Q b : ℕ}

private theorem contract_create_entry (i j : Fin Q) (R S : Level Q b) :
    (contract (b := b) K j * create (b := b) K i) R S =
      if i ∉ S.val ∧ j ∈ insert i S.val ∧ R.val = (insert i S.val).erase j then
        sign K i S.val * sign K j (insert i S.val) else 0 := by
  rw [Matrix.mul_apply]
  by_cases hi : i ∈ S.val
  · simp [create, hi]
  let U : Level Q (b + 1) := ⟨insert i S.val, by simp [hi, S.property]⟩
  rw [Finset.sum_eq_single U]
  · dsimp [U, create, contract]
    split_ifs <;> simp_all [mul_comm]
  · intro V _ hV
    have hne : V.val ≠ insert i S.val := fun h => hV (Subtype.ext h)
    simp [create, hne]
  · simp

private theorem create_contract_entry (i j : Fin Q) (R S : Level Q (b + 1)) :
    (create (b := b) K i * contract (b := b) K j) R S =
      if j ∈ S.val ∧ i ∉ S.val.erase j ∧ R.val = insert i (S.val.erase j) then
        sign K j S.val * sign K i (S.val.erase j) else 0 := by
  rw [Matrix.mul_apply]
  by_cases hj : j ∈ S.val
  · let U : Level Q b := ⟨S.val.erase j, by rw [Finset.card_erase_of_mem hj, S.property]; rfl⟩
    rw [Finset.sum_eq_single U]
    · dsimp [U, create, contract]
      split_ifs <;> simp_all [mul_comm]
    · intro V _ hV
      have hne : V.val ≠ S.val.erase j := fun h => hV (Subtype.ext h)
      simp [contract, hne]
    · simp
  · simp [contract, hj]

theorem anticommutator (i j : Fin Q) :
    contract K j * create K i + create K i * contract K j =
      (if i = j then 1 else 0 : Matrix (Level Q (b + 1)) (Level Q (b + 1)) K) := by
  ext R S
  rw [Matrix.add_apply, contract_create_entry, create_contract_entry]
  by_cases hij : i = j
  · subst j
    by_cases hi : i ∈ S.val
    · simp [hi, Finset.insert_erase hi, Matrix.one_apply,
        Subtype.ext_iff]
    · simp [hi, Finset.erase_insert hi, Matrix.one_apply,
        Subtype.ext_iff]
  · have hji := Ne.symm hij
    by_cases hi : i ∈ S.val <;> by_cases hj : j ∈ S.val
    all_goals simp [hij, hji, hi, hj, Finset.erase_insert_of_ne hij]
    by_cases he : R.val = insert i (S.val.erase j)
    · simpa [he] using sign_cancel K hij hi hj
    · simp [he]

theorem split_coeff (v : Fin Q → K) (i : Fin Q) (R S : Level Q (b + 1)) :
    (∑ j, (contract (b := b + 1) K j * create (b := b + 1) K i) R S * v j) +
      (∑ j, (create (b := b) K i * contract (b := b) K j) R S * v j) =
        (if R = S then 1 else 0) * v i := by
  rw [← Finset.sum_add_distrib]
  simp_rw [← add_mul, ← Matrix.add_apply]
  simp_rw [anticommutator]
  rw [Finset.sum_eq_single i]
  · simp [Matrix.one_apply]
  · intro j _ hji
    simp [Ne.symm hji]
  · simp

end Exterior

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedAddMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instNoZeroDivisorsTensorClassOfNonempty _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instNontrivialTensorClassOfNonempty _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace SiteTensor.Relocation

open Exterior
open scoped BigOperators Classical

variable {I J : Type} {K : Type*} {A : I → Type} [CommRing K] {Q b : ℕ}

theorem plus_add_minus_eq (T : (∀ i, A i) → Fin Q → K)
    (x : ∀ i, A i) (i : Fin Q) (α β : Level Q (b + 1)) :
    plusCoeff T (create K) (contract K) x i α β +
      minusCoeff T (contract K) (create K) x i α β =
        T x i * (if α = β then 1 else 0) := by
  have h := split_coeff K (T x) i β α
  simp only [Matrix.mul_apply, Finset.sum_mul] at h
  simpa only [plusCoeff, minusCoeff, mul_assoc, mul_comm, mul_left_comm, eq_comm] using h

theorem grouped_split_le_of_add {U H : Type} [Fintype U] [Fintype H]
    [Fintype I] [Fintype J] [Nonempty J] [∀ i, Fintype (A i)]
    (σ : I → J) (c a d : J) (P S R : (∀ i, A i) → U → H → H → K)
    (hsum : ∀ x i α β, P x i α β = S x i α β + R x i α β) :
    ofRaw ((split A U H P).group (placeSplit σ c a d)) ≤
      ofRaw ((split A U H S).group (placeSplit σ c a d)) +
        ofRaw ((split A U H R).group (placeSplit σ c a d)) := by
  let V (f : (∀ i, A i) → U → H → H → K) := (split A U H f).group (placeSplit σ c a d)
  let s : (∀ j, (V P).Leg j) → K := (V S).coeff
  let t : (∀ j, (V P).Leg j) → K := (V R).coeff
  have he : (V P).coeff = s + t := funext fun _ => hsum _ _ _ _
  apply ofRaw_le_iff.mpr
  change Crossing.IsRestriction (V P).coeff (sumCoeff s t)
  rw [he]
  exact ordinary_add_restricts _ _

theorem grouped_split_le [Fintype I] [Fintype J] [Nonempty J] [∀ i, Fintype (A i)]
    (T : (∀ i, A i) → Fin Q → K) (σ : I → J) (c a d : J) :
    ofRaw ((split A (Fin Q) (Level Q (b + 1))
      (fun x i α β => T x i * (if α = β then 1 else 0))).group (placeSplit σ c a d)) ≤
      ofRaw ((split A (Fin Q) (Level Q (b + 1)) (plusCoeff T (create K) (contract K))).group
        (placeSplit σ c a d)) +
      ofRaw ((split A (Fin Q) (Level Q (b + 1)) (minusCoeff T (contract K) (create K))).group
        (placeSplit σ c a d)) :=
  grouped_split_le_of_add σ c a d _ _ _ fun x i α β => (plus_add_minus_eq T x i α β).symm

end SiteTensor.Relocation

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedAddMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instNoZeroDivisorsTensorClassOfNonempty _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instNontrivialTensorClassOfNonempty _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical

namespace SiteTensor.Relocation

variable {I J Q : Type} {K : Type*} {A : I → Type}
variable [Fintype I] [Fintype J] [Fintype Q] [∀ i, Fintype (A i)] [CommSemiring K]

theorem grouped_split_eq_mul (T : (∀ i, A i) → Q → K) (H : Type) [Fintype H] [DecidableEq H]
    (σ : I → J) (c a b : J) :
    ofRaw ((split A Q H (fun x i α β => T x i * if α = β then 1 else 0)).group
      (placeSplit σ c a b)) =
      ofRaw ((marked A Q T).group (placeMark σ c)) * ofRaw (wire K H a b) := by
  let S := (split A Q H (fun x i α β => T x i * if α = β then 1 else 0)).group
    (placeSplit σ c a b)
  let U := (marked A Q T).group (placeMark σ c)
  let W := wire K H a b
  let mark (j : J) (x : S.Leg j) : U.Leg j := fun t => match t with
    | ⟨.inl i,h⟩ => x ⟨.inl i,h⟩
    | ⟨.inr (),h⟩ => x ⟨.inr 0,h⟩
  let ends (j : J) (x : S.Leg j) : W.Leg j := fun ⟨t,h⟩ =>
    match t,h with
    | 0,h => x ⟨.inr 1,h⟩
    | 1,h => x ⟨.inr 2,h⟩
  let join (j : J) (y : U.Leg j × W.Leg j) : S.Leg j := fun t => match t with
    | ⟨.inl i,h⟩ => y.1 ⟨.inl i,h⟩
    | ⟨.inr 0,h⟩ => y.1 ⟨.inr (),h⟩
    | ⟨.inr 1,h⟩ => y.2 ⟨0,h⟩
    | ⟨.inr 2,h⟩ => y.2 ⟨1,h⟩
  let e (j : J) : S.Leg j ≃ (U.mul W).Leg j := {
    toFun := fun x => (mark j x, ends j x)
    invFun := join j
    left_inv := by
      intro x
      funext ⟨k,h⟩
      rcases k with i | i
      · rfl
      · fin_cases i <;> rfl
    right_inv := by
      intro y
      apply Prod.ext
      · funext ⟨k,h⟩
        rcases k with i | ⟨⟩ <;> rfl
      · funext ⟨i,h⟩
        fin_cases i <;> rfl }
  apply ofRaw_eq_iff.mpr (Raw.reindex_equivalent e ?_)
  intro x
  let labels (t : Fin 2) : H := (ends _ (x (![a,b] t))) ⟨t,rfl⟩
  change _ * (if labels 0 = labels 1 then (1 : K) else 0) =
    _ * (Raw.diagonal (Fin 2) K H).coeff labels
  congr 1
  rw [Raw.diagonal_coeff_at (K := K) (1 : Fin 2) labels]
  congr 1
  exact propext ⟨fun h i => by fin_cases i <;> first | exact h | rfl, fun h => h 0⟩

end SiteTensor.Relocation

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.BinPackingGames.Foundations.PCP.InitialGraph.vertexNonempty _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedAddMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.noncentralGrid_nonempty _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1 _root_.OAI.LinearAlgebra.SpectralBooks.UniformDecorations.instNonemptyTag
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_add _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_nsmul _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_single _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_unitChord _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.left_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.left_unit _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.right_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.right_unit _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_coeff_ne_zero_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_restricts_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Relocation.MovingTensor.ofPower_grouped _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Relocation.MovingTensor.ofRaw_grouped _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_embedOldProduct _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_intervalWire _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_eq _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.contractNew_coeff_sum _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutRank_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_le_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_one _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.pullbackSpectrum_apply _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.withTrivialHom_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical NNReal
open Real

namespace SiteTensor

variable {J : Type} {K : Type*} [Fintype J] [Nonempty J] [Field K]
variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop))

private theorem logprice_le_of_sum (X Y Z : Raw.{0} J K) (c : ℝ) (hc : 0 ≤ c)
    (hX : X.coeff ≠ 0) (hs : ofRaw X ≤ ofRaw Y + ofRaw Z) :
    rawLogPrice φ c X ≤ c + max (rawLogPrice φ c Y) (rawLogPrice φ c Z) := by
  let f (T : Raw.{0} J K) : ℝ := φ.val (ofRaw T)
  have hx : 0 < f X := by exact_mod_cast zero_lt_one.trans_le (one_le_raw_spectralValue φ X hX)
  have hnn := φ.property.2.2.2.2 _ _ hs
  rw [φ.property.2.2.1] at hnn
  have h : f X ≤ f Y + f Z := by exact_mod_cast hnn
  have branch {U : Raw.{0} J K} (hU : f X ≤ 2 * f U) : rawLogPrice φ c X ≤ c + rawLogPrice φ c U := by
    have hu : 0 < f U := by linarith
    have hl := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hx hU
    rw [Real.logb_mul (by norm_num) hu.ne', Real.logb_self_eq_one (by norm_num)] at hl
    change c * logb 2 (f X) ≤ c + c * logb 2 (f U)
    linarith [mul_le_mul_of_nonneg_left hl hc]
  rcases le_total (f Y) (f Z) with h' | h'
  · exact (branch (U := Z) (by linarith)).trans (by gcongr; exact le_max_right _ _)
  · exact (branch (U := Y) (by linarith)).trans (by gcongr; exact le_max_left _ _)

omit [Fintype J] [Nonempty J] in
private theorem wire_coeff_nonzero (M : Type) [Fintype M] [Nonempty M] (p q : J) :
    (Relocation.wire K M p q).coeff ≠ 0 := by
  unfold Relocation.wire
  apply (Raw.group_ne_zero_iff ..).mpr
  intro h
  have H := congrFun h (fun _ => Classical.arbitrary M)
  change (Raw.diagonal (Fin 2) K M).coeff (fun _ => Classical.arbitrary M) = 0 at H
  simp [Raw.diagonal_coeff_at (0 : Fin 2)] at H

theorem relocation_finite_price_bound (A B C : Raw.{0} J K)
    (hA : A.coeff ≠ 0) (hB : B.coeff ≠ 0) (hC : C.coeff ≠ 0)
    (H P M : Type) [Fintype H] [Fintype P] [Fintype M] [Nonempty H] [Nonempty P] [Nonempty M]
    (a b z : J) (u d c : ℝ) (hc : 0 ≤ c)
    (hd : rawWireDistance φ c a b = d) (hza : rawWireDistance φ c z a = u * d)
    (hzb : rawWireDistance φ c z b = (1 - u) * d)
    (h : ofRaw C * ofRaw (Relocation.wire K H a b) ≤
      (ofRaw B * ofRaw (Relocation.wire K P z b)) * ofRaw (Relocation.wire K H z a) +
      (ofRaw A * ofRaw (Relocation.wire K M z a)) * ofRaw (Relocation.wire K H z b)) :
    rawLogPrice φ c C ≤ c +
      max (rawLogPrice φ c B + ((1 - u) * d) * (logb 2 (Fintype.card P) - logb 2 (Fintype.card H)))
        (rawLogPrice φ c A + (u * d) * (logb 2 (Fintype.card M) - logb 2 (Fintype.card H))) := by
  have mul_ne (X Y : Raw.{0} J K) (hx : X.coeff ≠ 0) (hy : Y.coeff ≠ 0) : (X.mul Y).coeff ≠ 0 := by
    intro hzero
    have H := (ofRaw_eq_zero_iff (X.mul Y)).mpr hzero
    rw [ofRaw_mul] at H
    exact (mul_ne_zero ((ofRaw_eq_zero_iff X).not.mpr hx) ((ofRaw_eq_zero_iff Y).not.mpr hy)) H
  have hw (D : Type) [Fintype D] [Nonempty D] (p q : J) :
      rawLogPrice φ c (Relocation.wire K D p q) = rawWireDistance φ c p q * logb 2 (Fintype.card D) :=
    rawLogPrice_group_diagonal φ ![p,q] c
  have addwire (X : Raw.{0} J K) (hx : X.coeff ≠ 0) (D : Type) [Fintype D] [Nonempty D] (p q : J) :
      rawLogPrice φ c (X.mul (Relocation.wire K D p q)) =
        rawLogPrice φ c X + rawWireDistance φ c p q * logb 2 (Fintype.card D) := by
    rw [rawLogPrice_mul φ c _ _ hx (wire_coeff_nonzero D p q), hw]
  have hs := logprice_le_of_sum φ (C.mul (Relocation.wire K H a b))
    ((B.mul (Relocation.wire K P z b)).mul (Relocation.wire K H z a))
    ((A.mul (Relocation.wire K M z a)).mul (Relocation.wire K H z b)) c hc
    (mul_ne _ _ hC (wire_coeff_nonzero H a b)) h
  rw [addwire C hC, addwire _ (mul_ne _ _ hB (wire_coeff_nonzero P z b)),
    addwire _ (mul_ne _ _ hA (wire_coeff_nonzero M z a)), addwire B hB, addwire A hA,
    hd, hza, hzb] at hs
  rw [← sub_le_iff_le_add']
  apply le_trans (b := max _ _ - d * logb 2 (Fintype.card H))
  · linarith only [hs]
  rw [sub_eq_add_neg, ← max_add_add_right]
  apply max_le_max <;> apply le_of_eq <;> ring

namespace Relocation

open Exterior

theorem marked_finite_price_bound {I : Type} [Fintype I] {A : I → Type} [∀ i, Fintype (A i)]
    {Q b : ℕ} (hb : b + 2 ≤ Q) (T : (∀ i, A i) → Fin Q → K)
    (hT : (marked A (Fin Q) T).coeff ≠ 0) (σ : I → J) (a z e : J)
    (u d c : ℝ) (hc : 0 ≤ c) (hd : rawWireDistance φ c a e = d)
    (hza : rawWireDistance φ c z a = u * d) (hze : rawWireDistance φ c z e = (1 - u) * d) :
    rawLogPrice φ c ((marked A (Fin Q) T).group (placeMark σ z)) ≤ c +
      max (rawLogPrice φ c ((marked A (Fin Q) T).group (placeMark σ e)) +
            ((1 - u) * d) * (logb 2 (Q.choose (b+2)) - logb 2 (Q.choose (b+1))))
          (rawLogPrice φ c ((marked A (Fin Q) T).group (placeMark σ a)) +
            (u * d) * (logb 2 (Q.choose b) - logb 2 (Q.choose (b+1)))) := by
  have nz (k : ℕ) (hk : k ≤ Q) : Nonempty (Level Q k) :=
    Fintype.card_pos_iff.mp (by rw [card_level]; exact Nat.choose_pos hk)
  have := nz b (by omega)
  have := nz (b+1) (by omega)
  have := nz (b+2) hb
  have hsplit := grouped_split_le (b := b) T σ z a e
  have hprod := grouped_split_eq_mul T (Level Q (b+1)) σ z a e
  have hclass := hprod.symm.le.trans <| hsplit.trans (add_mono
    (ofRaw_le_iff.mpr (plus_restricts T (create K) (contract K) σ z a e))
    (ofRaw_le_iff.mpr (minus_restricts T (contract K) (create K) σ z a e)))
  have nth (p : J) := ((marked A (Fin Q) T).group_ne_zero_iff (placeMark σ p)).mpr hT
  simpa only [card_level] using relocation_finite_price_bound φ _ _ _ (nth a) (nth e) (nth z)
    (Level Q (b+1)) (Level Q (b+2)) (Level Q b) a e z u d c hc hd hza hze hclass

end Relocation
end SiteTensor

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedAddMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_add _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_nsmul _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_single _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_unitChord _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.left_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.left_unit _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.right_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.right_unit _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_coeff_ne_zero_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_restricts_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Relocation.MovingTensor.ofPower_grouped _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Relocation.MovingTensor.ofRaw_grouped _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_embedOldProduct _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_intervalWire _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.contractNew_coeff_sum _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutRank_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_le_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_one _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.pullbackSpectrum_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Topology Classical
open Real Filter

namespace SiteTensor

variable {I J : Type} [Fintype I] [Fintype J] [Nonempty J] [DecidableEq I] {K : Type*} [Field K]

theorem rawLogPrice_relocate
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop)) (c : ℝ) (hc : 0 ≤ c)
    (T : Raw.{0} I K) (x : I → J) (i : I) (a z b : J) (u : ℝ) (hu : u ∈ Set.Icc 0 1)
    (hza : rawWireDistance φ c z a = u * rawWireDistance φ c a b)
    (hzb : rawWireDistance φ c z b = (1 - u) * rawWireDistance φ c a b) :
    rawLogPrice φ c (T.group (Function.update x i z)) ≤
      (1 - u) * rawLogPrice φ c (T.group (Function.update x i a)) +
      u * rawLogPrice φ c (T.group (Function.update x i b)) := by
  let w (p : J) := rawLogPrice φ c (T.group (Function.update x i p))
  let d := rawWireDistance φ c a b
  let q := Fintype.card (T.Leg i)
  change w z ≤ (1 - u) * w a + u * w b
  by_cases hT : T.coeff = 0
  · have hw (p : J) : w p = 0 := rawLogPrice_zero φ c _ (funext fun _ => congrFun hT _)
    simp [hw]
  have hm (p r : J) : w p ≤ w r + rawWireDistance φ c p r * logb 2 q := by
    have h := rawLogPrice_move_le φ c hc T hT (Function.update x i r) (Function.update x i p) i
      (fun j hj => by simp [Function.update_of_ne hj])
    simpa only [Function.update_self, rawWireDistance_symm φ c r p] using h
  have ha := hm z a
  have hb := hm z b
  rw [hza] at ha
  rw [hzb] at hb
  change w z ≤ w a + (u * d) * logb 2 q at ha
  change w z ≤ w b + ((1 - u) * d) * logb 2 q at hb
  have hdeg (hdl : d * logb 2 q = 0) : w z ≤ (1 - u) * w a + u * w b := by
    rw [mul_assoc, hdl, mul_zero, add_zero] at ha hb
    linarith only [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hu.2),
      mul_le_mul_of_nonneg_left hb hu.1]
  by_cases hd : 0 < d
  · by_cases hq : 2 ≤ q
    · apply relocation_le_of_two_bounds (d := d) (q := q) (c := c) hd hq
      · have hab := hm a b
        have hba := hm b a
        rw [rawWireDistance_symm φ c b a] at hba
        exact abs_le.mpr ⟨by dsimp [d] <;> linarith, by dsimp [d] <;> linarith⟩
      · intro s hs
        obtain ⟨l, hl, hp, hm⟩ := relocation_level_limits hq hs
        refine ⟨_, _, hp, hm, ?_⟩
        filter_upwards [hl] with n hn
        obtain ⟨S, hS, hw⟩ := Relocation.exists_finPower_update φ c T hT i x n
        have h := Relocation.marked_finite_price_bound φ hn S hS (x ∘ Subtype.val) a z b u d c
          hc rfl hza hzb
        dsimp only [w]
        rw [← hw z, ← hw b, ← hw a]
        exact h
    · have he : q = 0 ∨ q = 1 := by omega
      rcases he with hz | ho <;> apply hdeg <;> simp [*]
  · exact hdeg (by have hz : d = 0 := le_antisymm (le_of_not_gt hd) (rawLogPrice_nonneg φ hc _); rw [hz, zero_mul])

end SiteTensor

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedAddMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical
section

theorem CubeTable.IsCoupling.cost_sub_const {r : ℕ} {π : CubeTable r} {t : Fin r → ℝ}
    (h : CubeTable.IsCoupling π t) (N : CubeTable r) (C : ℝ) :
    CubeTable.cost π (fun e => N e - C) = CubeTable.cost π N - C := by
  simp only [CubeTable.cost, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h.total, one_mul]

namespace SiteTensor.Relocation
variable {r : ℕ} {q : Fin r → ℕ} {J : Type} {K : Type*}

theorem MovingTensor.placement_update (s : MovingTensor J K q) (p : Fin r → J) (i : Fin r) (v : J) :
    s.placement (Function.update p i v) = Function.update (s.placement p) (s.mark i) v := by
  funext k
  by_cases hk : k = s.mark i
  · subst k
    simp
  · rw [Function.update_of_ne hk]
    exact congrFun (s.background_update_same i p v) ⟨k,hk⟩

variable [Fintype J] [Nonempty J] [Field K]

theorem MovingTensor.rawLogPrice_independent (s : MovingTensor J K q)
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop))
    (c : ℝ) (hc : 0 ≤ c) (a b z : Fin r → J) (t : Fin r → ℝ)
    (ht : ∀ i, t i ∈ Set.Icc 0 1)
    (hza : ∀ i, rawWireDistance φ c (z i) (a i) = t i * rawWireDistance φ c (a i) (b i))
    (hzb : ∀ i, rawWireDistance φ c (z i) (b i) = (1-t i) * rawWireDistance φ c (a i) (b i)) :
    rawLogPrice φ c (s.grouped z) ≤ CubeTable.cost (CubeTable.independent t)
      (fun e => rawLogPrice φ c (s.grouped (fun i => if e i then b i else a i))) := by
  apply independent_relocation_cube (fun p => rawLogPrice φ c (s.grouped p)) a b z t ht
  intro i p
  simpa only [MovingTensor.grouped, s.placement_update] using
    rawLogPrice_relocate φ c hc s.T (s.placement p) (s.mark i) (a i) (z i) (b i)
      (t i) (ht i) (hza i) (hzb i)

theorem movingNodePrice_independent (x : MovingNode J K q)
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop))
    (c : ℝ) (hc : 0 ≤ c) (a b z : Fin r → J) (t : Fin r → ℝ)
    (ht : ∀ i, t i ∈ Set.Icc 0 1)
    (hza : ∀ i, rawWireDistance φ c (z i) (a i) = t i * rawWireDistance φ c (a i) (b i))
    (hzb : ∀ i, rawWireDistance φ c (z i) (b i) = (1-t i) * rawWireDistance φ c (a i) (b i)) :
    movingNodePrice φ c x z ≤ CubeTable.cost (CubeTable.independent t)
      (fun e => movingNodePrice φ c x (cornerAt a b e)) := by
  unfold movingNodePrice
  rw [(CubeTable.independent_isCoupling ht).cost_sub_const]
  exact sub_le_sub_right (x.1.val.rawLogPrice_independent φ c hc a b z t ht hza hzb) _

end SiteTensor.Relocation
end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.BinPackingGames.Foundations.PCP.InitialGraph.vertexNonempty _root_.OAI.LinearAlgebra.SpectralBooks.noncentralGrid_nonempty _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1 _root_.OAI.LinearAlgebra.SpectralBooks.UniformDecorations.instNonemptyTag
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter Real
open scoped Topology

theorem relocation_width_limit {d B w : ℝ}
    (h : ∀ a : ℕ, d ≤ B + w / (2 : ℝ) ^ a) : d ≤ B := by
  have hw : Tendsto (fun a : ℕ ↦ w / (2 : ℝ) ^ a) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  exact ge_of_tendsto' (by simpa using hw.const_add B) h

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter

namespace ManyRelocation

variable {ι T : Type*} (child : T → ι → Bool → T)

theorem eventually_atEveryNode {I : Type*} {l : Filter I} (ok : I → T → ι → Prop)
    (inv : T → Prop) (pres : ∀ N i b, inv N → inv (child N i b))
    (h : ∀ N i, inv N → ∀ᶠ n in l, ok n N i) (sites : List ι) (N : T) (hN : inv N) :
    ∀ᶠ n in l, AtEveryNode child (ok n) sites N := by
  induction sites generalizing N with
  | nil => exact .of_forall fun _ => trivial
  | cons i rest ih =>
    filter_upwards [h N i hN, ih (child N i false) (pres N i false hN),
        ih (child N i true) (pres N i true hN)] with n hroot hleft hright
    exact ⟨hroot, fun b => by cases b <;> assumption⟩

theorem width_at_leaf [DecidableEq ι] (width : T → ι → ℝ)
    (hsplit : ∀ N i b, width (child N i b) i ≤ width N i / 2)
    (hother : ∀ N i j b, j ≠ i → width (child N i b) j ≤ width N j)
    {sites : List ι} {N M : T} (h : Reaches child sites N M) (j : ι) :
    width M j ≤ width N j / 2 ^ sites.count j := by
  induction sites generalizing N with
  | nil => cases h; simp
  | cons i rest ih =>
    obtain ⟨b, h⟩ := h
    refine (ih h).trans ?_
    by_cases hij : j = i
    · subst j
      simp only [List.count_cons_self, pow_succ]
      rw [mul_comm ((2 : ℝ) ^ _), ← div_div]
      exact div_le_div_of_nonneg_right (hsplit N i b) (by positivity)
    · simp only [List.count_cons_of_ne (Ne.symm hij)]
      exact div_le_div_of_nonneg_right (hother N i j b hij) (by positivity)

theorem le_of_reaches [Preorder T] (parent : ∀ N i b, child N i b ≤ N)
    {sites : List ι} {N M : T} (h : Reaches child sites N M) : M ≤ N := by
  induction sites generalizing N with
  | nil => cases h; rfl
  | cons i rest ih =>
    obtain ⟨b, hb⟩ := h
    exact (ih hb).trans (parent N i b)

theorem selectedLeaf {X : Type*} (inside : X → ℝ) (bounded : X → T → ℝ → Prop)
    (ok : T → ι → Prop) {ε : ℝ} (hε : 0 ≤ ε)
    (step : ∀ x N i σ, ok N i → 0 ≤ σ → bounded x N σ →
      ∃ y b, inside x ≤ inside y + ε ∧ bounded y (child N i b) (σ + ε))
    (sites : List ι) (N : T) (x : X) {σ : ℝ} (hσ : 0 ≤ σ) (hx : bounded x N σ)
    (hcheck : AtEveryNode child ok sites N) :
    ∃ y M, Reaches child sites N M ∧ inside x ≤ inside y + sites.length * ε ∧
      bounded y M (σ + sites.length * ε) := by
  induction sites generalizing N x σ with
  | nil => exact ⟨x, N, rfl, by simp, by simpa using hx⟩
  | cons i rest ih =>
    obtain ⟨y, b, hxy, hy⟩ := step x N i σ hcheck.1 hσ hx
    obtain ⟨z, M, hpath, hyz, hz⟩ := ih (child N i b) y (add_nonneg hσ hε) hy (hcheck.2 b)
    refine ⟨z, M, ⟨b, hpath⟩, ?_, ?_⟩
    · simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      linarith
    · convert hz using 1
      all_goals try with_reducible_and_instances rfl
      simp [add_mul]
      ring

end ManyRelocation

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.BinPackingGames.Foundations.PCP.InitialGraph.vertexNonempty _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.FinitePolyhedron.Voltage.deckAction _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.noncentralGrid_nonempty _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1 _root_.OAI.LinearAlgebra.SpectralBooks.UniformDecorations.instNonemptyTag
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter
open scoped Topology
namespace CubeTable

variable {r : ℕ}

theorem admissibleGaps_of_transport {g : Fin r → ℝ} {N : CubeTable r}
    (h : ∀ i x, |gap N i x| ≤ g i) : AdmissibleGaps g N :=
  fun i => ⟨lower_ge_of_forall _ _ (fun x => (abs_le.mp (h i x)).1),
    upper_le_of_forall _ _ (fun x => (abs_le.mp (h i x)).2)⟩

theorem AdmissibleGaps.child {g : Fin r → ℝ} {N : CubeTable r} (h : AdmissibleGaps g N)
    (i : Fin r) (b : Bool) : AdmissibleGaps g (child N i b) :=
  fun j => ⟨(h j).1.trans (lower_le_child N i j b), (upper_child_le N i j b).trans (h j).2⟩

theorem AdmissibleGaps.abs_midpoint_le {g : Fin r → ℝ} {N : CubeTable r}
    (h : AdmissibleGaps g N) (i : Fin r) : |midpoint N i| ≤ g i :=
  abs_le.mpr ⟨(h i).1.trans (midpoint_mem N i).1, (midpoint_mem N i).2.trans (h i).2⟩

theorem root_le_of_selected_splits {X : ℕ → Type*} (endpoint : ∀ n, X n → CubeTable r)
    (inside : ∀ n, X n → ℝ) (root : ∀ n, X n) (M : CubeTable r) (g : Fin r → ℝ)
    {d B K : ℝ} (hM : AdmissibleGaps g M)
    (hroot : ∀ᶠ n : ℕ in atTop, d ≤ inside n (root n) ∧ endpoint n (root n) ≤ M)
    (step : ∀ ε > 0, ∀ N i, |midpoint N i| ≤ g i →
      ∀ᶠ n : ℕ in atTop, SelectedSplit (endpoint n) (inside n) ε N i)
    (leaf : ∀ᶠ n : ℕ in atTop, ∀ (y : X n) (N : CubeTable r) (σ ω : ℝ),
      N ≤ M → 0 ≤ ω → (∀ i, width N i ≤ ω) → EndpointBound (endpoint n y) N σ →
        inside n y ≤ B + K * ω + σ) : d ≤ B := by
  let W := ∑ i : Fin r, |width M i|
  have hW : 0 ≤ W := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hw (i : Fin r) : width M i ≤ W :=
    (le_abs_self _).trans (Finset.single_le_sum (fun j _ => abs_nonneg (width M j)) (Finset.mem_univ i))
  apply relocation_width_limit (w := K * W)
  intro a
  let sites := ManyRelocation.rounds r a
  have he (ε : ℝ) (hε : 0 < ε) :
      d ≤ (B + K * W / 2 ^ a) + (2 * sites.length) * ε := by
    have hcheck := ManyRelocation.eventually_atEveryNode child
      (fun n => SelectedSplit (endpoint n) (inside n) ε) (AdmissibleGaps g)
      (fun _ i b h => h.child i b) (fun N i h => step ε hε N i (h.abs_midpoint_le i)) sites M hM
    obtain ⟨n, ⟨⟨hd, hR⟩, htree⟩, hleaf⟩ := ((hroot.and hcheck).and leaf).exists
    have hentry : EndpointBound (endpoint n (root n)) M 0 := fun x => by simpa using hR x
    obtain ⟨y, N, path, interior, bound⟩ := ManyRelocation.selectedLeaf child (inside n)
      (fun x => EndpointBound (endpoint n x)) _ hε.le
      (fun x N i σ ok hs hx => ok x σ hs hx) sites M (root n) le_rfl hentry htree
    have hNM := ManyRelocation.le_of_reaches child child_le path
    have hsmall (i : Fin r) : width N i ≤ W / 2 ^ a := by
      have h := ManyRelocation.width_at_leaf child width width_child
        (fun N j k b _ => width_child_le N j k b) path i
      simp only [sites, ManyRelocation.count_rounds] at h
      exact h.trans (div_le_div_of_nonneg_right (hw i) (by positivity))
    have hprice := hleaf y N _ (W / 2 ^ a) hNM (by positivity) hsmall bound
    simp only [zero_add] at interior bound hprice
    rw [← mul_div_assoc] at hprice
    linarith
  have hzero : Tendsto (fun k : ℕ => (1 : ℝ) / (k + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim := (hzero.const_mul (2 * (sites.length : ℝ))).const_add (B + K * W / 2 ^ a)
  apply ge_of_tendsto' (by simpa using hlim)
  exact fun k => he _ (by positivity)

theorem IsCoupling.cost_le_of_endpointBound {π N M : CubeTable r} {t : Fin r → ℝ} {σ : ℝ}
    (hπ : IsCoupling π t) (h : EndpointBound N M σ) : cost π N ≤ cost π M + σ := by
  calc
    _ ≤ ∑ x, π x * (M x + σ) :=
      Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (hπ.nonneg x)
    _ = _ := by simp [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hπ.total, cost]

theorem manySiteCoupledRelocation {X : ℕ → Type*} (endpoint : ∀ n, X n → CubeTable r)
    (inside : ∀ n, X n → ℝ) (root : ∀ n, X n) (M : CubeTable r) (g : Fin r → ℝ)
    {d : ℝ} (hM : AdmissibleGaps g M) {t : Fin r → ℝ} (ht : ∀ i, t i ∈ Set.Icc 0 1)
    (hroot : ∀ᶠ n : ℕ in atTop, d ≤ inside n (root n) ∧ endpoint n (root n) ≤ M)
    (step : ∀ ε > 0, ∀ N i, |midpoint N i| ≤ g i →
      ∀ᶠ n : ℕ in atTop, SelectedSplit (endpoint n) (inside n) ε N i)
    (hind : ∀ᶠ n : ℕ in atTop, ∀ y, inside n y ≤ cost (independent t) (endpoint n y))
    (π : CubeTable r) (hπ : IsCoupling π t) : d ≤ cost π M := by
  apply root_le_of_selected_splits endpoint inside root M g (K := 2 * r) hM hroot step
  filter_upwards [hind] with n hn
  intro y N σ ω hN hω hw hB
  have hprod := independent_isCoupling ht
  linarith [hn y, hprod.cost_le_of_endpointBound hB,
    cost_le_cost_of_width hprod hπ N hω hw, cost_mono hπ hN]

theorem synchronized_isCoupling {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    IsCoupling (synchronized r t) (fun _ => t) := by
  constructor
  · intro x
    unfold synchronized
    split_ifs <;> linarith [ht.1, ht.2]
  · simp [synchronized, Finset.sum_add_distrib]
  · intro i
    have hm (x : Fin r → Bool) : (if x i then synchronized r t x else 0) =
        if (fun _ => true) = x then t else 0 := by
      by_cases h0 : (fun _ => false) = x
      · subst x
        have hne : (fun _ : Fin r => true) ≠ (fun _ => false) :=
          fun h => Bool.noConfusion (congrFun h i)
        simp [hne]
      by_cases h1 : (fun _ => true) = x
      · subst x
        simp [synchronized, h0]
      simp [synchronized, h0, h1]
    simp [hm]

theorem cost_synchronized (t : ℝ) (M : CubeTable r) :
    cost (synchronized r t) M = (1-t) * M (fun _ => false) + t * M (fun _ => true) := by
  simp [cost, synchronized, add_mul, Finset.sum_add_distrib, ite_mul]

theorem synchronized_of_forall_couplings {d t : ℝ} {M : CubeTable r}
    (ht : t ∈ Set.Icc 0 1)
    (h : ∀ π : CubeTable r, IsCoupling π (fun _ => t) → d ≤ cost π M) :
    d ≤ (1-t) * M (fun _ => false) + t * M (fun _ => true) := by
  simpa only [cost_synchronized] using h _ (synchronized_isCoupling ht)

end CubeTable

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical BigOperators

namespace SiteTensor.Relocation

variable {I J Q H M : Type} {K : Type*} {A : I → Type}
variable [Fintype I] [Fintype J] [∀ i, Fintype (A i)]
variable [Fintype Q] [Fintype H] [Fintype M] [CommSemiring K]

private theorem copy_entry (f : H → K) (z : H) (w : K) :
    w * f z = ∑ m, (w * if m = z then 1 else 0) * f m := by
  simp [mul_ite, ite_mul]

theorem split_restricts_at_column (T : (∀ i, A i) → Q → K)
    (S : (∀ i, A i) → Q → H → H → K) (f : Q → Q → H → H → K)
    (hS : ∀ x i α β, S x i α β = ∑ j, T x j * f i j α β)
    (σ : I → J) (a b : J) :
    ((split A Q H S).group (placeSplit σ a a b)).Restricts
      (((marked A Q T).group (placeMark σ a)).mul (wire K H b a)) := by
  refine restricts_contraction T σ b a _ (fun i x => x ⟨.inl i, rfl⟩)
    (fun x m => if m = x ⟨.inr 2,rfl⟩ then 1 else 0)
    (fun x j m => f (x ⟨.inr 0,rfl⟩) j (x ⟨.inr 1,rfl⟩) m) ?_
  intro x
  refine (hS _ _ _ _).trans ?_
  apply Finset.sum_congr rfl
  intro j _
  exact copy_entry (K := K) (H := H) (fun m => f (x a ⟨.inr 0,rfl⟩) j (x a ⟨.inr 1,rfl⟩) m) _ _

theorem split_restricts_at_row (T : (∀ i, A i) → Q → K)
    (S : (∀ i, A i) → Q → H → H → K) (f : Q → Q → H → H → K)
    (hS : ∀ x i α β, S x i α β = ∑ j, T x j * f i j α β)
    (σ : I → J) (a b : J) :
    ((split A Q H S).group (placeSplit σ b a b)).Restricts
      (((marked A Q T).group (placeMark σ b)).mul (wire K H a b)) := by
  refine restricts_contraction T σ a b _ (fun i x => x ⟨.inl i, rfl⟩)
    (fun x m => if m = x ⟨.inr 1,rfl⟩ then 1 else 0)
    (fun x j m => f (x ⟨.inr 0,rfl⟩) j m (x ⟨.inr 2,rfl⟩)) ?_
  intro x
  refine (hS _ _ _ _).trans ?_
  apply Finset.sum_congr rfl
  intro j _
  exact copy_entry (K := K) (H := H) (fun m => f (x b ⟨.inr 0,rfl⟩) j m (x b ⟨.inr 2,rfl⟩)) _ _

omit [Fintype I] [∀ i, Fintype (A i)] [Fintype H] in
theorem plusCoeff_eq (T : (∀ i, A i) → Q → K) (L : Q → M → H → K) (D : Q → H → M → K)
    (x : ∀ i, A i) (i : Q) (α β : H) :
    plusCoeff T L D x i α β = ∑ j, T x j * ∑ m, L i m α * D j β m := by
  simp only [plusCoeff, Finset.mul_sum, mul_assoc]

omit [Fintype I] [∀ i, Fintype (A i)] [Fintype H] in
theorem minusCoeff_eq (T : (∀ i, A i) → Q → K) (D : Q → M → H → K) (L : Q → H → M → K)
    (x : ∀ i, A i) (i : Q) (α β : H) :
    minusCoeff T D L x i α β = ∑ j, T x j * ∑ m, D j m α * L i β m := by
  simp only [minusCoeff, Finset.mul_sum, mul_assoc]

end SiteTensor.Relocation

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.BinPackingGames.Foundations.PCP.InitialGraph.vertexNonempty _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedAddMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.noncentralGrid_nonempty _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1 _root_.OAI.LinearAlgebra.SpectralBooks.UniformDecorations.instNonemptyTag
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace SiteTensor

variable {J : Type} {K : Type*} [Fintype J] [Nonempty J] [Field K]
variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop)) {c : ℝ}

theorem rawLogPrice_mul_le (hc : 0 ≤ c) (X Y : Raw.{0} J K) :
    rawLogPrice φ c (X.mul Y) ≤ rawLogPrice φ c X + rawLogPrice φ c Y := by
  by_cases hx : X.coeff = 0
  · have h : (X.mul Y).coeff = 0 := funext fun x => by
      change X.coeff _ * Y.coeff _ = 0
      rw [hx]; exact zero_mul _
    rw [rawLogPrice_zero φ c _ h, rawLogPrice_zero φ c _ hx, zero_add]
    exact rawLogPrice_nonneg φ hc _
  by_cases hy : Y.coeff = 0
  · have h : (X.mul Y).coeff = 0 := funext fun x => by
      change X.coeff _ * Y.coeff _ = 0
      rw [hy]; exact mul_zero _
    rw [rawLogPrice_zero φ c _ h, rawLogPrice_zero φ c _ hy, add_zero]
    exact rawLogPrice_nonneg φ hc _
  exact (rawLogPrice_mul φ c X Y hx hy).le

namespace Relocation

variable {I Q H M : Type} {A : I → Type}
variable [Fintype I] [∀ i, Fintype (A i)] [Fintype Q] [Fintype H] [Fintype M]
variable [Nonempty H] [Nonempty M]

private theorem price_le_add_wire {D : Type} [Fintype D] [Nonempty D] (hc : 0 ≤ c)
    {X Y : Raw.{0} J K} (p q : J) (h : X.Restricts (Y.mul (wire K D p q))) :
    rawLogPrice φ c X ≤ rawLogPrice φ c Y +
      rawWireDistance φ c p q * Real.logb 2 (Fintype.card D) := by
  have hw : rawLogPrice φ c (wire K D p q) =
      rawWireDistance φ c p q * Real.logb 2 (Fintype.card D) :=
    rawLogPrice_group_diagonal φ ![p,q] c
  exact (rawLogPrice_mono φ hc h).trans ((rawLogPrice_mul_le φ hc Y _).trans_eq (by rw [hw]))

theorem collocated_prices (hc : 0 ≤ c)
    (T : (∀ i, A i) → Q → K) (S : (∀ i, A i) → Q → H → H → K) (f : Q → Q → H → H → K)
    (hS : ∀ x i α β, S x i α β = ∑ j, T x j * f i j α β) (σ : I → J) (a b : J) :
    let child (p : J) := rawLogPrice φ c ((split A Q H S).group (placeSplit σ p a b))
    let parent (p : J) := rawLogPrice φ c ((marked A Q T).group (placeMark σ p))
    let t := rawWireDistance φ c a b
    child a ≤ parent a + t * Real.logb 2 (Fintype.card H) ∧
    child b ≤ parent b + t * Real.logb 2 (Fintype.card H) := by
  refine ⟨?_, price_le_add_wire φ hc a b (split_restricts_at_row T S f hS σ a b)⟩
  have h := price_le_add_wire φ hc b a (split_restricts_at_column T S f hS σ a b)
  rwa [rawWireDistance_symm φ c b a] at h

theorem plus_endpoint_prices (hc : 0 ≤ c) (T : (∀ i, A i) → Q → K)
    (L : Q → M → H → K) (D : Q → H → M → K) (σ : I → J) (a b : J) :
    let child (p : J) := rawLogPrice φ c ((split A Q H (plusCoeff T L D)).group (placeSplit σ p a b))
    let parent (p : J) := rawLogPrice φ c ((marked A Q T).group (placeMark σ p))
    let t := rawWireDistance φ c a b
    child a ≤ parent a + t * Real.logb 2 (Fintype.card H) ∧
    child b ≤ parent b + t * Real.logb 2 (Fintype.card H) ∧
    child a ≤ parent b + t * Real.logb 2 (Fintype.card M) := by
  have h := collocated_prices φ hc T _ _ (plusCoeff_eq T L D) σ a b
  exact ⟨h.1, h.2, price_le_add_wire φ hc a b (plus_restricts_opposite T L D σ a b)⟩

theorem minus_endpoint_prices (hc : 0 ≤ c) (T : (∀ i, A i) → Q → K)
    (D : Q → M → H → K) (L : Q → H → M → K) (σ : I → J) (a b : J) :
    let child (p : J) := rawLogPrice φ c ((split A Q H (minusCoeff T D L)).group (placeSplit σ p a b))
    let parent (p : J) := rawLogPrice φ c ((marked A Q T).group (placeMark σ p))
    let t := rawWireDistance φ c a b
    child a ≤ parent a + t * Real.logb 2 (Fintype.card H) ∧
    child b ≤ parent b + t * Real.logb 2 (Fintype.card H) ∧
    child b ≤ parent a + t * Real.logb 2 (Fintype.card M) := by
  have h := collocated_prices φ hc T _ _ (minusCoeff_eq T D L) σ a b
  refine ⟨h.1, h.2, ?_⟩
  have h' := price_le_add_wire φ hc b a (minus_restricts_opposite T D L σ b a)
  rwa [rawWireDistance_symm φ c b a] at h'

end Relocation
end SiteTensor

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedAddMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_add _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_nsmul _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_single _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_unitChord _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.left_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.left_unit _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.right_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.right_unit _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_coeff_ne_zero_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_restricts_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Relocation.MovingTensor.ofPower_grouped _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Relocation.MovingTensor.ofRaw_grouped _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_embedOldProduct _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_intervalWire _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.contractNew_coeff_sum _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutRank_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_le_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_one _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.pullbackSpectrum_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical
namespace SiteTensor.Relocation

open Exterior

variable {I J : Type} {K : Type*} {A : I → Type} [Fintype I] [Fintype J]
  [Nonempty J] [∀ i, Fintype (A i)] [Field K] {Q b : ℕ}

theorem select_split (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop))
    {scale : ℝ} (hscale : 0 ≤ scale) (T : (∀ i, A i) → Fin Q → K)
    (hT : (marked A (Fin Q) T).coeff ≠ 0) [Nonempty (Level Q (b + 1))]
    (σ : I → J) (c a d : J) :
    let parent := (marked A (Fin Q) T).group (placeMark σ c)
    let W := wire K (Level Q (b + 1)) a d
    let upper := split A (Fin Q) (Level Q (b + 1)) (plusCoeff T (create K) (contract K))
    let lower := split A (Fin Q) (Level Q (b + 1)) (minusCoeff T (contract K) (create K))
    (upper.coeff ≠ 0 ∧ rawLogPrice φ scale parent + rawLogPrice φ scale W ≤
      rawLogPrice φ scale (upper.group (placeSplit σ c a d)) + scale) ∨
    (lower.coeff ≠ 0 ∧ rawLogPrice φ scale parent + rawLogPrice φ scale W ≤
      rawLogPrice φ scale (lower.group (placeSplit σ c a d)) + scale) := by
  let H := Level Q (b + 1)
  let f := placeSplit σ c a d
  let V (v : (∀ i, A i) → Fin Q → H → H → K) := (split A (Fin Q) H v).group f
  let P := V (fun x i α β => T x i * if α = β then 1 else 0)
  let U := (marked A (Fin Q) T).group (placeMark σ c)
  let W := wire K H a d
  have hw : W.coeff ≠ 0 := by
    apply (Raw.group_ne_zero_iff ..).mpr
    intro h
    have hz := congrFun h (fun _ => Classical.arbitrary H)
    change (Raw.diagonal (Fin 2) K H).coeff (fun _ => Classical.arbitrary H) = 0 at hz
    simp [Raw.diagonal_coeff_at (0 : Fin 2)] at hz
  have hu : U.coeff ≠ 0 := (Raw.group_ne_zero_iff ..).mpr hT
  have hp : ofRaw P = ofRaw U * ofRaw W := grouped_split_eq_mul T H σ c a d
  have hpn : P.coeff ≠ 0 := by
    apply (ofRaw_eq_zero_iff P).not.mp
    rw [hp]
    exact mul_ne_zero ((ofRaw_eq_zero_iff U).not.mpr hu) ((ofRaw_eq_zero_iff W).not.mpr hw)
  have hpprice : rawLogPrice φ scale P = rawLogPrice φ scale U + rawLogPrice φ scale W := by
    rw [← rawLogPrice_mul φ scale U W hu hw]
    simp only [rawLogPrice, ofRaw_mul, hp]
  let s : (∀ j, P.Leg j) → K := (V (plusCoeff T (create K) (contract K))).coeff
  let t : (∀ j, P.Leg j) → K := (V (minusCoeff T (contract K) (create K))).coeff
  have he : P.coeff = s + t := funext fun _ => (plus_add_minus_eq T _ _ _ _).symm
  have hval : rawLogPrice φ scale ⟨P.Leg, P.finiteLeg, s + t⟩ = rawLogPrice φ scale P := by
    rw [← he]
  rcases rawLogPrice_add_select φ scale hscale s t (he ▸ hpn) with ⟨hs, hb⟩ | ⟨ht, hb⟩
  · rw [hval, hpprice] at hb
    exact Or.inl ⟨(Raw.group_ne_zero_iff ..).mp hs, hb⟩
  · rw [hval, hpprice] at hb
    exact Or.inr ⟨(Raw.group_ne_zero_iff ..).mp ht, hb⟩

end SiteTensor.Relocation

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.BinPackingGames.Foundations.PCP.InitialGraph.vertexNonempty _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedAddMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.noncentralGrid_nonempty _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1 _root_.OAI.LinearAlgebra.SpectralBooks.UniformDecorations.instNonemptyTag
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

open scoped Classical
open Function Real

namespace SiteTensor.Relocation

open Exterior

variable {r : ℕ} {J : Type} {K : Type*} [Fintype J] [Nonempty J] [Field K]
variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop))

private theorem value_marked {q : Fin r → ℕ} (scale : ℝ) (s : MovingTensor J K q)
    (i : Fin r) (p : Fin r → J) :
    value φ scale s p = rawLogPrice φ scale ((marked (s.backgroundLeg i) _ (s.markedCoeff i)).group
      (placeMark (s.background i p) (p i))) := by
  simp only [value, rawLogPrice, s.ofRaw_grouped_eq_marked i p]

theorem moving_selectedSplit {scale : ℝ} (hs : 0 ≤ scale) {n : ℕ} (hn : 0 < n)
    (a b z : Fin r → J) (N : CubeTable r) (i : Fin r)
    (hmid : |CubeTable.midpoint N i| ≤ n * rawWireDistance φ scale (a i) (b i))
    {ε : ℝ} (hε : scale ≤ ε) :
    CubeTable.SelectedSplit
      (fun (x : MovingNode J K (fun _ : Fin r ↦ 2 ^ n)) k ↦
        movingNodePrice φ scale x (cornerAt a b k))
      (fun x ↦ movingNodePrice φ scale x z) ε N i := by
  let d := rawWireDistance φ scale (a i) (b i)
  have hd : 0 ≤ d := rawLogPrice_nonneg φ hs _
  obtain ⟨l, hl, hhi, hlo⟩ := relocation_level_bounds_for_threshold hn hd hmid
  let Q := 2 ^ n
  let L (j : ℕ) := Level Q j
  let hlev (j : ℕ) (hj : j ≤ Q) : Nonempty (Level Q j) := by
    apply Fintype.card_pos_iff.mp
    rw [card_level]
    exact Nat.choose_pos hj
  have hQ : l + 2 ≤ Q := hl
  let : Nonempty (Level Q l) := hlev l (by omega)
  let : Nonempty (Level Q (l+1)) := hlev _ (by omega)
  let : Nonempty (Level Q (l+2)) := hlev _ hQ
  let cost (j : ℕ) := d * logb 2 (Fintype.card (L j))
  have hposcost : cost (l+2) - cost (l+1) ≤ CubeTable.midpoint N i := by
    simpa only [cost, L, card_level, Q, ← mul_sub] using hhi
  have hnegcost : cost l - cost (l+1) ≤ -CubeTable.midpoint N i := by
    simpa only [cost, L, card_level, Q, ← mul_sub] using hlo
  intro x σ _ hbound
  let s := x.1.val
  let T := s.markedCoeff i
  let upper := s.child i (L (l+1)) (a i) (b i)
    (plusCoeff T (create (b := l+1) K) (contract K))
  let lower := s.child i (L (l+1)) (a i) (b i)
    (minusCoeff T (contract (b := l) K) (create K))
  let childState (v : Bool) := if v then lower else upper
  let site (v : Bool) := if v then b i else a i
  have parent (p : Fin r → J) (t : J) :
      value φ scale s (update p i t) = rawLogPrice φ scale
        ((marked (s.backgroundLeg i) _ T).group (placeMark (s.background i p) t)) := by
    rw [value_marked φ scale s i, s.background_update_same, update_self]
  have upperBounds (p : Fin r → J) :
      value φ scale upper (update p i (a i)) ≤ value φ scale s (update p i (a i)) + cost (l+1) ∧
      value φ scale upper (update p i (b i)) ≤ value φ scale s (update p i (b i)) + cost (l+1) ∧
      value φ scale upper (update p i (a i)) ≤ value φ scale s (update p i (b i)) + cost (l+2) := by
    simp only [parent, upper, value, s.grouped_child, update_self, s.background_update_same]
    exact plus_endpoint_prices φ hs T (create (b := l+1) K) (contract K)
      (s.background i p) (a i) (b i)
  have lowerBounds (p : Fin r → J) :
      value φ scale lower (update p i (a i)) ≤ value φ scale s (update p i (a i)) + cost (l+1) ∧
      value φ scale lower (update p i (b i)) ≤ value φ scale s (update p i (b i)) + cost (l+1) ∧
      value φ scale lower (update p i (b i)) ≤ value φ scale s (update p i (a i)) + cost l := by
    simp only [parent, lower, value, s.grouped_child, update_self, s.background_update_same]
    exact minus_endpoint_prices φ hs T (contract (b := l) K) (create K)
      (s.background i p) (a i) (b i)
  have endpoints (v : Bool) (p : Fin r → J) (k : Bool) :
      value φ scale (childState v) (update p i (site k)) ≤ value φ scale s (update p i (site k)) + cost (l+1) := by
    cases v <;> cases k
    · exact (upperBounds p).1
    · exact (upperBounds p).2.1
    · exact (lowerBounds p).1
    · exact (lowerBounds p).2.1
  have opposite (v : Bool) (p : Fin r → J) :
      value φ scale (childState v) (update p i (site v)) ≤
        value φ scale s (update p i (site (!v))) + cost (l+1) +
          (if v then -CubeTable.midpoint N i else CubeTable.midpoint N i) := by
    cases v
    · change value φ scale upper (update p i (a i)) ≤
        value φ scale s (update p i (b i)) + cost (l+1) + CubeTable.midpoint N i
      linarith only [(upperBounds p).2.2, hposcost]
    · change value φ scale lower (update p i (b i)) ≤
        value φ scale s (update p i (a i)) + cost (l+1) + -CubeTable.midpoint N i
      linarith only [(lowerBounds p).2.2, hnegcost]
  have hsel := select_split (b := l) φ hs T (s.marked_ne_zero i x.1.property) (s.background i z)
    (z i) (a i) (b i)
  have hw : rawLogPrice φ scale (wire K (Level (2^n) (l+1)) (a i) (b i)) = cost (l+1) :=
    rawLogPrice_group_diagonal φ ![a i,b i] scale
  have winner : ∃ v : Bool, (childState v).T.coeff ≠ 0 ∧
      value φ scale s z + cost (l+1) ≤ value φ scale (childState v) z + scale := by
    rcases hsel with ⟨hnz, hb⟩ | ⟨hnz, hb⟩
    · refine ⟨false, hnz, ?_⟩
      simpa only [childState, Bool.false_eq_true, ite_false, if_false, upper, value_marked φ scale s i z,
        value, s.grouped_child, ← hw] using hb
    · refine ⟨true, hnz, ?_⟩
      simpa only [childState, ite_true, if_true, lower, value_marked φ scale s i z,
        value, s.grouped_child, ← hw] using hb
  obtain ⟨v, hnz, hv⟩ := winner
  let y : MovingNode J K (fun _ : Fin r ↦ 2^n) := (⟨childState v, hnz⟩, x.2 + cost (l+1))
  refine ⟨y, v, ?_, ?_⟩
  · change value φ scale s z - x.2 ≤ value φ scale (childState v) z - (x.2 + cost (l+1)) + ε
    linarith
  · intro k
    let p := cornerAt a b k
    have hp : update p i (site (k i)) = p := update_eq_self ..
    have h₁ := endpoints v p (k i)
    rw [hp] at h₁
    have hold := hbound k
    change value φ scale s p - x.2 ≤ N k + σ at hold
    change value φ scale (childState v) p - (x.2 + cost (l+1)) ≤ CubeTable.child N i v k + (σ+ε)
    have he : 0 ≤ ε := hs.trans hε
    simp only [CubeTable.child]
    split <;> rename_i hk
    · rw [← min_add_add_right]
      apply le_min
      · linarith
      · have h₂ := opposite v p
        rw [← hk, hp] at h₂
        have hm := hbound (update k i (!v))
        change value φ scale s (cornerAt a b (update k i (!v))) - x.2 ≤ N (update k i (!v)) + σ at hm
        rw [cornerAt_update] at hm
        change value φ scale s (update p i (site (!v))) - x.2 ≤ _ at hm
        rw [hk] at h₂
        linarith
    · linarith

end SiteTensor.Relocation

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedAddMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor.Raw

variable {I : Type*} [Fintype I] {K : Type*} [CommSemiring K]

theorem Equivalent.coeff_ne_zero_iff {T U : Raw I K} (h : T.Equivalent U) :
    T.coeff ≠ 0 ↔ U.coeff ≠ 0 := by
  apply not_congr
  rw [← ofRaw_eq_zero_iff T, ← ofRaw_eq_zero_iff U, ofRaw_eq_iff.mpr h]

theorem exists_dyadic_padding (T : Raw.{0} I K) :
    ∃ k : ℕ, 0 < k ∧ ∃ U : Raw.{0} I K,
      (∀ i, Fintype.card (U.Leg i) = 2 ^ k) ∧ T.Equivalent U := by
  classical
  let d := Finset.univ.sup (fun i => Fintype.card (T.Leg i))
  let k := d + 1
  have hd (i : I) : Fintype.card (T.Leg i) ≤ d :=
    Finset.le_sup (f := fun i => Fintype.card (T.Leg i)) (Finset.mem_univ i)
  let e (i : I) : T.Leg i ↪ Fin (2 ^ k) :=
    (Fintype.equivFin (T.Leg i)).toEmbedding.trans
      (Fin.castLEEmb ((hd i).trans ((Nat.le_succ d).trans k.lt_two_pow_self.le)))
  let U : Raw.{0} I K := ⟨fun _ => Fin (2 ^ k), fun _ => inferInstance,
    pushCoeff (fun x i => e i (x i)) T.coeff⟩
  exact ⟨k, Nat.succ_pos _, U, fun _ => Fintype.card_fin _, equivalent_pushCoeff e T.coeff⟩

end SiteTensor.Raw

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.BinPackingGames.Foundations.PCP.InitialGraph.vertexNonempty _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.FinitePolyhedron.Voltage.deckAction _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedAddMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.noncentralGrid_nonempty _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1 _root_.OAI.LinearAlgebra.SpectralBooks.UniformDecorations.instNonemptyTag
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_add _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_nsmul _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_single _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_unitChord _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.left_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.left_unit _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.right_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.right_unit _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_coeff_ne_zero_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_restricts_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_embedOldProduct _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_intervalWire _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.contractNew_coeff_sum _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutRank_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_le_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_one _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.pullbackSpectrum_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open Filter
open scoped Topology Classical

namespace SiteTensor

open Relocation

variable {J : Type} [Fintype J] [Nonempty J] {K : Type*} [Field K] {r : ℕ}

private theorem dyadic_admissible
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop)) (c : ℝ) (hc : 0 ≤ c)
    (T : Raw.{0} (Fin r) K) (k : ℕ) (hcard : ∀ i, Fintype.card (T.Leg i) = 2^k)
    (a b : Fin r → J) : CubeTable.AdmissibleGaps (fun i => k * rawWireDistance φ c (a i) (b i))
      (fun x => rawLogPrice φ c (T.group (cornerAt a b x))) := by
  apply CubeTable.admissibleGaps_of_transport
  intro i x
  let p := Function.update (cornerAt a b x) i (a i)
  let v := Function.update (cornerAt a b x) i (b i)
  have h := rawLogPrice_transport φ c hc T p v
  have hsum : (∑ j, rawWireDistance φ c (p j) (v j) * Real.logb 2 (Fintype.card (T.Leg j))) =
      k * rawWireDistance φ c (a i) (b i) := by
    rw [Finset.sum_eq_single i]
    · simp [p, v, hcard, Real.logb_pow, mul_comm]
    · intro j _ hji
      simp [p, v, Function.update_of_ne hji, rawWireDistance_self φ c hc]
    · simp
  rw [hsum] at h
  simpa [CubeTable.gap, cornerAt_update, p, v] using h

private theorem dyadic_coupled [NeZero r]
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop)) (c : ℝ) (hc : 0 ≤ c)
    (T : Raw.{0} (Fin r) K) (hT : T.coeff ≠ 0) (k : ℕ) (hk : 0 < k)
    (hcard : ∀ i, Fintype.card (T.Leg i) = 2^k) (a z b : Fin r → J)
    (t : Fin r → ℝ) (ht : ∀ i, t i ∈ Set.Icc 0 1)
    (hza : ∀ i, rawWireDistance φ c (z i) (a i) = t i * rawWireDistance φ c (a i) (b i))
    (hzb : ∀ i, rawWireDistance φ c (z i) (b i) = (1-t i) * rawWireDistance φ c (a i) (b i))
    (π : CubeTable r) (hπ : CubeTable.IsCoupling π t) :
    rawLogPrice φ c (T.group z) ≤ CubeTable.cost π
      (fun e => rawLogPrice φ c (T.group (cornerAt a b e))) := by
  let M : CubeTable r := fun e => rawLogPrice φ c (T.group (cornerAt a b e))
  let endpoint (n : ℕ) (y : MovingNode J K (fun _ : Fin r => 2^(k*n))) (e : Fin r → Bool) :=
    movingNodePrice φ (c/n) y (cornerAt a b e)
  let inside (n : ℕ) (y : MovingNode J K (fun _ : Fin r => 2^(k*n))) := movingNodePrice φ (c/n) y z
  have hw (n : ℕ) (p q : J) : rawWireDistance φ (c/n) p q = rawWireDistance φ c p q / n := by
    unfold rawWireDistance rawLogPrice
    ring
  have rootPrice (n : ℕ) (hn : 0 < n) (p : Fin r → J) :
      movingNodePrice φ (c/n) (dyadicRoot T hT k hcard n) p = rawLogPrice φ c (T.group p) := by
    change rawLogPrice φ (c/n) ((T.powerTensor n).group p) - 0 = _
    rw [sub_zero, rawLogPrice_group_powerTensor]
    unfold rawLogPrice
    field_simp
  apply CubeTable.manySiteCoupledRelocation endpoint inside (dyadicRoot T hT k hcard) M
    (fun i => k * rawWireDistance φ c (a i) (b i)) (dyadic_admissible φ c hc T k hcard a b)
    ht ?_ ?_ ?_ π hπ
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact ⟨(rootPrice n hn z).ge, fun e => (rootPrice n hn _).le⟩
  · intro ε hε N i hmid
    have hsmall := (tendsto_const_div_atTop_nhds_zero_nat c).eventually_lt_const hε
    filter_upwards [eventually_gt_atTop 0, hsmall] with n hn hsc
    refine moving_selectedSplit φ (by positivity) (Nat.mul_pos hk hn) a b z N i ?_ hsc.le
    rw [hw, Nat.cast_mul, mul_assoc, mul_div_cancel₀ _ (by exact_mod_cast hn.ne' : (n:ℝ) ≠ 0)]
    exact hmid
  · refine .of_forall fun n y => movingNodePrice_independent y φ (c/n) (by positivity) a b z t ht ?_ ?_
    · intro i
      rw [hw, hw, hza, mul_div_assoc]
    · intro i
      rw [hw, hw, hzb, mul_div_assoc]

theorem rawLogPrice_coupled_relocation
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop)) (c : ℝ) (hc : 0 ≤ c)
    (T : Raw.{0} (Fin r) K) (a z b : Fin r → J) (t : Fin r → ℝ) (ht : ∀ i, t i ∈ Set.Icc 0 1)
    (hza : ∀ i, rawWireDistance φ c (z i) (a i) = t i * rawWireDistance φ c (a i) (b i))
    (hzb : ∀ i, rawWireDistance φ c (z i) (b i) = (1-t i) * rawWireDistance φ c (a i) (b i))
    (π : CubeTable r) (hπ : CubeTable.IsCoupling π t) :
    rawLogPrice φ c (T.group z) ≤ CubeTable.cost π
      (fun e => rawLogPrice φ c (T.group (cornerAt a b e))) := by
  rcases eq_or_ne r 0 with rfl | hr
  · have he (x : Fin 0 → Bool) : cornerAt a b x = z := Subsingleton.elim _ _
    simp only [CubeTable.cost, he, ← Finset.sum_mul, hπ.total, one_mul, le_refl]
  let : NeZero r := ⟨hr⟩
  by_cases hT : T.coeff = 0
  · have hzero (p : Fin r → J) : rawLogPrice φ c (T.group p) = 0 :=
      rawLogPrice_zero φ c _ (funext fun x => congrFun hT _)
    simp [hzero, CubeTable.cost]
  obtain ⟨k,hk,U,hcard,hU⟩ := T.exists_dyadic_padding
  have he (p : Fin r → J) : rawLogPrice φ c (T.group p) = rawLogPrice φ c (U.group p) := by
    change c * Real.logb 2 (φ.val _ : ℝ) = _
    have eqClass : ofRaw (T.group p) = ofRaw (U.group p) := ofRaw_eq_iff.mpr
      ⟨Raw.group_restricts p hU.1, Raw.group_restricts p hU.2⟩
    rw [eqClass]
    rfl
  simp only [he]
  exact dyadic_coupled φ c hc U (hU.coeff_ne_zero_iff.mp hT) k hk hcard a z b t ht hza hzb π hπ

end SiteTensor

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedAddMonoidTensorClass
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

namespace SiteTensor
open Relocation

variable {J : Type} [Fintype J] [Nonempty J] {K : Type*} [Field K] {r : ℕ}

theorem binaryDiagonal_coupled_relocation
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop)) (c : ℝ) (hc : 0 < c)
    (a z b : Fin r → J) (t : Fin r → ℝ) (ht : ∀ i, t i ∈ Set.Icc 0 1)
    (hza : ∀ i, rawWireDistance φ c (z i) (a i) = t i * rawWireDistance φ c (a i) (b i))
    (hzb : ∀ i, rawWireDistance φ c (z i) (b i) = (1-t i) * rawWireDistance φ c (a i) (b i))
    (π : CubeTable r) (hπ : CubeTable.IsCoupling π t) :
    rawLogPrice φ c ((Raw.diagonal (Fin r) K (Fin 2)).group z) ≤ CubeTable.cost π
      (fun e ↦ rawLogPrice φ c ((Raw.diagonal (Fin r) K (Fin 2)).group (cornerAt a b e))) :=
  rawLogPrice_coupled_relocation φ c hc.le _ a z b t ht hza hzb π hπ

theorem rawDiagonalJointConvexity (K : Type*) [Field K] : RawDiagonalJointConvexity K := by
  intro J _ _ φ c hc r _ a z b t ht hza hzb
  let T := Raw.diagonal (Fin r) K (Fin 2)
  let M : CubeTable r := fun e ↦ rawLogPrice φ c (T.group (cornerAt a b e))
  have h := CubeTable.synchronized_of_forall_couplings (M := M) ht
    (binaryDiagonal_coupled_relocation φ c hc a z b (fun _ ↦ t) (fun _ ↦ ht) hza hzb)
  have h0 : cornerAt a b (fun _ ↦ false) = a := rfl
  have h1 : cornerAt a b (fun _ ↦ true) = b := rfl
  simpa only [M, h0, h1, T] using h

end SiteTensor

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators

variable {K A B I : Type*} [Field K] [Fintype A] [Fintype I]

theorem groupedSliceBasis_mutualRestriction (rows : A → B → K)
    (w : Module.Basis I K (Submodule.span K (Set.range rows))) :
    (∃ expand : A → I → K, ∀ a b,
      ∑ i, expand a i * (w i).val b = rows a b) ∧
    (∃ compress : I → A → K, ∀ i b,
      ∑ a, compress i a * rows a b = (w i).val b) := by
  classical
  let row (a : A) : Submodule.span K (Set.range rows) :=
    ⟨rows a, Submodule.subset_span (Set.mem_range_self a)⟩
  constructor
  · refine ⟨fun a => w.repr (row a), ?_⟩
    intro a b
    have h := congrArg (fun x : Submodule.span K (Set.range rows) => x.val b)
      (w.sum_repr (row a))
    simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, row] using h
  · have h (i : I) := (Submodule.mem_span_range_iff_exists_fun K).mp (w i).property
    choose compress hcompress using h
    refine ⟨compress, fun i b => ?_⟩
    simpa [Finset.sum_apply] using congrFun (hcompress i) b

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Foundation

variable {K U B C I J : Type*} [Field K]

private theorem dualSlice_mem [Fintype B] (T : Tensor K U B C) (u : U)
    (f : (B → K) →ₗ[K] K) :
    (fun c => f (fun b => T u b c)) ∈ rightSliceSpace T := by
  classical
  have h : (fun c => f (fun b => T u b c)) =
      ∑ b, f (Pi.single b 1) • T u b := by
    funext c
    conv_lhs => rw [pi_eq_sum_univ' (fun b => T u b c)]
    simp [mul_comm]
  rw [h]
  exact Submodule.sum_mem _ fun b _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨(u, b), rfl⟩)

private theorem basisExpansion {D : Type*} {W : Submodule K (D → K)}
    [Fintype I] (basis : Module.Basis I K W) (v : W) (d : D) :
    ∑ i, basis.repr v i * (basis i).val d = v.val d := by
  have h := congrArg (fun w : W => w.val d) (basis.sum_repr v)
  simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul] using h

theorem sliceProduct_coefficients [Fintype B] [Fintype I] [Fintype J]
    (T : Tensor K U B C)
    (left : Module.Basis I K (leftSliceSpace T))
    (right : Module.Basis J K (rightSliceSpace T)) :
    ∃ A : U → I × J → K, ∀ u b c,
      ∑ i, ∑ j, A u (i, j) * ((left i).val b * (right j).val c) = T u b c := by
  classical
  choose f hf using fun i => (left.coord i).exists_extend
  let v (u : U) (i : I) : rightSliceSpace T :=
    ⟨fun c => f i (fun b => T u b c), dualSlice_mem T u (f i)⟩
  refine ⟨fun u p => right.repr (v u p.1) p.2, ?_⟩
  intro u b c
  calc
    _ = ∑ i, (∑ j, right.repr (v u i) j * (right j).val c) * (left i).val b := by
      simp only [Finset.sum_mul]
      congr 1
      funext i
      congr 1
      funext j
      ring
    _ = ∑ i, left.repr (leftSlice T u c) i * (left i).val b := by
      apply Finset.sum_congr rfl
      intro i _
      rw [basisExpansion]
      have he := DFunLike.congr_fun (hf i) (leftSlice T u c)
      exact congrArg (· * (left i).val b) he
    _ = T u b c := basisExpansion left (leftSlice T u c) b

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Foundation
open scoped Classical

variable {K S R U I J : Type*} [Field K] [Fintype S] [Fintype R]
  {X : S → Type*} {Y : R → Type*}
  [∀ s, Fintype (X s)] [∀ r, Fintype (Y r)] [Fintype I] [Fintype J]

theorem siteRestriction_central_map {V : Type*} [Fintype V]
    (T : Tensor K U (∀ s, X s) (∀ r, Y r))
    (P : Tensor K V (∀ s, X s) (∀ r, Y r)) (A : U → V → K)
    (hA : ∀ u x y, ∑ v, A u v * P v x y = T u x y) : SiteRestriction T P := by
  classical
  refine ⟨A, fun _ x' x => if x = x' then 1 else 0,
    fun _ y' y => if y = y' then 1 else 0, ?_⟩
  funext u x y
  simp only [Tensor.restrict]
  simp_rw [Fintype.prod_boole, ← funext_iff]
  simpa [mul_ite, ite_mul] using (hA u x y).symm

theorem siteRestriction_grouped_product [Fintype U]
    (T : Tensor K U (∀ s, X s) (∀ r, Y r)) :
    SiteRestriction T
      (fun (p : (U × (∀ r, Y r)) × (U × (∀ s, X s))) x y =>
        T p.1.1 x p.1.2 * T p.2.1 p.2.2 y) := by
  classical
  let L : (U × (∀ r, Y r)) → (∀ s, X s) → K := fun p x => T p.1 x p.2
  let Rw : (U × (∀ s, X s)) → (∀ r, Y r) → K := fun p => T p.1 p.2
  let left := Module.finBasis K (leftSliceSpace T)
  let right := Module.finBasis K (rightSliceSpace T)
  obtain ⟨core, hcore⟩ := sliceProduct_coefficients T left right
  obtain ⟨P, hP⟩ := (groupedSliceBasis_mutualRestriction L left).2
  obtain ⟨Q, hQ⟩ := (groupedSliceBasis_mutualRestriction Rw right).2
  let A (u : U) (p : (U × (∀ r, Y r)) × (U × (∀ s, X s))) :=
    ∑ ij, core u ij * (P ij.1 p.1 * Q ij.2 p.2)
  apply siteRestriction_central_map _ _ A
  intro u x y
  change ∑ p, A u p * (L p.1 x * Rw p.2 y) = T u x y
  calc
    _ = ∑ ij, ∑ p : (U × (∀ r, Y r)) × (U × (∀ s, X s)),
        (core u ij * (P ij.1 p.1 * Q ij.2 p.2)) * (L p.1 x * Rw p.2 y) := by
      simp only [A, Finset.sum_mul]
      rw [Finset.sum_comm]
    _ = ∑ ij, core u ij * ((∑ s, P ij.1 s * L s x) * ∑ r, Q ij.2 r * Rw r y) := by
      apply Finset.sum_congr rfl
      intro ij _
      rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      apply Finset.sum_congr rfl
      intro r _
      ring
    _ = T u x y := by
      simp_rw [hP, hQ]
      rw [Fintype.sum_prod_type]
      apply hcore

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Foundation
open scoped Classical

variable {B C U : Type} {X : B → Type} {Y : C → Type}

theorem bookRaw_group_collapseLeft {K : Type*} [Field K] [Fintype B] [Fintype C] [Fintype U]
    [∀ b, Fintype (X b)] [∀ c, Fintype (Y c)] (T : Tensor K U (∀ b, X b) (∀ c, Y c)) :
    ((bookRaw T).group collapseBookLeft).Equivalent (bookRaw (groupLeft T)) := by
  apply SiteTensor.Raw.reindex_equivalent (fun j => leftCollapseLeg (U := U) (X := X) (Y := Y) j)
  intro x
  rfl

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.left_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.left_unit _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.right_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.right_unit _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_coeff_ne_zero_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_restricts_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Relocation.MovingTensor.ofPower_grouped _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Relocation.MovingTensor.ofRaw_grouped _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_intervalWire _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.contractNew_coeff_sum _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutRank_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.groupClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.gridPlacement_aux _root_.OAI.LinearAlgebra.SpectralBooks.gridPlacement_left _root_.OAI.LinearAlgebra.SpectralBooks.gridPlacement_right
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Foundation SiteTensor
open scoped Classical

variable {B C : Type}

theorem bookRaw_group_collapseRight {K : Type*} {U : Type} [CommSemiring K] [Fintype B] [Fintype C]
    {X : B → Type} {Y : C → Type} [Fintype U] [∀ b, Fintype (X b)] [∀ c, Fintype (Y c)]
    (T : Tensor K U (∀ b, X b) (∀ c, Y c)) :
    ((bookRaw T).group collapseBookRight).Equivalent (bookRaw (groupRight T)) := by
  let e : ∀ j, ((bookRaw T).group collapseBookRight).Leg j ≃ (bookRaw (groupRight T)).Leg j
    | .inl _ => centerRightEquiv X Y
    | .inr (.inl b) => fiberAtEquiv collapseBookRight (bookLeg U X Y) (.inr (.inl b)) (by
        rintro (u | (b' | c)) h
        · contradiction
        · simpa [collapseBookRight] using h
        · contradiction)
    | .inr (.inr c) => fiberEmptyEquiv collapseBookRight (bookLeg U X Y) (.inr (.inr c)) (by
        rintro (u | (b | c')) h <;> simp [collapseBookRight] at h)
  exact Raw.reindex_equivalent e (fun _ => rfl)

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor.Raw

variable {I S : Type} {K : Type*} [Fintype I] [Fintype S] [CommSemiring K]

theorem group_support_equivalent (T : Raw.{0} I K) (σ : I → S) (O : Type) [Fintype O] :
    (T.group (fun i => (Sum.inl (σ i) : S ⊕ O))).Equivalent (withTrivial O (T.group σ)) := by
  let e (j : S ⊕ O) : (T.group (fun i => (Sum.inl (σ i) : S ⊕ O))).Leg j ≃
      (withTrivial O (T.group σ)).Leg j := match j with
    | .inl s => supportFiber σ T.Leg O s
    | .inr o => fiberEmptyEquiv (fun i => (Sum.inl (σ i) : S ⊕ O)) T.Leg (.inr o) (fun _ => Sum.inl_ne_inr)
  exact reindex_equivalent e (fun _ => rfl)

theorem group_inl_equivalent (T : Raw.{0} S K) (O : Type) [Fintype O] :
    (T.group (Sum.inl : S → S ⊕ O)).Equivalent (withTrivial O T) := by
  let e (j : S ⊕ O) : (T.group (Sum.inl : S → S ⊕ O)).Leg j ≃
      (withTrivial O T).Leg j := match j with
    | .inl s => fiberAtEquiv (Sum.inl : S → S ⊕ O) T.Leg s (fun _ => Sum.inl.inj)
    | .inr o => fiberEmptyEquiv (Sum.inl : S → S ⊕ O) T.Leg (.inr o) (fun _ => Sum.inl_ne_inr)
  exact reindex_equivalent e (fun _ => rfl)

end SiteTensor.Raw

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

variable {S : Type*} [CommSemiring S] [Preorder S] [IsOrderedAddMonoid S] [IsOrderedMonoid S]

omit [IsOrderedMonoid S] in
private theorem reuse_additive_catalyst {a b w : S} (h : a + w ≤ b + w) (n : ℕ) :
    (n : S) * a + w ≤ n * b + w := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      ((n + 1 : ℕ) : S) * a + w = a + (n * a + w) := by push_cast <;> ring
      _ ≤ a + (n * b + w) := add_le_add_right ih _
      _ = n * b + (a + w) := by ring
      _ ≤ n * b + (b + w) := add_le_add_right h _
      _ = ((n + 1 : ℕ) : S) * b + w := by push_cast <;> ring

theorem powerComparison_of_additiveGain
    (hzero : ∀ z : S, 0 ≤ z) (hbound : ∀ z : S, ∃ n : ℕ, z ≤ (n : S))
    {x y : S} (hy : 1 ≤ y) (gain : ∃ s w : S, 1 + s * x + w ≤ s * y + w) :
    ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, 0 < n → x ^ n ≤ C • y ^ n := by
  obtain ⟨s, w, hgain⟩ := gain
  obtain ⟨j, hj⟩ := hbound w
  let J : S := (j : S) + 1
  have hJ : 1 ≤ J := by
    simpa only [J, zero_add] using add_le_add_left (hzero (j : S)) 1
  have hw : w ≤ J * y := calc
    w ≤ (j : S) := hj
    _ ≤ J := by simpa only [J, add_zero] using add_le_add_right (hzero 1) (j : S)
    _ = J * 1 := (mul_one _).symm
    _ ≤ J * y := mul_le_mul_right hy J
  obtain ⟨r, hr⟩ := hbound (J * x)
  let t : S := r * s + J
  have ht : 1 ≤ t := hJ.trans (by
    simpa only [t, zero_add] using add_le_add_left (hzero ((r : S) * s)) J)
  have hxy : t * x ≤ t * y := calc
    t * x = r * s * x + J * x := by dsimp [t] <;> ring
    _ ≤ r * s * x + r := add_le_add_right hr _
    _ = r * (1 + s * x) + 0 := by ring
    _ ≤ r * (1 + s * x) + w := add_le_add_right (hzero w) _
    _ ≤ r * (s * y) + w := reuse_additive_catalyst hgain r
    _ ≤ r * (s * y) + J * y := add_le_add_right hw _
    _ = t * y := by dsimp [t] <;> ring
  have hpow (n : ℕ) : t * x ^ n ≤ t * y ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        t * x ^ (n + 1) = (t * x ^ n) * x := by rw [pow_succ, mul_assoc]
        _ ≤ (t * y ^ n) * x := mul_le_mul_left ih x
        _ = (t * x) * y ^ n := by ring
        _ ≤ (t * y) * y ^ n := mul_le_mul_left hxy _
        _ = t * y ^ (n + 1) := by ring
  obtain ⟨c, hc⟩ := hbound t
  refine ⟨c + 1, Nat.succ_pos _, fun n _ => ?_⟩
  calc
    x ^ n = 1 * x ^ n := (one_mul _).symm
    _ ≤ t * x ^ n := mul_le_mul_left ht _
    _ ≤ t * y ^ n := hpow n
    _ ≤ (c : S) * y ^ n := mul_le_mul_left hc _
    _ ≤ (c + 1) • y ^ n := by
      simpa only [succ_nsmul, nsmul_eq_mul, add_zero] using
        add_le_add_right (hzero (y ^ n)) ((c : S) * y ^ n)

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

variable {S : Type*} [CommSemiring S] [Preorder S]

theorem TradeLE.reversed (x y : S) : TradeLE x y y x :=
  ⟨1, 0, by simp [add_comm]⟩

variable [IsOrderedAddMonoid S]

theorem TradeLE.add {x y a b c d : S} (h : TradeLE x y a b) (g : TradeLE x y c d) :
    TradeLE x y (a + c) (b + d) := by
  obtain ⟨s, w, hs⟩ := h
  obtain ⟨t, v, ht⟩ := g
  refine ⟨s + t, w + v, ?_⟩
  calc
    _ = (a + s*x + w) + (c + t*x + v) := by ring
    _ ≤ (b + s*y + w) + (d + t*y + v) := add_le_add hs ht
    _ = _ := by ring

variable [IsOrderedMonoid S]

omit [IsOrderedAddMonoid S] in
theorem TradeLE.mul_left {x y a b : S} (z : S) (h : TradeLE x y a b) :
    TradeLE x y (z*a) (z*b) := by
  obtain ⟨s, w, hs⟩ := h
  refine ⟨z*s, z*w, ?_⟩
  calc
    _ = z * (a + s*x + w) := by ring
    _ ≤ z * (b + s*y + w) := mul_le_mul_right hs z
    _ = _ := by ring

theorem powerComparison_of_tradeCompression (hzero : ∀ a : S, 0 ≤ a)
    (hbound : ∀ a : S, ∃ n : ℕ, a ≤ (n : S)) {x y : S} (hy : 1 ≤ y)
    {D : S} {m : ℕ} (hm : 0 < m) (h : TradeLE x y (D + m) D) :
    ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, 0 < n → x ^ n ≤ C • y ^ n := by
  obtain ⟨s, w, hs⟩ := h
  have hm' : (1 : S) ≤ (m : S) := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    simpa using add_le_add_left (hzero (n : S)) (1 : S)
  apply powerComparison_of_additiveGain hzero hbound hy
  refine ⟨s, D + w, ?_⟩
  calc
    _ ≤ (m : S) + s*x + (D+w) := add_le_add_left (add_le_add_left hm' _) _
    _ = D + m + s*x + w := by ring
    _ ≤ D + s*y + w := hs
    _ = _ := by ring

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open MatrixMultiplication.AuxiliarySeparation

theorem spectralPoint_of_no_compression {S : Type*} [CommSemiring S] [Preorder S]
    (R : S → ℕ) (hzero : ∀ x : S, 0 ≤ x) (hbound : ∀ x : S, x ≤ (R x : S))
    (hadd : ∀ a b c d : S, a ≤ b → c ≤ d → a + c ≤ b + d)
    (hmul : ∀ z a b : S, a ≤ b → z * a ≤ z * b)
    (hunit : ∀ z : S, z ≠ 0 → 1 ≤ z)
    (hno : ∀ (D : S) (m : ℕ), 0 < m → ¬ D + (m : S) ≤ D) :
    (normalizedSpectrum ((· ≤ ·) : S → S → Prop)).Nonempty := by
  have hstates := normalizedStates_nonempty_of_no_catalyst R 0 0 hzero hbound hadd
    (fun D s m hm => by simpa only [Nat.cast_zero, zero_mul, add_zero] using hno D m hm)
  have hdom (z x : S) : z * x ≤ (R x : S) * z :=
    (hmul z _ _ (hbound x)).trans_eq (mul_comm _ _)
  obtain ⟨f, hf, hfbound, _⟩ :=
    exists_monotone_semiringHom_of_normalizedStates R 0 0 hunit hmul hdom (by simpa only [Nat.cast_zero] using hstates)
  refine ⟨fun x => ⟨f x, (hfbound x).1⟩, ?_⟩
  exact ⟨Subtype.ext (map_zero f), Subtype.ext (map_one f),
    fun x y => Subtype.ext (map_add f x y), fun x y => Subtype.ext (map_mul f x y),
    fun _ _ h => hf h⟩

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

universe v

variable {I K : Type*} [Fintype I] [Nonempty I]

instance instIsOrderedMonoidTensorClass [CommSemiring K] : IsOrderedMonoid (TensorClass.{v} I K) where
  mul_le_mul_left _ _ h _ := mul_mono h le_rfl

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open scoped NNReal

theorem powerComparison_of_spectral_lt {S : Type*} [CommSemiring S] [Preorder S]
    [IsOrderedAddMonoid S] [IsOrderedMonoid S] (hzero : ∀ z : S, 0 ≤ z)
    (hbound : ∀ z : S, ∃ n : ℕ, z ≤ (n : S)) (hunit : ∀ z : S, z ≠ 0 → 1 ≤ z)
    {x y : S} (hy : y ≠ 0)
    (hgap : ∀ f : normalizedSpectrum ((· ≤ ·) : S → S → Prop), f.val x < f.val y) :
    ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, 0 < n → x ^ n ≤ C • y ^ n := by
  classical
  by_contra hnone
  let R (a : S) : ℕ := (hbound a).choose
  have hno (D : S) (m : ℕ) (hm : 0 < m) : ¬ TradeLE x y (D + m) D :=
    fun h => hnone (powerComparison_of_tradeCompression hzero hbound (hunit y hy) hm h)
  obtain ⟨f, hf⟩ := @spectralPoint_of_no_compression S _ (tradePreorder x y) R
    (fun a => TradeLE.of_le (hzero a)) (fun a => TradeLE.of_le (hbound a).choose_spec)
    (fun _ _ _ _ h g => TradeLE.add h g) (fun z _ _ h => TradeLE.mul_left z h)
    (fun z hz => TradeLE.of_le (hunit z hz)) hno
  have point : f ∈ normalizedSpectrum ((· ≤ ·) : S → S → Prop) :=
    ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, fun a b h => hf.2.2.2.2 a b (TradeLE.of_le h)⟩
  exact (hgap ⟨f, point⟩).not_ge (hf.2.2.2.2 y x (TradeLE.reversed x y))

namespace SiteTensor

universe v
variable (I K : Type*) [Fintype I] [Nonempty I] [Field K]

theorem strictSpectralComparison : StrictSpectralComparison.{v} I K :=
  fun _ _ _ hy hgap => powerComparison_of_spectral_lt zero_le_tensor exists_le_natCast
    (fun _ => one_le_of_ne_zero) hy hgap

theorem expandedStrictComparison :
    ExpandedStrictComparison (Set.range (logPoint.{v} (I := I) (K := K)))
      (fun x y => classOfProduct x ≤ classOfProduct y) ClassOrdinarySum :=
  expandedStrictComparison_of_strict (strictSpectralComparison I K)

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.BinPackingGames.Foundations.PCP.InitialGraph.vertexNonempty _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.FinitePolyhedron.Voltage.deckAction _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedAddMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.noncentralGrid_nonempty _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1 _root_.OAI.LinearAlgebra.SpectralBooks.UniformDecorations.instNonemptyTag
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_add _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_nsmul _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_single _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_unitChord _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_embedOldProduct _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_intervalWire _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_eq _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.coeffValue_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_le_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_one _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.groupClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofCoeffs_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_diagonal_eq_natCast _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_diagonal_fin_eq_natCast _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.pullbackSpectrum_apply _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.rawWireDistance_self _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.withTrivialHom_zero _root_.OAI.LinearAlgebra.SpectralBooks.gridPlacement_aux _root_.OAI.LinearAlgebra.SpectralBooks.gridPlacement_left _root_.OAI.LinearAlgebra.SpectralBooks.gridPlacement_right
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

namespace SiteTensor.BookFactors

open PermutationStretch Foundation
open scoped Classical BigOperators

variable (K : Type*) [Field K] (B C O : Type) [Fintype B] [Fintype C] [Fintype O]

attribute [instance] PrivateData.finiteCenter PrivateData.finiteLeg

variable {K B C O}

theorem left_mem (p : PrivateData K B) : p.left O C ∈ targetProducts K B C O :=
  ⟨0, p, PrivateData.unit K C, by simp⟩

theorem right_mem (q : PrivateData K C) : q.right O B ∈ targetProducts K B C O :=
  ⟨0, PrivateData.unit K B, q, by simp⟩

theorem diagonal_mem : jointDiagonal K B C O ∈ targetProducts K B C O :=
  ⟨1, PrivateData.unit K B, PrivateData.unit K C, by simp⟩

theorem power_target {x : NonzeroProduct (BookSite B C ⊕ O) K}
    (hx : x ∈ targetProducts K B C O) {m : ℕ} (hm : 0 < m) :
    ∃ k : ℕ, 0 < k ∧ ∃ (p : PrivateData K B) (q : PrivateData K C),
      m • (jointDiagonal K B C O + x) = k • jointDiagonal K B C O + p.left O C + q.right O B := by
  have hmx := (targetProducts K B C O).nsmul_mem hx m
  obtain ⟨n, p, q, h⟩ := hmx
  refine ⟨m + n, Nat.add_pos_left hm _, p, q, ?_⟩
  rw [nsmul_add, h, add_nsmul]
  abel

end SiteTensor.BookFactors

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.BinPackingGames.Foundations.PCP.InitialGraph.vertexNonempty _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedAddMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.noncentralGrid_nonempty _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1 _root_.OAI.LinearAlgebra.SpectralBooks.UniformDecorations.instNonemptyTag
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_add _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_nsmul _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_single _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_unitChord _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_embedOldProduct _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_intervalWire _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_eq _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.coeffValue_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_le_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_one _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.groupClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofCoeffs_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.pullbackSpectrum_apply _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.rawWireDistance_self _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.withTrivialHom_zero _root_.OAI.LinearAlgebra.SpectralBooks.gridPlacement_aux _root_.OAI.LinearAlgebra.SpectralBooks.gridPlacement_left _root_.OAI.LinearAlgebra.SpectralBooks.gridPlacement_right
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

namespace SiteTensor.BookFactors

open PermutationStretch
open scoped NNReal

variable {K : Type*} [Field K] {B C O : Type} [Fintype B] [Fintype C] [Fintype O]

theorem doubling_of_class_stretch
    (strict : StrictSpectralComparison.{0} (BookSite B C ⊕ O) K)
    (a b c : NonzeroProduct.{0} (BookSite B C ⊕ O) K →+ ℝ)
    (ha : IsSpectralPrice unit_le_nonzeroClass a)
    (hb : IsSpectralPrice unit_le_nonzeroClass b)
    (hc : IsSpectralPrice unit_le_nonzeroClass c)
    (lam : ℝ) (hlam : 0 ≤ lam)
    (hD : 0 < a ((privateDiagonal K B).left O C))
    (hag : b ((privateDiagonal K B).left O C) = a ((privateDiagonal K B).left O C))
    (stretch : ∀ {k L : ℕ}, 0 < k →
      ∀ (p : PrivateData K B) (q : PrivateData K C)
        (Z : Fin L → NonzeroProduct.{0} (BookSite B C ⊕ O) K),
      let x := k • jointDiagonal K B C O + p.left O C + q.right O B
      ClassOrdinarySum x L Z → ∃ l,
        (lam • a + b + c) x ≤ (lam • a + b + c) (Z l) +
          ((lam + 1) * a ((privateDiagonal K B).left O C) +
            a ((privateDiagonal K C).right O B)) * Real.logb 2 L) :
    ∃ g : NonzeroProduct.{0} (BookSite B C ⊕ O) K →+ ℝ,
      IsSpectralPrice unit_le_nonzeroClass g ∧
      (∀ t, g t ≤ (lam • a + b + c) t) ∧
      (∀ p : PrivateData K B, g (p.left O C) = (lam • a + b + c) (p.left O C)) ∧
      (∀ q : PrivateData K C, g (q.right O B) = (lam • a + b + c) (q.right O B)) ∧
      g (jointDiagonal K B C O) = (lam • a + b + c) (jointDiagonal K B C O) := by
  have hne : (normalizedSpectrum
      (S := TensorClass.{0} (BookSite B C ⊕ O) K) (· ≤ ·)).Nonempty := by
    rcases ha with hz | ⟨f, _, _, _⟩
    · simp [hz] at hD
    · exact ⟨f.val, f.property⟩
  have h₂ : (2 : TensorClass.{0} (BookSite B C ⊕ O) K) ∈ nonzeroClasses _ _ := by
    obtain ⟨v, hv⟩ := hne
    let f := normalizedSpectrum.toRingHom ⟨v, hv⟩
    change (2 : TensorClass.{0} (BookSite B C ⊕ O) K) ≠ 0
    intro heq
    have hbad := congrArg f heq
    rw [map_ofNat, map_zero] at hbad
    norm_num at hbad
  have hcost : 0 ≤ (lam + 1) * a ((privateDiagonal K B).left O C) +
      a ((privateDiagonal K C).right O B) :=
    add_nonneg (mul_nonneg (by positivity) hD.le) (ha.nonneg _)
  have hanchor : 0 < (lam • a + b + c) ((privateDiagonal K B).left O C) := by
    change 0 < lam * _ + b _ + c _
    rw [hag]
    linarith only [hD, mul_nonneg hlam hD.le, hc.nonneg ((privateDiagonal K B).left O C)]
  obtain ⟨g, hg, hle, heq⟩ := spectral_price_of_permutation_stretch unit_le_nonzeroClass h₂
    exists_le_natCast hne ClassOrdinarySum (expandedStrictComparison_of_strict strict)
    (targetProducts K B C O) (jointDiagonal K B C O) ((privateDiagonal K B).left O C)
    (left_mem _) a b c ha hb hc lam _ hlam hcost hanchor (by
      intro x hx m L Z hm hZ
      obtain ⟨k, hk, p, q, heq⟩ := power_target hx hm
      rw [heq] at hZ ⊢
      exact stretch hk p q Z hZ)
  exact ⟨g, hg, hle, fun p => heq _ (left_mem p), fun q => heq _ (right_mem q), heq _ diagonal_mem⟩

end SiteTensor.BookFactors

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.BinPackingGames.Foundations.PCP.InitialGraph.vertexNonempty _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedAddMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.noncentralGrid_nonempty _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1 _root_.OAI.LinearAlgebra.SpectralBooks.UniformDecorations.instNonemptyTag
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

open MatrixMultiplication.Foundation
open scoped Classical
namespace PermutationStretch
open SiteTensor SitePriceEval

variable {K : Type*} [Field K] {B C : Type} [Fintype B] [Fintype C]
  {U V : Type} [Fintype U] [Fintype V] {X : B → Type} {Y : C → Type}
  [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]

theorem ofRaw_joinedPrivate (P : U → (∀ b, X b) → K) (Q : V → (∀ c, Y c) → K) :
    ofRaw (bookRaw (joinedPrivate P Q)) =
      ofRaw (bookRaw (placeB C P)) * ofRaw (bookRaw (placeC B Q)) := by
  apply ofRaw_eq_iff.mpr
  let e : ∀ i, (bookRaw (joinedPrivate P Q)).Leg i ≃
      ((bookRaw (placeB C P)).mul (bookRaw (placeC B Q))).Leg i
    | .inl _ => Equiv.refl _
    | .inr (.inl b) => (Equiv.prodUnique (X b) Unit).symm
    | .inr (.inr c) => (Equiv.uniqueProd (Y c) Unit).symm
  exact Raw.reindex_equivalent e (fun _ => rfl)

theorem ofRaw_sharedTarget (R : Type) [Fintype R] (P : U → (∀ b, X b) → K)
    (Q : V → (∀ c, Y c) → K) :
    ofRaw (bookRaw (sharedTarget (R := R) P Q)) = ofRaw (bookRaw (diagAll (K := K) B C R)) *
      ofRaw (bookRaw (placeB C P)) * ofRaw (bookRaw (placeC B Q)) := by
  have he : sharedTarget (R := R) P Q = splitProduct (diagAll B C R) (joinedPrivate P Q) := by
    funext u x y
    simp only [sharedTarget, splitProduct, diagAll, joinedPrivate, mul_assoc]
  rw [he, bookRaw_splitProduct, ofRaw_mul, ofRaw_joinedPrivate, mul_assoc]

theorem ofRaw_withTrivial_sharedTarget {O : Type} [Fintype O] (k : ℕ)
    (P : U → (∀ b, X b) → K) (Q : V → (∀ c, Y c) → K) :
    ofRaw (Raw.withTrivial O (bookRaw (sharedTarget (R := Fin (2^k)) P Q))) =
      ofRaw (Raw.withTrivial O (bookRaw (diagAll (K := K) B C (Fin 2)))) ^ k *
        ofRaw (Raw.withTrivial O (bookRaw (placeB C P))) *
        ofRaw (Raw.withTrivial O (bookRaw (placeC B Q))) := by
  have he : ofRaw (bookRaw (diagAll (K := K) B C (Fin (2^k)))) =
      ofRaw (bookRaw (diagAll (K := K) B C (Fin 2))) ^ k := by
    simp only [ofRaw_bookRaw_diagAll, ofRaw_diagonal_fin_eq_natCast, Nat.cast_pow, Nat.cast_ofNat]
  have h := congrArg (withTrivialHom O) (ofRaw_sharedTarget (Fin (2^k)) P Q)
  rwa [he, map_mul, map_mul, map_pow] at h

theorem bookProduct_sharedTarget {O : Type} [Fintype O] (k : ℕ)
    (P : BookFactors.PrivateData K B) (Q : BookFactors.PrivateData K C) :
    BookFactors.bookProduct O (sharedTarget (R := Fin (2^k)) P.coeff Q.coeff)
      (sharedTarget_ne_zero P.coeff_ne Q.coeff_ne) =
      k • BookFactors.jointDiagonal K B C O + P.left O C + Q.right O B := by
  apply Additive.ext <| Subtype.ext ?_
  exact ofRaw_withTrivial_sharedTarget k P.coeff Q.coeff

end PermutationStretch

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.BinPackingGames.Foundations.PCP.InitialGraph.vertexNonempty _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedAddMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.noncentralGrid_nonempty _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1 _root_.OAI.LinearAlgebra.SpectralBooks.UniformDecorations.instNonemptyTag
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_add _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_nsmul _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_single _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_unitChord _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.left_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.left_unit _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.right_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.right_unit _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_coeff_ne_zero_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_restricts_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Relocation.MovingTensor.ofPower_grouped _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Relocation.MovingTensor.ofRaw_grouped _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_embedOldProduct _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_intervalWire _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_eq _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.coeffValue_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.contractNew_coeff_sum _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutRank_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_le_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_one _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.groupClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofCoeffs_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_diagonal_eq_natCast _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_diagonal_fin_eq_natCast _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.pullbackSpectrum_apply _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.rawWireDistance_self _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.withTrivialHom_zero _root_.OAI.LinearAlgebra.SpectralBooks.gridPlacement_aux _root_.OAI.LinearAlgebra.SpectralBooks.gridPlacement_left _root_.OAI.LinearAlgebra.SpectralBooks.gridPlacement_right
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open MatrixMultiplication.Foundation
open scoped BigOperators Classical

namespace SiteTensor

variable {K : Type*} [Field K] {B C O U : Type} [Fintype B] [Fintype C] [Fintype O] [Fintype U]
  {X : B → Type} {Y : C → Type} [∀ b, Fintype (X b)] [∀ c, Fintype (Y c)]

theorem ClassOrdinarySum.in_book_format
    {A : NonzeroProduct.{0} (BookSite B C ⊕ O) K} {L : ℕ} {Z : Fin L → _}
    (hs : ClassOrdinarySum A L Z) (S : Tensor K U (∀ b, X b) (∀ c, Y c))
    (hA : ofRaw (Raw.withTrivial O (bookRaw S)) = classOfProduct A) :
    ∃ N : ℕ, 0 < N ∧ N ≤ L ∧ ∃ T : Fin N → Tensor K U (∀ b, X b) (∀ c, Y c),
      S = ∑ j, T j ∧
      ∀ j, T j ≠ 0 ∧ ∃ l, ofRaw (Raw.withTrivial O (bookRaw (T j))) ≤ classOfProduct (Z l) := by
  let R := Raw.withTrivial O (bookRaw S)
  let e : (∀ i, R.Leg i) ≃ U × (∀ b, X b) × (∀ c, Y c) :=
    (Raw.withTrivialIndex O (bookRaw S)).trans bookCoordinates
  obtain ⟨N, hN, hNL, t, he, ht⟩ := hs.nonzero_in_format R hA
  let T (j : Fin N) (u : U) (x : ∀ b, X b) (y : ∀ c, Y c) := t j (e.symm (u, x, y))
  have hraw (j : Fin N) : Raw.withTrivial O (bookRaw (T j)) = { R with coeff := t j } := by
    have h : (Raw.withTrivial O (bookRaw (T j))).coeff = t j := by
      funext q
      change t j (e.symm (e q)) = t j q
      exact congrArg (t j) (e.symm_apply_apply q)
    exact congrArg (fun f : (∀ i, R.Leg i) → K => { R with coeff := f }) h
  refine ⟨N, hN, hNL, T, ?_, fun j => ?_⟩
  · funext u x y
    have hx := congrFun he (e.symm (u, x, y))
    change S (e (e.symm (u, x, y))).1 (e (e.symm (u, x, y))).2.1 (e (e.symm (u, x, y))).2.2 = _ at hx
    simpa only [e.apply_symm_apply, Finset.sum_apply, T] using hx
  · refine ⟨fun h => (ht j).1 ?_, ?_⟩
    · funext q
      have hq := congrFun (congrFun (congrFun h (e q).1) (e q).2.1) (e q).2.2
      change t j (e.symm (e q)) = 0 at hq
      change t j q = 0
      simpa only [Equiv.symm_apply_apply] using hq
    · rw [hraw]
      exact (ht j).2

theorem ClassOrdinarySum.exists_selected_of_book_format
    {A : NonzeroProduct.{0} (BookSite B C ⊕ O) K} {L : ℕ} {Z : Fin L → _}
    (hs : ClassOrdinarySum A L Z) (S : Tensor K U (∀ b, X b) (∀ c, Y c))
    (hA : ofRaw (Raw.withTrivial O (bookRaw S)) = classOfProduct A)
    (h : NonzeroProduct.{0} (BookSite B C ⊕ O) K → ℝ)
    (hmono : ∀ {x y}, classOfProduct x ≤ classOfProduct y → h x ≤ h y)
    (p : Tensor K U (∀ b, X b) (∀ c, Y c) → ℝ)
    (hprice : ∀ T t, ofRaw (Raw.withTrivial O (bookRaw T)) = classOfProduct t → p T = h t)
    {d : ℝ} (hd : 0 ≤ d)
    (hbound : ∀ N : ℕ, 0 < N → ∀ T : Fin N → Tensor K U (∀ b, X b) (∀ c, Y c),
      (∀ j, T j ≠ 0) → S = ∑ j, T j → ∃ j, p S ≤ p (T j) + d * Real.logb 2 N) :
    ∃ l, h A ≤ h (Z l) + d * Real.logb 2 L := by
  obtain ⟨N, hN, hNL, T, hsum, hT⟩ := hs.in_book_format S hA
  obtain ⟨j, hj⟩ := hbound N hN T (fun i => (hT i).1) hsum
  let r := Raw.withTrivial O (bookRaw (T j))
  have hnz : r.coeff ≠ 0 := by
    intro hz
    apply (hT j).1
    funext u x y
    exact congrFun hz ((Raw.withTrivialIndex O (bookRaw (T j))).symm (bookCoordinates.symm (u, x, y)))
  let z : NonzeroProduct.{0} (BookSite B C ⊕ O) K := Additive.ofMul ⟨ofRaw r,
    fun hz => hnz ((ofRaw_eq_zero_iff r).mp hz)⟩
  obtain ⟨l, hl⟩ := (hT j).2
  refine ⟨l, ?_⟩
  rw [hprice S A hA, hprice (T j) z rfl] at hj
  refine hj.trans (add_le_add (hmono (x := z) (y := Z l) hl) (mul_le_mul_of_nonneg_left ?_ hd))
  exact Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hN) (by exact_mod_cast hNL)

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.BinPackingGames.Foundations.PCP.InitialGraph.vertexNonempty _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.noncentralGrid_nonempty _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1 _root_.OAI.LinearAlgebra.SpectralBooks.UniformDecorations.instNonemptyTag
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

open MatrixMultiplication.Foundation
open scoped Classical BigOperators

namespace PermutationStretch

variable {K : Type*} [Field K] {B C : Type} [Fintype B] [Fintype C]

omit [Fintype B] [Fintype C] in
private theorem copies_ne_zero (B C H J W : Type) [Nonempty W] :
    copies (K := K) B C H J W ≠ 0 := by
  obtain ⟨w⟩ := ‹Nonempty W›
  intro he
  simpa [copies] using congrFun (congrFun (congrFun he w) (fun _ _ => w)) (fun _ _ => w)

variable (p : SitePriceEval K B C) (H J : Type) [Fintype H] [DecidableEq H]
  [Fintype J] [DecidableEq J]

private theorem value_copies_mono {V W : Type} [Fintype V] [Fintype W] (e : V ↪ W) :
    p.value (copies (K := K) B C H J V) ≤ p.value (copies (K := K) B C H J W) := by
  apply p.mono
  convert siteRestriction_pullback e (fun _ : B => fun (x : H → V) => e ∘ x)
    (fun _ : C => fun (y : J → V) => e ∘ y) (copies (K := K) B C H J W) using 1
  all_goals try with_reducible_and_instances rfl
  funext w x y
  simp [copies, Tensor.pullback]

private theorem value_copies_mul (hmul : p.BinaryProductAdditive) (V W : Type)
    [Fintype V] [Nonempty V] [Fintype W] [Nonempty W] :
    p.value (copies (K := K) B C H J (V × W)) =
      p.value (copies (K := K) B C H J V) + p.value (copies (K := K) B C H J W) := by
  rw [← hmul _ _ (copies_ne_zero B C H J V) (copies_ne_zero B C H J W)]
  apply p.value_reindex (Equiv.refl _) (fun _ => Equiv.arrowProdEquivProdArrow H _ _)
    (fun _ => Equiv.arrowProdEquivProdArrow J _ _)
  intro w x y
  have he : ((∀ b h, x b h = w) ∧ (∀ c j, y c j = w)) ↔
      (((∀ b h, (x b h).1 = w.1) ∧ (∀ c j, (y c j).1 = w.1)) ∧
       ((∀ b h, (x b h).2 = w.2) ∧ (∀ c j, (y c j).2 = w.2))) := by
    simp only [Prod.ext_iff, forall_and]
    tauto
  simp only [copies, he, SitePriceEval.splitProduct, Equiv.refl_apply,
    Equiv.arrowProdEquivProdArrow_apply]
  split_ifs <;> simp_all

private theorem value_copies_eq_logb (hmul : p.BinaryProductAdditive) (W : Type)
    [Fintype W] [Nonempty W] :
    p.value (copies (K := K) B C H J W) =
      p.value (copies (K := K) B C H J (Fin 2)) * Real.logb 2 (Fintype.card W) := by
  let f (n : ℕ) := p.value (copies (K := K) B C H J (Fin n))
  have hc {V Z : Type} [Fintype V] [Fintype Z] (e : V ≃ Z) :
      p.value (copies (K := K) B C H J V) = p.value (copies (K := K) B C H J Z) :=
    le_antisymm (value_copies_mono p H J e.toEmbedding) (value_copies_mono p H J e.symm.toEmbedding)
  have hm (i j : ℕ) (hi : 0 < i) (hj : 0 < j) : f (i*j) = f i + f j := by
    have : Nonempty (Fin i) := Fin.pos_iff_nonempty.mp hi
    have : Nonempty (Fin j) := Fin.pos_iff_nonempty.mp hj
    exact (hc (finProdFinEquiv (m := i) (n := j)).symm).trans (value_copies_mul p H J hmul _ _)
  have hone : f 1 = 0 := by have h := hm 1 1 (by decide) (by decide); norm_num at h; exact h
  exact (hc (Fintype.equivFin W)).trans (dimension_price_eq_logb (p := f)
    (fun _ _ _ hij => value_copies_mono p H J (Fin.castLEEmb hij)) hone hm Fintype.card_pos)

private theorem all_unit {P : Unit → Prop} : (∀ u, P u) ↔ P PUnit.unit :=
  ⟨fun h => h (), fun h u => by cases u; exact h⟩

private theorem value_copies_B (W : Type) [Fintype W] :
    p.value (copies (K := K) B C Unit Empty W) = p.value (diagB (K := K) B C W) := by
  apply p.value_reindex (Equiv.refl _) (fun _ => Equiv.funUnique Unit W)
    (fun _ => Equiv.ofUnique _ _)
  intro w x y
  simp [copies, diagB, placeB, diagonalCoeff, Equiv.funUnique, Equiv.piUnique, all_unit]
  split_ifs with h
  · exact (ite_eq_left h).symm
  · exact (ite_eq_right h).symm

private theorem value_copies_C (W : Type) [Fintype W] :
    p.value (copies (K := K) B C Empty Unit W) = p.value (diagC (K := K) B C W) := by
  apply p.value_reindex (Equiv.refl _) (fun _ => Equiv.ofUnique _ _)
    (fun _ => Equiv.funUnique Unit W)
  intro w x y
  simp [copies, diagC, placeC, diagonalCoeff, Equiv.funUnique, Equiv.piUnique, all_unit]
  split_ifs with h
  · exact (ite_eq_left h).symm
  · exact (ite_eq_right h).symm

private theorem value_copies_all (W : Type) [Fintype W] :
    p.value (copies (K := K) B C Unit Unit W) = p.value (diagAll (K := K) B C W) := by
  apply p.value_reindex (Equiv.refl _) (fun _ => Equiv.funUnique Unit W)
    (fun _ => Equiv.funUnique Unit W)
  intro w x y
  simp only [copies, diagAll, diagonalCoeff, Equiv.refl_apply]
  by_cases hx : ∀ b, x b PUnit.unit = w <;> by_cases hy : ∀ c, y c PUnit.unit = w <;>
    simp [Equiv.funUnique, Equiv.piUnique, all_unit, hx, hy]

theorem value_diagB_eq_logb (hmul : p.BinaryProductAdditive) (W : Type) [Fintype W] [Nonempty W] :
    p.value (diagB (K := K) B C W) =
      p.value (diagB (K := K) B C (Fin 2)) * Real.logb 2 (Fintype.card W) := by
  simpa only [value_copies_B] using value_copies_eq_logb p Unit Empty hmul W

theorem value_diagC_eq_logb (hmul : p.BinaryProductAdditive) (W : Type) [Fintype W] [Nonempty W] :
    p.value (diagC (K := K) B C W) =
      p.value (diagC (K := K) B C (Fin 2)) * Real.logb 2 (Fintype.card W) := by
  simpa only [value_copies_C] using value_copies_eq_logb p Empty Unit hmul W

theorem value_diagAll_eq_logb (hmul : p.BinaryProductAdditive) (W : Type) [Fintype W] [Nonempty W] :
    p.value (diagAll (K := K) B C W) =
      p.value (diagAll (K := K) B C (Fin 2)) * Real.logb 2 (Fintype.card W) := by
  simpa only [value_copies_all] using value_copies_eq_logb p Unit Unit hmul W

theorem value_diagC_two_nonneg (hmul : p.BinaryProductAdditive) :
    0 ≤ p.value (diagC (K := K) B C (Fin 2)) := by
  have h1 : p.value (diagC (K := K) B C (Fin 1)) = 0 := by
    simpa only [Fintype.card_fin, Nat.cast_one, Real.logb_one, mul_zero] using
      value_diagC_eq_logb p hmul (Fin 1)
  rw [← h1, ← value_copies_C, ← value_copies_C]
  exact value_copies_mono p Empty Unit (Fin.castLEEmb (by decide))

end PermutationStretch

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.BinPackingGames.Foundations.PCP.InitialGraph.vertexNonempty _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.noncentralGrid_nonempty _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1 _root_.OAI.LinearAlgebra.SpectralBooks.UniformDecorations.instNonemptyTag
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open MatrixMultiplication.Foundation
open scoped BigOperators Classical

section

open PermutationControl

variable {K : Type*} [CommSemiring K] {B C : Type} [Fintype B] [Fintype C]

variable {U J L Tag : Type} {X : B → Type} {Y : C → Type}
  [Fintype U] [Fintype J] [DecidableEq J] [Fintype Tag] [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]

theorem taggedWord_price_upper_a (a : SitePriceEval K B C) {E : ℝ}
    (hdiag : a.DiagonalControlBound E) [Nonempty Tag]
    (T : L → Tensor K U (∀ i, X i) (∀ i, Y i)) (s : J → L) (perm : Tag → Equiv.Perm J) :
    a.value (tagged (fun t y i => y i ∘ perm t) (wordProduct T s)) ≤
      a.value (wordProduct T s) + E * Real.logb 2 (Fintype.card Tag) := by
  exact (a.mono (tagged_siteRestriction_diagonal (wordProduct T s)
    (fun t _ y => y ∘ perm t))).trans (hdiag (Tag := Tag) _)

theorem taggedWord_price_upper_bc (a b c : SitePriceEval K B C) {E : ℝ}
    (hb : b.MonoGroupedC) (hc : c.MonoGroupedB) (hcSum : c.OrdinarySumBound E)
    [Fintype L] [Nonempty L] (T : L → Tensor K U (∀ i, X i) (∀ i, Y i)) (s : J → L)
    (perm : Tag → Equiv.Perm J)
    (hslice : let Z := tagged (fun t y i => y i ∘ perm t) (wordProduct T s)
      a.value Z ≤ b.value Z + c.value Z) :
    a.value (tagged (fun t y i => y i ∘ perm t) (wordProduct T s)) ≤
      b.value (wordProduct T s) + c.value (wordProduct T s) +
        E * (Fintype.card J : ℝ) * Real.logb 2 (Fintype.card L) := by
  classical
  let Z := tagged (fun t y i => y i ∘ perm t) (wordProduct T s)
  change a.value Z ≤ _ at hslice ⊢
  have hB : b.value Z ≤ b.value (wordProduct T s) :=
    hb (wordProduct T s) (groupedCMap (fun t y i => y i ∘ perm t))
  let G (q : J → L) (S : Tensor K (J → U) (∀ i, J → X i) (∀ i, J → Y i)) :
      Tensor K (Tag × (J → U)) (∀ i, J → X i) (∀ i, J → Y i) := fun u x y =>
    groupedBMap perm s q (fun v => S v.1 v.2 y) (u, x)
  let parts (q : J → L) := G q (wordProduct T q)
  have he : Z = fun u x y => ∑ q, parts q u x y :=
    funext fun u => funext fun x => funext fun y =>
      tagged_wordProduct_eq_groupedB_sum T s perm u x y
  obtain ⟨q, hq⟩ := hcSum parts
  rw [← he] at hq
  have hpart : c.value (parts q) ≤ c.value (wordProduct T s) := by
    by_cases hit : ∃ t, s ∘ (perm t).symm = q
    · obtain ⟨t, rfl⟩ := hit
      exact (hc _ (groupedBMap perm s _)).trans (c.mono (wordProduct_reorder_restriction T s _))
    · have hzero : parts q = G q (wordProduct T s) := by
        funext u x y
        have h : s ∘ (perm u.1).symm ≠ q := fun h => hit ⟨u.1, h⟩
        simp [parts, G, groupedBMap, h]
      rw [hzero]
      exact hc _ (groupedBMap perm s _)
  have hcard : Real.logb 2 (Fintype.card (J → L)) =
      (Fintype.card J : ℝ) * Real.logb 2 (Fintype.card L) := by
    simp [Real.logb_pow]
  rw [hcard] at hq
  calc
    a.value Z ≤ b.value Z + c.value Z := hslice
    _ ≤ b.value (wordProduct T s) +
        (c.value (wordProduct T s) + E * ((Fintype.card J : ℝ) * Real.logb 2 (Fintype.card L))) :=
      add_le_add hB (hq.trans (add_le_add_left hpart _))
    _ = _ := by ring

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

open MatrixMultiplication.Foundation
open scoped Classical
section
open PermutationStretch

variable {K : Type*} [Field K] {B C : Type} [Fintype B] [Fintype C]

theorem SitePriceEval.value_unit_eq_zero (p : SitePriceEval K B C) (hmul : p.BinaryProductAdditive) :
    p.value (fun (_ : Unit) (_ : B → Unit) (_ : C → Unit) => (1 : K)) = 0 := by
  let T : Tensor K Unit (B → Unit) (C → Unit) := fun _ _ _ => 1
  have hn : T ≠ 0 := by
    intro hz
    exact one_ne_zero (congrFun (congrFun (congrFun hz ()) (fun _ => ())) (fun _ => ()))
  have h : p.value T = p.value (SitePriceEval.splitProduct T T) := by
    apply p.value_reindex (Equiv.prodPUnit Unit).symm (fun _ => (Equiv.prodPUnit Unit).symm)
      (fun _ => (Equiv.prodPUnit Unit).symm)
    intros
    simp [T, SitePriceEval.splitProduct]
  rw [hmul T T hn hn] at h
  change p.value T = 0
  linarith

theorem SitePriceEval.MonoGroupedC.value_diagAll_eq_diagB {p : SitePriceEval K B C}
    (hg : p.MonoGroupedC) (W : Type) [Fintype W] :
    p.value (diagAll (K := K) B C W) = p.value (diagB (K := K) B C W) := by
  apply le_antisymm
  · let A := weightedRead (fun (z : W × (C → W)) => (z.1, (fun _ : C => ())))
        (fun z => diagonalCoeff (K := K) z.1 z.2)
    convert hg (diagB (K := K) B C W) A using 2
    all_goals try with_reducible_and_instances rfl
    funext v x y
    simp [A, weightedRead, diagAll, diagB, placeB, mul_comm]
  · let A := LinearMap.funLeft K K (fun (z : W × (C → Unit)) => (z.1, (fun _ : C => z.1)))
    convert hg (diagAll (K := K) B C W) A using 2
    all_goals try with_reducible_and_instances rfl
    funext v x y
    simp [A, diagAll, diagB, placeB, diagonalCoeff]

theorem SitePriceEval.MonoGroupedB.value_diagAll_eq_diagC {p : SitePriceEval K B C}
    (hg : p.MonoGroupedB) (W : Type) [Fintype W] :
    p.value (diagAll (K := K) B C W) = p.value (diagC (K := K) B C W) := by
  apply le_antisymm
  · let A := weightedRead (fun (z : W × (B → W)) => (z.1, (fun _ : B => ())))
        (fun z => diagonalCoeff (K := K) z.1 z.2)
    convert hg (diagC (K := K) B C W) A using 2
    all_goals try with_reducible_and_instances rfl
    rfl
  · let A := LinearMap.funLeft K K (fun (z : W × (B → Unit)) => (z.1, (fun _ : B => z.1)))
    convert hg (diagAll (K := K) B C W) A using 2
    all_goals try with_reducible_and_instances rfl
    funext v x y
    simp [A, diagAll, diagC, placeC, diagonalCoeff]

theorem SitePriceEval.MonoGroupedC.value_placeC_eq_zero {p : SitePriceEval K B C}
    (hg : p.MonoGroupedC) (hmul : p.BinaryProductAdditive)
    {U : Type} {Y : C → Type} [Fintype U] [∀ i, Fintype (Y i)]
    (Q : U → (∀ i, Y i) → K) (hQ : Q ≠ 0) : p.value (placeC B Q) = 0 := by
  let T : Tensor K Unit (B → Unit) (C → Unit) := fun _ _ _ => 1
  rw [← p.value_unit_eq_zero hmul]
  change p.value (placeC B Q) = p.value T
  apply le_antisymm
  · let A := weightedRead (fun _ : U × (∀ c, Y c) => ((), (fun _ : C => ())))
        (fun z => Q z.1 z.2)
    convert hg T A using 2
    all_goals try with_reducible_and_instances rfl
    funext v x y
    simp [A, weightedRead, T, placeC]
  · obtain ⟨u, y, hy⟩ : ∃ u y, Q u y ≠ 0 := by
      by_contra! hh
      exact hQ (funext fun u => funext (hh u))
    let A := weightedRead (fun _ : Unit × (C → Unit) => (u, y)) (fun _ => (Q u y)⁻¹)
    convert hg (placeC B Q) A using 2
    all_goals try with_reducible_and_instances rfl
    funext v x y
    simp [A, weightedRead, T, placeC, hy]

theorem SitePriceEval.MonoGroupedB.value_placeB_eq_zero {p : SitePriceEval K B C}
    (hg : p.MonoGroupedB) (hmul : p.BinaryProductAdditive)
    {U : Type} {X : B → Type} [Fintype U] [∀ i, Fintype (X i)]
    (P : U → (∀ i, X i) → K) (hP : P ≠ 0) : p.value (placeB C P) = 0 := by
  let T : Tensor K Unit (B → Unit) (C → Unit) := fun _ _ _ => 1
  rw [← p.value_unit_eq_zero hmul]
  change p.value (placeB C P) = p.value T
  apply le_antisymm
  · let A := weightedRead (fun _ : U × (∀ b, X b) => ((), (fun _ : B => ())))
        (fun z => P z.1 z.2)
    convert hg T A using 2
    all_goals try with_reducible_and_instances rfl
    funext v x y
    simp [A, weightedRead, T, placeB]
  · obtain ⟨u, x, hx⟩ : ∃ u x, P u x ≠ 0 := by
      by_contra! hh
      exact hP (funext fun u => funext (hh u))
    let A := weightedRead (fun _ : Unit × (B → Unit) => (u, x)) (fun _ => (P u x)⁻¹)
    convert hg (placeB C P) A using 2
    all_goals try with_reducible_and_instances rfl
    funext v x y
    simp [A, weightedRead, T, placeB, hx]

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Foundation PermutationStretch
open scoped Classical

variable {K : Type*} [Field K] {B C U : Type} [Fintype B] [Fintype C] [Fintype U]
  {X : B → Type} {Y : C → Type} [∀ b, Fintype (X b)] [∀ c, Fintype (Y c)]

theorem SitePriceEval.MonoGroupedC.groupRight_le {p : SitePriceEval K B C}
    (hp : p.MonoGroupedC) (T : Tensor K U (∀ b, X b) (∀ c, Y c)) :
    p.value (groupRight T) ≤ p.value T :=
  hp T (LinearMap.funLeft K K (Prod.fst : (U × (∀ c, Y c)) × (C → Unit) → U × (∀ c, Y c)))

theorem SitePriceEval.MonoGroupedB.groupLeft_le {p : SitePriceEval K B C}
    (hp : p.MonoGroupedB) (T : Tensor K U (∀ b, X b) (∀ c, Y c)) :
    p.value (groupLeft T) ≤ p.value T :=
  hp T (LinearMap.funLeft K K (Prod.fst : (U × (∀ b, X b)) × (B → Unit) → U × (∀ b, X b)))

theorem collapsed_slice_price_le (a b c : SitePriceEval K B C)
    (ha : a.BinaryProductAdditive) (hb : b.MonoGroupedC) (hc : c.MonoGroupedB)
    (T : Tensor K U (∀ b, X b) (∀ c, Y c)) (hT : T ≠ 0)
    (hagB : a.value (groupRight T) = b.value (groupRight T))
    (hagC : a.value (groupLeft T) = c.value (groupLeft T)) :
    a.value T ≤ b.value T + c.value T := by
  let P (p : U × (∀ c, Y c)) (x : ∀ b, X b) := T p.1 x p.2
  let Q (p : U × (∀ b, X b)) (y : ∀ c, Y c) := T p.1 p.2 y
  have hP : P ≠ 0 := fun h => hT (funext fun u => funext fun x => funext fun y =>
    congrFun (congrFun h (u, y)) x)
  have hQ : Q ≠ 0 := fun h => hT (funext fun u => funext fun x => funext fun y =>
    congrFun (congrFun h (u, x)) y)
  calc
    a.value T ≤ a.value (joinedPrivate P Q) := a.mono (siteRestriction_grouped_product T)
    _ = a.value (groupRight T) + a.value (groupLeft T) := value_joinedPrivate a ha P Q hP hQ
    _ = b.value (groupRight T) + c.value (groupLeft T) := by rw [hagB, hagC]
    _ ≤ b.value T + c.value T := add_le_add (hb.groupRight_le T) (hc.groupLeft_le T)

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open MatrixMultiplication.Foundation
open scoped Classical

section
open PermutationControl PermutationStretch

theorem SitePriceEval.diagonalControlBound_of_product {K : Type*} [Field K]
    {B C : Type} [Fintype B] [Fintype C] (p : SitePriceEval K B C)
    (hmul : p.BinaryProductAdditive) {E : ℝ} (hE : 0 ≤ E)
    (hdiag : ∀ (W : Type) [Fintype W] [Nonempty W],
      p.value (diagC (K := K) B C W) = E * Real.logb 2 (Fintype.card W)) :
    p.DiagonalControlBound E := by
  intro Tag U X Y _ _ _ _ _ T
  by_cases hz : T = 0
  · have leT : p.value (diagonalControl (Tag := Tag) T) ≤ p.value T := by
      apply p.mono
      refine ⟨fun _ _ => 0, fun _ _ _ => 0, fun _ _ _ => 0, ?_⟩
      funext u x y
      simp [Tensor.restrict, diagonalControl, hz]
    have hcard : (1 : ℝ) ≤ Fintype.card Tag := by exact_mod_cast Fintype.card_pos (α := Tag)
    exact leT.trans (le_add_of_nonneg_right (mul_nonneg hE (Real.logb_nonneg (by norm_num) hcard)))
  · let D := diagC (K := K) B C Tag
    have hre : p.value (diagonalControl (Tag := Tag) T) = p.value (SitePriceEval.splitProduct D T) := by
      apply p.value_reindex (Equiv.refl _) (fun b => (Equiv.uniqueProd (X b) Unit).symm)
        (fun _ => Equiv.refl _)
      intro u x y
      simp [D, SitePriceEval.splitProduct, diagonalControl, diagC, placeC, diagonalCoeff, ite_mul]
    rw [hre, hmul D T diagC_ne_zero hz, hdiag Tag, add_comm]

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.FinitePolyhedron.Voltage.deckAction _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

theorem missedPairs_lt_one (N : ℕ) (hN : 0 < N) :
    (N : ℝ)^2 * (1 - 1 / (N : ℝ))^(⌈3 * (N : ℝ) * Real.logb 2 (2 * (N : ℝ))⌉₊) < 1 := by
  let M := ⌈3 * (N : ℝ) * Real.logb 2 (2 * (N : ℝ))⌉₊
  change (N : ℝ)^2 * (1 - 1 / (N : ℝ))^M < 1
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  have hn' : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2' : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlog : 0 ≤ Real.log N := Real.log_nonneg hn'
  have hlogb : Real.log 2 + Real.log N ≤ Real.logb 2 (2 * (N : ℝ)) := by
    rw [Real.logb, Real.log_mul (by norm_num) hn.ne']
    apply (le_div_iff₀ hlog2).2
    exact mul_le_of_le_one_right (by positivity) hlog2'
  have hexp : 2 * Real.log N < (M : ℝ) / N := by
    apply (lt_div_iff₀ hn).2
    calc
      2 * Real.log N * N < 3 * (N : ℝ) * (Real.log 2 + Real.log N) := by
        nlinarith [mul_pos hn hlog2, mul_nonneg hn.le hlog]
      _ ≤ 3 * (N : ℝ) * Real.logb 2 (2 * (N : ℝ)) := by gcongr
      _ ≤ (M : ℝ) := Nat.le_ceil _
  have hbase : 0 ≤ 1 - 1 / (N : ℝ) := sub_nonneg.mpr ((div_le_one hn).mpr hn')
  calc
    (N : ℝ)^2 * (1 - 1 / (N : ℝ))^M ≤
        (N : ℝ)^2 * (Real.exp (-(1 / (N : ℝ))))^M := by
      gcongr
      linarith [Real.add_one_le_exp (-(1 / (N : ℝ)))]
    _ = Real.exp (Real.log ((N : ℝ)^2) - (M : ℝ) / N) := by
      rw [← Real.exp_nat_mul, sub_eq_add_neg, Real.exp_add, Real.exp_log (by positivity)]
      congr 2
      ring
    _ < 1 := by
      rw [Real.exp_lt_one_iff, Real.log_pow]
      norm_num at *
      linarith

theorem permutationCover_logb_le {R m N M : ℕ}
    (hR : 0 < R) (hm : 0 < m) (hN : 0 < N) (hM : 0 < M)
    (hwords : N ≤ R^m) (hcover : M ≤ ⌈3 * (N : ℝ) * Real.logb 2 (2 * (N : ℝ))⌉₊) :
    Real.logb 2 M ≤ m * Real.logb 2 R + Real.logb 2 (4 * (1 + Real.logb 2 R)) +
      Real.logb 2 m := by
  have base : (1 : ℝ) < 2 := by norm_num
  have hR1 : 1 ≤ (R : ℝ) := by exact_mod_cast hR
  have hm1 : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have hn1 : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have hlogR := Real.logb_nonneg base hR1
  have hlogN := Real.logb_nonneg base hn1
  have hnle : (N : ℝ) ≤ (R : ℝ)^m := by exact_mod_cast hwords
  have hlogs := Real.logb_le_logb_of_le base (by positivity) hnle
  rw [Real.logb_pow] at hlogs
  have htwice : Real.logb 2 (2 * (N : ℝ)) = 1 + Real.logb 2 N := by
    rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_self_eq_one (by norm_num)]
  have hceil := Nat.ceil_lt_add_one (by positivity : 0 ≤ 3 * (N : ℝ) * (1 + Real.logb 2 N))
  rw [htwice] at hcover
  have hM' : (M : ℝ) ≤ ⌈3 * (N : ℝ) * (1 + Real.logb 2 N)⌉₊ := by exact_mod_cast hcover
  have hfactor : 1 + Real.logb 2 N ≤ (1 + Real.logb 2 R) * m := by linarith
  have hMle : (M : ℝ) ≤ (R : ℝ)^m * (4 * (1 + Real.logb 2 R)) * m := by
    calc
      (M : ℝ) ≤ 3 * (N : ℝ) * (1 + Real.logb 2 N) + 1 := (hM'.trans hceil.le)
      _ ≤ 4 * (N : ℝ) * (1 + Real.logb 2 N) := by nlinarith [mul_nonneg (Nat.cast_nonneg N) hlogN]
      _ ≤ 4 * (R : ℝ)^m * ((1 + Real.logb 2 R) * m) :=
        mul_le_mul (by gcongr) hfactor (by positivity) (by positivity)
      _ = _ := by ring
  have h := Real.logb_le_logb_of_le base (by positivity) hMle
  rwa [Real.logb_mul (by positivity) (by positivity),
    Real.logb_mul (by positivity) (by positivity), Real.logb_pow] at h

open Filter
open scoped Topology

theorem tendsto_permutationCover_error (R : ℕ) :
    Tendsto (fun m : ℕ ↦ (Real.logb 2 (4 * (1 + Real.logb 2 R)) + Real.logb 2 m) / m)
      atTop (𝓝 0) := by
  have hlog : Tendsto (fun m : ℕ ↦ Real.logb 2 m / m) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (Real.tendsto_pow_logb_div_mul_add_atTop (b := 2) 1 0 1 one_ne_zero).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  simpa only [add_div, add_zero] using
    (tendsto_const_div_atTop_nhds_zero_nat (Real.logb 2 (4 * (1 + Real.logb 2 R)))).add hlog

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.BinPackingGames.Foundations.PCP.InitialGraph.vertexNonempty _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.FinitePolyhedron.Voltage.deckAction _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.noncentralGrid_nonempty _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1 _root_.OAI.LinearAlgebra.SpectralBooks.UniformDecorations.instNonemptyTag
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Finset

variable (G X : Type*) [Group G] [Fintype G] [Fintype X] [MulAction G X]
    [MulAction.IsPretransitive G X]

theorem card_smul_fiber_mul_card (x y : X) [DecidableEq X] :
    Fintype.card {g : G // g • x = y} * Fintype.card X = Fintype.card G := by
  classical
  have h (z : X) :
      Fintype.card {g : G // g • x = z} = Fintype.card {g : G // g • x = y} := by
    obtain ⟨t, ht⟩ := MulAction.exists_smul_eq G z y
    exact Fintype.card_congr ((Equiv.mulLeft t).subtypeEquiv (fun g => by
      change g • x = z ↔ (t * g) • x = y
      rw [mul_smul, ← ht]
      exact (MulAction.injective t).eq_iff.symm))
  have hsum := Fintype.card_congr (Equiv.sigmaFiberEquiv (fun g : G => g • x))
  rw [Fintype.card_sigma] at hsum
  simpa [h, mul_comm] using hsum

theorem exists_action_cover_of_missedPairs_lt_one [Nonempty X] (M : ℕ)
    (hM : (Fintype.card X : ℝ)^2 * (1 - 1 / (Fintype.card X : ℝ))^M < 1) :
    ∃ P : Finset G, P.card ≤ M ∧ ∀ x y : X, ∃ g ∈ P, g • x = y := by
  classical
  let N : ℝ := Fintype.card X
  let Q : ℝ := Fintype.card G
  have hN : 0 < N := by dsimp [N]; exact_mod_cast (Fintype.card_pos (α := X))
  have hQ : 0 < Q := by dsimp [Q]; exact_mod_cast (Fintype.card_pos (α := G))
  let misses (p : X × X) : Finset G := univ.filter (fun g => g • p.1 ≠ p.2)
  have hmisses (p : X × X) : ((misses p).card : ℝ) = Q * (1 - 1 / N) := by
    let good := Fintype.card {g : G // g • p.1 = p.2}
    have hgood : (good : ℝ) * N = Q := by
      dsimp [good, N, Q]
      exact_mod_cast card_smul_fiber_mul_card G X p.1 p.2
    have htotal : good + (misses p).card = Fintype.card G := by
      simpa [good, misses, Fintype.card_subtype] using
        (card_filter_add_card_filter_not (s := univ) (fun g : G => g • p.1 = p.2))
    have ht : (good : ℝ) + (misses p).card = Q := by dsimp [Q]; exact_mod_cast htotal
    field_simp [hN.ne']
    nlinarith [congrArg (fun t : ℝ => t * N) ht]
  let bad (p : X × X) : Finset (Fin M → G) := Fintype.piFinset (fun _ => misses p)
  have hbad (p : X × X) : ((bad p).card : ℝ) = (Q * (1 - 1 / N))^M := by
    rw [show (bad p).card = (misses p).card ^ M from Fintype.card_piFinset_const _ _, Nat.cast_pow,
      hmisses]
  have hcount : (((univ.biUnion bad).card : ℕ) : ℝ) ≤ N^2 * (Q * (1 - 1 / N))^M := by
    calc
      _ ≤ ((∑ p, (bad p).card : ℕ) : ℝ) := by exact_mod_cast card_biUnion_le
      _ = _ := by simp [Nat.cast_sum, hbad, Fintype.card_prod, N, pow_two]
  have hall : (univ.biUnion bad).card < Fintype.card (Fin M → G) := by
    have hp : 0 < Q^M := pow_pos hQ _
    change N^2 * (1 - 1 / N)^M < 1 at hM
    have hlt : (((univ.biUnion bad).card : ℕ) : ℝ) < Q^M := calc
      _ ≤ _ := hcount
      _ = (N^2 * (1 - 1 / N)^M) * Q^M := by rw [mul_pow]; ring
      _ < Q^M := by simpa using mul_lt_mul_of_pos_right hM hp
    rw [Fintype.card_pi_const]
    dsimp [Q] at hlt
    exact_mod_cast hlt
  obtain ⟨f, hf⟩ : ∃ f, f ∉ univ.biUnion bad := by
    by_contra! h
    exact (card_lt_iff_ne_univ _).mp hall (eq_univ_of_forall h)
  refine ⟨univ.image f, ?_, fun x y => ?_⟩
  · simpa using card_image_le (s := univ) (f := f)
  · have hxy : f ∉ bad (x,y) := fun h => hf (mem_biUnion.mpr ⟨(x,y), mem_univ _, h⟩)
    have hex : ∃ j, f j • x = y := by
      by_contra! h
      exact hxy (Fintype.mem_piFinset.mpr (fun i => mem_filter.mpr ⟨mem_univ _, h i⟩))
    obtain ⟨j, hj⟩ := hex
    exact ⟨f j, mem_image_of_mem f (mem_univ _), hj⟩

theorem exists_small_action_cover [Nonempty X] :
    ∃ P : Finset G,
      P.card ≤ ⌈3 * (Fintype.card X : ℝ) * Real.logb 2 (2 * (Fintype.card X : ℝ))⌉₊ ∧
      ∀ x y : X, ∃ g ∈ P, g • x = y :=
  exists_action_cover_of_missedPairs_lt_one G X _ (missedPairs_lt_one _ Fintype.card_pos)

open Filter
open scoped Topology

theorem exists_balanced_permutation_covers {R : ℕ} (hR : 0 < R) :
    ∃ P : (k : ℕ) → Finset (Equiv.Perm (Fin (R * k))),
      (∀ k (i j : BalancedWords R k), ∃ π ∈ P k, j.1 ∘ π = i.1) ∧
      Tendsto (fun k : ℕ => Real.logb 2 (P k).card / ((R : ℝ) * k)) atTop (𝓝 (Real.logb 2 R)) := by
  classical
  let W := BalancedWords R
  have hpos (k : ℕ) : 0 < Fintype.card (W k) := Nat.pos_of_mul_pos_right
    ((card_balancedWords_mul_factorial R k) ▸ Nat.factorial_pos _)
  let (k : ℕ) : Nonempty (W k) := Fintype.card_pos_iff.mp (hpos k)
  choose P hsize hcover using
    (fun k : ℕ => exists_small_action_cover (Equiv.Perm (Fin (R * k))) (W k))
  refine ⟨P, ?_, ?_⟩
  · intro k i j
    obtain ⟨π, hπ, eq⟩ := hcover k i j
    refine ⟨π, hπ, funext fun t => ?_⟩
    have ht := (congrArg (fun w : W k => w.1 (π t)) eq).symm
    change j.1 (π t) = i.1 (π.symm (π t)) at ht
    simpa using ht
  · have hlo (k : ℕ) : Fintype.card (W k) ≤ (P k).card := by
      let x : W k := Classical.choice (Fintype.card_pos_iff.mp (hpos k))
      have hsurj : Function.Surjective (fun p : P k => p.1 • x) := by
        intro y
        obtain ⟨p, hp, h⟩ := hcover k x y
        exact ⟨⟨p, hp⟩, h⟩
      simpa using Fintype.card_le_of_surjective _ hsurj
    have htop : Tendsto (fun k : ℕ => R * k) atTop atTop := by
      exact tendsto_atTop_mono (f := fun k : ℕ => k) (fun k => Nat.le_mul_of_pos_left k hR) tendsto_id
    have herr := (tendsto_permutationCover_error R).comp htop
    let A : ℝ := Real.logb 2 (4 * (1 + Real.logb 2 R))
    have hupper : Tendsto (fun k : ℕ => Real.logb 2 R +
        (A + Real.logb 2 (R * k : ℕ)) / (R * k : ℕ)) atTop (𝓝 (Real.logb 2 R)) := by
      simpa [A, Function.comp_def] using (tendsto_const_nhds (x := Real.logb 2 R)).add herr
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (tendsto_logb_card_balancedWords_div_length hR) hupper
    · filter_upwards with k
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hpos k)
        (by exact_mod_cast hlo k)
    · filter_upwards [eventually_gt_atTop 0] with k hk
      have hlen : 0 < (R : ℝ) * (k : ℝ) := by positivity
      have h := permutationCover_logb_le hR (Nat.mul_pos hR hk) (hpos k)
        ((hpos k).trans_le (hlo k)) (card_balancedWords_le R k) (hsize k)
      apply (div_le_iff₀ hlen).mpr
      push_cast at h ⊢
      dsimp only [A]
      field_simp
      linarith

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.BinPackingGames.Foundations.PCP.InitialGraph.vertexNonempty _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.noncentralGrid_nonempty _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1 _root_.OAI.LinearAlgebra.SpectralBooks.UniformDecorations.instNonemptyTag
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter Real
open scoped BigOperators Topology

theorem permutationStretch_sum_bound {R L : ℕ} (hR : 0 < R) (hL : 0 < L)
    {lam D E aX bcX : ℝ} (hlam : 0 ≤ lam)
    (a bc : Fin L → ℝ) (N M : ℕ → ℕ)
    (hincrement : bcX = aX + E * logb 2 R)
    (hN : Tendsto (fun k : ℕ ↦ logb 2 (N k) / ((R : ℝ) * k)) atTop (𝓝 (logb 2 R)))
    (hM : Tendsto (fun k : ℕ ↦ logb 2 (M k) / ((R : ℝ) * k)) atTop (𝓝 (logb 2 R)))
    (hselect : ∀ k : ℕ, 0 < k → ∃ (w : Fin (R * k) → Fin L) (z : ℝ),
      (R : ℝ) * k * (aX - D * logb 2 R) + (D + E) * logb 2 (N k) ≤
        z + D * ((R : ℝ) * k) * logb 2 L ∧
      z ≤ (∑ j, a (w j)) + E * logb 2 (M k) ∧
      z ≤ (∑ j, bc (w j)) + E * ((R : ℝ) * k) * logb 2 L) :
    ∃ i : Fin L, lam * aX + bcX ≤ lam * a i + bc i + ((lam + 1) * D + E) * logb 2 L := by
  classical
  have : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
  obtain ⟨i, _, hi⟩ := Finset.univ.exists_max_image (fun l => lam * a l + bc l)
    Finset.univ_nonempty
  refine ⟨i, ?_⟩
  let P := aX - D * logb 2 R
  let bound (k : ℕ) := (lam + 1) *
      (P + (D + E) * (logb 2 (N k) / ((R : ℝ) * k)) - D * logb 2 L) -
      lam * E * (logb 2 (M k) / ((R : ℝ) * k)) - E * logb 2 L
  have hbound : ∀ᶠ k : ℕ in atTop, bound k ≤ lam * a i + bc i := by
    filter_upwards [eventually_gt_atTop 0] with k hk
    obtain ⟨w, z, hlow, ha, hbc⟩ := hselect k hk
    have hlength : 0 < (R : ℝ) * k := by positivity
    have hwords : lam * (∑ j, a (w j)) + (∑ j, bc (w j)) ≤
        ((R : ℝ) * k) * (lam * a i + bc i) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      calc
        _ ≤ ∑ _j : Fin (R * k), (lam * a i + bc i) :=
          Finset.sum_le_sum fun j _ => hi (w j) (Finset.mem_univ _)
        _ = _ := by simp [mul_add]
    change (R : ℝ) * k * P + _ ≤ _ at hlow
    apply (mul_le_mul_iff_right₀ hlength).mp
    dsimp only [bound]
    have hcancel : (logb 2 (N k) / ((R : ℝ) * k)) * ((R : ℝ) * k) = logb 2 (N k) :=
      div_mul_cancel₀ _ hlength.ne'
    linarith only [hwords, hbc, mul_le_mul_of_nonneg_left ha hlam,
      mul_le_mul_of_nonneg_left hlow (show 0 ≤ lam + 1 by positivity),
      congrArg (fun x => lam * E * x) (div_mul_cancel₀ (logb 2 (M k)) hlength.ne'),
      congrArg (fun x => (lam + 1) * (D + E) * x) hcancel]
  have hlim : Tendsto bound atTop (𝓝 ((lam + 1) * (P + (D + E) * logb 2 R - D * logb 2 L) -
      lam * E * logb 2 R - E * logb 2 L)) := by
    dsimp only [bound]
    exact (((((hN.const_mul (D + E)).const_add P).sub_const (D * logb 2 L)).const_mul
      (lam + 1)).sub (hM.const_mul (lam * E))).sub_const _
  have hfinal := le_of_tendsto hlim hbound
  dsimp only [P] at hfinal
  linarith only [hfinal, hincrement]

theorem permutationStretch_sum_bound_of_covers {R L : ℕ} (hR : 0 < R) (hL : 0 < L)
    {lam D E aX bcX : ℝ} (hlam : 0 ≤ lam) (a bc : Fin L → ℝ)
    (hincrement : bcX = aX + E * logb 2 R)
    (hselect : ∀ k : ℕ, 0 < k → ∀ P : Finset (Equiv.Perm (Fin (R * k))),
      (∀ i j : BalancedWords R k, ∃ perm ∈ P, j.1 ∘ perm = i.1) →
      ∃ (w : Fin (R * k) → Fin L) (z : ℝ),
        (R : ℝ) * k * (aX - D * logb 2 R) +
            (D + E) * logb 2 (Fintype.card (BalancedWords R k)) ≤
          z + D * ((R : ℝ) * k) * logb 2 L ∧
        z ≤ (∑ j, a (w j)) + E * logb 2 P.card ∧
        z ≤ (∑ j, bc (w j)) + E * ((R : ℝ) * k) * logb 2 L) :
    ∃ i : Fin L, lam * aX + bcX ≤ lam * a i + bc i + ((lam + 1) * D + E) * logb 2 L := by
  obtain ⟨P, hcover, hlimit⟩ := exists_balanced_permutation_covers hR
  exact permutationStretch_sum_bound hR hL hlam a bc
    (fun k => Fintype.card (BalancedWords R k)) (fun k => (P k).card) hincrement
    (tendsto_logb_card_balancedWords_div_length hR) hlimit
    (fun k hk => hselect k hk (P k) (hcover k))

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.BinPackingGames.Foundations.PCP.InitialGraph.vertexNonempty _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.noncentralGrid_nonempty _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1 _root_.OAI.LinearAlgebra.SpectralBooks.UniformDecorations.instNonemptyTag
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open scoped Classical BigOperators
open MatrixMultiplication.Foundation

section

open PermutationStretch PermutationControl

variable {K : Type*} [CommSemiring K] {B C : Type} [Fintype B] [Fintype C]
    {X : B → Type} {Y : C → Type} [∀ b, Fintype (X b)] [∀ c, Fintype (Y c)]
    {R UB UC J W L Tag : Type} [Fintype R] [Fintype UB] [Fintype UC]
    [Fintype J] [DecidableEq J] [Fintype W] [Fintype L] [Nonempty L] [Fintype Tag] [Nonempty Tag]

omit [Nonempty L] [Nonempty Tag] in

theorem tagged_expansion_restriction (perm : Tag → Equiv.Perm J)
    (P : UB → (∀ h, X h) → K) (Q : UC → (∀ i, Y i) → K)
    (T : L → Tensor K (R × UB × UC) (∀ h, R × X h) (∀ i, R × Y i))
    (hsum : ∀ w u v (b : ∀ h, R × X h) (c : ∀ i, R × Y i),
      diagonalCoeff w (fun h => (b h).1) * diagonalCoeff w (fun i => (c i).1) *
        P u (fun h => (b h).2) * Q v (fun i => (c i).2) = ∑ l, T l (w, u, v) b c) :
    SiteRestriction (PermutationStretch.tagged (R := R) perm P Q) (fun u b c => ∑ s : J → L,
      PermutationControl.tagged (fun t d i => d i ∘ perm t) (wordProduct T s) u b c) := by
  let center (a : Tag × (J → R) × (J → UB) × (J → UC)) :=
    (a.1, fun j => (a.2.1 j, a.2.2.1 j, a.2.2.2 j))
  let left (h : B) (b : (J → R) × (J → X h)) := fun j => (b.1 j, b.2 j)
  let right (i : C) (c : (J → R) × (J → Y i)) := fun j => (c.1 j, c.2 j)
  let S := fun u b c => ∑ s : J → L,
    PermutationControl.tagged (fun t d i => d i ∘ perm t) (wordProduct T s) u b c
  have h : PermutationStretch.tagged (R := R) perm P Q =
      Tensor.pullback center (fun b h => left h (b h)) (fun c i => right i (c i)) S :=
    funext fun a => funext fun b => funext fun c => tagged_sharedPower_eq_sum_wordProduct perm P Q T hsum a b c
  change SiteRestriction _ S
  rw [h]
  exact siteRestriction_pullback center left right S

theorem exists_stretch_word (a b c : SitePriceEval K B C) {D E : ℝ}
    (haSum : a.OrdinarySumBound D) (haDiag : a.DiagonalControlBound E)
    (hb : b.MonoGroupedC) (hc : c.MonoGroupedB) (hcSum : c.OrdinarySumBound E)
    (word : W ↪ (J → R)) (perm : Tag → Equiv.Perm J) (hcover : ∀ i j, ∃ t, word j ∘ perm t = word i)
    (P : UB → (∀ h, X h) → K) (Q : UC → (∀ i, Y i) → K)
    (T : L → Tensor K (R × UB × UC) (∀ h, R × X h) (∀ i, R × Y i))
    (hsum : ∀ w u v (x : ∀ h, R × X h) (y : ∀ i, R × Y i),
      diagonalCoeff w (fun h => (x h).1) * diagonalCoeff w (fun i => (y i).1) *
        P u (fun h => (x h).2) * Q v (fun i => (y i).2) = ∑ l, T l (w, u, v) x y)
    (hslice : ∀ s : J → L,
      let Z := PermutationControl.tagged (fun t d i => d i ∘ perm t) (wordProduct T s)
      a.value Z ≤ b.value Z + c.value Z) :
    ∃ (s : J → L) (z : ℝ),
      a.value (independent (W := W) (M := J) P Q) ≤ z + D * Fintype.card J * Real.logb 2 (Fintype.card L) ∧
      z ≤ a.value (wordProduct T s) + E * Real.logb 2 (Fintype.card Tag) ∧
      z ≤ b.value (wordProduct T s) + c.value (wordProduct T s) +
        E * Fintype.card J * Real.logb 2 (Fintype.card L) := by
  let Z (s : J → L) := PermutationControl.tagged (fun t d i => d i ∘ perm t) (wordProduct T s)
  have hlower := a.mono (independent_restriction word perm hcover P Q)
  have hexpand := a.mono (tagged_expansion_restriction perm P Q T hsum)
  obtain ⟨s, hs⟩ := haSum Z
  refine ⟨s, a.value (Z s), ?_, taggedWord_price_upper_a a haDiag T s perm,
    taggedWord_price_upper_bc a b c hb hc hcSum T s perm (hslice s)⟩
  exact (hlower.trans hexpand).trans (by simpa [Real.logb_pow, mul_assoc] using hs)

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open MatrixMultiplication.Foundation
open scoped BigOperators Classical

section
open PermutationStretch PermutationControl

variable {K : Type*} [Field K] {B C : Type} [Fintype B] [Fintype C]

private theorem private_slice_le (a b c : SitePriceEval K B C) (ha : a.BinaryProductAdditive)
    (hb : b.MonoGroupedC) (hc : c.MonoGroupedB) (hagB : b.AgreesB a) (hagC : c.AgreesC a)
    {U : Type} {X : B → Type} {Y : C → Type} [Fintype U] [∀ b, Fintype (X b)] [∀ c, Fintype (Y c)]
    (T : Tensor K U (∀ b, X b) (∀ c, Y c)) (h : T ≠ 0) : a.value T ≤ b.value T + c.value T := by
  apply collapsed_slice_price_le a b c ha hb hc T h
  · apply (hagB (fun (p : U × (∀ c, Y c)) x => T p.1 x p.2) ?_).symm
    exact fun hz => h (funext fun u => funext fun x => funext fun y => congrFun (congrFun hz (u,y)) x)
  · apply (hagC (fun (p : U × (∀ b, X b)) y => T p.1 p.2 y) ?_).symm
    exact fun hz => h (funext fun u => funext fun x => funext fun y => congrFun (congrFun hz (u,x)) y)

theorem permutationStretch_ordinary_sum {R L : ℕ} (hR : 0 < R) (hL : 0 < L)
    {lam D E : ℝ} (hlam : 0 ≤ lam) (hE : 0 ≤ E)
    (a b c : SitePriceEval K B C) (ha : a.BinaryProductAdditive)
    (hwordA : a.WordProductAdditive) (hwordB : b.WordProductAdditive) (hwordC : c.WordProductAdditive)
    (hsumA : a.OrdinarySumBound D) (hsumC : c.OrdinarySumBound E)
    (hb : b.MonoGroupedC) (hc : c.MonoGroupedB) (hagB : b.AgreesB a) (hagC : c.AgreesC a)
    (hdiagB : ∀ (W : Type) [Fintype W] [Nonempty W],
      a.value (diagB (K := K) B C W) = D * Real.logb 2 (Fintype.card W))
    (hdiagC : ∀ (W : Type) [Fintype W] [Nonempty W],
      a.value (diagC (K := K) B C W) = E * Real.logb 2 (Fintype.card W))
    (hdiag : a.value (diagAll (K := K) B C (Fin R)) = D * Real.logb 2 R)
    {U V : Type} {X : B → Type} {Y : C → Type} [Fintype U] [Fintype V]
    [∀ b, Fintype (X b)] [∀ c, Fintype (Y c)]
    (P : U → (∀ b, X b) → K) (Q : V → (∀ c, Y c) → K) (hP : P ≠ 0) (hQ : Q ≠ 0)
    (T : Fin L → Tensor K (Fin R × U × V) (∀ b, Fin R × X b) (∀ c, Fin R × Y c))
    (hT : ∀ l, T l ≠ 0)
    (hsum : sharedTarget (R := Fin R) P Q = ∑ l, T l)
    (hinc : let S := sharedTarget (R := Fin R) P Q
      b.value S + c.value S = a.value S + E * Real.logb 2 R) :
    let S := sharedTarget (R := Fin R) P Q
    ∃ l, lam * a.value S + (b.value S + c.value S) ≤
      lam * a.value (T l) + (b.value (T l) + c.value (T l)) + ((lam + 1) * D + E) * Real.logb 2 L := by
  let : Nonempty (Fin R) := ⟨⟨0, hR⟩⟩
  let : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
  apply permutationStretch_sum_bound_of_covers hR hL hlam (fun l => a.value (T l))
    (fun l => b.value (T l) + c.value (T l)) hinc
  intro k _ tags htags
  let W := BalancedWords R k
  have hw : 0 < Fintype.card W := Nat.pos_of_mul_pos_right
    ((card_balancedWords_mul_factorial R k) ▸ Nat.factorial_pos _)
  let nw : Nonempty W := Fintype.card_pos_iff.mp hw
  let word : W ↪ (Fin (R * k) → Fin R) := ⟨Subtype.val, Subtype.val_injective⟩
  let perm : tags → Equiv.Perm (Fin (R * k)) := Subtype.val
  have cover (i j : W) : ∃ t : tags, word j ∘ perm t = word i := by
    obtain ⟨t, ht, he⟩ := htags i j
    exact ⟨⟨t, ht⟩, he⟩
  let : Nonempty tags := (cover nw.some nw.some).elim (fun t _ => ⟨t⟩)
  have he w u v x y := congrFun (congrFun (congrFun hsum (w, u, v)) x) y
  obtain ⟨s, z, hlow, hua, hubc⟩ := exists_stretch_word a b c hsumA
    (a.diagonalControlBound_of_product ha hE hdiagC) hb hc hsumC word perm cover P Q T
    (fun w u v x y => by simpa [sharedTarget, Finset.sum_apply] using he w u v x y)
    (fun s => private_slice_le a b c ha hb hc hagB hagC _
      (tagged_permutations_ne_zero perm _ (wordProduct_ne_zero T hT s)))
  have hlowval := value_independent_eq_sharedTarget_sub (R := Fin R) (M := Fin (R * k)) (W := W)
    a ha hwordA P Q hP hQ (by simpa using hdiag) (hdiagB W) (hdiagC W)
  rw [hlowval] at hlow
  refine ⟨s, z, ?_, ?_, ?_⟩
  · simpa only [W, Fintype.card_fin, Nat.cast_mul] using hlow
  · simpa only [hwordA T hT, Fintype.card_coe] using hua
  · simpa only [hwordB T hT, hwordC T hT, Finset.sum_add_distrib, Fintype.card_fin,
      Nat.cast_mul] using hubc

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.BinPackingGames.Foundations.PCP.InitialGraph.vertexNonempty _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.noncentralGrid_nonempty _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1 _root_.OAI.LinearAlgebra.SpectralBooks.UniformDecorations.instNonemptyTag
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open scoped BigOperators Classical
open MatrixMultiplication.Foundation

section
open PermutationStretch

variable {K : Type*} [Field K] {B C : Type} [Fintype B] [Fintype C]

theorem permutationStretch_of_collapses {R L : ℕ} (hR : 0 < R) (hL : 0 < L)
    {lam : ℝ} (hlam : 0 ≤ lam) (a b c : SitePriceEval K B C)
    (ha : a.BinaryProductAdditive) (hb : b.BinaryProductAdditive) (hc : c.BinaryProductAdditive)
    (haSum : a.OrdinarySumBound (a.value (diagAll (K := K) B C (Fin 2))))
    (hcSum : c.OrdinarySumBound (c.value (diagAll (K := K) B C (Fin 2))))
    (hbc : b.MonoGroupedC) (hcb : c.MonoGroupedB) (hagB : b.AgreesB a) (hagC : c.AgreesC a)
    (hD : a.value (diagAll (K := K) B C (Fin 2)) = a.value (diagB (K := K) B C (Fin 2)))
    {U V : Type} {X : B → Type} {Y : C → Type} [Fintype U] [Fintype V]
    [∀ b, Fintype (X b)] [∀ c, Fintype (Y c)]
    (P : U → (∀ b, X b) → K) (Q : V → (∀ c, Y c) → K) (hP : P ≠ 0) (hQ : Q ≠ 0)
    (T : Fin L → Tensor K (Fin R × U × V) (∀ b, Fin R × X b) (∀ c, Fin R × Y c))
    (hT : ∀ l, T l ≠ 0) (hsum : sharedTarget (R := Fin R) P Q = ∑ l, T l) :
    let S := sharedTarget (R := Fin R) P Q
    let D := a.value (diagAll (K := K) B C (Fin 2))
    let E := a.value (diagC (K := K) B C (Fin 2))
    ∃ l, lam * a.value S + (b.value S + c.value S) ≤
      lam * a.value (T l) + (b.value (T l) + c.value (T l)) + ((lam + 1) * D + E) * Real.logb 2 L := by
  let : Nonempty (Fin R) := ⟨⟨0,hR⟩⟩
  have diagNZ {I W : Type} [Nonempty W] : diagonalCoeff (K := K) (B := I) (W := W) ≠ 0 := by
    intro hz
    let w := Classical.arbitrary W
    simpa [diagonalCoeff] using congrFun (congrFun hz w) (fun _ => w)
  have bdiag (W : Type) [Fintype W] [Nonempty W] :
      b.value (diagAll (K := K) B C W) = a.value (diagB (K := K) B C W) :=
    (hbc.value_diagAll_eq_diagB W).trans (hagB _ diagNZ)
  have cdiag (W : Type) [Fintype W] [Nonempty W] :
      c.value (diagAll (K := K) B C W) = a.value (diagC (K := K) B C W) :=
    (hcb.value_diagAll_eq_diagC W).trans (hagC _ diagNZ)
  rw [cdiag (Fin 2)] at hcSum
  apply permutationStretch_ordinary_sum hR hL hlam (value_diagC_two_nonneg a ha) a b c ha
    (a.wordProductAdditive_of_binaryProductAdditive ha) (b.wordProductAdditive_of_binaryProductAdditive hb)
    (c.wordProductAdditive_of_binaryProductAdditive hc) haSum hcSum hbc hcb hagB hagC
    (fun W _ _ => hD ▸ value_diagB_eq_logb a ha W) (fun W _ _ => value_diagC_eq_logb a ha W)
    (by simpa only [Fintype.card_fin] using value_diagAll_eq_logb a ha (Fin R)) P Q hP hQ T hT hsum
  simpa only [Fintype.card_fin] using sharedTarget_increment (R := Fin R) a b c ha hb hc P Q hP hQ
    (value_diagAll_eq_logb a ha (Fin R))
    ((bdiag (Fin R)).trans (hD ▸ value_diagB_eq_logb a ha (Fin R)))
    ((cdiag (Fin R)).trans (value_diagC_eq_logb a ha (Fin R))) (hagB P hP)
    (hbc.value_placeC_eq_zero hb Q hQ) (hcb.value_placeB_eq_zero hc P hP) (hagC Q hQ)

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.BinPackingGames.Foundations.PCP.InitialGraph.vertexNonempty _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedAddMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.noncentralGrid_nonempty _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1 _root_.OAI.LinearAlgebra.SpectralBooks.UniformDecorations.instNonemptyTag
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open MatrixMultiplication.Foundation
open scoped BigOperators Classical

namespace SiteTensor
open BookFactors PermutationStretch SitePriceEval

variable {K : Type*} [Field K] {B C O : Type} [Fintype B] [Fintype C] [Fintype O]

theorem ClassOrdinarySum.stretch_in_format {a b c : NonzeroProduct.{0} (BookSite B C ⊕ O) K →+ ℝ}
    (ha : IsSpectralPrice unit_le_nonzeroClass a) (hb : IsSpectralPrice unit_le_nonzeroClass b)
    (hc : IsSpectralPrice unit_le_nonzeroClass c) {lam : ℝ} (hlam : 0 ≤ lam)
    (hbc : (ofSupportedClassPrice b hb).MonoGroupedC) (hcb : (ofSupportedClassPrice c hc).MonoGroupedB)
    (hagB : ∀ P : PrivateData K B, b (P.left O C) = a (P.left O C))
    (hagC : ∀ Q : PrivateData K C, c (Q.right O B) = a (Q.right O B))
    (hD : a (jointDiagonal K B C O) = a ((privateDiagonal K B).left O C))
    {R L : ℕ} (hR : 0 < R) (P : PrivateData K B) (Q : PrivateData K C) (Z : Fin L → _)
    {A : NonzeroProduct.{0} (BookSite B C ⊕ O) K}
    (hformat : ofRaw (Raw.withTrivial O (bookRaw (sharedTarget (R := Fin R) P.coeff Q.coeff))) = classOfProduct A)
    (hs : ClassOrdinarySum A L Z) :
    ∃ l, (lam • a + b + c) A ≤ (lam • a + b + c) (Z l) +
      ((lam + 1) * a ((privateDiagonal K B).left O C) + a ((privateDiagonal K C).right O B)) * Real.logb 2 L := by
  let ap := ofSupportedClassPrice a ha
  let bp := ofSupportedClassPrice b hb
  let cp := ofSupportedClassPrice c hc
  let S := sharedTarget (R := Fin R) P.coeff Q.coeff
  let H := lam • a + b + c
  have hB : bp.AgreesB ap := by
    intro U X _ _ T hn
    let p : PrivateData K B := ⟨U, X, inferInstance, inferInstance, T, hn⟩
    exact (ofSupportedClassPrice_agrees b hb _ (p.left O C) rfl).trans
      ((hagB p).trans (ofSupportedClassPrice_agrees a ha _ (p.left O C) rfl).symm)
  have hC : cp.AgreesC ap := by
    intro U Y _ _ T hn
    let q : PrivateData K C := ⟨U, Y, inferInstance, inferInstance, T, hn⟩
    exact (ofSupportedClassPrice_agrees c hc _ (q.right O B) rfl).trans
      ((hagC q).trans (ofSupportedClassPrice_agrees a ha _ (q.right O B) rfl).symm)
  have hdAll : ap.value (diagAll (K := K) B C (Fin 2)) = a (jointDiagonal K B C O) :=
    ofSupportedClassPrice_agrees a ha _ _ rfl
  have hdB : ap.value (diagB (K := K) B C (Fin 2)) = a ((privateDiagonal K B).left O C) :=
    ofSupportedClassPrice_agrees a ha _ _ rfl
  have hdC : ap.value (diagC (K := K) B C (Fin 2)) = a ((privateDiagonal K C).right O B) :=
    ofSupportedClassPrice_agrees a ha _ _ rfl
  apply hs.exists_selected_of_book_format S hformat H
    (fun {x y} hxy => add_le_add (add_le_add (mul_le_mul_of_nonneg_left (ha.mono hxy) hlam) (hb.mono hxy)) (hc.mono hxy))
    (fun T => lam * ap.value T + (bp.value T + cp.value T))
  · intro T t ht
    change lam * (ofSupportedClassPrice a ha).value T +
      ((ofSupportedClassPrice b hb).value T + (ofSupportedClassPrice c hc).value T) = lam * a t + b t + c t
    rw [ofSupportedClassPrice_agrees a ha T t ht, ofSupportedClassPrice_agrees b hb T t ht,
      ofSupportedClassPrice_agrees c hc T t ht, add_assoc]
  · exact add_nonneg (mul_nonneg (by positivity) (ha.nonneg _)) (ha.nonneg _)
  · intro N hN T hT he
    have hh := permutationStretch_of_collapses hR hN hlam ap bp cp
      (ofSupportedClassPrice_binaryProductAdditive a ha) (ofSupportedClassPrice_binaryProductAdditive b hb)
      (ofSupportedClassPrice_binaryProductAdditive c hc) (ofSupportedClassPrice_ordinarySumBound_diagAll a ha)
      (ofSupportedClassPrice_ordinarySumBound_diagAll c hc) hbc hcb hB hC (hdAll.trans (hD.trans hdB.symm))
      P.coeff Q.coeff P.coeff_ne Q.coeff_ne T hT he
    obtain ⟨i, hi⟩ := hh
    exact ⟨i, by simpa only [hdAll, hD, hdC] using hi⟩

theorem ClassOrdinarySum.stretch {a b c : NonzeroProduct.{0} (BookSite B C ⊕ O) K →+ ℝ}
    (ha : IsSpectralPrice unit_le_nonzeroClass a) (hb : IsSpectralPrice unit_le_nonzeroClass b)
    (hc : IsSpectralPrice unit_le_nonzeroClass c) {lam : ℝ} (hlam : 0 ≤ lam)
    (hbc : (ofSupportedClassPrice b hb).MonoGroupedC) (hcb : (ofSupportedClassPrice c hc).MonoGroupedB)
    (hagB : ∀ P : PrivateData K B, b (P.left O C) = a (P.left O C))
    (hagC : ∀ Q : PrivateData K C, c (Q.right O B) = a (Q.right O B))
    (hD : a (jointDiagonal K B C O) = a ((privateDiagonal K B).left O C))
    {k L : ℕ} (P : PrivateData K B) (Q : PrivateData K C) (Z : Fin L → _)
    (hs : ClassOrdinarySum (k • jointDiagonal K B C O + P.left O C + Q.right O B) L Z) :
    let A := k • jointDiagonal K B C O + P.left O C + Q.right O B
    ∃ l, (lam • a + b + c) A ≤ (lam • a + b + c) (Z l) +
      ((lam + 1) * a ((privateDiagonal K B).left O C) + a ((privateDiagonal K C).right O B)) * Real.logb 2 L := by
  exact ClassOrdinarySum.stretch_in_format ha hb hc hlam hbc hcb hagB hagC hD
    (R := 2^k) (by positivity) P Q Z (congrArg classOfProduct (bookProduct_sharedTarget (O := O) k P Q)) hs

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.BinPackingGames.Foundations.PCP.InitialGraph.vertexNonempty _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.noncentralGrid_nonempty _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1 _root_.OAI.LinearAlgebra.SpectralBooks.UniformDecorations.instNonemptyTag
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

namespace SiteTensor.BookFactors

open SitePriceEval

variable {K : Type*} [Field K] {B C O : Type} [Fintype B] [Fintype C] [Fintype O]

theorem doubling_of_grouped_prices
    (a b c : NonzeroProduct.{0} (BookSite B C ⊕ O) K →+ ℝ)
    (ha : IsSpectralPrice unit_le_nonzeroClass a)
    (hb : IsSpectralPrice unit_le_nonzeroClass b)
    (hc : IsSpectralPrice unit_le_nonzeroClass c)
    (hbc : (ofSupportedClassPrice b hb).MonoGroupedC)
    (hcb : (ofSupportedClassPrice c hc).MonoGroupedB)
    (hagB : ∀ p : PrivateData K B, b (p.left O C) = a (p.left O C))
    (hagC : ∀ q : PrivateData K C, c (q.right O B) = a (q.right O B))
    (hD : a (jointDiagonal K B C O) = a ((privateDiagonal K B).left O C))
    (hpos : 0 < a ((privateDiagonal K B).left O C))
    (lam : ℝ) (hlam : 0 ≤ lam) :
    ∃ g : NonzeroProduct.{0} (BookSite B C ⊕ O) K →+ ℝ, IsSpectralPrice unit_le_nonzeroClass g ∧
      (∀ t, g t ≤ (lam • a + b + c) t) ∧
      (∀ p : PrivateData K B, g (p.left O C) = (lam • a + b + c) (p.left O C)) ∧
      (∀ q : PrivateData K C, g (q.right O B) = (lam • a + b + c) (q.right O B)) ∧
      g (jointDiagonal K B C O) = (lam • a + b + c) (jointDiagonal K B C O) :=
  doubling_of_class_stretch (strictSpectralComparison _ _) a b c ha hb hc lam hlam hpos (hagB _)
    (fun _ p q Z hs => ClassOrdinarySum.stretch ha hb hc hlam hbc hcb hagB hagC hD p q Z hs)

end SiteTensor.BookFactors

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.FinitePolyhedron.Voltage.deckAction _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open MatrixMultiplication.Foundation
open scoped Classical

namespace SitePriceEval

variable {K : Type*} [Field K] {B C : Type} [Fintype B] [Fintype C]
  (p : SitePriceEval K B C)

theorem monoGroupedC_iff_groupingInvariant : p.MonoGroupedC ↔ p.GroupingInvariantC := by
  constructor
  · intro hp U X Y _ _ _ T
    apply le_antisymm (hp.groupRight_le T)
    exact hp (groupRight T) (LinearMap.funLeft K K
      (fun t : U × (∀ c, Y c) => (t, fun _ : C => ())))
  · intro hinv U V X Y Y' _ _ _ _ _ T A
    rw [← hinv (fun v x y => A (fun t => T t.1 x t.2) (v, y)), ← hinv T]
    apply p.mono
    apply siteRestriction_central_map _ _ (LinearMap.toMatrix' A)
    intro v x _
    exact congrFun (A.toMatrix'_mulVec (fun t => T t.1 x t.2)) v

theorem monoGroupedB_iff_groupingInvariant : p.MonoGroupedB ↔ p.GroupingInvariantB := by
  constructor
  · intro hp U X Y _ _ _ T
    apply le_antisymm (hp.groupLeft_le T)
    exact hp (groupLeft T) (LinearMap.funLeft K K
      (fun t : U × (∀ b, X b) => (t, fun _ : B => ())))
  · intro hinv U V X X' Y _ _ _ _ _ T A
    rw [← hinv (fun v x y => A (fun t => T t.1 t.2 y) (v, x)), ← hinv T]
    apply p.mono
    apply siteRestriction_central_map _ _ (LinearMap.toMatrix' A)
    intro v _ y
    exact congrFun (A.toMatrix'_mulVec (fun t => T t.1 t.2 y)) v

end SitePriceEval

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.BinPackingGames.Foundations.PCP.InitialGraph.vertexNonempty _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedAddMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.noncentralGrid_nonempty _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1 _root_.OAI.LinearAlgebra.SpectralBooks.UniformDecorations.instNonemptyTag
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_add _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_nsmul _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_single _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_unitChord _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.left_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.left_unit _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.right_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.right_unit _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_coeff_ne_zero_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_restricts_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Relocation.MovingTensor.ofPower_grouped _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Relocation.MovingTensor.ofRaw_grouped _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_embedOldProduct _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_intervalWire _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.contractNew_coeff_sum _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutRank_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_le_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_one _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.pullbackSpectrum_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

section

open Foundation SiteTensor
open scoped Classical

variable {K : Type*} [Field K] {B C O : Type} [Fintype B] [Fintype C] [Fintype O]

private theorem supported_group_price {S : Type} [Fintype S] [Nonempty S]
    (g : NonzeroProduct.{0} (S ⊕ O) K →+ ℝ) (hg : IsSpectralPrice unit_le_nonzeroClass g)
    (T : Raw.{0} S K) (σ : S → S)
    (hwire : ∀ i, σ i ≠ i → classPrice g (ofRaw ((Raw.diagonal (Fin 2) K (Fin 2)).group
      ![.inl (σ i), .inl i])) = 0) :
    classPrice g (ofRaw (Raw.withTrivial O (T.group σ))) =
      classPrice g (ofRaw (Raw.withTrivial O T)) := by
  rcases hg with rfl | ⟨φ, c, hc, rfl⟩
  · simp
  · rw [← ofRaw_eq_iff.mpr (T.group_support_equivalent σ O),
      ← ofRaw_eq_iff.mpr (T.group_inl_equivalent O)]
    simp only [classPrice_scaled_log]
    apply rawLogPrice_eq_of_collapsed φ c hc.le T (fun i => Sum.inl (σ i)) Sum.inl
    intro i
    by_cases hi : σ i = i
    · rw [hi]
      exact rawWireDistance_self φ c hc.le _
    · simpa only [rawWireDistance, rawLogPrice, classPrice_scaled_log] using hwire i hi

private theorem supported_eq_of_equivalent {S : Type} [Fintype S] [Nonempty S]
    (g : NonzeroProduct.{0} (S ⊕ O) K →+ ℝ) {T U : Raw.{0} S K} (h : T.Equivalent U) :
    classPrice g (ofRaw (Raw.withTrivial O T)) = classPrice g (ofRaw (Raw.withTrivial O U)) :=
  congrArg (classPrice g) (congrArg (withTrivialHom O) (ofRaw_eq_iff.mpr h))

variable (g : NonzeroProduct.{0} (BookSite B C ⊕ O) K →+ ℝ)
  (hg : IsSpectralPrice unit_le_nonzeroClass g)

theorem wireCollapseC_monoGroupedC (h : WireCollapseC g) :
    (SitePriceEval.ofSupportedClassPrice g hg).MonoGroupedC := by
  apply (SitePriceEval.monoGroupedC_iff_groupingInvariant _).2
  intro U X Y _ _ _ T
  change classPrice g (ofRaw (Raw.withTrivial O (bookRaw (groupRight T)))) = _
  rw [← supported_eq_of_equivalent g (bookRaw_group_collapseRight T)]
  apply supported_group_price g hg
  rintro (u | (b | c)) hi
  · cases u
    exact (hi rfl).elim
  · exact (hi rfl).elim
  · exact h c

theorem wireCollapseB_monoGroupedB (h : WireCollapseB g) :
    (SitePriceEval.ofSupportedClassPrice g hg).MonoGroupedB := by
  apply (SitePriceEval.monoGroupedB_iff_groupingInvariant _).2
  intro U X Y _ _ _ T
  change classPrice g (ofRaw (Raw.withTrivial O (bookRaw (groupLeft T)))) = _
  rw [← supported_eq_of_equivalent g (bookRaw_group_collapseLeft T)]
  apply supported_group_price g hg
  rintro (u | (b | c)) hi
  · cases u
    exact (hi rfl).elim
  · exact h b
  · exact (hi rfl).elim

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.BinPackingGames.Foundations.PCP.InitialGraph.vertexNonempty _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.noncentralGrid_nonempty _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1 _root_.OAI.LinearAlgebra.SpectralBooks.UniformDecorations.instNonemptyTag
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

namespace SiteTensor.BookFactors

theorem doubling {K : Type*} [Field K] {B C O : Type} [Fintype B] [Fintype C] [Fintype O]
    [Nonempty B] [Nonempty C]
    (a b c : NonzeroProduct.{0} (BookSite B C ⊕ O) K →+ ℝ)
    (ha : IsSpectralPrice unit_le_nonzeroClass a)
    (hb : IsSpectralPrice unit_le_nonzeroClass b)
    (hc : IsSpectralPrice unit_le_nonzeroClass c)
    (hbc : WireCollapseC b)
    (hagB : ∀ p : PrivateData K B, b (p.left O C) = a (p.left O C))
    (hcb : WireCollapseB c)
    (hagC : ∀ q : PrivateData K C, c (q.right O B) = a (q.right O B))
    (hD : a (jointDiagonal K B C O) = a ((privateDiagonal K B).left O C))
    (hpos : 0 < a ((privateDiagonal K B).left O C))
    (lam : ℝ) (hlam : 0 ≤ lam) :
    ∃ g : NonzeroProduct.{0} (BookSite B C ⊕ O) K →+ ℝ, IsSpectralPrice unit_le_nonzeroClass g ∧
      (∀ t, g t ≤ (lam • a + b + c) t) ∧
      (∀ p : PrivateData K B, g (p.left O C) = (lam • a + b + c) (p.left O C)) ∧
      (∀ q : PrivateData K C, g (q.right O B) = (lam • a + b + c) (q.right O B)) ∧
      g (jointDiagonal K B C O) = (lam • a + b + c) (jointDiagonal K B C O) :=
  doubling_of_grouped_prices a b c ha hb hc (wireCollapseC_monoGroupedC b hb hbc)
    (wireCollapseB_monoGroupedB c hc hcb) hagB hagC hD hpos lam hlam

end SiteTensor.BookFactors

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.BinPackingGames.Foundations.PCP.InitialGraph.vertexNonempty _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.noncentralGrid_nonempty _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1 _root_.OAI.LinearAlgebra.SpectralBooks.UniformDecorations.instNonemptyTag
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_add _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_nsmul _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_single _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_unitChord _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_coeff_ne_zero_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_restricts_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Relocation.MovingTensor.ofPower_grouped _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Relocation.MovingTensor.ofRaw_grouped _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_embedOldProduct _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_intervalWire _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.contractNew_coeff_sum _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutRank_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_le_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_one _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.pullbackSpectrum_apply _root_.OAI.LinearAlgebra.SpectralBooks.SpectralPlacementPrices.diagonal_empty _root_.OAI.LinearAlgebra.SpectralBooks.SpectralPlacementPrices.diagonal_singleton _root_.OAI.LinearAlgebra.SpectralBooks.gridPlacement_aux _root_.OAI.LinearAlgebra.SpectralBooks.gridPlacement_left _root_.OAI.LinearAlgebra.SpectralBooks.gridPlacement_right
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

namespace SiteTensor.BookFactors

open PermutationStretch

variable {K : Type*} [Field K] {B C O : Type} [Fintype B] [Fintype C] [Fintype O]

variable {X : Type*} [MetricSpace X] (H : SpectralPlacementPrices K X)

private theorem price_eq_if_moved_scalar {I : Type} [Fintype I] (T : Raw.{0} I K)
    {x y : I → X} (h : ∀ i, x i = y i ∨ Fintype.card (T.Leg i) = 1) :
    H.price T x = H.price T y := by
  have hcost (i : I) : dist (x i) (y i) * Real.logb 2 (Fintype.card (T.Leg i)) = 0 := by
    rcases h i with he | he <;> simp [he]
  exact dist_le_zero.mp (by simpa only [hcost, Finset.sum_const_zero] using H.transport T x y)

theorem doubling_of_placements [Nonempty B] [Nonempty C]
    (x y z : BookSite B C ⊕ O → X)
    (hyu : y (.inl (.inl ())) = x (.inl (.inl ())))
    (hzu : z (.inl (.inl ())) = x (.inl (.inl ())))
    (hyB : ∀ b : B, y (.inl (.inr (.inl b))) = x (.inl (.inr (.inl b))))
    (hzC : ∀ c : C, z (.inl (.inr (.inr c))) = x (.inl (.inr (.inr c))))
    (hyC : ∀ c : C, y (.inl (.inr (.inr c))) = y (.inl (.inl ())))
    (hzB : ∀ b : B, z (.inl (.inr (.inl b))) = z (.inl (.inl ())))
    (hD : H.price (jointRaw K B C O) x = H.price ((privateDiagonal K B).leftRaw O C) x)
    (hpos : 0 < H.price ((privateDiagonal K B).leftRaw O C) x) (lam : ℝ) (hlam : 0 ≤ lam) :
    let upper (T : Raw.{0} (BookSite B C ⊕ O) K) := lam * H.price T x + H.price T y + H.price T z
    ∃ g : NonzeroProduct.{0} (BookSite B C ⊕ O) K →+ ℝ, IsSpectralPrice unit_le_nonzeroClass g ∧
      (∀ T, classPrice g (ofRaw T) ≤ upper T) ∧
      (∀ p : PrivateData K B, classPrice g (ofRaw (p.leftRaw O C)) = upper (p.leftRaw O C)) ∧
      (∀ q : PrivateData K C, classPrice g (ofRaw (q.rightRaw O B)) = upper (q.rightRaw O B)) ∧
      classPrice g (ofRaw (jointRaw K B C O)) = upper (jointRaw K B C O) := by
  obtain ⟨a, ha, hax⟩ := H.exists_spectralPrice_of_placement x
  obtain ⟨b, hb, hby⟩ := H.exists_spectralPrice_of_placement y
  obtain ⟨c, hc, hcz⟩ := H.exists_spectralPrice_of_placement z
  have leftEval (p : PrivateData K B) : classOfProduct (p.left O C) = ofRaw (p.leftRaw O C) := rfl
  have rightEval (p : PrivateData K C) : classOfProduct (p.right O B) = ofRaw (p.rightRaw O B) := rfl
  have jointEval : classOfProduct (jointDiagonal K B C O) = ofRaw (jointRaw K B C O) := rfl
  have hbc : WireCollapseC b := by
    intro j
    rw [← hby, ← H.group, H.wire]
    change dist (y (.inl (.inl ()))) (y (.inl (.inr (.inr j)))) = 0
    simp [hyC]
  have hcb : WireCollapseB c := by
    intro i
    rw [← hcz, ← H.group, H.wire]
    change dist (z (.inl (.inl ()))) (z (.inl (.inr (.inl i)))) = 0
    simp [hzB]
  have hBag (p : PrivateData K B) : b (p.left O C) = a (p.left O C) := by
    rw [← classPrice_eq b, ← classPrice_eq a, leftEval, ← hby, ← hax]
    apply price_eq_if_moved_scalar
    rintro ((u | (i | j)) | o)
    · cases u; exact Or.inl hyu
    · exact Or.inl (hyB i)
    · exact Or.inr Fintype.card_unit
    · exact Or.inr (Fintype.card_unique : Fintype.card PUnit = 1)
  have hCag (q : PrivateData K C) : c (q.right O B) = a (q.right O B) := by
    rw [← classPrice_eq c, ← classPrice_eq a, rightEval, ← hcz, ← hax]
    apply price_eq_if_moved_scalar
    rintro ((u | (i | j)) | o)
    · cases u; exact Or.inl hzu
    · exact Or.inr Fintype.card_unit
    · exact Or.inl (hzC j)
    · exact Or.inr (Fintype.card_unique : Fintype.card PUnit = 1)
  rw [hax, ← jointEval, classPrice_eq, hax, ← leftEval, classPrice_eq] at hD
  rw [hax, ← leftEval, classPrice_eq] at hpos
  obtain ⟨g, hg, hle, heqB, heqC, heqAll⟩ :=
    doubling a b c ha hb hc hbc hBag hcb hCag hD hpos lam hlam
  let upper (T : Raw.{0} (BookSite B C ⊕ O) K) := lam * H.price T x + H.price T y + H.price T z
  have hprice (T : Raw.{0} (BookSite B C ⊕ O) K) (t : NonzeroProduct _ K)
      (ht : classOfProduct t = ofRaw T) : (lam • a + b + c) t = upper T := by
    simp only [upper, hax, hby, hcz, ← ht, classPrice_eq]
    rfl
  refine ⟨g, hg, ?_, fun p => ?_, fun q => ?_, ?_⟩
  · intro T
    by_cases hzero : T.coeff = 0
    · rw [(ofRaw_eq_zero_iff T).mpr hzero]
      simp [classPrice, H.zero_tensor T hzero]
    · let t : NonzeroProduct _ K := Additive.ofMul ⟨ofRaw T, fun he => hzero ((ofRaw_eq_zero_iff T).mp he)⟩
      exact (classPrice_eq g t).le.trans ((hle t).trans_eq (hprice T t rfl))
  · exact (classPrice_eq g _).trans ((heqB p).trans (hprice _ _ (leftEval p)))
  · exact (classPrice_eq g _).trans ((heqC q).trans (hprice _ _ (rightEval q)))
  · exact (classPrice_eq g _).trans (heqAll.trans (hprice _ _ jointEval))

end SiteTensor.BookFactors

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.MatrixMultiplication.Arithmetic.Gate.cost_mapInput _root_.OAI.MatrixMultiplication.Arithmetic.Gate.cost_mapSource _root_.OAI.MatrixMultiplication.Arithmetic.Gate.eval_mapInput _root_.OAI.MatrixMultiplication.Arithmetic.Gate.eval_mapSource
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Arithmetic MvPolynomial
open scoped BigOperators

namespace RationalProgram

variable {F I R : Type*} {r : ℕ}

theorem productQuotientCount_le_cost (p : RationalProgram F I r) :
    p.productQuotientCount ≤ p.cost := by
  induction p with
  | nil => rfl
  | step p g ih => cases g <;> simp [productQuotientCount, cost, Gate.cost] <;> omega
  | quot p i j ih => exact Nat.succ_le_succ ih

end RationalProgram

namespace RationalMatrixAlgorithm

variable {F : Type*} {a b c : ℕ}

variable [Field F]

theorem correct_ofDivisionFree {P : MatrixAlgorithm F a b c} (h : FormalCorrect P) :
    (ofDivisionFree P).Correct :=
  ⟨RationalProgram.valid_ofDivisionFree _, fun i k =>
    (RationalProgram.value_ofDivisionFree _ _).trans (congrArg _ (h i k))⟩

end RationalMatrixAlgorithm

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.FinitePolyhedron.Voltage.deckAction _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.MatrixMultiplication.Arithmetic.RecursiveBlock.Family.cost_ofMatrix
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

section

open MvPolynomial
open scoped nonZeroDivisors BigOperators

variable {F I A B : Type*} [Field F]

private theorem rationalPerturb_polynomial (i : I) (p : MvPolynomial I F) :
    rationalPerturb i (algebraMap _ _ p) = polynomialPerturb i p :=
  IsLocalization.lift_eq _ _

private theorem rationalPerturb_fst (i : I) (p : K F I) : (rationalPerturb i p).fst = p := by
  let proj := (TrivSqZeroExt.fstHom (K F I) (K F I) (K F I)).toRingHom
  have h : proj.comp (rationalPerturb i) = RingHom.id (K F I) := by
    apply IsFractionRing.ringHom_ext (A := MvPolynomial I F)
    intro q
    change (rationalPerturb i (algebraMap _ _ q)).fst = _
    rw [rationalPerturb_polynomial]
    rfl
  exact DFunLike.congr_fun h p

@[simp] theorem ratPartial_polynomial (i : I) (p : MvPolynomial I F) :
    ratPartial i (algebraMap _ (K F I) p) = algebraMap _ _ (pderiv i p) := by
  rw [ratPartial, rationalPerturb_polynomial]
  rfl

@[simp] theorem ratPartial_mul (i : I) (p q : K F I) :
    ratPartial i (p * q) = ratPartial i p * q + p * ratPartial i q := by
  simp only [ratPartial, map_mul, TrivSqZeroExt.snd_mul, rationalPerturb_fst]
  change p * _ + _ * q = _
  exact add_comm _ _

@[simp] theorem ratMixed_C (c : F) (x : A) (y : B) :
    ratMixed (algebraMap (MvPolynomial (A ⊕ B) F) (K F (A ⊕ B)) (C c)) x y = 0 := by
  simp [ratMixed]

@[simp] theorem ratMixed_X (s : A ⊕ B) (x : A) (y : B) :
    ratMixed (algebraMap _ (K F (A ⊕ B)) (X s : MvPolynomial (A ⊕ B) F)) x y = 0 := by
  by_cases h : s = Sum.inl x
  · subst s
    simp [ratMixed]
  · rw [ratMixed, ratPartial_polynomial, ratPartial_polynomial, pderiv_X_of_ne h]
    simp

theorem ratMixed_mul (p q : K F (A ⊕ B)) (x : A) (y : B) :
    ratMixed (p * q) x y = q * ratMixed p x y + p * ratMixed q x y +
      ratPartial (.inl x) p * ratPartial (.inr y) q +
      ratPartial (.inl x) q * ratPartial (.inr y) p := by
  simp only [ratMixed, ratPartial_mul, ratPartial_add]
  ring

theorem ratMixed_matrixEntry {a b c : ℕ} (i : Fin a) (k : Fin c)
    (x : Fin a × Fin b) (y : Fin b × Fin c) :
    ratMixed (∑ j : Fin b, algebraMap _ _ (X (.inl (i,j)) : MvPolynomial (Arithmetic.MatrixInput a b c) F) *
      algebraMap _ _ (X (.inr (j,k)) : MvPolynomial (Arithmetic.MatrixInput a b c) F)) x y =
        matrixTensor (K F (Arithmetic.MatrixInput a b c)) b c a x y (k,i) := by
  classical
  simp_rw [← map_mul]
  rw [← map_sum, ratMixed, ratPartial_polynomial, ratPartial_polynomial]
  rcases x with ⟨u, v⟩
  rcases y with ⟨w, z⟩
  simp [pderiv_X, Pi.single_apply, apply_ite, Foundation.Tensor.matrixCoefficients, Prod.ext_iff,
    ite_and, eq_comm]
  split_ifs <;> simp_all

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.FinitePolyhedron.Voltage.deckAction _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.MatrixMultiplication.Arithmetic.Gate.cost_mapInput _root_.OAI.MatrixMultiplication.Arithmetic.Gate.cost_mapSource _root_.OAI.MatrixMultiplication.Arithmetic.Gate.eval_mapInput _root_.OAI.MatrixMultiplication.Arithmetic.Gate.eval_mapSource
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Arithmetic Foundation MvPolynomial
open scoped BigOperators

noncomputable section

variable {K A B : Type*} [Field K]

private theorem hasExpansion_zero {n : ℕ} (u : Fin n → A → K) (v : Fin n → B → K) :
    HasExpansion u v 0 :=
  ⟨0, by simp⟩

private theorem hasExpansion_add {n : ℕ} {u : Fin n → A → K} {v : Fin n → B → K}
    {H G : A → B → K} (hH : HasExpansion u v H) (hG : HasExpansion u v G) :
    HasExpansion u v (H + G) := by
  obtain ⟨c, hc⟩ := hH
  obtain ⟨d, hd⟩ := hG
  exact ⟨c + d, by simp [Pi.add_apply, mul_add, Finset.sum_add_distrib, hc, hd]⟩

private theorem hasExpansion_sub {n : ℕ} {u : Fin n → A → K} {v : Fin n → B → K}
    {H G : A → B → K} (hH : HasExpansion u v H) (hG : HasExpansion u v G) :
    HasExpansion u v (H - G) := by
  obtain ⟨c, hc⟩ := hH
  obtain ⟨d, hd⟩ := hG
  exact ⟨c - d, by simp [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, hc, hd]⟩

private theorem hasExpansion_insert {n : ℕ} {u : Fin n → A → K} {v : Fin n → B → K}
    {H : A → B → K} (hH : HasExpansion u v H) (a : A → K) (b : B → K) :
    HasExpansion (Fin.cons a u) (Fin.cons b v) H := by
  obtain ⟨c, hc⟩ := hH
  exact ⟨Fin.cons 0 c, by simp [Fin.sum_univ_succ, hc]⟩

private theorem hasExpansion_twoProducts {n : ℕ} {u : Fin n → A → K} {v : Fin n → B → K}
    {H G T : A → B → K} (hH : HasExpansion u v H) (hG : HasExpansion u v G)
    (a a' : A → K) (b b' : B → K) (s t w : K)
    (h : ∀ x y, T x y = s * H x y + t * G x y + w * (a x * b y + a' x * b' y)) :
    HasExpansion (Fin.cons a (Fin.cons a' u)) (Fin.cons b (Fin.cons b' v)) T := by
  obtain ⟨c, hc⟩ := hH
  obtain ⟨d, hd⟩ := hG
  refine ⟨Fin.cons w (Fin.cons w (fun j => s * c j + t * d j)), fun x y => ?_⟩
  simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, h, hc, hd, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum]
  ring_nf

variable {F : Type*} [Field F]

private theorem expansion_mul {n : ℕ} {u : Fin n → A → RatInputs F A B}
    {v : Fin n → B → RatInputs F A B} {p q : RatInputs F A B}
    (hp : HasExpansion u v (ratMixed p)) (hq : HasExpansion u v (ratMixed q)) :
    HasExpansion (Fin.cons (leftDerivative p) (Fin.cons (leftDerivative q) u))
      (Fin.cons (rightDerivative q) (Fin.cons (rightDerivative p) v)) (ratMixed (p * q)) := by
  apply hasExpansion_twoProducts hp hq _ _ _ _ q p 1
  intro x y
  rw [ratMixed_mul]
  simp only [leftDerivative, rightDerivative, one_mul]
  abel

private theorem expansion_quot {n : ℕ} {u : Fin n → A → RatInputs F A B}
    {v : Fin n → B → RatInputs F A B} {p q : RatInputs F A B}
    (hp : HasExpansion u v (ratMixed p)) (hq : HasExpansion u v (ratMixed q)) (hne : q ≠ 0) :
    HasExpansion (Fin.cons (leftDerivative (p / q)) (Fin.cons (leftDerivative q) u))
      (Fin.cons (rightDerivative q) (Fin.cons (rightDerivative (p / q)) v)) (ratMixed (p / q)) := by
  apply hasExpansion_twoProducts hp hq _ _ _ _ q⁻¹ (-(q⁻¹ * (p / q))) (-q⁻¹)
  intro x y
  have h := ratMixed_mul (p / q) q x y
  rw [div_mul_cancel₀ _ hne] at h
  rw [h]
  simp only [leftDerivative, rightDerivative]
  field_simp
  ring

private theorem rationalRegisterProducts {r : ℕ} (p : RationalProgram F (A ⊕ B) r)
    (h : p.Valid) :
    ∃ (u : Fin (2 * p.productQuotientCount) → A → RatInputs F A B)
      (v : Fin (2 * p.productQuotientCount) → B → RatInputs F A B),
      ∀ i, HasExpansion u v (ratMixed (p.value i)) := by
  induction p with
  | nil => exact ⟨Fin.elim0, Fin.elim0, fun i => i.elim0⟩
  | step p g ih =>
    obtain ⟨u, v, huv⟩ := ih h
    cases g with
    | constant z =>
      simp only [RationalProgram.productQuotientCount]
      refine ⟨u, v, Fin.cases ?_ huv⟩
      simpa [HasExpansion, RationalProgram.value, RationalProgram.gateValue] using hasExpansion_zero u v
    | input i =>
      simp only [RationalProgram.productQuotientCount]
      refine ⟨u, v, Fin.cases ?_ huv⟩
      simpa [HasExpansion, RationalProgram.value, RationalProgram.gateValue] using hasExpansion_zero u v
    | add i j =>
      simp only [RationalProgram.productQuotientCount]
      refine ⟨u, v, Fin.cases ?_ huv⟩
      simpa [HasExpansion, RationalProgram.value, RationalProgram.gateValue] using hasExpansion_add (huv i) (huv j)
    | sub i j =>
      simp only [RationalProgram.productQuotientCount]
      refine ⟨u, v, Fin.cases ?_ huv⟩
      simpa [HasExpansion, RationalProgram.value, RationalProgram.gateValue] using hasExpansion_sub (huv i) (huv j)
    | mul i j =>
      simp only [RationalProgram.productQuotientCount]
      refine ⟨_, _, Fin.cases (expansion_mul (huv i) (huv j)) (fun k => ?_)⟩
      exact hasExpansion_insert (hasExpansion_insert (huv k) _ _) _ _
  | quot p i j ih =>
    obtain ⟨u, v, huv⟩ := ih h.1
    simp only [RationalProgram.productQuotientCount]
    refine ⟨_, _, Fin.cases (expansion_quot (huv i) (huv j) h.2) (fun k => ?_)⟩
    exact hasExpansion_insert (hasExpansion_insert (huv k) _ _) _ _

theorem matrixTensor_rank_le_twice_productQuotientCount {a b c : ℕ}
    {P : RationalMatrixAlgorithm F a b c} (h : P.Correct) :
    tensorRank (matrixTensor (FractionRing (MvPolynomial (MatrixInput a b c) F)) b c a) ≤
      2 * P.program.productQuotientCount := by
  classical
  obtain ⟨u, v, huv⟩ := rationalRegisterProducts P.program h.1
  choose w hw using huv
  apply tensorRank_le_of_rankAtMost
  refine ⟨u, v, fun t z => w (P.output z.2 z.1) t, ?_⟩
  funext x y z
  have hout := hw (P.output z.2 z.1) x y
  rw [h.2, map_sum] at hout
  simp only [map_mul, ratMixed_matrixEntry] at hout
  exact hout

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Foundation

private theorem matrixTensor_map (F L : Type*) [Field F] [Field L] [Algebra F L]
    (a b c : ℕ) :
    (fun x y z => algebraMap F L (matrixTensor F a b c x y z)) = matrixTensor L a b c := by
  funext x y z
  simp [matrixTensor, Tensor.matrixCoefficients, apply_ite]

theorem matrix_tensorRank_algebraicClosure_le_fractionRing (F I : Type*) [Field F]
    (a b c : ℕ) :
    tensorRank (matrixTensor (AlgebraicClosure F) a b c) ≤
      tensorRank (matrixTensor (FractionRing (MvPolynomial I F)) a b c) := by
  let K := FractionRing (MvPolynomial I F)
  let : Algebra F K := ((algebraMap (MvPolynomial I F) K).comp MvPolynomial.C).toAlgebra
  have h : Tensor.RankAtMost (fun x y z => algebraMap F K (matrixTensor F a b c x y z))
      (tensorRank (matrixTensor K a b c)) := by
    rw [matrixTensor_map]
    exact rankAtMost_tensorRank _
  apply tensorRank_le_of_rankAtMost
  rw [← matrixTensor_map F (AlgebraicClosure F)]
  exact rankAtMost_of_extension_to_algClosed (AlgebraicClosure F) h

variable {F : Type*} [Field F] {a b c : ℕ} {P : RationalMatrixAlgorithm F a b c}

theorem algebraicClosure_rank_le_twice_productQuotientCount (h : P.Correct) :
    tensorRank (matrixTensor (AlgebraicClosure F) b c a) ≤
      2 * P.program.productQuotientCount :=
  (matrix_tensorRank_algebraicClosure_le_fractionRing F (Arithmetic.MatrixInput a b c) b c a).trans
    (matrixTensor_rank_le_twice_productQuotientCount h)

theorem algebraicClosure_rank_le_twice_cost (h : P.Correct) :
    tensorRank (matrixTensor (AlgebraicClosure F) b c a) ≤ 2 * P.cost :=
  (algebraicClosure_rank_le_twice_productQuotientCount h).trans
    (Nat.mul_le_mul_left 2 P.program.productQuotientCount_le_cost)

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.BinPackingGames.Foundations.PCP.InitialGraph.vertexNonempty _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedAddMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.noncentralGrid_nonempty _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1 _root_.OAI.LinearAlgebra.SpectralBooks.UniformDecorations.instNonemptyTag
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_add _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_nsmul _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_single _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_unitChord _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.left_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.left_unit _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.right_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.right_unit _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_coeff_ne_zero_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_restricts_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Relocation.MovingTensor.ofPower_grouped _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Relocation.MovingTensor.ofRaw_grouped _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_embedOldProduct _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_intervalWire _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_eq _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutRank_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_le_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_one _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.groupClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.pullbackSpectrum_apply _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.rawWireDistance_self _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.withTrivialHom_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators NNReal Classical
noncomputable section

namespace SiteTensor

universe v
variable {I K : Type*} [Fintype I] [Nonempty I] [Field K]

variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{v} I K → _ → Prop))

theorem contractionPrice_nonneg (T : Raw.{v} (Option I) K) : 0 ≤ contractionPrice φ T :=
  (rawLogPrice_nonneg φ zero_le_one _).trans (le_contractionPrice φ T 0)

theorem classContractionPrice_mono {X Y : TensorClass.{v} (Option I) K} (h : X ≤ Y) :
    classContractionPrice φ X ≤ classContractionPrice φ Y := by
  induction X, Y using Quotient.inductionOn₂ with | _ X Y =>
    exact contractionPrice_mono φ h

theorem classContractionPrice_ordinary_sum
    (X : NonzeroProduct.{v} (Option I) K) (L : ℕ) (Z : Fin L → NonzeroProduct.{v} (Option I) K)
    (h : ClassOrdinarySum X L Z) :
    ∃ l, classContractionPrice φ (classOfProduct X) ≤
      classContractionPrice φ (classOfProduct (Z l)) + Real.logb 2 L := by
  classical
  obtain ⟨T, z, hT, hsum, hz⟩ := h
  have hL : 0 < L := by
    by_contra! hL
    obtain rfl : L = 0 := Nat.eq_zero_of_le_zero hL
    exact X.toMul.property (hT.symm.trans ((ofRaw_eq_zero_iff T).mpr (by simpa using hsum)))
  have : Nonempty (Fin L) := ⟨⟨0,hL⟩⟩
  obtain ⟨j, hj⟩ := Finite.exists_max (fun l ↦ classContractionPrice φ (classOfProduct (Z l)))
  refine ⟨j, ?_⟩
  rw [← hT]
  change contractionPrice φ T ≤ _
  apply ciSup_le
  intro ξ
  have hh := contractNew_coeff_sum ξ z hsum
  by_cases he : (T.contractNew ξ).coeff = 0
  · rw [rawLogPrice_zero φ 1 _ he, ← hz j]
    exact add_nonneg (contractionPrice_nonneg φ _) (Real.logb_nonneg (by norm_num)
      (by exact_mod_cast hL : (1 : ℝ) ≤ L))
  let zz (l : Fin L) := ({T with coeff := z l} : Raw _ K).contractNew ξ
  let C (l : Fin L) : (∀ i, T.Leg (some i)) → K := (zz l).coeff
  change (T.contractNew ξ).coeff = ∑ l, C l at hh
  obtain ⟨l, _, hp⟩ := ordinary_sum_logb_le φ C (hh ▸ he) zero_le_one
  have hprice : rawLogPrice φ 1 (T.contractNew ξ) ≤ rawLogPrice φ 1 (zz l) + Real.logb 2 L := by
    have heq := congrArg (coeffValue φ (A := fun i => T.Leg (some i))) hh
    simp only [← heq, Fintype.card_fin, one_mul] at hp
    simpa [rawLogPrice, coeffValue, ofCoeffs, C, zz, Raw.contractNew] using hp
  refine hprice.trans (add_le_add_left (?_ : rawLogPrice φ 1 (zz l) ≤ _) _)
  exact (le_contractionPrice φ {T with coeff := z l} ξ).trans (by
    change classContractionPrice φ (ofRaw _) ≤ _
    rw [hz]
    exact hj l)

end SiteTensor

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_coeff_ne_zero_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_restricts_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Relocation.MovingTensor.ofPower_grouped _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Relocation.MovingTensor.ofRaw_grouped _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutRank_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.groupClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators

namespace SiteTensor.Raw

universe v
variable {I K : Type*} [Fintype I] [Field K]

theorem exists_contractNew_ne_zero (T : Raw.{v} (Option I) K) (h : T.coeff ≠ 0) :
    ∃ ξ : T.Leg none → K, (T.contractNew ξ).coeff ≠ 0 := by
  classical
  obtain ⟨a, ha⟩ : ∃ a, T.coeff a ≠ 0 := by
    by_contra! hz
    exact h (funext hz)
  let e := Equiv.piOptionEquivProd (β := T.Leg)
  refine ⟨fun b ↦ if (e a).1 = b then 1 else 0, fun hz ↦ ha ?_⟩
  have hs := congrFun hz (e a).2
  change (∑ b, (if (e a).1 = b then 1 else 0) * T.coeff (e.symm (b, (e a).2))) = 0 at hs
  simpa [ite_mul] using hs

end SiteTensor.Raw

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedAddMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_add _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_nsmul _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_single _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_unitChord _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.left_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.left_unit _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.right_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.right_unit _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_coeff_ne_zero_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_restricts_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Relocation.MovingTensor.ofPower_grouped _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Relocation.MovingTensor.ofRaw_grouped _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_embedOldProduct _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_intervalWire _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_eq _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutRank_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_le_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_one _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.groupClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.pullbackSpectrum_apply _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.rawWireDistance_self _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.withTrivialHom_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators Classical

namespace SiteTensor

universe v
variable {I : Type*}

private theorem extendIndex_inl {A B : Option I → Type v} (b : A none) (a : ∀ i, A (some i)) :
    extendIndex (L := fun j => A j ⊕ B j) (Sum.inl b) (fun i => Sum.inl (a i)) =
      (fun j => Sum.inl (extendIndex b a j)) := by
  funext j
  cases j <;> rfl

private theorem extendIndex_inr {A B : Option I → Type v} (b : B none) (a : ∀ i, B (some i)) :
    extendIndex (L := fun j => A j ⊕ B j) (Sum.inr b) (fun i => Sum.inr (a i)) =
      (fun j => Sum.inr (extendIndex b a j)) := by
  funext j
  cases j <;> rfl

variable {K : Type*} [Fintype I] [Nonempty I] [Field K]

theorem ofRaw_contractNew_add (X Y : Raw.{v} (Option I) K) (ξ : X.Leg none ⊕ Y.Leg none → K) :
    ofRaw ((X.add Y).contractNew ξ) =
      ofRaw (X.contractNew (ξ ∘ Sum.inl)) + ofRaw (Y.contractNew (ξ ∘ Sum.inr)) := by
  classical
  rw [← ofRaw_add, ofRaw_eq_iff]
  apply Raw.reindex_equivalent (X := (X.add Y).contractNew ξ)
    (Y := (X.contractNew (ξ ∘ Sum.inl)).add (Y.contractNew (ξ ∘ Sum.inr)))
    (fun _ => Equiv.refl _)
  intro (a : ∀ i, X.Leg (some i) ⊕ Y.Leg (some i))
  change (∑ z : X.Leg none ⊕ Y.Leg none, ξ z * sumCoeff X.coeff Y.coeff
    (extendIndex (L := fun j => X.Leg j ⊕ Y.Leg j) z a)) =
      sumCoeff (fun x => ∑ b, ξ (Sum.inl b) * X.coeff (extendIndex b x))
        (fun y => ∑ b, ξ (Sum.inr b) * Y.coeff (extendIndex b y)) a
  rw [Fintype.sum_sum_type]
  by_cases hl : ∃ x : ∀ i, X.Leg (some i), (fun i => Sum.inl (x i)) = a
  · obtain ⟨x, rfl⟩ := hl
    rw [sumCoeff_inl]
    simp_rw [extendIndex_inl, sumCoeff_inl]
    have hm (b : Y.Leg none) : sumCoeff X.coeff Y.coeff
        (extendIndex (L := fun j => X.Leg j ⊕ Y.Leg j) (Sum.inr b) (fun i => Sum.inl (x i))) = 0 := by
      apply sumCoeff_mixed
      · intro z hz
        cases congrFun hz none
      · intro z hz
        cases congrFun hz (some (Classical.arbitrary I))
    simp [hm]
  by_cases hr : ∃ y : ∀ i, Y.Leg (some i), (fun i => Sum.inr (y i)) = a
  · obtain ⟨y, rfl⟩ := hr
    rw [sumCoeff_inr]
    simp_rw [extendIndex_inr, sumCoeff_inr]
    have hm (b : X.Leg none) : sumCoeff X.coeff Y.coeff
        (extendIndex (L := fun j => X.Leg j ⊕ Y.Leg j) (Sum.inl b) (fun i => Sum.inr (y i))) = 0 := by
      apply sumCoeff_mixed
      · intro z hz
        cases congrFun hz (some (Classical.arbitrary I))
      · intro z hz
        cases congrFun hz none
    simp [hm]
  have hm (b : X.Leg none ⊕ Y.Leg none) : sumCoeff X.coeff Y.coeff
      (extendIndex (L := fun j => X.Leg j ⊕ Y.Leg j) b a) = 0 := by
    apply sumCoeff_mixed
    · intro z hz
      exact hl ⟨fun i => z (some i), funext fun i => congrFun hz (some i)⟩
    · intro z hz
      exact hr ⟨fun i => z (some i), funext fun i => congrFun hz (some i)⟩
  rw [sumCoeff_mixed _ _ a (not_exists.mp hl) (not_exists.mp hr)]
  simp [hm]

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.BinPackingGames.Foundations.PCP.InitialGraph.vertexNonempty _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedAddMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.noncentralGrid_nonempty _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1 _root_.OAI.LinearAlgebra.SpectralBooks.UniformDecorations.instNonemptyTag
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_add _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_nsmul _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_single _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_unitChord _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.left_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.left_unit _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.right_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.right_unit _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_coeff_ne_zero_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_restricts_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Relocation.MovingTensor.ofPower_grouped _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Relocation.MovingTensor.ofRaw_grouped _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_embedOldProduct _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_intervalWire _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_eq _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutRank_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_le_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_one _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.groupClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.pullbackSpectrum_apply _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.rawWireDistance_self _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.withTrivialHom_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators NNReal Classical

noncomputable section

namespace SiteTensor

universe v
variable {I K : Type*} [Fintype I] [Nonempty I] [Field K]
variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{v} I K → _ → Prop))

theorem classContractionPrice_eq_logb {X : TensorClass.{v} (Option I) K}
    (h : 1 ≤ classContractionValue φ X) :
    classContractionPrice φ X = Real.logb 2 (classContractionValue φ X) := by
  induction X using Quotient.inductionOn with | _ T =>
    change 1 ≤ rawContractionValue φ T at h
    change contractionPrice φ T = Real.logb 2 (rawContractionValue φ T)
    apply le_antisymm
    · apply ciSup_le
      intro ξ
      change 1 * Real.logb 2 (contractedValue φ T ξ) ≤ _
      rw [one_mul]
      by_cases hz : contractedValue φ T ξ = 0
      · simpa [hz] using Real.logb_nonneg (b := 2) (by norm_num) h
      · have hp : 0 ≤ contractedValue φ T ξ := NNReal.coe_nonneg _
        exact Real.logb_le_logb_of_le (by norm_num) (lt_of_le_of_ne hp (Ne.symm hz))
          (le_rawContractionValue φ T ξ)
    · apply (Real.logb_le_iff_le_rpow (by norm_num) (zero_lt_one.trans_le h)).mpr
      apply ciSup_le
      intro ξ
      by_cases hz : contractedValue φ T ξ = 0
      · rw [hz]
        positivity
      · have hp : 0 ≤ contractedValue φ T ξ := NNReal.coe_nonneg _
        apply (Real.logb_le_iff_le_rpow (by norm_num) (lt_of_le_of_ne hp (Ne.symm hz))).mp
        simpa only [rawLogPrice, one_mul, contractedValue] using le_contractionPrice φ T ξ

theorem one_le_classContractionValue {X : TensorClass.{v} (Option I) K} (hX : X ≠ 0) :
    1 ≤ classContractionValue φ X := by
  induction X using Quotient.inductionOn with | _ T =>
    obtain ⟨ξ, hξ⟩ := T.exists_contractNew_ne_zero (fun h ↦ hX ((ofRaw_eq_zero_iff T).mpr h))
    apply le_trans _ (le_rawContractionValue φ T ξ)
    exact_mod_cast one_le_raw_spectralValue φ (T.contractNew ξ) hξ

theorem classContractionValue_add (X Y : TensorClass.{v} (Option I) K) :
    classContractionValue φ (X + Y) = classContractionValue φ X + classContractionValue φ Y := by
  induction X, Y using Quotient.inductionOn₂ with | _ X Y =>
    change rawContractionValue φ (X.add Y) = rawContractionValue φ X + rawContractionValue φ Y
    have hv (ζ : X.Leg none ⊕ Y.Leg none → K) :
        contractedValue φ (X.add Y) ζ =
          contractedValue φ X (ζ ∘ Sum.inl) + contractedValue φ Y (ζ ∘ Sum.inr) := by
      simp only [contractedValue, ofRaw_contractNew_add, φ.property.2.2.1, NNReal.coe_add]
    apply le_antisymm
    · apply ciSup_le
      intro ζ
      apply (hv ζ).le.trans
      exact add_le_add (le_rawContractionValue φ X _) (le_rawContractionValue φ Y _)
    · apply le_sub_iff_add_le.mp
      apply ciSup_le
      intro ξ
      apply le_sub_iff_add_le.mpr
      apply le_sub_iff_add_le'.mp
      apply ciSup_le
      intro η
      apply le_sub_iff_add_le'.mpr
      exact (hv (Sum.elim ξ η)).symm.le.trans (le_rawContractionValue φ (X.add Y) _)

theorem classContractionValue_natCast_mul (k : ℕ) (X : TensorClass.{v} (Option I) K) :
    classContractionValue φ (k * X) = k * classContractionValue φ X := by
  induction k with
  | zero =>
    have h := classContractionValue_add φ (0 : TensorClass.{v} (Option I) K) 0
    simp only [add_zero] at h
    simpa using (show classContractionValue φ (0 : TensorClass.{v} (Option I) K) = 0 by linarith)
  | succ k ih => rw [Nat.cast_succ, add_mul, one_mul, classContractionValue_add, ih,
      Nat.cast_succ, add_mul, one_mul]

theorem classContractionPrice_natCast_mul {k : ℕ} (hk : 0 < k)
    {X : TensorClass.{v} (Option I) K} (hX : X ≠ 0) :
    classContractionPrice φ (k * X) = Real.logb 2 k + classContractionPrice φ X := by
  have hk' : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have hval := one_le_classContractionValue φ hX
  have hmul : 1 ≤ classContractionValue φ (k * X) := by
    rw [classContractionValue_natCast_mul]
    exact one_le_mul_of_one_le_of_one_le hk' hval
  rw [classContractionPrice_eq_logb φ hmul, classContractionPrice_eq_logb φ hval,
    classContractionValue_natCast_mul, Real.logb_mul (by positivity) (zero_lt_one.trans_le hval).ne']

end SiteTensor

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Arithmetic Arithmetic.RecursiveBlock MvPolynomial
open scoped BigOperators

noncomputable section

variable {F I O : Type*} [Field F]

private theorem expressionPolynomial_linear_sumFin (n : ℕ) (f : Fin n → Expression F I) :
    expressionPolynomial (LinearExpression.sumFin n f) = ∑ i, expressionPolynomial (f i) := by
  induction n with
  | zero => simp [LinearExpression.sumFin, expressionPolynomial]
  | succ n ih => simp [LinearExpression.sumFin, expressionPolynomial, ih, Fin.sum_univ_succ]

theorem expressionPolynomial_linear {Term : Type*} [Fintype Term]
    (a : Term → F) (wire : Term → I) :
    expressionPolynomial (LinearExpression.linear a wire) = ∑ i, C (a i) * X (wire i) := by
  rw [LinearExpression.linear, expressionPolynomial_linear_sumFin]
  exact (Fintype.equivFin Term).symm.sum_comp (fun i => C (a i) * X (wire i))

theorem registerPolynomial_expressions [Fintype O] (e : O → Expression F I) (o : O) :
    registerPolynomial (Family.expressions e).program ((Family.expressions e).output o) =
      expressionPolynomial (e o) :=
  registerPolynomial_compileFamily e o

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.RationalProgram.cost_ofDivisionFree _root_.OAI.LinearAlgebra.SpectralBooks.RationalProgram.valid_ofDivisionFree _root_.OAI.LinearAlgebra.SpectralBooks.RationalProgram.value_ofDivisionFree
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Arithmetic Arithmetic.RecursiveBlock MvPolynomial
noncomputable section

variable {F I J O : Type*} [Field F]

theorem registerPolynomial_mapInput (f : I → J) {r : ℕ}
    (p : Program F I r) (i : Fin r) :
    registerPolynomial (p.mapInput f) i = rename f (registerPolynomial p i) := by
  induction p with
  | nil => exact i.elim0
  | step p g ih =>
    refine Fin.cases ?_ (fun j => ih j) i
    cases g <;> simp [Program.mapInput, Gate.mapInput, gatePolynomial, ih]

private theorem familyPolynomial_parallel (r : ℕ) (p : Fin r → Family F I O)
    (o : Fin r × O) :
    familyPolynomial (Family.parallel r p) o = familyPolynomial (p o.1) o.2 := by
  induction r with
  | zero => exact o.1.elim0
  | succ r ih =>
    rcases o with ⟨i, o⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · exact registerPolynomial_append_old _ _ _
    · exact (registerPolynomial_append_new _ _ _).trans (ih _ (j, o))

theorem familyPolynomial_copies (r : ℕ) (p : Family F I O) (o : Fin r × O) :
    familyPolynomial (Family.copies r p) o =
      rename (fun i => (o.1, i)) (familyPolynomial p o.2) := by
  rw [Family.copies, familyPolynomial_parallel]
  exact registerPolynomial_mapInput _ _ _

theorem familyPolynomial_ofMatrix {a b c : ℕ} (p : MatrixAlgorithm F a b c)
    (o : Fin a × Fin c) :
    familyPolynomial (Family.ofMatrix p) o = registerPolynomial p.program (p.output o.1 o.2) :=
  rfl

theorem familyPolynomial_expressions [Fintype O] (e : O → Expression F I) (o : O) :
    familyPolynomial (Family.expressions e) o = expressionPolynomial (e o) :=
  registerPolynomial_expressions e o

variable {n₁ n₂ n₃ r m₁ m₂ m₃ : ℕ}

theorem familyPolynomial_inputFamily_left
    (a : Fin r → Fin n₁ × Fin n₂ → F) (b : Fin r → Fin n₂ × Fin n₃ → F)
    (q : Fin r) (s : Fin m₁) (t : Fin m₂) :
    familyPolynomial (inputFamily (m₃ := m₃) a b) (q, .inl (s, t)) =
      ∑ x, C (a q x) * X (.inl (join x.1 s, join x.2 t)) := by
  rw [inputFamily, familyPolynomial_expressions, inputExpressions, expressionPolynomial_linear]

theorem familyPolynomial_inputFamily_right
    (a : Fin r → Fin n₁ × Fin n₂ → F) (b : Fin r → Fin n₂ × Fin n₃ → F)
    (q : Fin r) (t : Fin m₂) (u : Fin m₃) :
    familyPolynomial (inputFamily (m₁ := m₁) a b) (q, .inr (t, u)) =
      ∑ y, C (b q y) * X (.inr (join y.1 t, join y.2 u)) := by
  rw [inputFamily, familyPolynomial_expressions, inputExpressions, expressionPolynomial_linear]

theorem bind₁_outputFamily {V : Type*} (c : Fin r → Fin n₃ × Fin n₁ → F)
    (v : Fin r × (Fin m₁ × Fin m₃) → MvPolynomial V F)
    (i : Fin n₁) (k : Fin n₃) (s : Fin m₁) (u : Fin m₃) :
    bind₁ v (familyPolynomial (outputFamily c) (join i s, join k u)) =
      ∑ q, C (c q (k, i)) * v (q, (s, u)) := by
  simp only [outputFamily, familyPolynomial_expressions, outputExpressions,
    expressionPolynomial_linear, join, Equiv.symm_apply_apply, map_sum, map_mul,
    bind₁_C_right, bind₁_X_right]

theorem familyPolynomial_recursiveProducts
    (a : Fin r → Fin n₁ × Fin n₂ → F) (b : Fin r → Fin n₂ × Fin n₃ → F)
    (P : MatrixAlgorithm F m₁ m₂ m₃) (hP : FormalCorrect P)
    (q : Fin r) (s : Fin m₁) (u : Fin m₃) :
    familyPolynomial (recursiveProducts a b P) (q, (s, u)) =
      ∑ t : Fin m₂,
        (∑ x, C (a q x) * X (.inl (join x.1 s, join x.2 t))) *
        (∑ y, C (b q y) * X (.inr (join y.1 t, join y.2 u))) := by
  rw [recursiveProducts, familyPolynomial_compose, familyPolynomial_copies,
    familyPolynomial_ofMatrix, hP, bind₁_rename, map_sum]
  simp only [map_mul, bind₁_X_right, Function.comp_apply, familyPolynomial_inputFamily_left,
    familyPolynomial_inputFamily_right]

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Arithmetic Arithmetic.RecursiveBlock Foundation MvPolynomial
open scoped BigOperators

noncomputable section

variable {F : Type*} [Field F] {n₁ n₂ n₃ r m₁ m₂ m₃ : ℕ}

private theorem polynomial_block_identity {I : Type*}
    (a : Fin r → Fin n₁ × Fin n₂ → F) (b : Fin r → Fin n₂ × Fin n₃ → F)
    (c : Fin r → Fin n₃ × Fin n₁ → F)
    (h : Tensor.matrixCoefficients (K := F) (Fin n₁) (Fin n₂) (Fin n₃) =
      fun x y z => ∑ q, Tensor.rankOne (a q) (b q) (c q) x y z)
    (A : Matrix (Fin (n₁ * m₁)) (Fin (n₂ * m₂)) (MvPolynomial I F))
    (B : Matrix (Fin (n₂ * m₂)) (Fin (n₃ * m₃)) (MvPolynomial I F))
    (i : Fin n₁) (k : Fin n₃) (s : Fin m₁) (u : Fin m₃) :
    (∑ q, C (c q (k,i)) * ∑ t : Fin m₂,
      (∑ x, C (a q x) * A (join x.1 s) (join x.2 t)) *
      (∑ y, C (b q y) * B (join y.1 t) (join y.2 u))) =
      ∑ j, A (join i s) j * B j (join k u) := by
  let K := FractionRing (MvPolynomial I F)
  let ι := algebraMap (MvPolynomial I F) K
  let φ : F →+* K := ι.comp C
  have hK : Tensor.matrixCoefficients (K := K) (Fin n₁) (Fin n₂) (Fin n₃) =
      fun x y z => ∑ q, Tensor.rankOne (φ ∘ a q) (φ ∘ b q) (φ ∘ c q) x y z := by
    funext x y z
    have he := congrArg φ (congrFun (congrFun (congrFun h x) y) z)
    simpa [Tensor.matrixCoefficients, Tensor.rankOne, apply_ite] using he
  apply IsFractionRing.injective (MvPolynomial I F) K
  simp only [map_sum, map_mul]
  exact block_identity (fun q => φ ∘ a q) (fun q => φ ∘ b q) (fun q => φ ∘ c q) hK
    (fun x y => ι (A x y)) (fun x y => ι (B x y)) i k s u

theorem formalCorrect_blockAlgorithm (a : Fin r → Fin n₁ × Fin n₂ → F)
    (b : Fin r → Fin n₂ × Fin n₃ → F) (c : Fin r → Fin n₃ × Fin n₁ → F)
    (h : Tensor.matrixCoefficients (K := F) (Fin n₁) (Fin n₂) (Fin n₃) =
      fun x y z => ∑ q, Tensor.rankOne (a q) (b q) (c q) x y z)
    (P : MatrixAlgorithm F m₁ m₂ m₃) (hP : FormalCorrect P) :
    FormalCorrect (algorithm a b c P) := by
  intro i k
  obtain ⟨⟨i,s⟩,rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨k,u⟩,rfl⟩ := finProdFinEquiv.surjective k
  change familyPolynomial ((recursiveProducts a b P).compose (outputFamily c)) (join i s, join k u) = _
  rw [familyPolynomial_compose, bind₁_outputFamily]
  simp_rw [familyPolynomial_recursiveProducts a b P hP]
  exact polynomial_block_identity (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)
    (I := MatrixInput (n₁*m₁) (n₂*m₂) (n₃*m₃)) a b c h
    (fun x y => X (.inl (x,y))) (fun x y => X (.inr (x,y))) i k s u

theorem square_formal_block_step {n m r : ℕ}
    (hr : Tensor.RankAtMost (matrixTensor F n n n) r) (P : MatrixAlgorithm F m m m)
    (hP : FormalCorrect P) : ∃ Q : MatrixAlgorithm F (n*m) (n*m) (n*m),
    FormalCorrect Q ∧ Q.cost ≤ r * P.cost + 6 * r * n ^ 2 * m ^ 2 := by
  obtain ⟨a,b,c,h⟩ := hr
  refine ⟨algorithm a b c P, formalCorrect_blockAlgorithm a b c h P hP, ?_⟩
  rw [algorithm_cost]
  exact le_of_eq (by ring)

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.RationalMatrixAlgorithm.cost_ofDivisionFree _root_.OAI.LinearAlgebra.SpectralBooks.RationalProgram.cost_ofDivisionFree _root_.OAI.LinearAlgebra.SpectralBooks.RationalProgram.valid_ofDivisionFree _root_.OAI.LinearAlgebra.SpectralBooks.RationalProgram.value_ofDivisionFree _root_.OAI.MatrixMultiplication.Arithmetic.RecursiveBlock.Family.cost_ofMatrix
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Arithmetic MvPolynomial
noncomputable section

variable {F I J : Type*} [Field F]

theorem registerPolynomial_mapSource (f : I → J ⊕ F) {r : ℕ}
    (p : Program F I r) (i : Fin r) :
    registerPolynomial (p.mapSource f) i =
      aeval (fun j => Sum.elim X C (f j) : I → MvPolynomial J F) (registerPolynomial p i) := by
  induction p with
  | nil => exact i.elim0
  | step p g ih =>
    refine Fin.cases ?_ (fun j => ih j) i
    cases g with
    | input j =>
      cases h : f j <;> simp [Program.mapSource, Gate.mapSource, gatePolynomial, h]
    | constant z => simp [Program.mapSource, Gate.mapSource, gatePolynomial]
    | add a b => simp [Program.mapSource, Gate.mapSource, gatePolynomial, ih]
    | sub a b => simp [Program.mapSource, Gate.mapSource, gatePolynomial, ih]
    | mul a b => simp [Program.mapSource, Gate.mapSource, gatePolynomial, ih]

theorem FormalCorrect.pad {a b c A B C : ℕ} {P : MatrixAlgorithm F A B C}
    (hP : FormalCorrect P) (ha : a ≤ A) (hb : b ≤ B) (hc : c ≤ C) :
    FormalCorrect (P.pad ha hb hc) := by
  intro i k
  change registerPolynomial (P.program.mapSource _) (P.output (i.castLE ha) (k.castLE hc)) = _
  rw [registerPolynomial_mapSource, hP, map_sum]
  simp only [map_mul, aeval_X]
  symm
  refine Fintype.sum_of_injective (Fin.castLE hb) (fun a b hab => Fin.ext (congrArg (fun v : Fin B => v.val) hab))
    _ _ ?_ ?_
  · intro j hj
    have hlarge : ¬ j.val < b := fun hsmall => hj ⟨⟨j.val, hsmall⟩, Fin.ext rfl⟩
    simp [padSource, hlarge, i.isLt]
  · intro j
    simp [padSource, i.isLt, j.isLt, k.isLt]

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.RationalMatrixAlgorithm.cost_ofDivisionFree _root_.OAI.LinearAlgebra.SpectralBooks.RationalProgram.value_ofDivisionFree
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Arithmetic Foundation
noncomputable section

variable {F : Type*} [Field F]

private theorem formalCorrect_scalar : FormalCorrect (scalarAlgorithm F) := by
  intro i k
  fin_cases i
  fin_cases k
  change MvPolynomial.X (Sum.inl (0,0)) * MvPolynomial.X (Sum.inr (0,0)) = _
  simp

private theorem squareAdmissible_of_power_costs {a : ℕ} (ha : 2 ≤ a) {τ : ℝ} (hτ : 0 ≤ τ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ t : ℕ,
      ∃ P : MatrixAlgorithm F (a ^ t) (a ^ t) (a ^ t),
        FormalCorrect P ∧ (P.cost : ℝ) ≤ C * ((a : ℝ) ^ (τ + ε)) ^ t) :
    FormalAdmissibleExponent F 1 1 1 τ := by
  intro ε hε
  have ha' : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  obtain ⟨C, hC, hbound⟩ := h ε hε
  refine ⟨C * (a : ℝ) ^ (τ + ε), by positivity, ?_⟩
  intro N hN
  have hd : wireDimension N 1 = N := by simp [wireDimension]
  rw [hd]
  obtain ⟨t, hlow, hhigh⟩ := Foundation.Arithmetic.exists_power_cover ha hN
  obtain ⟨P, hP, hcost⟩ := hbound t
  refine ⟨P.pad hlow hlow hlow, hP.pad hlow hlow hlow, ?_⟩
  rw [MatrixAlgorithm.pad_cost_eq]
  apply hcost.trans
  calc
    _ = C * ((a ^ t : ℕ) : ℝ) ^ (τ + ε) := by rw [Nat.cast_pow, Real.rpow_pow_comm ha'.le]
    _ ≤ C * ((a : ℝ) * N) ^ (τ + ε) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hhigh) (by linarith)) hC.le
    _ = _ := by rw [Real.mul_rpow ha'.le (Nat.cast_nonneg _)]; ring

private theorem rpow_formalOmega_le_of_block_step {n R : ℕ} (hn : 2 ≤ n)
    (hR : n * n ≤ R)
    (hstep : ∀ (m : ℕ) (P : MatrixAlgorithm F m m m), FormalCorrect P →
      ∃ Q : MatrixAlgorithm F (n*m) (n*m) (n*m), FormalCorrect Q ∧
        Q.cost ≤ R * P.cost + 6 * R * n ^ 2 * m ^ 2) :
    (n : ℝ) ^ formalOmega F 1 1 1 ≤ R := by
  have hn' : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hR' : (0 : ℝ) < R := by
    exact_mod_cast (Nat.mul_pos (by omega : 0 < n) (by omega : 0 < n)).trans_le hR
  let τ := Real.logb (n : ℝ) R
  have hrate : (n : ℝ) ^ τ = R := Real.rpow_logb (by linarith) hn'.ne' hR'
  have hτ : 0 ≤ τ := Real.logb_nonneg hn' (by exact_mod_cast (show 1 ≤ R by nlinarith))
  let K := 6 * R * n ^ 2
  have powers (t : ℕ) :
      ∃ P : MatrixAlgorithm F (n ^ t) (n ^ t) (n ^ t),
        FormalCorrect P ∧ P.cost ≤ rectangularBlockCost n n R K t := by
    induction t with
    | zero =>
      simpa using (show ∃ P : MatrixAlgorithm F 1 1 1, FormalCorrect P ∧ P.cost ≤ 1 from
        ⟨scalarAlgorithm F, formalCorrect_scalar, (scalarAlgorithm_cost F).le⟩)
    | succ t ih =>
      obtain ⟨P, hP, hcost⟩ := ih
      obtain ⟨Q, hQ, hrec⟩ := hstep (n^t) P hP
      rw [pow_succ']
      refine ⟨Q, hQ, hrec.trans ?_⟩
      apply Nat.add_le_add (Nat.mul_le_mul_left R hcost)
      change K * (n ^ t) ^ 2 ≤ K * ((n*n)^t + (n^2)^t)
      rw [← pow_mul, Nat.mul_comm t 2, pow_mul]
      exact Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
  have hadm : FormalAdmissibleExponent F 1 1 1 τ := by
    apply squareAdmissible_of_power_costs hn hτ
    intro ε hε
    have hsize : ((n * n : ℕ) : ℝ) ≤ (n : ℝ) ^ τ := by rw [hrate]; exact_mod_cast hR
    obtain ⟨C, hC, hCbound⟩ := rectangularBlockCost_bound (b := n) (R := R) (K := K) hn hε
      hrate.ge hsize (by simpa [pow_two] using hsize)
    refine ⟨C, hC, fun t => ?_⟩
    obtain ⟨P, hP, hc⟩ := powers t
    exact ⟨P, hP, (Nat.cast_le.mpr hc).trans (hCbound t)⟩
  rw [← hrate]
  apply Real.rpow_le_rpow_of_exponent_le hn'.le
  exact csInf_le (s := {σ : ℝ | FormalAdmissibleExponent F 1 1 1 σ})
    ⟨loads 1 1 1 0, fun _ h => h.load_le 0⟩ hadm

theorem rpow_formalOmega_le_tensorRank (F : Type*) [Field F] {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) ^ formalOmega F 1 1 1 ≤ tensorRank (matrixTensor F n n n) := by
  apply rpow_formalOmega_le_of_block_step hn
  · exact (le_max_left _ _).trans (matrix_flattening_le_tensorRank F (by omega) (by omega) (by omega))
  · exact fun _ P hP => square_formal_block_step (rankAtMost_tensorRank _) P hP

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open MatrixMultiplication.Foundation

private theorem matrixCoefficients_rankAtMost_reindex {F A B C A' B' C' : Type*}
    [Field F] [DecidableEq A] [DecidableEq B] [DecidableEq C]
    [DecidableEq A'] [DecidableEq B'] [DecidableEq C']
    (f : A' ≃ A) (g : B' ≃ B) (j : C' ≃ C) {r : ℕ}
    (h : Tensor.RankAtMost (Tensor.matrixCoefficients (K := F) A B C) r) :
    Tensor.RankAtMost (Tensor.matrixCoefficients (K := F) A' B' C') r := by
  have h' := h.pullback (Prod.map f g) (Prod.map g j) (Prod.map j f)
  convert h' using 1
  all_goals try with_reducible_and_instances rfl
  funext x y z
  simp [Tensor.pullback, Tensor.matrixCoefficients]

theorem tensorRank_matrixTensor_power (F : Type*) [Field F] (a b c k : ℕ) :
    tensorRank (Tensor.power (matrixTensor F a b c) k) =
      tensorRank (matrixTensor F (a ^ k) (b ^ k) (c ^ k)) := by
  let e (n : ℕ) : (Fin k → Fin n) ≃ Fin (n ^ k) := Fintype.equivFinOfCardEq (by simp)
  apply le_antisymm <;> apply tensorRank_le_of_rankAtMost
  · have h := matrixCoefficients_rankAtMost_reindex (e c) (e a) (e b)
      (rankAtMost_tensorRank (matrixTensor F (a ^ k) (b ^ k) (c ^ k)))
    have h' := h.pullback
      (fun x : Fin k → Fin c × Fin a => (fun i => (x i).1, fun i => (x i).2))
      (fun y : Fin k → Fin a × Fin b => (fun i => (y i).1, fun i => (y i).2))
      (fun z : Fin k → Fin b × Fin c => (fun i => (z i).1, fun i => (z i).2))
    convert h' using 1
    all_goals try with_reducible_and_instances rfl
    funext x y z
    exact Tensor.matrixCoefficients_power k
      (fun i => (x i).1, fun i => (x i).2)
      (fun i => (y i).1, fun i => (y i).2)
      (fun i => (z i).1, fun i => (z i).2)
  · exact matrixCoefficients_rankAtMost_reindex (e c).symm (e a).symm (e b).symm
      (matrix_power_rankAtMost F k)

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.BinPackingGames.Foundations.PCP.InitialGraph.vertexNonempty _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.noncentralGrid_nonempty _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1 _root_.OAI.LinearAlgebra.SpectralBooks.UniformDecorations.instNonemptyTag
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Foundation Filter
open scoped Topology

noncomputable section

theorem square_asymptoticRank_le_of_rank_growth (F : Type*) [Field F] {n : ℕ} (hn : 0 < n)
    {ω : ℝ} (hgrowth : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      (tensorRank (matrixTensor F (wireDimension N 1) (wireDimension N 1) (wireDimension N 1)) : ℝ)
        ≤ C * (N : ℝ) ^ (ω + ε)) :
    asymptoticRank (matrixTensor F n n n) ≤ (n : ℝ) ^ ω := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hcont : Continuous fun ε : ℝ => (n : ℝ) ^ (ω + ε) :=
    (Real.continuous_const_rpow hn').comp (continuous_const.add continuous_id)
  have hlim : Tendsto (fun ε : ℝ => (n : ℝ) ^ (ω + ε)) (𝓝[>] 0) (𝓝 ((n : ℝ) ^ ω)) := by
    simpa using (hcont.continuousAt (x := 0) |>.continuousWithinAt (s := Set.Ioi 0)).tendsto
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with ε hε
  obtain ⟨C, hC, hbound⟩ := hgrowth ε hε
  let r := (n : ℝ) ^ (ω + ε)
  have wd (N : ℕ) : wireDimension N 1 = N := by simp [wireDimension]
  have hr : 0 ≤ r := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hroot : Tendsto (fun k : ℕ => C ^ ((k : ℝ)⁻¹)) atTop (𝓝 1) := by
    simpa only [Real.rpow_zero, Function.comp_def] using
      (Real.continuousAt_const_rpow (a := C) (b := 0) hC.ne').tendsto.comp
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  apply le_of_tendsto_of_tendsto (tendsto_tensorRank_power_root _)
    (show Tendsto (fun k : ℕ => C ^ ((k : ℝ)⁻¹) * r) atTop (𝓝 r) by simpa using hroot.mul_const r)
  filter_upwards [eventually_ne_atTop (0 : ℕ)] with k hk
  have hg : (tensorRank (Tensor.power (matrixTensor F n n n) k) : ℝ) ≤ C * r ^ k := by
    rw [tensorRank_matrixTensor_power]
    have hb := hbound (n ^ k) (Nat.one_le_pow _ _ hn)
    rw [wd] at hb
    simpa only [Nat.cast_pow,
      ← Real.rpow_natCast_mul (Nat.cast_nonneg n), mul_comm (k : ℝ), Real.rpow_mul_natCast
      (Nat.cast_nonneg n)] using hb
  calc
    _ ≤ (C * r ^ k) ^ ((k : ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) hg (by positivity)
    _ = _ := by rw [Real.mul_rpow hC.le (pow_nonneg hr _), Real.pow_rpow_inv_natCast hr hk]

theorem square_asymptoticRank_le_rpow_formalOmega (F : Type*) [Field F] {n : ℕ} (hn : 0 < n) :
    asymptoticRank (matrixTensor F n n n) ≤ (n : ℝ) ^ formalOmega F 1 1 1 :=
  square_asymptoticRank_le_of_rank_growth F hn
    (formalOmega_admissible F (by norm_num) (by norm_num) (by norm_num)).rank_growth

theorem rpow_formalOmega_le_asymptoticRank (F : Type*) [Field F] {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) ^ formalOmega F 1 1 1 ≤ asymptoticRank (matrixTensor F n n n) := by
  apply le_ciInf
  intro k
  rw [tensorRank_matrixTensor_power]
  apply (Real.le_rpow_inv_iff_of_pos (by positivity) (by positivity)
    (show 0 < (k : ℝ) + 1 by positivity)).mpr
  rw [← Nat.cast_succ, Real.rpow_natCast, Real.rpow_pow_comm (Nat.cast_nonneg n), ← Nat.cast_pow]
  apply rpow_formalOmega_le_tensorRank
  exact hn.trans (le_self_pow (by omega) (by omega))

theorem square_asymptoticRank_eq_rpow_formalOmega (F : Type*) [Field F] {n : ℕ} (hn : 2 ≤ n) :
    asymptoticRank (matrixTensor F n n n) = (n : ℝ) ^ formalOmega F 1 1 1 :=
  le_antisymm (square_asymptoticRank_le_rpow_formalOmega F (by omega))
    (rpow_formalOmega_le_asymptoticRank F hn)

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

theorem FormalAdmissibleExponent.toDivision {F : Type*} [Field F] {w12 w23 w31 τ : ℝ}
    (hτ : FormalAdmissibleExponent F w12 w23 w31 τ) :
    DivisionAdmissibleExponent F w12 w23 w31 τ := by
  intro ε hε
  obtain ⟨C, hC, hbound⟩ := hτ ε hε
  refine ⟨C, hC, fun N hN => ?_⟩
  obtain ⟨P, hP, hcost⟩ := hbound N hN
  exact ⟨.ofDivisionFree P, RationalMatrixAlgorithm.correct_ofDivisionFree hP, by simpa using hcost⟩

section RankBound

variable {F : Type*} [Field F]
variable (hfinite : ∀ (x y z : ℕ), 0 < x → 0 < y → 0 < z →
  RadicalTest (loads (Real.logb 2 x) (Real.logb 2 y) (Real.logb 2 z))
    (Real.logb 2 (tensorRank (matrixTensor (AlgebraicClosure F) x y z))))

theorem DivisionAdmissibleExponent.rank_growth {w12 w23 w31 τ : ℝ}
    (hτ : DivisionAdmissibleExponent F w12 w23 w31 τ) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      (tensorRank (matrixTensor (AlgebraicClosure F) (wireDimension N w12) (wireDimension N w23)
        (wireDimension N w31)) : ℝ) ≤ C * (N : ℝ) ^ (τ + ε) := by
  obtain ⟨C, hC, hc⟩ := hτ ε hε
  refine ⟨2 * C, by positivity, ?_⟩
  intro N hN
  obtain ⟨P, hP, hPCost⟩ := hc N hN
  calc
    _ ≤ (2 : ℝ) * P.cost := by exact_mod_cast algebraicClosure_rank_le_twice_cost hP
    _ ≤ 2 * (C * (N : ℝ) ^ (τ + ε)) := by linarith only [hPCost]
    _ = _ := by ring

end RankBound

theorem divisionOmega_square_eq_formalOmega (F : Type*) [Field F] :
    divisionOmega F 1 1 1 = formalOmega F 1 1 1 := by
  let S := {τ : ℝ | DivisionAdmissibleExponent F 1 1 1 τ}
  have hω : DivisionAdmissibleExponent F 1 1 1 (formalOmega F 1 1 1) :=
    (formalOmega_admissible F (by norm_num) (by norm_num) (by norm_num)).toDivision
  have hlower (τ : ℝ) (hτ : τ ∈ S) : formalOmega F 1 1 1 ≤ τ := by
    apply (Real.rpow_le_rpow_left_iff (show (1 : ℝ) < 2 by norm_num)).mp
    have h := square_asymptoticRank_le_of_rank_growth (AlgebraicClosure F) (n := 2)
      (by decide) (DivisionAdmissibleExponent.rank_growth hτ)
    rw [asymptoticRank_matrixTensor_baseChange F (AlgebraicClosure F),
      square_asymptoticRank_eq_rpow_formalOmega F (by decide)] at h
    exact h
  exact le_antisymm (csInf_le (s := S) ⟨_, fun τ hτ => hlower τ hτ⟩ hω)
    (le_csInf (s := S) ⟨_, hω⟩ hlower)

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace DyadicSegment

variable {X : Type*}

theorem grid_even (mid : X → X → X) (x y : X) (n k : ℕ) :
    grid mid x y (n + 1) (2 * k) = grid mid x y n k := by
  simp [grid]

theorem grid_odd (mid : X → X → X) (x y : X) (n k : ℕ) :
    grid mid x y (n + 1) (2 * k + 1) =
      mid (grid mid x y n k) (grid mid x y n (k + 1)) := by
  simp [grid, show (2 * k + 1) / 2 = k by omega,
    show (2 * k + 1) % 2 = 1 by omega]

theorem grid_zero (mid : X → X → X) (x y : X) (n : ℕ) :
    grid mid x y n 0 = x := by
  induction n with
  | zero => simp [grid]
  | succ n ih => simpa using (grid_even mid x y n 0).trans ih

theorem grid_last (mid : X → X → X) (x y : X) (n : ℕ) :
    grid mid x y n (2 ^ n) = y := by
  induction n with
  | zero => simp [grid]
  | succ n ih => rwa [pow_succ', grid_even]

variable [MetricSpace X]

theorem grid_adjacent (mid : X → X → X)
    (hm : ∀ a b, dist a (mid a b) = dist a b / 2 ∧ dist (mid a b) b = dist a b / 2)
    (x y : X) (n k : ℕ) (hk : k < 2 ^ n) :
    dist (grid mid x y n k) (grid mid x y n (k + 1)) = dist x y / 2 ^ n := by
  induction n generalizing k with
  | zero =>
    have : k = 0 := by simpa using hk
    simp [this, grid]
  | succ n ih =>
    rw [pow_succ'] at hk
    let j := k / 2
    have hj : j < 2 ^ n := by dsimp [j]; omega
    have cases : k = 2 * j ∨ k = 2 * j + 1 := by dsimp [j]; omega
    have half : dist x y / 2 ^ n / 2 = dist x y / 2 ^ (n + 1) := by
      rw [pow_succ, div_div]
    rcases cases with he | ho
    · rw [he, grid_even, grid_odd, (hm _ _).1, ih _ hj, half]
    · rw [ho, show 2 * j + 1 + 1 = 2 * (j + 1) by omega,
        grid_odd, grid_even, (hm _ _).2, ih _ hj, half]

private theorem chain_dist_le (p : ℕ → X) (N : ℕ) (δ : ℝ)
    (h : ∀ k < N, dist (p k) (p (k + 1)) ≤ δ) (k l : ℕ) (hkl : k ≤ l) (hl : l ≤ N) :
    dist (p k) (p l) ≤ ((l : ℝ) - k) * δ := by
  induction l, hkl using Nat.le_induction with
  | base => simp
  | succ l hkl ih =>
    have h₁ := ih (by omega)
    have h₂ := h l (by omega)
    have h₃ := dist_triangle (p k) (p l) (p (l + 1))
    push_cast
    linarith

theorem grid_dist (mid : X → X → X)
    (hm : ∀ a b, dist a (mid a b) = dist a b / 2 ∧ dist (mid a b) b = dist a b / 2)
    (x y : X) (n k l : ℕ) (hkl : k ≤ l) (hl : l ≤ 2 ^ n) :
    dist (grid mid x y n k) (grid mid x y n l) = ((l : ℝ) - k) / 2 ^ n * dist x y := by
  let p := grid mid x y n
  let N := 2 ^ n
  let δ := dist x y / 2 ^ n
  have bound := chain_dist_le p N δ (fun i hi => (grid_adjacent mid hm x y n i hi).le)
  have full : (N : ℝ) * δ = dist x y := by
    dsimp [N, δ]
    push_cast
    field_simp
  have ends : dist (p 0) (p N) = dist x y := by
    simp only [p, N, grid_zero, grid_last]
  have h₁ := bound 0 k (Nat.zero_le _) (hkl.trans hl)
  have h₂ := bound l N hl le_rfl
  have h₃ := dist_triangle (p 0) (p k) (p N)
  have h₄ := dist_triangle (p k) (p l) (p N)
  rw [ends] at h₃
  simp only [Nat.cast_zero, sub_zero] at h₁
  change dist (p k) (p l) = _
  rw [show ((l : ℝ) - k) / 2 ^ n * dist x y = ((l : ℝ) - k) * δ by dsimp [δ]; ring]
  exact le_antisymm (bound k l hkl hl) (by linarith)

end DyadicSegment

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

open Filter Topology

namespace DyadicSegment

theorem index_mono (n : ℕ) : Monotone (index n) :=
  fun _ _ h ↦ Nat.floor_mono (mul_le_mul_of_nonneg_left h (by positivity))

theorem index_le (n : ℕ) {t : ℝ} (ht : t ≤ 1) : index n t ≤ 2 ^ n := by
  simpa using index_mono n ht

theorem index_refine (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    index (n + 1) t = 2 * index n t ∨ index (n + 1) t = 2 * index n t + 1 := by
  have hfloor : (index n t : ℝ) ≤ 2 ^ n * t := Nat.floor_le (by positivity)
  have hsucc : 2 ^ n * t < (index n t : ℝ) + 1 := Nat.lt_floor_add_one _
  have hlo : 2 * index n t ≤ index (n + 1) t := by
    apply Nat.le_floor
    push_cast
    rw [pow_succ]
    linarith
  have hhi : index (n + 1) t < 2 * index n t + 2 := by
    apply (Nat.floor_lt (by positivity)).2
    push_cast
    rw [pow_succ]
    linarith
  omega

theorem tendsto_index_div {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ ↦ (index n t : ℝ) / 2 ^ n) atTop (𝓝 t) := by
  have hmesh : Tendsto (fun n : ℕ ↦ 1 / (2 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa only [one_div, inv_pow] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa only [sub_zero] using (tendsto_const_nhds (x := t)).sub hmesh) tendsto_const_nhds
  · intro n
    have h := Nat.lt_floor_add_one ((2 : ℝ) ^ n * t)
    change (2 : ℝ) ^ n * t < (index n t : ℝ) + 1 at h
    change t - 1 / 2 ^ n ≤ (index n t : ℝ) / 2 ^ n
    rw [le_div_iff₀ (by positivity), sub_mul, div_mul_cancel₀ _ (by positivity)]
    linarith
  · intro n
    apply (div_le_iff₀ (by positivity)).2
    rw [mul_comm]
    exact Nat.floor_le (by positivity)

end DyadicSegment

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_coeff_ne_zero_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_restricts_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Relocation.MovingTensor.ofPower_grouped _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Relocation.MovingTensor.ofRaw_grouped _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.contractNew_coeff_sum _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutRank_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.groupClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SpectralPlacementPrices.diagonal_empty _root_.OAI.LinearAlgebra.SpectralBooks.SpectralPlacementPrices.diagonal_singleton
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SpectralPlacementPrices

open SiteTensor

variable {X K : Type*} [PseudoMetricSpace X] [Field K]

theorem separationQuotient_price (P : SpectralPlacementPrices K X)
    {I : Type} [Fintype I] (T : Raw.{0} I K) (x : I → X) :
    P.separationQuotient.price T (SeparationQuotient.mk ∘ x) = P.price T x := by
  let y := representative ∘ SeparationQuotient.mk ∘ x
  have hdist (i : I) : dist (y i) (x i) = 0 := by
    change dist (representative _) _ = 0
    rw [← SeparationQuotient.dist_mk, mk_representative]
    exact dist_self _
  have h := P.transport T y x
  change P.price T y = P.price T x
  simpa [hdist] using h

end SpectralPlacementPrices

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedAddMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

noncomputable section

open scoped NNReal
variable {J : Type} [Fintype J] [Nonempty J] {K : Type*} [Field K]
  (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop))
  (c : ℝ) (hc : 0 ≤ c)

include hc in

theorem exists_metric_price_realization :
    ∃ (X : Type) (_ : MetricSpace X) (P : SpectralPlacementPrices K X) (ι : J → X),
      Function.Surjective ι ∧
      (∀ s t, dist (ι s) (ι t) = rawWireDistance φ c s t) ∧
      ∀ {I : Type} [Fintype I] (T : Raw.{0} I K) (p : I → J),
        P.price T (ι ∘ p) = rawLogPrice φ c (T.group p) := by
  let := wirePseudoMetric φ c hc
  let P := finitePlacementPrices φ c hc
  refine ⟨SeparationQuotient J, inferInstance, P.separationQuotient,
    SeparationQuotient.mk, SeparationQuotient.surjective_mk, SeparationQuotient.dist_mk, ?_⟩
  intro I _ T p
  exact P.separationQuotient_price T p

end
end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

section

open SiteTensor

variable {K : Type*} [Field K]

theorem IsWireMidpoint.map {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {a b m : X} (h : IsWireMidpoint a b m) {f : X → Y} (hf : Isometry f) :
    IsWireMidpoint (f a) (f b) (f m) := by
  simpa only [IsWireMidpoint, hf.dist_eq] using h

attribute [instance] FinitePriceSpace.metric FinitePriceSpace.finite

private theorem insert_finite_midpoints (h : HasFiniteMidpointExtensions K) (A : FinitePriceSpace K)
    (s : Finset (A.carrier × A.carrier)) :
    ∃ (B : FinitePriceSpace K) (f : PriceEmbedding A.prices B.prices),
      ∀ p ∈ s, ∃ m, IsWireMidpoint (f.map p.1) (f.map p.2) m := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨A, PriceEmbedding.refl _, by simp⟩
  | @insert p s _ ih =>
    obtain ⟨B, f, hs⟩ := ih
    obtain ⟨C, g, m, hm⟩ := h B (f.map p.1) (f.map p.2)
    refine ⟨C, f.trans g, fun q hq ↦ ?_⟩
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact ⟨m, hm⟩
    obtain ⟨n, hn⟩ := hs q hq
    exact ⟨g.map n, hn.map g.isometry⟩

theorem HasFiniteMidpointExtensions.all_pairs (h : HasFiniteMidpointExtensions K)
    (A : FinitePriceSpace K) :
    ∃ (B : FinitePriceSpace K) (f : PriceEmbedding A.prices B.prices),
      ∀ a b, ∃ m, IsWireMidpoint (f.map a) (f.map b) m := by
  classical
  let := Fintype.ofFinite A.carrier
  obtain ⟨B, f, hf⟩ := insert_finite_midpoints h A Finset.univ
  exact ⟨B, f, fun a b ↦ hf (a,b) (Finset.mem_univ _)⟩

theorem HasFiniteMidpointExtensions.tower (h : HasFiniteMidpointExtensions K)
    (A : FinitePriceSpace K) :
    ∃ T : MidpointTower K, Nonempty (PriceEmbedding A.prices (T.stage 0).prices) := by
  classical
  choose next embed mid using h.all_pairs
  let stage : ℕ → FinitePriceSpace K := Nat.rec A (fun _ B ↦ next B)
  let T : MidpointTower K := ⟨stage, fun n ↦ embed (stage n), fun n ↦ mid (stage n)⟩
  exact ⟨T, ⟨PriceEmbedding.refl _⟩⟩

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_coeff_ne_zero_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_restricts_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Relocation.MovingTensor.ofPower_grouped _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Relocation.MovingTensor.ofRaw_grouped _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutRank_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.groupClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators Classical
noncomputable section

namespace SiteTensor.Raw

variable {I : Type*} (K : Type*) [Field K]

theorem contractNew_newStar_coeff [Fintype I] (a b : I) (A B : Type) [Fintype A] [Fintype B]
    (ξ : A × B → K) (x : ∀ i, (i = a → A) × (i = b → B)) :
    ((newStar K a b A B).contractNew ξ).coeff x = ξ ((x a).1 rfl, (x b).2 rfl) := by
  change (∑ s : A × B, ξ s * ((if s.1 = (x a).1 rfl then 1 else 0) *
    (if s.2 = (x b).2 rfl then 1 else 0))) = _
  rw [Fintype.sum_prod_type]
  simp [mul_ite]

end SiteTensor.Raw

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedAddMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_coeff_ne_zero_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_restricts_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Relocation.MovingTensor.ofPower_grouped _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Relocation.MovingTensor.ofRaw_grouped _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_intervalWire _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutRank_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.groupClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical

namespace SiteTensor

variable {I : Type*} (K : Type*) [Field K]

private theorem twoDiagonal_coeff (A : Type) [Fintype A] (x : Fin 2 → A) :
    (Raw.diagonal (Fin 2) K A).coeff x = if x 0 = x 1 then 1 else 0 := by
  rw [Raw.diagonal_coeff_at (1 : Fin 2)]
  simp [Fin.forall_fin_two]

theorem ofRaw_newStar [Fintype I] (a b : I) (A B : Type) [Fintype A] [Fintype B] :
    ofRaw (Raw.newStar K a b A B) =
      ofRaw ((Raw.diagonal (Fin 2) K A).group ![none, some a]) *
      ofRaw ((Raw.diagonal (Fin 2) K B).group ![none, some b]) := by
  let W (i : I) (D : Type) [Fintype D] := (Raw.diagonal (Fin 2) K D).group ![none, some i]
  let e (s : Option I) : (Raw.newStar K a b A B).Leg s ≃ ((W a A).mul (W b B)).Leg s :=
    match s with
    | none => (newLegEquiv a A none).prodCongr (newLegEquiv b B none)
    | some i => (newLegEquiv a A (some i)).prodCongr (newLegEquiv b B (some i))
  rw [← ofRaw_mul]
  apply ofRaw_eq_iff.mpr (Raw.reindex_equivalent e ?_)
  intro x
  let u (j : Fin 2) : A := (e (![none, some a] j) (x _)).1 ⟨j, rfl⟩
  let v (j : Fin 2) : B := (e (![none, some b] j) (x _)).2 ⟨j, rfl⟩
  change _ = (Raw.diagonal (Fin 2) K A).coeff u * (Raw.diagonal (Fin 2) K B).coeff v
  rw [twoDiagonal_coeff K A u, twoDiagonal_coeff K B v]
  rfl

end SiteTensor

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedAddMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instNoZeroDivisorsTensorClassOfNonempty _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instNontrivialTensorClassOfNonempty _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_add _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_nsmul _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_single _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_unitChord _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.left_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.left_unit _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.right_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.right_unit _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_coeff_ne_zero_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_restricts_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Relocation.MovingTensor.ofPower_grouped _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Relocation.MovingTensor.ofRaw_grouped _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_embedOldProduct _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_intervalWire _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_eq _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.coeffValue_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.contractNew_coeff_sum _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutRank_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_le_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_one _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.groupClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofCoeffs_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_diagonal_eq_natCast _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_diagonal_fin_eq_natCast _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.pullbackSpectrum_apply _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.rawWireDistance_self _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.withTrivialHom_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical BigOperators

namespace SiteTensor.Raw

variable {I K : Type*}

variable [Fintype I] [Field K]

private theorem grouped_diagonal_coeff_basis (a b : I) (D : Type) [Fintype D] :
    ((diagonal (Fin 2) K D).group ![a,b]).coeff =
      Crossing.basisTensor (F := K)
        (fun (d : D) (i : I) (_ : {j : Fin 2 // ![a,b] j = i}) ↦ d) := by
  funext x
  apply Finset.sum_congr rfl
  intro d _
  let z (j : Fin 2) : D := x (![a,b] j) ⟨j, rfl⟩
  have he : (z = fun _ ↦ d) ↔ x = fun _ _ ↦ d := by
    constructor
    · intro h
      funext i ⟨j, hj⟩
      subst i
      exact congrFun h j
    · rintro rfl
      rfl
  by_cases h : z = fun _ ↦ d
  · exact (ite_eq_left h).trans (ite_eq_left (he.mp h)).symm
  · exact (ite_eq_right h).trans (ite_eq_right (h ∘ he.mpr)).symm

private theorem endpointMatrix_restricts_factor (a b : I) {A B D : Type}
    [Fintype A] [Fintype B] [Fintype D] (M : A → B → K) (L : A → D → K) (R : B → D → K)
    (hM : ∀ x y, M x y = ∑ d, L x d * R y d) :
    (endpointMatrix a b A B M).Restricts ((diagonal (Fin 2) K D).group ![a,b]) := by
  unfold Restricts
  rw [grouped_diagonal_coeff_basis]
  apply (Crossing.restriction_basisTensor_iff _ _).mpr
  refine ⟨fun i x y ↦
    (if h : i = a then L (x.1 h) (y ⟨0,h.symm⟩) else 1) *
    (if h : i = b then R (x.2 h) (y ⟨1,h.symm⟩) else 1), fun x ↦ ?_⟩
  change M ((x a).1 rfl) ((x b).2 rfl) = _
  rw [hM]
  apply Finset.sum_congr rfl
  intro d _
  rw [Finset.prod_mul_distrib]
  congr 1
  · rw [Finset.prod_eq_single a] <;> simp_all
  · rw [Finset.prod_eq_single b] <;> simp_all

theorem endpointMatrix_restricts_leftWire (a b : I) {A B : Type} [Fintype A] [Fintype B]
    (M : A → B → K) :
    (endpointMatrix a b A B M).Restricts ((diagonal (Fin 2) K A).group ![a,b]) := by
  apply endpointMatrix_restricts_factor a b M (fun x d ↦ if d = x then 1 else 0)
    (fun y d ↦ M d y)
  intro x y
  simp [ite_mul]

theorem endpointMatrix_restricts_rightWire (a b : I) {A B : Type} [Fintype A] [Fintype B]
    (M : A → B → K) :
    (endpointMatrix a b A B M).Restricts ((diagonal (Fin 2) K B).group ![a,b]) := by
  apply endpointMatrix_restricts_factor a b M (fun x d ↦ M x d)
    (fun y d ↦ if d = y then 1 else 0)
  intro x y
  simp [mul_ite]

theorem ofRaw_endpointMatrix_diagonal (a b : I) (A : Type) [Fintype A] :
    ofRaw (endpointMatrix a b A A (fun x y ↦ if x = y then (1 : K) else 0)) =
      ofRaw ((diagonal (Fin 2) K A).group ![a,b]) := by
  symm
  apply ofRaw_eq_iff.mpr (reindex_equivalent (fun i ↦ endpointLegEquiv a b i A) ?_)
  intro x
  let z (j : Fin 2) : A := x (![a,b] j) ⟨j,rfl⟩
  change (diagonal (Fin 2) K A).coeff z = if z 0 = z 1 then 1 else 0
  rw [diagonal_coeff_at (1 : Fin 2)]
  simp [Fin.forall_fin_two]

end SiteTensor.Raw

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedAddMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

variable {A I : Type} [Fintype A] [Nonempty A] [Fintype I] [Nonempty I]
variable (K : Type*) [CommSemiring K] (σ : A → I)

theorem ofRaw_group_diagonal_fun_fin (D : Type) [Fintype D] (n : ℕ) :
    ofRaw ((Raw.diagonal A K (Fin n → D)).group σ) =
      ofRaw ((Raw.diagonal A K D).group σ) ^ n := by
  change groupMulHom σ (ofRaw (Raw.diagonal A K (Fin n → D))) =
    groupMulHom σ (ofRaw (Raw.diagonal A K D)) ^ n
  rw [ofRaw_diagonal_eq_natCast, ofRaw_diagonal_eq_natCast, Fintype.card_fun,
    Fintype.card_fin, Nat.cast_pow, map_pow]

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.BinPackingGames.Foundations.PCP.InitialGraph.vertexNonempty _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedAddMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.noncentralGrid_nonempty _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1 _root_.OAI.LinearAlgebra.SpectralBooks.UniformDecorations.instNonemptyTag
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_add _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_nsmul _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_single _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_unitChord _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.left_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.left_unit _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.right_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.right_unit _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Relocation.MovingTensor.ofPower_grouped _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Relocation.MovingTensor.ofRaw_grouped _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_embedOldProduct _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_intervalWire _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_eq _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutRank_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_le_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_one _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.pullbackSpectrum_apply _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.withTrivialHom_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators Classical NNReal
noncomputable section

namespace SiteTensor

variable {I : Type} {K : Type*} [Fintype I] [Nonempty I] [Field K]
variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I K → _ → Prop))

omit [Nonempty I] in
private theorem contractNew_newStar_eq (a b : I) (A B : Type) [Fintype A] [Fintype B]
    (ξ : A × B → K) :
    (Raw.newStar K a b A B).contractNew ξ =
      Raw.endpointMatrix a b A B (fun s t ↦ ξ (s,t)) := by
  exact congrArg (Raw.mk _ _) (funext (Raw.contractNew_newStar_coeff K a b A B ξ))

theorem contractionPrice_newStar_le (a b : I) (A B : Type) [Fintype A] [Fintype B] :
    contractionPrice φ (Raw.newStar K a b A B) ≤
      min (rawLogPrice φ 1 ((Raw.diagonal (Fin 2) K A).group ![a,b]))
          (rawLogPrice φ 1 ((Raw.diagonal (Fin 2) K B).group ![a,b])) := by
  apply ciSup_le
  intro ξ
  rw [contractNew_newStar_eq a b A B ξ]
  exact le_min (rawLogPrice_mono φ zero_le_one (Raw.endpointMatrix_restricts_leftWire a b _))
    (rawLogPrice_mono φ zero_le_one (Raw.endpointMatrix_restricts_rightWire a b _))

theorem contractionPrice_newStar_self (a b : I) (A : Type) [Fintype A] :
    contractionPrice φ (Raw.newStar K a b A A) =
      rawLogPrice φ 1 ((Raw.diagonal (Fin 2) K A).group ![a,b]) := by
  apply le_antisymm ((contractionPrice_newStar_le φ a b A A).trans (min_le_left _ _))
  let ξ (s : A × A) : K := if s.1 = s.2 then 1 else 0
  have h := le_contractionPrice φ (Raw.newStar K a b A A) ξ
  rw [contractNew_newStar_eq, rawLogPrice, Raw.ofRaw_endpointMatrix_diagonal] at h
  exact h

private theorem logPrice_wire_power (a b : I) (n : ℕ) :
    rawLogPrice φ 1 ((Raw.diagonal (Fin 2) K (Fin n → Fin 2)).group ![a,b]) =
      n * rawWireDistance φ 1 a b := by
  rw [rawLogPrice, ofRaw_group_diagonal_fun_fin]
  change 1 * Real.logb 2 (normalizedSpectrum.toRingHom φ (_ ^ n) : ℝ≥0) = _
  rw [map_pow, NNReal.coe_pow, Real.logb_pow, one_mul]
  simp [rawWireDistance, rawLogPrice, normalizedSpectrum.toRingHom]

private theorem ofRaw_newStar_words (a b : I) (m n : ℕ) :
    ofRaw (Raw.newStar K a b (Fin m → Fin 2) (Fin n → Fin 2)) =
      ofRaw ((Raw.diagonal (Fin 2) K (Fin 2)).group ![none,some a]) ^ m *
      ofRaw ((Raw.diagonal (Fin 2) K (Fin 2)).group ![none,some b]) ^ n := by
  rw [ofRaw_newStar, ofRaw_group_diagonal_fun_fin, ofRaw_group_diagonal_fun_fin]

theorem classContractionPrice_wire_powers_le (a b : I) (m n : ℕ) :
    classContractionPrice φ
      (ofRaw ((Raw.diagonal (Fin 2) K (Fin 2)).group ![none,some a]) ^ m *
       ofRaw ((Raw.diagonal (Fin 2) K (Fin 2)).group ![none,some b]) ^ n) ≤
      min (m : ℝ) n * rawWireDistance φ 1 a b := by
  rw [← ofRaw_newStar_words]
  have h := contractionPrice_newStar_le φ a b (Fin m → Fin 2) (Fin n → Fin 2)
  have hdist : 0 ≤ rawWireDistance φ 1 a b := rawLogPrice_nonneg φ zero_le_one _
  rw [logPrice_wire_power, logPrice_wire_power, ← min_mul_of_nonneg _ _ hdist] at h
  exact h

theorem classContractionPrice_wire_powers_self (a b : I) (m : ℕ) :
    classContractionPrice φ
      (ofRaw ((Raw.diagonal (Fin 2) K (Fin 2)).group ![none,some a]) ^ m *
       ofRaw ((Raw.diagonal (Fin 2) K (Fin 2)).group ![none,some b]) ^ m) =
      (m : ℝ) * rawWireDistance φ 1 a b := by
  rw [← ofRaw_newStar_words]
  exact (contractionPrice_newStar_self φ a b (Fin m → Fin 2)).trans
    (logPrice_wire_power φ a b m)

end SiteTensor

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedAddMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

universe v
variable {A I : Type} {K : Type*} [Fintype A] [Fintype I] [CommSemiring K]

theorem ofRaw_embedOld_eq_group_some (T : Raw.{v} I K) :
    ofRaw T.embedOld = ofRaw (T.group some) := by
  symm
  exact ofRaw_eq_iff.mpr (Raw.reindex_equivalent (groupSomeLegEquiv T) (fun _ => rfl))

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.BinPackingGames.Foundations.PCP.InitialGraph.vertexNonempty _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedAddMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.noncentralGrid_nonempty _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1 _root_.OAI.LinearAlgebra.SpectralBooks.UniformDecorations.instNonemptyTag
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped Classical NNReal
noncomputable section

namespace SiteTensor

variable {I : Type} {K : Type*} [Fintype I] [Nonempty I] [Field K]

variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I K → _ → Prop))

theorem contractionPrice_intervalWires_le (a b : I) (m n : ℕ) :
    classContractionPrice φ (classOfProduct (m • intervalWire K a + n • intervalWire K b)) ≤
      min (m : ℝ) n * rawWireDistance φ 1 a b :=
  classContractionPrice_wire_powers_le φ a b m n

theorem contractionPrice_intervalWires_equal (a b : I) (m : ℕ) :
    classContractionPrice φ (classOfProduct (m • intervalWire K a + m • intervalWire K b)) =
      m * rawWireDistance φ 1 a b :=
  classContractionPrice_wire_powers_self φ a b m

theorem group_some_logPrice_of_old_logPoint
    (ψ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (Option I) K → _ → Prop))
    (hold : ∀ X, logPoint ψ (embedOldProduct X) = logPoint φ X) (T : Raw.{0} I K) :
    rawLogPrice ψ 1 (T.group some) = rawLogPrice φ 1 T := by
  by_cases h : T.coeff = 0
  · have hh : (T.group some).coeff = 0 := not_not.mp (fun hn => ((T.group_ne_zero_iff some).mp hn) h)
    rw [rawLogPrice_zero _ _ _ h, rawLogPrice_zero _ _ _ hh]
  let X : NonzeroProduct.{0} I K := Additive.ofMul ⟨ofRaw T, fun he => h ((ofRaw_eq_zero_iff _).mp he)⟩
  have he := hold X
  change Real.logb 2 (ψ.val (ofRaw T.embedOld) : ℝ) = Real.logb 2 (φ.val (ofRaw T) : ℝ) at he
  simpa only [rawLogPrice, one_mul, ofRaw_embedOld_eq_group_some] using he

theorem logPoint_intervalWire_eq
    (ψ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (Option I) K → _ → Prop)) (a : I) :
    logPoint ψ (intervalWire K a) = rawWireDistance ψ 1 none (some a) := by
  simp only [rawWireDistance, rawLogPrice, one_mul]
  rfl

end SiteTensor

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.BinPackingGames.Foundations.PCP.InitialGraph.vertexNonempty _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedAddMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.noncentralGrid_nonempty _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1 _root_.OAI.LinearAlgebra.SpectralBooks.UniformDecorations.instNonemptyTag
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_add _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_nsmul _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_single _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_unitChord _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.left_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.left_unit _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.right_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.right_unit _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Relocation.MovingTensor.ofPower_grouped _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Relocation.MovingTensor.ofRaw_grouped _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_intervalWire _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_eq _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutRank_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.groupClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.pullbackSpectrum_apply _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.rawWireDistance_self _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.withTrivialHom_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators NNReal Classical

noncomputable section

namespace SiteTensor

universe v
variable {I K : Type*} [Fintype I] [Nonempty I] [Field K]

namespace Raw

omit [Nonempty I] in

theorem contractNew_embedOld_mul (X : Raw.{v} I K) (T : Raw.{v} (Option I) K)
    (ξ : (X.embedOld.mul T).Leg none → K) :
    ofRaw ((X.embedOld.mul T).contractNew ξ) =
      ofRaw (X.mul (T.contractNew (fun b ↦ ξ (PUnit.unit, b)))) := by
  apply ofRaw_eq_iff.mpr
  apply reindex_equivalent (fun i ↦ Equiv.refl (X.Leg i × T.Leg (some i)))
  intro a
  change (∑ c : PUnit × T.Leg none, ξ c *
      (X.coeff (fun i ↦ (a i).1) * T.coeff (fun j ↦
        ((Equiv.piOptionEquivProd (β := (X.embedOld.mul T).Leg)).symm (c, a) j).2))) = _
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_unique]
  change (∑ b, ξ (PUnit.unit, b) *
      (X.coeff (fun i ↦ (a i).1) * T.coeff (fun j ↦
        ((Equiv.piOptionEquivProd (β := (X.embedOld.mul T).Leg)).symm ((PUnit.unit, b), a) j).2))) =
    X.coeff (fun i ↦ (a i).1) * ∑ b, ξ (PUnit.unit, b) *
      T.coeff (Equiv.piOptionEquivProd.symm (b, fun i ↦ (a i).2))
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have eq : (fun j ↦
      ((Equiv.piOptionEquivProd (β := (X.embedOld.mul T).Leg)).symm ((PUnit.unit, b), a) j).2) =
      Equiv.piOptionEquivProd.symm (b, fun i ↦ (a i).2) := by
    funext j
    cases j <;> rfl
  rw [eq]
  ring

end Raw

variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{v} I K → _ → Prop))

theorem contractionPrice_embedOld_mul (X : Raw.{v} I K) (T : Raw.{v} (Option I) K)
    (hX : X.coeff ≠ 0) (hT : T.coeff ≠ 0) :
    contractionPrice φ (X.embedOld.mul T) = rawLogPrice φ 1 X + contractionPrice φ T := by
  have hcontract (ξ : (X.embedOld.mul T).Leg none → K) :
      rawLogPrice φ 1 ((X.embedOld.mul T).contractNew ξ) =
        rawLogPrice φ 1 (X.mul (T.contractNew (fun b ↦ ξ (PUnit.unit, b)))) := by
    simp only [rawLogPrice, Raw.contractNew_embedOld_mul]
  have hlower (η : T.Leg none → K) (hn : (T.contractNew η).coeff ≠ 0) :
      rawLogPrice φ 1 X + rawLogPrice φ 1 (T.contractNew η) ≤
        contractionPrice φ (X.embedOld.mul T) := by
    have h := le_contractionPrice φ (X.embedOld.mul T) (fun c ↦ η c.2)
    rw [hcontract, rawLogPrice_mul φ 1 _ _ hX hn] at h
    exact h
  apply le_antisymm
  · apply ciSup_le
    intro ξ
    rw [hcontract]
    let U := T.contractNew (fun b ↦ ξ (PUnit.unit, b))
    change rawLogPrice φ 1 (X.mul U) ≤ _
    by_cases hu : U.coeff = 0
    · have hz : (X.mul U).coeff = 0 := by ext; simp [Raw.mul, hu]
      rw [rawLogPrice_zero φ 1 _ hz]
      exact add_nonneg (rawLogPrice_nonneg φ zero_le_one X) (contractionPrice_nonneg φ T)
    · rw [rawLogPrice_mul φ 1 _ _ hX hu]
      exact add_le_add_right (le_contractionPrice φ T _) _
  · suffices h : contractionPrice φ T ≤
        contractionPrice φ (X.embedOld.mul T) - rawLogPrice φ 1 X by linarith
    apply ciSup_le
    intro η
    by_cases hn : (T.contractNew η).coeff = 0
    · obtain ⟨ζ, hz⟩ := T.exists_contractNew_ne_zero hT
      have hp := hlower ζ hz
      have hzpos := rawLogPrice_nonneg φ zero_le_one (T.contractNew ζ)
      rw [rawLogPrice_zero φ 1 _ hn]
      linarith
    · have hp := hlower η hn
      linarith

theorem classContractionPrice_embedOldProduct_add (x : NonzeroProduct.{v} I K)
    (t : NonzeroProduct.{v} (Option I) K) :
    classContractionPrice φ (classOfProduct (embedOldProduct x + t)) =
      logPoint φ x + classContractionPrice φ (classOfProduct t) := by
  obtain ⟨X, hX⟩ := Quotient.exists_rep (classOfProduct x)
  obtain ⟨T, hT⟩ := Quotient.exists_rep (classOfProduct t)
  change ofRaw X = classOfProduct x at hX
  change ofRaw T = classOfProduct t at hT
  have h := contractionPrice_embedOld_mul φ X T
    (fun h ↦ x.toMul.property (hX.symm.trans ((ofRaw_eq_zero_iff _).2 h)))
    (fun h ↦ t.toMul.property (hT.symm.trans ((ofRaw_eq_zero_iff _).2 h)))
  change classContractionPrice φ (embedOldClass (classOfProduct x) * classOfProduct t) =
    Real.logb 2 (φ.val (classOfProduct x) : ℝ) + _
  rw [← hX, ← hT, embedOldClass_ofRaw, ← ofRaw_mul]
  change contractionPrice φ (X.embedOld.mul T) = _ + contractionPrice φ T
  simpa only [rawLogPrice, one_mul] using h

@[simp] theorem classContractionPrice_one : classContractionPrice φ 1 = 0 := by
  let U := Raw.one.{v} (Option I) K
  change contractionPrice φ U = 0
  apply le_antisymm _ (contractionPrice_nonneg φ _)
  apply ciSup_le
  intro ξ
  let i₀ : I := Classical.choice inferInstance
  have h : (U.contractNew ξ).Restricts (Raw.one I K) := by
    refine ⟨fun i _ _ ↦ if i = i₀ then ξ PUnit.unit else 1, fun _ ↦ ?_⟩
    change (∑ b : PUnit, ξ b * (1 : K)) =
      ∑ _ : I → PUnit, (1 : K) * ∏ i, (if i = i₀ then ξ PUnit.unit else (1 : K))
    simp only [Fintype.sum_unique, mul_one, one_mul, Finset.prod_ite_eq', Finset.mem_univ, ite_true, if_true]
    exact Fintype.sum_unique (f := fun b : PUnit ↦ ξ b)
  simpa [rawLogPrice, φ.property.2.1] using rawLogPrice_mono φ zero_le_one h

@[simp] theorem classContractionPrice_embedOldProduct (x : NonzeroProduct.{v} I K) :
    classContractionPrice φ (classOfProduct (embedOldProduct x)) = logPoint φ x := by
  simpa [show classOfProduct (0 : NonzeroProduct.{v} (Option I) K) = 1 from rfl] using
    classContractionPrice_embedOldProduct_add φ x 0

end SiteTensor

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.BinPackingGames.Foundations.PCP.InitialGraph.vertexNonempty _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.noncentralGrid_nonempty _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1 _root_.OAI.LinearAlgebra.SpectralBooks.UniformDecorations.instNonemptyTag
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_add _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_nsmul _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_single _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_unitChord _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.left_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.left_unit _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.right_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.right_unit _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classContractionPrice_embedOldProduct _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classContractionPrice_one _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_embedOldProduct _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_intervalWire _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_eq _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.coeffValue_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_le_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_one _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.groupClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofCoeffs_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.pullbackSpectrum_apply _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.rawWireDistance_self _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.withTrivialHom_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open scoped BigOperators NNReal
noncomputable section

section

variable {M T : Type*} [AddCommMonoid M] [AddCommMonoid T]

private theorem comparison_on_generators
    {E : Type*} (F : E → T →+ ℝ) (eval : M →+ T)
    {res : T → T → Prop} {ordinary : T → (L : ℕ) → (Fin L → T) → Prop}
    (h : ExpandedStrictComparison (Set.range F) res ordinary) :
    ExpandedStrictComparison (Set.range fun f ↦ (F f).comp eval) Eq
      (fun x L y ↦ ∃ z : Fin L → T, ordinary (eval x) L z ∧ ∀ l, res (z l) (eval (y l))) := by
  intro J x y hj cover
  obtain ⟨k, hk, hi⟩ := h (eval x) (eval ∘ y) hj (by
    rintro _ ⟨f,rfl⟩
    exact cover _ ⟨f, rfl⟩)
  refine ⟨k, hk, fun n hn ↦ ?_⟩
  obtain ⟨L, hL, hcount, z, hsum, words⟩ := hi n hn
  choose w hw using words
  refine ⟨L, hL, hcount, fun l ↦ ∑ t, y (w l t), ?_, fun l ↦ ⟨w l, rfl⟩⟩
  exact ⟨z, by simpa using hsum, fun l ↦ by simpa using hw l⟩

namespace SiteTensor

universe v
variable {I K : Type*} [Fintype I] [Nontrivial I] [Field K]

theorem spectral_extension_of_contraction_bounds
    (eval : M →+ NonzeroProduct.{v} I K) (target : M →+ ℝ) (G : AddSubmonoid M)
    (cost : NonzeroProduct.{v} I K → ℝ)
    (hmono : ∀ {x y}, classOfProduct x ≤ classOfProduct y → cost x ≤ cost y)
    (upper : ∀ x, cost (eval x) ≤ target x)
    (sharp : ∀ x ∈ G, target x ≤ cost (eval x))
    (nneg : ∀ x, 0 ≤ target x)
    (cost_sum : ∀ (x L z), ClassOrdinarySum x L z →
      ∃ l, cost x ≤ cost (z l) + Real.logb 2 L)
    (u : M) (hu : u ∈ G) (h1 : target u = 1)
    (hu1 : ∀ f, logPoint.{v} (I := I) (K := K) f (eval u) = 1) :
    ∃ f, (∀ x, logPoint.{v} (I := I) (K := K) f (eval x) ≤ target x) ∧
      ∀ x ∈ G, logPoint f (eval x) = target x := by
  classical
  let E := normalizedSpectrum ((· ≤ ·) : TensorClass.{v} I K → _ → Prop)
  let : CompactSpace E := isCompact_iff_compactSpace.mp isCompact_spectrum
  let : Nonempty E := (spectrum_nonempty.{v} I K).to_subtype
  let F (f : E) : M →+ ℝ := (logPoint f).comp eval
  have cont (x : M) : Continuous (fun f ↦ F f x) :=
    continuous_spectralLogHom unit_le_nonzeroClass (eval x)
  have pos (f : E) (x : M) : 0 ≤ F f x := spectralLogHom_nonneg unit_le_nonzeroClass f _
  let ord (x : M) (L : ℕ) (y : Fin L → M) := ∃ z : Fin L → NonzeroProduct.{v} I K,
    ClassOrdinarySum (eval x) L z ∧ ∀ l, classOfProduct (z l) ≤ classOfProduct (eval (y l))
  have compare : ExpandedStrictComparison (Set.range F) Eq ord := @comparison_on_generators M (NonzeroProduct.{v} I K) _ _ E
    (logPoint (I := I) (K := K)) eval (fun x y ↦ classOfProduct x ≤ classOfProduct y)
    ClassOrdinarySum (expandedStrictComparison I K)
  obtain ⟨f, c, _, hle, heq⟩ := select_spectral_price_of_finite_comparison F target G 0 u
    cont pos nneg hu (h1 ▸ zero_lt_one) (fun f ↦ ⟨u, (hu1 f).symm ▸ zero_lt_one⟩) (by
      intro x hx J y cover
      obtain ⟨j, _⟩ := cover (Classical.choice inferInstance)
      refine finite_comparison_of_ordinary_sum (spectrum := Set.range F) (restricts := Eq)
        (ordinarySum := ord) (fun {j} ↦ @compare j) target (fun he ↦ (congrArg target he).le)
        (C := 1) zero_le_one ?_ (Fin.pos j) y ?_
      · intro n L Y _ hord
        obtain ⟨z, hsum, hz⟩ := hord
        obtain ⟨l, hl⟩ := cost_sum _ _ _ hsum
        have htarget := sharp (n • (0 + x)) (G.nsmul_mem (show 0 + x ∈ G by simpa) n)
        have hh := (hmono (hz l)).trans (upper _)
        exact ⟨l, by simpa only [one_mul] using htarget.trans (hl.trans (add_le_add_left hh _))⟩
      · rintro _ ⟨q, rfl⟩
        exact cover q)
  have hc : c = 1 := by
    have h := heq u hu
    change c * logPoint f (eval u) = target u at h
    simpa [hu1, h1] using h
  exact ⟨f, fun x ↦ by simpa [hc, F] using hle x, fun x hx ↦ by simpa [hc, F] using heq x hx⟩

end SiteTensor
end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.BinPackingGames.Foundations.PCP.InitialGraph.vertexNonempty _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.FinitePolyhedron.Voltage.deckAction _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.noncentralGrid_nonempty _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1 _root_.OAI.LinearAlgebra.SpectralBooks.UniformDecorations.instNonemptyTag
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_add _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_nsmul _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_single _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_unitChord _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.left_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.left_unit _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.right_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.right_unit _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classContractionPrice_embedOldProduct _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classContractionPrice_one _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_embedOldProduct _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_intervalWire _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_eq _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_le_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_one _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.groupClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.pullbackSpectrum_apply _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.rawWireDistance_self _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.withTrivialHom_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

namespace SiteTensor

variable {O T : Type*} [AddCommMonoid O] [AddCommMonoid T]

theorem interval_prices_of_balanced (embed : O →+ T) (A B D : T)
    (old : O →+ ℝ) (la lb : ℝ) (price : T →+ ℝ)
    (upper : ∀ x, price (intervalEval embed A B D x) ≤ intervalTarget old la lb x)
    (exactOn : ∀ x ∈ intervalBalanced O,
      price (intervalEval embed A B D x) = intervalTarget old la lb x) :
    (∀ X, price (embed X) = old X) ∧ price A = la ∧ price B = lb := by
  refine ⟨fun X ↦ ?_, ?_⟩
  · simpa [intervalEval, intervalTarget] using exactOn (X, 0, 0, 0) rfl
  have ha : price A ≤ la := by
    simpa [intervalEval, intervalTarget] using upper (0, 1, 0, 0)
  have hb : price B ≤ lb := by
    simpa [intervalEval, intervalTarget] using upper (0, 0, 1, 0)
  have hab : price A + price B = la + lb := by
    simpa [intervalEval, intervalTarget] using exactOn (0, 1, 1, 0) rfl
  constructor <;> linarith

universe v
variable {I K : Type*} [Fintype I] [Nonempty I] [Field K]

theorem spectral_interval_of_contraction_formula
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{v} I K → _ → Prop))
    (embed : NonzeroProduct.{v} I K →+ NonzeroProduct.{v} (Option I) K)
    (A B D : NonzeroProduct.{v} (Option I) K) (hD : classOfProduct D = 2)
    (la lb : ℝ) (ha : 0 ≤ la) (hb : 0 ≤ lb)
    (upper : ∀ X (m n k : ℕ),
      classContractionPrice φ (classOfProduct (intervalEval embed A B D (X, m, n, k))) ≤
        logPoint φ X + (min m n : ℕ) * (la + lb) + (k : ℝ))
    (sharp : ∀ X (m k : ℕ),
      logPoint φ X + (m : ℝ) * (la + lb) + (k : ℝ) ≤
        classContractionPrice φ (classOfProduct (intervalEval embed A B D (X, m, m, k)))) :
    ∃ f : normalizedSpectrum ((· ≤ ·) : TensorClass.{v} (Option I) K → _ → Prop),
      (∀ X, logPoint f (embed X) = logPoint φ X) ∧ logPoint f A = la ∧ logPoint f B = lb := by
  let eval := intervalEval embed A B D
  let target := intervalTarget (logPoint φ) la lb
  let G := intervalBalanced (NonzeroProduct.{v} I K)
  let u : IntervalMonomial (NonzeroProduct.{v} I K) := (0, 0, 0, 1)
  have upper' (x) : classContractionPrice φ (classOfProduct (eval x)) ≤ target x := by
    obtain ⟨X, m, n, k⟩ := x
    refine (upper X m n k).trans ?_
    have hm : ((min m n : ℕ) : ℝ) ≤ m := by exact_mod_cast min_le_left m n
    have hn : ((min m n : ℕ) : ℝ) ≤ n := by exact_mod_cast min_le_right m n
    change _ ≤ logPoint φ X + (m : ℝ) * la + (n : ℝ) * lb + (k : ℝ)
    rw [mul_add]
    linarith [mul_le_mul_of_nonneg_right hm ha, mul_le_mul_of_nonneg_right hn hb]
  have sharp' (x) (hx : x ∈ G) : target x ≤ classContractionPrice φ (classOfProduct (eval x)) := by
    obtain ⟨X, m, n, k⟩ := x
    change m = n at hx
    subst n
    simpa [target, intervalTarget, eval, mul_add, add_assoc] using sharp X m k
  have nneg (x) : 0 ≤ target x := by
    change 0 ≤ logPoint φ x.1 + _ * la + _ * lb + _
    have := spectralLogHom_nonneg unit_le_nonzeroClass φ x.1
    positivity
  have normalized (f : normalizedSpectrum ((· ≤ ·) : TensorClass.{v} (Option I) K → _ → Prop)) :
      logPoint f (eval u) = 1 := by
    have h : eval u = D := by simp [eval, u, intervalEval]
    rw [h]
    change Real.logb 2 (f.val (classOfProduct D) : ℝ) = 1
    rw [hD, show f.val 2 = 2 from map_ofNat (normalizedSpectrum.toRingHom f) 2]
    exact Real.logb_self_eq_one (by norm_num)
  obtain ⟨f, hf, hG⟩ := spectral_extension_of_contraction_bounds eval target G
    (fun x ↦ classContractionPrice φ (classOfProduct x))
    (fun h ↦ classContractionPrice_mono φ h) upper' sharp' nneg
    (classContractionPrice_ordinary_sum φ) u rfl (by simp [target, intervalTarget, u]) normalized
  exact ⟨f, interval_prices_of_balanced embed A B D (logPoint φ) la lb (logPoint f) hf hG⟩

end SiteTensor

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.BinPackingGames.Foundations.PCP.InitialGraph.vertexNonempty _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.noncentralGrid_nonempty _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1 _root_.OAI.LinearAlgebra.SpectralBooks.UniformDecorations.instNonemptyTag
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_add _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_nsmul _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_single _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_unitChord _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.left_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.left_unit _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.right_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.right_unit _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_intervalWire _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_eq _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.groupClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.pullbackSpectrum_apply _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.rawWireDistance_self _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.withTrivialHom_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

namespace SiteTensor

universe v
variable {I K : Type*} [Fintype I] [Nonempty I] [Field K]

private theorem interval_contraction_split
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{v} I K → _ → Prop))
    (A B : NonzeroProduct.{v} (Option I) K) (X : NonzeroProduct.{v} I K) (m n k : ℕ) :
    classContractionPrice φ (classOfProduct
      (intervalEval embedOldProduct A B intervalFullBinary (X, m, n, k))) =
      logPoint φ X + classContractionPrice φ (classOfProduct (m • A + n • B)) + (k : ℝ) := by
  let P := embedOldProduct X + (m • A + n • B)
  have he : intervalEval embedOldProduct A B intervalFullBinary (X, m, n, k) =
      k • intervalFullBinary + P := by
    change (embedOldProduct X + m • A + n • B) + k • intervalFullBinary = _
    rw [add_comm _ (k • intervalFullBinary), add_assoc (embedOldProduct X)]
  have hd : classOfProduct (k • intervalFullBinary + P) =
      (((2 ^ k : ℕ) : TensorClass.{v} (Option I) K)) * classOfProduct P := by
    change (2 : TensorClass.{v} (Option I) K)^k * _ = _
    rw [Nat.cast_pow, Nat.cast_ofNat]
  rw [he, hd, classContractionPrice_natCast_mul φ (pow_pos (by decide : 0 < 2) _) P.toMul.property]
  rw [show classContractionPrice φ (classOfProduct P) = _ from
    classContractionPrice_embedOldProduct_add φ X (m • A + n • B)]
  simp only [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
  exact add_comm _ _

theorem spectral_interval_of_wire_bounds
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{v} I K → _ → Prop))
    (A B : NonzeroProduct.{v} (Option I) K) (la lb : ℝ) (ha : 0 ≤ la) (hb : 0 ≤ lb)
    (upper : ∀ m n : ℕ, classContractionPrice φ (classOfProduct (m • A + n • B)) ≤
      min (m : ℝ) n * (la + lb))
    (sharp : ∀ m : ℕ, (m : ℝ) * (la + lb) ≤
      classContractionPrice φ (classOfProduct (m • A + m • B))) :
    ∃ f : normalizedSpectrum ((· ≤ ·) : TensorClass.{v} (Option I) K → _ → Prop),
      (∀ X, logPoint f (embedOldProduct X) = logPoint φ X) ∧ logPoint f A = la ∧ logPoint f B = lb := by
  apply spectral_interval_of_contraction_formula φ embedOldProduct A B intervalFullBinary rfl la lb ha hb
  · intro X m n k
    rw [interval_contraction_split, Nat.cast_min]
    linarith [upper m n]
  · intro X m k
    rw [interval_contraction_split]
    linarith [sharp m]

end SiteTensor

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.BinPackingGames.Foundations.PCP.InitialGraph.vertexNonempty _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.noncentralGrid_nonempty _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1 _root_.OAI.LinearAlgebra.SpectralBooks.UniformDecorations.instNonemptyTag
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open scoped NNReal
noncomputable section
namespace SiteTensor

variable {I : Type} {K : Type*} [Fintype I] [Nonempty I] [Field K]

theorem exists_spectral_interval_point
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I K → _ → Prop))
    (a b : I) (la lb : ℝ) (ha : 0 ≤ la) (hb : 0 ≤ lb)
    (hs : la + lb = rawWireDistance φ 1 a b) :
    ∃ ψ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (Option I) K → _ → Prop),
      (∀ T : Raw.{0} I K, rawLogPrice ψ 1 (T.group some) = rawLogPrice φ 1 T) ∧
      rawWireDistance ψ 1 none (some a) = la ∧ rawWireDistance ψ 1 none (some b) = lb := by
  obtain ⟨ψ, hψ, hA, hB⟩ := spectral_interval_of_wire_bounds φ
    (intervalWire K a) (intervalWire K b) la lb ha hb
    (fun m n ↦ by rw [hs]; exact contractionPrice_intervalWires_le φ a b m n)
    (fun m ↦ by rw [hs, contractionPrice_intervalWires_equal])
  exact ⟨ψ, group_some_logPrice_of_old_logPoint φ ψ hψ,
    (logPoint_intervalWire_eq ψ a).symm.trans hA, (logPoint_intervalWire_eq ψ b).symm.trans hB⟩

theorem exists_midpoint_spectral_point
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I K → _ → Prop)) (a b : I) :
    ∃ ψ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (Option I) K → _ → Prop),
      (∀ T : Raw.{0} I K, rawLogPrice ψ 1 (T.group some) = rawLogPrice φ 1 T) ∧
      rawWireDistance ψ 1 none (some a) = rawWireDistance φ 1 a b / 2 ∧
      rawWireDistance ψ 1 none (some b) = rawWireDistance φ 1 a b / 2 := by
  have h : 0 ≤ rawWireDistance φ 1 a b := rawLogPrice_nonneg φ zero_le_one _
  exact exists_spectral_interval_point φ a b _ _ (by positivity) (by positivity) (by ring)

end SiteTensor

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.BinPackingGames.Foundations.PCP.InitialGraph.vertexNonempty _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.noncentralGrid_nonempty _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1 _root_.OAI.LinearAlgebra.SpectralBooks.UniformDecorations.instNonemptyTag
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_add _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_nsmul _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_single _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_unitChord _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.left_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.left_unit _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.right_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.right_unit _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Relocation.MovingTensor.ofPower_grouped _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Relocation.MovingTensor.ofRaw_grouped _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_eq _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.pullbackSpectrum_apply _root_.OAI.LinearAlgebra.SpectralBooks.SpectralPlacementPrices.diagonal_empty _root_.OAI.LinearAlgebra.SpectralBooks.SpectralPlacementPrices.diagonal_singleton
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

section

open SiteTensor

variable {K : Type*} [Field K]

theorem SpectralPlacementPrices.exists_finite_midpoint_extension : HasFiniteMidpointExtensions K := by
  classical
  intro A a b
  by_cases hab : a = b
  · subst b
    exact ⟨A, PriceEmbedding.refl _, a, by simp [IsWireMidpoint, PriceEmbedding.refl]⟩
  have : Nontrivial A.carrier := ⟨⟨a, b, hab⟩⟩
  let := Fintype.ofFinite A.carrier
  let e := Function.Embedding.refl A.carrier
  let c := A.prices.price (Raw.diagonal A.carrier K (Fin 2)) e
  obtain ⟨φ, hc, normalized⟩ := A.prices.normalized_group e
  obtain ⟨ψ, old, hma, hmb⟩ := exists_midpoint_spectral_point φ a b
  obtain ⟨Y, met, Q, j, hj, hDist, hPrice⟩ := exists_metric_price_realization ψ c hc.le
  let B : FinitePriceSpace K := ⟨Y, met, Finite.of_surjective j hj, Q⟩
  let f := j ∘ some
  have hprice {I : Type} [Fintype I] (T : Raw.{0} I K) (p : I → A.carrier) :
      Q.price T (f ∘ p) = A.prices.price T p := by
    by_cases hT : T.coeff = 0
    · exact (Q.zero_tensor T hT _).trans (A.prices.zero_tensor T hT _).symm
    change Q.price T (j ∘ (some ∘ p)) = _
    rw [hPrice, show A.prices.price T p = _ from normalized p T hT]
    have heq := ofRaw_eq_iff.mpr (Raw.group_group_equivalent T p (some : A.carrier → Option _))
    have hg := old (T.group p)
    simp only [rawLogPrice, one_mul, heq] at hg
    change c * Real.logb 2 (ψ.val _) = c * Real.logb 2 (φ.val _)
    exact congrArg (c * ·) hg
  have hf : Isometry f := by
    apply Isometry.of_dist_eq
    intro x y
    have h := hprice (Raw.diagonal (Fin 2) K (Fin 2)) ![x,y]
    simpa [Q.wire, A.prices.wire] using h
  let emb : PriceEmbedding A.prices B.prices := ⟨f, hf, hprice⟩
  have oldDist : dist a b = c * rawWireDistance φ 1 a b := by
    let W := Raw.diagonal (Fin 2) K (Fin 2)
    have hn : W.coeff ≠ 0 := by
      intro hz
      have h := (A.prices.zero_tensor W hz ![a,b])
      rw [show A.prices.price W ![a,b] = dist a b from A.prices.wire _] at h
      exact hab (dist_eq_zero.mp h)
    have h := normalized ![a, b] W hn
    change A.prices.price W ![a,b] = _ at h
    simpa only [W, A.prices.wire, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, rawWireDistance, rawLogPrice, one_mul] using h
  have halfway (s : A.carrier)
      (hs : rawWireDistance ψ 1 none (some s) = rawWireDistance φ 1 a b / 2) :
      dist (f s) (j none) = dist a b / 2 := by
    change dist (j (some s)) (j none) = _
    rw [dist_comm, hDist, oldDist]
    have hp : rawWireDistance ψ c none (some s) = c * rawWireDistance ψ 1 none (some s) := by
      simp [rawWireDistance, rawLogPrice]
    rw [hp, hs]
    ring
  exact ⟨B, emb, j none, by
    change dist (f a) (j none) = dist (f a) (f b) / 2 ∧
      dist (f b) (j none) = dist (f a) (f b) / 2
    rw [hf.dist_eq]
    exact ⟨halfway _ hma, halfway _ hmb⟩⟩

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.BinPackingGames.Foundations.PCP.InitialGraph.vertexNonempty _root_.OAI.HyperbolicObstruction.FinitePolyhedron.Voltage.totalSpace_t2 _root_.OAI.LinearAlgebra.SpectralBooks.noncentralGrid_nonempty _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1 _root_.OAI.LinearAlgebra.SpectralBooks.UniformDecorations.instNonemptyTag
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter Topology DyadicSegment

theorem isGeodesic_of_exactMidpoints {X : Type*} [MetricSpace X] [CompleteSpace X]
    (mid : X → X → X)
    (hm : ∀ a b, dist a (mid a b) = dist a b / 2 ∧ dist (mid a b) b = dist a b / 2) :
    HyperbolicObstruction.IsGeodesic X := by
  intro x y
  let : Nonempty X := ⟨x⟩
  let p (t : ℝ) (n : ℕ) := grid mid x y n (index n t)
  let γ (t : ℝ) := limUnder atTop (p t)
  have hlim (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : Tendsto (p t) atTop (𝓝 (γ t)) := by
    apply CauchySeq.tendsto_limUnder
    apply cauchySeq_of_le_geometric_two (C := dist x y)
    intro n
    change dist (grid mid x y n (index n t)) (grid mid x y (n + 1) (index (n + 1) t)) ≤ _
    rw [← grid_even mid x y n (index n t)]
    rcases index_refine n ht.1 with he | ho
    · rw [he, dist_self]
      positivity
    · have h := index_le (n + 1) ht.2
      rw [ho] at h ⊢
      rw [grid_dist mid hm x y (n + 1) _ _ (by omega) h]
      push_cast
      rw [pow_succ]
      apply le_of_eq
      ring
  have hdist {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1)
      (hst : s ≤ t) : dist (γ s) (γ t) = (t - s) * dist x y := by
    apply tendsto_nhds_unique ((hlim s hs).dist (hlim t ht))
    apply (((tendsto_index_div ht.1).sub (tendsto_index_div hs.1)).mul_const (dist x y)).congr'
    apply Eventually.of_forall
    intro n
    dsimp only [p]
    rw [grid_dist mid hm x y n _ _ (index_mono n hst) (index_le n ht.2), sub_div]
  refine ⟨γ, ?_, ?_, ?_⟩
  · apply tendsto_nhds_unique (hlim 0 (by constructor <;> norm_num))
    simp [p, grid_zero]
  · apply tendsto_nhds_unique (hlim 1 (by constructor <;> norm_num))
    simp [p, grid_last]
  · intro s hs t ht
    rcases le_total s t with hst | hts
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)]
      exact hdist hs ht hst
    · rw [dist_comm, abs_of_nonneg (sub_nonneg.mpr hts)]
      exact hdist ht hs hts

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.FinitePolyhedron.Voltage.deckAction _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter Topology HyperbolicObstruction MetricLimit

theorem completeSpace_metricLimit {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ atTop)
    {X : ℕ → Type*} [∀ n, MetricSpace (X n)] {o : ∀ n, X n} :
    CompleteSpace (Space (U := U) (X := X) (o := o)) := by
  classical
  let b (j : ℕ) : ℝ := 1 / (j + 1)
  have hb (j : ℕ) : 0 < b j := by dsimp [b] <;> positivity
  apply Metric.complete_of_convergent_controlled_sequences b hb
  intro q hq
  choose r hr using fun j ↦ SeparationQuotient.surjective_mk (q j)
  have hd (i j : ℕ) (hij : i ≤ j) :
      ∀ᶠ n in (U : Filter ℕ), dist ((r i).val n) ((r j).val n) ≤ 2 * b i := by
    have h := tendsto_point_dist (r i) (r j)
    change Tendsto _ _ (𝓝 (dist (SeparationQuotient.mk (r i)) (SeparationQuotient.mk (r j)))) at h
    rw [hr, hr] at h
    exact (h.eventually_lt_const (by linarith [hq i i j le_rfl hij, hb i])).mono
      (fun _ ↦ le_of_lt)
  let Good (n k : ℕ) : Prop := ∀ i ∈ Finset.range (k+1), ∀ j ∈ Finset.range (k+1),
    i ≤ j → dist ((r i).val n) ((r j).val n) ≤ 2 * b i
  have hevent (k : ℕ) : ∀ᶠ n in (U : Filter ℕ), Good n k := by
    apply (Finset.eventually_all _).2
    intro i _
    apply (Finset.eventually_all _).2
    intro j _
    by_cases hij : i ≤ j
    · exact (hd i j hij).mono (fun _ hn _ ↦ hn)
    · exact Eventually.of_forall (fun _ h ↦ (hij h).elim)
  let diag (n : ℕ) := Nat.findGreatest (Good n) n
  have hg (n : ℕ) : Good n (diag n) := by
    apply Nat.findGreatest_spec (Nat.zero_le _)
    simp [Good, mul_nonneg (by norm_num : 0 ≤ (2 : ℝ)) (hb 0).le]
  have hdiag (i : ℕ) : ∀ᶠ n in (U : Filter ℕ), i ≤ diag n := by
    filter_upwards [hU (eventually_ge_atTop i), hevent i] with n hin hgood
    exact Nat.le_findGreatest hin hgood
  obtain ⟨R, hR⟩ := (r 0).bound
  let x : Bounded U X o := ⟨fun n ↦ (r (diag n)).val n, R + 2 * b 0, fun n ↦
    (dist_triangle _ ((r 0).val n) _).trans (add_le_add (hR n)
      (hg n 0 (by simp) (diag n) (by simp) (Nat.zero_le _)))⟩
  have hclose (i : ℕ) : dist (q i) (point x) ≤ 2 * b i := by
    rw [← hr i]
    apply le_of_tendsto (tendsto_point_dist (r i) x)
    filter_upwards [hdiag i] with n hn
    exact hg n i (Finset.mem_range.mpr (by omega)) (diag n) (by simp) hn
  refine ⟨point x, Metric.tendsto_nhds.mpr (fun ε hε ↦ ?_)⟩
  have hlim : Tendsto (fun n ↦ 2 * b n) atTop (𝓝 0) := by
    simpa [b] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
  exact (hlim.eventually_lt_const hε).mono (fun i hi ↦ (hclose i).trans_lt hi)

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

section

open Filter Topology HyperbolicObstruction MetricLimit

universe u v
variable {U : Ultrafilter ℕ} {X : ℕ → Type u} [∀ n, MetricSpace (X n)] {o : ∀ n, X n}
variable {A : Type v} [Fintype A]

theorem metricLimitPrice_jointConvex (hX : ∀ n, CATZero (X n)) (w : A → ℝ)
    (H : (n : ℕ) → (A → X n) → ℝ) (hzero : ∀ n (x : X n), H n (fun _ ↦ x) = 0)
    (hmove : ∀ n p q, dist (H n p) (H n q) ≤ ∑ a, dist (p a) (q a) * w a)
    (hconv : ∀ n p q t, t ∈ Set.Icc (0 : ℝ) 1 →
      H n (fun a ↦ CATZero.segment (hX n) (p a) (q a) t) ≤ (1-t) * H n p + t * H n q)
    (p q : A → Space (U := U) (X := X) (o := o)) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    metricLimitPrice H (fun a ↦ CATZero.segment (MetricLimit.catZero hX) (p a) (q a) t) ≤
      (1-t) * metricLimitPrice H p + t * metricLimitPrice H q := by
  let m (a : A) := MetricLimit.segment hX (representative (p a)) (representative (q a)) t
  have hm := tendsto_metricLimitPrice w H hzero hmove m
  have he (a : A) : point (m a) = CATZero.segment (MetricLimit.catZero hX) (p a) (q a) t := by
    simp only [m, point_segment hX _ _ ht, point_representative]
  rw [show point ∘ m = _ by exact funext he] at hm
  apply le_of_tendsto_of_tendsto' hm
    (((tendsto_sectionPrice w H hzero hmove (representative ∘ p)).const_mul (1-t)).add
      ((tendsto_sectionPrice w H hzero hmove (representative ∘ q)).const_mul t))
  intro n
  simpa only [Function.comp_apply, m, segment_val hX _ _ ht] using
    hconv n (fun a ↦ (representative (p a)).val n) (fun a ↦ (representative (q a)).val n) t ht

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.BinPackingGames.Foundations.PCP.InitialGraph.vertexNonempty _root_.OAI.HyperbolicObstruction.FinitePolyhedron.Voltage.totalSpace_t2 _root_.OAI.LinearAlgebra.SpectralBooks.noncentralGrid_nonempty _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1 _root_.OAI.LinearAlgebra.SpectralBooks.UniformDecorations.instNonemptyTag
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
section

open Filter Topology HyperbolicObstruction MetricLimit

universe u
variable {X : Type u} [MetricSpace X]

private theorem metricLimit_has_midpoints (U : Ultrafilter ℕ) (o : X)
    (hm : ∀ a b : X, ∃ m, IsWireMidpoint a b m) :
    ∀ a b : Space (U := U) (X := fun _ ↦ X) (o := fun _ ↦ o), ∃ m, IsWireMidpoint a b m := by
  intro a b
  obtain ⟨a, rfl⟩ := SeparationQuotient.surjective_mk a
  obtain ⟨b, rfl⟩ := SeparationQuotient.surjective_mk b
  choose v hv using fun n ↦ hm (a.val n) (b.val n)
  obtain ⟨R, hR⟩ := a.bound
  obtain ⟨D, hD⟩ := bounded_dist a b
  let m : Bounded U (fun _ ↦ X) (fun _ ↦ o) := ⟨v, R + D / 2, fun n ↦ by
    have ht := dist_triangle o (a.val n) (v n)
    rw [(hv n).1] at ht
    linarith [hR n, (hD n).2]⟩
  refine ⟨point m, ?_, ?_⟩
  · apply tendsto_nhds_unique (tendsto_point_dist a m)
    apply ((tendsto_point_dist a b).div_const 2).congr'
    exact Eventually.of_forall fun n ↦ (hv n).1.symm
  · apply tendsto_nhds_unique (tendsto_point_dist b m)
    apply ((tendsto_point_dist a b).div_const 2).congr'
    exact Eventually.of_forall fun n ↦ (hv n).2.symm

theorem exists_complete_geodesic_price_extension {K : Type*} [Field K]
    (P : SpectralPlacementPrices K X) (o : X) (hmid : ∀ a b : X, ∃ m, IsWireMidpoint a b m) :
    ∃ (Y : Type u) (_ : MetricSpace Y) (Q : SpectralPlacementPrices K Y),
      Nonempty (PriceEmbedding P Q) ∧ CompleteSpace Y ∧ IsGeodesic Y := by
  let U := Ultrafilter.of (atTop : Filter ℕ)
  let Y := Space (U := U) (X := fun _ ↦ X) (o := fun _ ↦ o)
  let c (x : X) : Bounded U (fun _ ↦ X) (fun _ ↦ o) := ⟨fun _ ↦ x, dist o x, fun _ ↦ le_rfl⟩
  let Q : SpectralPlacementPrices K Y := SpectralPlacementPrices.metricLimit U (fun _ ↦ P)
  let f : PriceEmbedding P Q := {
    map := point ∘ c
    isometry := Isometry.of_dist_eq fun x y ↦ tendsto_nhds_unique
      (tendsto_point_dist (c x) (c y)) tendsto_const_nhds
    price := fun T p ↦ tendsto_nhds_unique
      (SpectralPlacementPrices.metricLimit_price_tendsto U (fun _ ↦ P) T (c ∘ p)) tendsto_const_nhds }
  let : CompleteSpace Y := completeSpace_metricLimit (Ultrafilter.of_le atTop)
  choose mid h using metricLimit_has_midpoints U o hmid
  refine ⟨Y, inferInstance, Q, ⟨f⟩, inferInstance, isGeodesic_of_exactMidpoints mid ?_⟩
  exact fun a b ↦ ⟨(h a b).1, (dist_comm _ _).trans (h a b).2⟩

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.BinPackingGames.Foundations.PCP.InitialGraph.vertexNonempty _root_.OAI.HyperbolicObstruction.FinitePolyhedron.Voltage.totalSpace_t2 _root_.OAI.LinearAlgebra.SpectralBooks.noncentralGrid_nonempty _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1 _root_.OAI.LinearAlgebra.SpectralBooks.UniformDecorations.instNonemptyTag
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace MidpointTower

open Filter Topology HyperbolicObstruction MetricLimit SiteTensor

variable {K : Type*} [Field K] (T : MidpointTower K)

variable (o : (T.stage 0).carrier)

private theorem embed_push {n m : ℕ} (h : n ≤ m) (x : (T.stage n).carrier) :
    (T.embed o m).map (T.push h x) = (T.embed o n).map x := by
  apply dist_eq_zero.mp
  apply tendsto_nhds_unique (tendsto_point_dist (T.sectionAt o m (T.push h x)) (T.sectionAt o n x))
  apply tendsto_const_nhds.congr'
  filter_upwards [Ultrafilter.of_le (atTop : Filter ℕ) (eventually_ge_atTop m)] with k hk
  simp only [sectionAt, dite_eq_left hk, dite_eq_left (h.trans hk), T.push_trans h hk, dist_self]

theorem exists_midpoint_union (o : (T.stage 0).carrier) :
    ∃ (X : Type) (_ : MetricSpace X) (P : SpectralPlacementPrices K X),
      Nonempty (PriceEmbedding (T.stage 0).prices P) ∧
      ∀ a b : X, ∃ m, IsWireMidpoint a b m := by
  classical
  let S : Set (T.ambient o) := ⋃ n, Set.range (T.embed o n).map
  let ι (n : ℕ) (x : (T.stage n).carrier) : S :=
    ⟨(T.embed o n).map x, Set.mem_iUnion.mpr ⟨n, x, rfl⟩⟩
  let P := (T.prices o).pullback (Subtype.val : S → _) isometry_subtype_coe
  let f : PriceEmbedding (T.stage 0).prices P := {
    map := ι 0
    isometry := (T.embed o 0).isometry
    price := (T.embed o 0).price }
  refine ⟨S, inferInstance, P, ⟨f⟩, ?_⟩
  rintro ⟨a, ha⟩ ⟨b, hb⟩
  obtain ⟨i, x, rfl⟩ := Set.mem_iUnion.mp ha
  obtain ⟨j, y, rfl⟩ := Set.mem_iUnion.mp hb
  let k := max i j
  let u := T.push (le_max_left i j) x
  let v := T.push (le_max_right i j) y
  obtain ⟨m, hm⟩ := T.midpoint k u v
  refine ⟨ι (k+1) m, ?_⟩
  change IsWireMidpoint ((T.embed o i).map x) ((T.embed o j).map y) ((T.embed o (k+1)).map m)
  have eqstep (w : (T.stage k).carrier) :
      (T.embed o (k+1)).map ((T.step k).map w) = (T.embed o k).map w := by
    simpa only [push, Nat.leRecOn_succ'] using T.embed_push o (Nat.le_succ k) w
  have h := hm.map (T.embed o (k+1)).isometry
  rw [eqstep, eqstep] at h
  dsimp only [u, v, k] at h
  rwa [T.embed_push, T.embed_push] at h

end MidpointTower

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

section

open HyperbolicObstruction SiteTensor

variable {K : Type*} [Field K]

theorem HasFiniteMidpointExtensions.complete_geodesic_extension
    (h : HasFiniteMidpointExtensions K) (A : FinitePriceSpace K) (o : A.carrier) :
    ∃ (Y : Type) (_ : MetricSpace Y) (Q : SpectralPlacementPrices K Y),
      Nonempty (PriceEmbedding A.prices Q) ∧ CompleteSpace Y ∧ IsGeodesic Y := by
  obtain ⟨T, ⟨f⟩⟩ := h.tower A
  obtain ⟨X, _, P, ⟨g⟩, hm⟩ := T.exists_midpoint_union (f.map o)
  obtain ⟨Y, met, Q, ⟨j⟩, complete, geodesic⟩ :=
    exists_complete_geodesic_price_extension P (g.map (f.map o)) hm
  exact ⟨Y, met, Q, ⟨(f.trans g).trans j⟩, complete, geodesic⟩

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.noncentralGrid_nonempty _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.left_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.left_unit _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.right_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.right_unit _root_.OAI.LinearAlgebra.SpectralBooks.gridPlacement_aux _root_.OAI.LinearAlgebra.SpectralBooks.gridPlacement_center _root_.OAI.LinearAlgebra.SpectralBooks.gridPlacement_left _root_.OAI.LinearAlgebra.SpectralBooks.gridPlacement_right
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

open Set
open scoped Classical

section

variable (ι : Type*) [Fintype ι]

private theorem meanWidth_grid_subset (n : ℕ) (page : Option Bool) (k : Bool)
    (S : Finset (DoubledGridSite ι n)) (hS : S.Nonempty)
    (hcorner : cornerLabels ι n k ⊆ S) (hgrid : S ⊆ gridLabels ι n k) :
    meanWidth (S.image (gridPlacement page)) (hS.image _) =
      if page = none ∨ page = some k then innerCubeWidth ι else 0 := by
  split
  next h =>
    exact placed_width_of_corners_subset ι n page S hS
      ((corners_subset_placed ι n h).trans (Finset.image_mono _ hcorner))
      (fun _ hs ↦ gridPlacement_grid_mem ι n page k (hgrid hs))
  next h =>
    have he : S.image (gridPlacement page) = {0} := by
      apply Finset.eq_singleton_iff_unique_mem.mpr
      have hz : ∀ s ∈ S, gridPlacement page s = 0 := by
        intro s hs
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp (hgrid hs)
        simp [h]
      obtain ⟨s, hs⟩ := hS
      refine ⟨Finset.mem_image.mpr ⟨s, hs, hz s hs⟩, ?_⟩
      intro y hy
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hy
      exact hz t ht
    simp [he, meanWidth, support]

theorem meanWidth_gridLabels (n : ℕ) (page : Option Bool) (k : Bool) :
    meanWidth ((gridLabels ι n k).image (gridPlacement page)) ((gridLabels_nonempty ι n k).image _) =
      if page = none ∨ page = some k then innerCubeWidth ι else 0 :=
  meanWidth_grid_subset ι n page k _ (gridLabels_nonempty ι n k) (cornerLabels_subset_gridLabels ι n k) Finset.Subset.rfl

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.left_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.left_unit _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.right_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.right_unit
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open scoped Classical

section

variable {ι : Type*} [Fintype ι] {n : ℕ}

theorem mem_gridLabels_false_iff {s : DoubledGridSite ι n} :
    s ∈ gridLabels ι n false ↔ s = gridCenter ∨ ∃ b : NoncentralGrid ι n, s = .inl (.inr (.inl b)) := by
  simp only [gridLabels, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨x, rfl⟩
    by_cases hx : (x : EuclideanSpace ℝ ι) = 0
    · exact Or.inl (by simp [gridLabel, hx])
    · exact Or.inr ⟨⟨x, hx⟩, by simp [gridLabel, hx]⟩
  · rintro (rfl | ⟨b, rfl⟩)
    · exact ⟨⟨0, zero_mem_cubeGrid ι n⟩, by simp [gridLabel]⟩
    · exact ⟨b.val, by simp [gridLabel, b.property]⟩

theorem mem_gridLabels_true_iff {s : DoubledGridSite ι n} :
    s ∈ gridLabels ι n true ↔ s = gridCenter ∨ ∃ c : NoncentralGrid ι n, s = .inl (.inr (.inr c)) := by
  simp only [gridLabels, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨x, rfl⟩
    by_cases hx : (x : EuclideanSpace ℝ ι) = 0
    · exact Or.inl (by simp [gridLabel, hx])
    · exact Or.inr ⟨⟨x, hx⟩, by simp [gridLabel, hx]⟩
  · rintro (rfl | ⟨c, rfl⟩)
    · exact ⟨⟨0, zero_mem_cubeGrid ι n⟩, by simp [gridLabel]⟩
    · exact ⟨c.val, by simp [gridLabel, c.property]⟩

theorem mem_gridLabels_union_iff {s : DoubledGridSite ι n} :
    s ∈ gridLabels ι n false ∪ gridLabels ι n true ↔ ∃ t, s = .inl t := by
  rw [Finset.mem_union, mem_gridLabels_false_iff, mem_gridLabels_true_iff]
  rcases s with ((⟨⟩ | (b | c)) | o) <;> simp [gridCenter]

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.BinPackingGames.Foundations.PCP.InitialGraph.vertexNonempty _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedAddMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1 _root_.OAI.LinearAlgebra.SpectralBooks.UniformDecorations.instNonemptyTag
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_add _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_nsmul _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_single _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_unitChord _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_coeff_ne_zero_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_restricts_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Relocation.MovingTensor.ofPower_grouped _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Relocation.MovingTensor.ofRaw_grouped _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classContractionPrice_embedOldProduct _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classContractionPrice_one _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_embedOldProduct _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_intervalWire _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_eq _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.coeffValue_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.contractNew_coeff_sum _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutRank_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_le_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_one _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.groupClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofCoeffs_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.pullbackSpectrum_apply _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.rawWireDistance_self _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.withTrivialHom_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical

section

open SiteTensor SiteTensor.BookFactors PermutationStretch

variable (F : Type*) [Field F]

private theorem grouped_support_of_range {A J : Type} [Fintype A] [Fintype J]
    (σ : A → J) (hσ : Function.Injective σ) (S : Finset J) (hS : ∀ j, j ∈ S ↔ ∃ a, j = σ a) :
    ofRaw ((Raw.diagonal S F (Fin 2)).group Subtype.val) =
      ofRaw ((Raw.diagonal A F (Fin 2)).group σ) := by
  let f (a : A) : S := ⟨σ a, (hS _).2 ⟨a, rfl⟩⟩
  let e := Equiv.ofBijective f ⟨fun _ _ h ↦ hσ (congrArg Subtype.val h), by
    intro ⟨j, hj⟩
    obtain ⟨a, rfl⟩ := (hS j).1 hj
    exact ⟨a, rfl⟩⟩
  exact ofRaw_eq_iff.mpr (Raw.grouped_diagonal_reindex F (Fin 2) e Subtype.val)

variable (ι : Type) [Fintype ι] (n : ℕ)

theorem ofRaw_gridLabels_union_diagonal :
    ofRaw ((Raw.diagonal ↥(gridLabels ι n false ∪ gridLabels ι n true) F (Fin 2)).group Subtype.val) =
      classOfProduct (jointDiagonal F (NoncentralGrid ι n) (NoncentralGrid ι n) (coordinateCubeCorners ι 1)) := by
  apply (grouped_support_of_range F Sum.inl Sum.inl_injective _ (fun _ ↦ mem_gridLabels_union_iff)).trans
  apply (ofRaw_eq_iff.mpr (Raw.group_inl_equivalent _ _)).trans
  exact ofRaw_eq_iff.mpr ⟨Raw.withTrivial_restricts _ bookRaw_diagAll_equivalent.2,
    Raw.withTrivial_restricts _ bookRaw_diagAll_equivalent.1⟩

private theorem leftIndex_injective {B C O : Type} : Function.Injective (@leftIndex B C O) := by
  rintro (u | b) (v | d) h <;> simp_all [leftIndex]

private theorem ofRaw_leftIndex_diagonal {B C O : Type} [Fintype B] [Fintype C] [Fintype O] :
    ofRaw ((Raw.diagonal (Unit ⊕ B) F (Fin 2)).group (@leftIndex B C O)) =
      classOfProduct ((privateDiagonal F B).left O C) := by
  let σ := @leftIndex B C O
  let T := (Raw.diagonal (Unit ⊕ B) F (Fin 2)).group σ
  let U := Raw.withTrivial O (bookRaw (placeB C (privateDiagonal F B).coeff))
  let e (i : BookSite B C ⊕ O) : T.Leg i ≃ U.Leg i := by
    rcases i with ((u | (b | c)) | o)
    · exact fiberAtEquiv σ (fun _ ↦ Fin 2) (.inl u) (fun _ h ↦ leftIndex_injective h)
    · exact fiberAtEquiv σ (fun _ ↦ Fin 2) (.inr b) (fun _ h ↦ leftIndex_injective h)
    · exact fiberEmptyEquiv σ (fun _ ↦ Fin 2) _ (by rintro (_ | _) <;> simp [σ, leftIndex])
    · exact fiberEmptyEquiv σ (fun _ ↦ Fin 2) _ (by rintro (_ | _) <;> simp [σ, leftIndex])
  apply ofRaw_eq_iff.mpr (Raw.reindex_equivalent e ?_)
  intro x
  let z (i : Unit ⊕ B) : Fin 2 := x (σ i) ⟨i, rfl⟩
  change (Raw.diagonal (Unit ⊕ B) F (Fin 2)).coeff z = diagonalCoeff (z (.inl ())) (fun b ↦ z (.inr b))
  rw [Raw.diagonal_coeff_at (.inl ()), diagonalCoeff]
  have hiff : (∀ i, z i = z (.inl ())) ↔ ∀ b, z (.inr b) = z (.inl ()) := by
    constructor
    · exact fun h b ↦ h (.inr b)
    · rintro h (⟨⟩ | b)
      · rfl
      · exact h b
  by_cases h : ∀ b, z (.inr b) = z (.inl ())
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
  · rw [ite_eq_right (fun ht ↦ h (hiff.mp ht)), ite_eq_right h]

theorem ofRaw_gridLabels_false_diagonal :
    ofRaw ((Raw.diagonal (gridLabels ι n false) F (Fin 2)).group Subtype.val) =
      classOfProduct ((privateDiagonal F (NoncentralGrid ι n)).left (coordinateCubeCorners ι 1)
        (NoncentralGrid ι n)) := by
  apply (grouped_support_of_range F leftIndex leftIndex_injective _ ?_).trans (ofRaw_leftIndex_diagonal F)
  intro j
  rw [mem_gridLabels_false_iff]
  constructor
  · rintro (rfl | ⟨b, rfl⟩)
    · exact ⟨.inl (), rfl⟩
    · exact ⟨.inr b, rfl⟩
  · rintro ⟨(⟨⟩ | b), rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨b, rfl⟩

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.gridPlacement_aux _root_.OAI.LinearAlgebra.SpectralBooks.gridPlacement_left _root_.OAI.LinearAlgebra.SpectralBooks.gridPlacement_right
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical
open MeasureTheory

section

variable {ι : Type*} [Fintype ι] {n : ℕ}

theorem innerCubeWidth_pos [Nonempty ι] : 0 < innerCubeWidth ι := by
  let a : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun _ ↦ (-1 : ℝ))
  let b : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  have hne : a ≠ b := by
    intro he
    have h := congrArg (fun x : EuclideanSpace ℝ ι ↦ x (Classical.arbitrary ι)) he
    norm_num [a, b] at h
  have hsub : ({a,b} : Finset _) ⊆ coordinateCubeCorners ι 1 := by
    apply Finset.insert_subset_iff.mpr
    exact ⟨mem_coordinateCubeCorners_iff.mpr (fun _ ↦ Or.inl rfl),
      Finset.singleton_subset_iff.mpr (mem_coordinateCubeCorners_iff.mpr (fun _ ↦ Or.inr rfl))⟩
  have hmono : meanWidth {a,b} (Finset.insert_nonempty ..) ≤ innerCubeWidth ι := by
    unfold meanWidth innerCubeWidth
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    apply integral_mono (integrable_support _ _) (integrable_support _ _)
    intro u
    exact Finset.sup'_le _ _ (fun _ hx ↦ Finset.le_sup' _ (hsub hx))
  exact (dist_pos.mpr hne).trans_le ((meanWidth_pair a b) ▸ hmono)

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.BinPackingGames.Foundations.PCP.InitialGraph.vertexNonempty _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedAddMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.noncentralGrid_nonempty _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1 _root_.OAI.LinearAlgebra.SpectralBooks.UniformDecorations.instNonemptyTag
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

namespace SiteTensor.BookFactors

open PermutationStretch

variable {B C O : Type} [Fintype B] [Fintype C] [Fintype O] {K : Type*} [Field K]

theorem exists_privateData_left_of_subsingleton (T : Raw.{0} (BookSite B C ⊕ O) K)
    (hT : T.coeff ≠ 0) (hC : ∀ c, Subsingleton (T.Leg (.inl (.inr (.inr c)))))
    (hO : ∀ o, Subsingleton (T.Leg (.inr o))) :
    ∃ P : PrivateData K B, classOfProduct (P.left O C) = ofRaw T := by
  classical
  obtain ⟨a, ha⟩ : ∃ a, T.coeff a ≠ 0 := by
    by_contra! h
    exact hT (funext h)
  let extend (u : T.Leg (.inl (.inl ()))) (x : ∀ b : B, T.Leg (.inl (.inr (.inl b)))) :
      ∀ i, T.Leg i
    | .inl (.inl ()) => u
    | .inl (.inr (.inl b)) => x b
    | .inl (.inr (.inr c)) => a (.inl (.inr (.inr c)))
    | .inr o => a (.inr o)
  let P : PrivateData K B := {
    Center := T.Leg (.inl (.inl ()))
    Leg := fun b ↦ T.Leg (.inl (.inr (.inl b)))
    finiteCenter := inferInstance
    finiteLeg := fun _ ↦ inferInstance
    coeff := fun u x ↦ T.coeff (extend u x)
    coeff_ne := by
      intro hz
      have he : extend (a (.inl (.inl ()))) (fun b ↦ a (.inl (.inr (.inl b)))) = a := by
        funext i
        rcases i with ((⟨⟩ | (_ | _)) | _) <;> rfl
      apply ha
      rw [← he]
      exact congrFun (congrFun hz _) _ }
  refine ⟨P, ofRaw_eq_iff.mpr ?_⟩
  let R := Raw.withTrivial O (bookRaw (placeB C P.coeff))
  let e (i : BookSite B C ⊕ O) : R.Leg i ≃ T.Leg i := by
    rcases i with ((⟨⟩ | (b | c)) | o)
    · exact Equiv.refl _
    · exact Equiv.refl _
    · exact equivSingletonLeg (A := Unit) (a _) (hC c)
    · exact equivSingletonLeg (A := PUnit) (a _) (hO o)
  apply Raw.reindex_equivalent e
  intro y
  apply congrArg T.coeff
  funext i
  rcases i with ((⟨⟩ | (_ | _)) | _) <;> rfl

theorem exists_privateData_right_of_subsingleton (T : Raw.{0} (BookSite B C ⊕ O) K)
    (hT : T.coeff ≠ 0) (hB : ∀ b, Subsingleton (T.Leg (.inl (.inr (.inl b)))))
    (hO : ∀ o, Subsingleton (T.Leg (.inr o))) :
    ∃ P : PrivateData K C, classOfProduct (P.right O B) = ofRaw T := by
  classical
  obtain ⟨a, ha⟩ : ∃ a, T.coeff a ≠ 0 := by
    by_contra! h
    exact hT (funext h)
  let extend (u : T.Leg (.inl (.inl ()))) (x : ∀ c : C, T.Leg (.inl (.inr (.inr c)))) :
      ∀ i, T.Leg i
    | .inl (.inl ()) => u
    | .inl (.inr (.inl b)) => a (.inl (.inr (.inl b)))
    | .inl (.inr (.inr c)) => x c
    | .inr o => a (.inr o)
  let P : PrivateData K C := {
    Center := T.Leg (.inl (.inl ()))
    Leg := fun c ↦ T.Leg (.inl (.inr (.inr c)))
    finiteCenter := inferInstance
    finiteLeg := fun _ ↦ inferInstance
    coeff := fun u x ↦ T.coeff (extend u x)
    coeff_ne := by
      intro hz
      have he : extend (a (.inl (.inl ()))) (fun c ↦ a (.inl (.inr (.inr c)))) = a := by
        funext i
        rcases i with ((⟨⟩ | (_ | _)) | _) <;> rfl
      apply ha
      rw [← he]
      exact congrFun (congrFun hz _) _ }
  refine ⟨P, ofRaw_eq_iff.mpr ?_⟩
  let R := Raw.withTrivial O (bookRaw (placeC B P.coeff))
  let e (i : BookSite B C ⊕ O) : R.Leg i ≃ T.Leg i := by
    rcases i with ((⟨⟩ | (b | c)) | o)
    · exact Equiv.refl _
    · exact equivSingletonLeg (A := Unit) (a _) (hB b)
    · exact Equiv.refl _
    · exact equivSingletonLeg (A := PUnit) (a _) (hO o)
  apply Raw.reindex_equivalent e
  intro y
  apply congrArg T.coeff
  funext i
  rcases i with ((⟨⟩ | (_ | _)) | _) <;> rfl

end SiteTensor.BookFactors

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.BinPackingGames.Foundations.PCP.InitialGraph.vertexNonempty _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1 _root_.OAI.LinearAlgebra.SpectralBooks.UniformDecorations.instNonemptyTag
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_add _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_nsmul _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_single _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_unitChord _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_coeff_ne_zero_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_restricts_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Relocation.MovingTensor.ofPower_grouped _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Relocation.MovingTensor.ofRaw_grouped _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classContractionPrice_embedOldProduct _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classContractionPrice_one _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_embedOldProduct _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_intervalWire _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.contractNew_coeff_sum _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutRank_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_le_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_one _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.pullbackSpectrum_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical
section
open SiteTensor SiteTensor.BookFactors

variable {F : Type*} [Field F] {ι : Type} [Fintype ι]

private theorem price_congr_class {I : Type} [Fintype I] [Nonempty I] {X : Type*} [MetricSpace X]
    (H : SpectralPlacementPrices F X) {T V : Raw.{0} I F} (he : ofRaw T = ofRaw V) (x : I → X) :
    H.price T x = H.price V x := by
  obtain ⟨g, _, hg⟩ := H.exists_spectralPrice_of_placement x
  rw [hg, hg, he]

private theorem sumGridTensorPrices_congr {n : ℕ} (H : SpectralPlacementPrices F (EuclideanSpace ℝ ι))
    {T V : Raw.{0} (DoubledGridSite ι n) F} (h : ofRaw T = ofRaw V) : sumGridTensorPrices H T = sumGridTensorPrices H V := by
  unfold sumGridTensorPrices
  rw [price_congr_class H h, price_congr_class H h, price_congr_class H h]

theorem exists_selected_gridPrice [Nonempty ι] (H : SpectralPlacementPrices F (EuclideanSpace ℝ ι))
    (hflat : ∀ (S : Finset (EuclideanSpace ℝ ι)) (hS : S.Nonempty), H.diagonal S = meanWidth S hS)
    (n : ℕ) : Nonempty (SelectedGridPrice H n) := by
  let B := NoncentralGrid ι n
  let O := ↥(coordinateCubeCorners ι 1)
  let S := gridLabels ι n false ∪ gridLabels ι n true
  have hS : S.Nonempty := (gridLabels_nonempty ι n false).mono Finset.subset_union_left
  have hj : ofRaw (gridSupportDiagonal F S) = ofRaw (jointRaw F B B O) :=
    ofRaw_gridLabels_union_diagonal F ι n
  have hl : ofRaw (gridSupportDiagonal F (gridLabels ι n false)) = ofRaw ((privateDiagonal F B).leftRaw O B) :=
    ofRaw_gridLabels_false_diagonal F ι n
  have hjoint : H.price (jointRaw F B B O) (gridPlacement none) = innerCubeWidth ι := by
    rw [← price_congr_class H hj, gridSupport_price _ _ hS]
    exact (hflat _ (hS.image _)).trans (meanWidth_gridLabels_union ι n none)
  have hleft : H.price ((privateDiagonal F B).leftRaw O B) (gridPlacement none) = innerCubeWidth ι := by
    rw [← price_congr_class H hl, gridSupport_price _ _ (gridLabels_nonempty ι n false)]
    exact (hflat _ ((gridLabels_nonempty ι n false).image _)).trans (by simpa using meanWidth_gridLabels ι n none false)
  obtain ⟨g, hg, hu, heB, heC, hjoint'⟩ := doubling_of_placements H
    (gridPlacement (ι := ι) (n := n) none) (gridPlacement (some false)) (gridPlacement (some true))
    rfl rfl (by simp) (by simp) (by simp) (by simp)
    (hjoint.trans hleft.symm) (hleft ▸ innerCubeWidth_pos) 1 zero_le_one
  simp only [one_mul] at hu heB heC hjoint'
  refine ⟨⟨g, hg, hu, ?_, ?_⟩⟩
  · intro k T hT hsupport
    cases k
    · obtain ⟨p, hp⟩ := exists_privateData_left_of_subsingleton T hT
        (fun c ↦ hsupport _ (by simp [mem_gridLabels_false_iff, gridCenter]))
        (fun o ↦ hsupport _ (by simp [mem_gridLabels_false_iff, gridCenter]))
      change ofRaw (p.leftRaw O B) = ofRaw T at hp
      exact (congrArg (classPrice g) hp.symm).trans ((heB p).trans (sumGridTensorPrices_congr H hp))
    · obtain ⟨p, hp⟩ := exists_privateData_right_of_subsingleton T hT
        (fun b ↦ hsupport _ (by simp [mem_gridLabels_true_iff, gridCenter]))
        (fun o ↦ hsupport _ (by simp [mem_gridLabels_true_iff, gridCenter]))
      change ofRaw (p.rightRaw O B) = ofRaw T at hp
      exact (congrArg (classPrice g) hp.symm).trans ((heC p).trans (sumGridTensorPrices_congr H hp))
  · exact (congrArg (classPrice g) hj).trans (hjoint'.trans (sumGridTensorPrices_congr H hj.symm))

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.BinPackingGames.Foundations.PCP.InitialGraph.vertexNonempty _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1 _root_.OAI.LinearAlgebra.SpectralBooks.UniformDecorations.instNonemptyTag
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_add _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_nsmul _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_single _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_unitChord _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_coeff_ne_zero_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_restricts_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Relocation.MovingTensor.ofPower_grouped _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Relocation.MovingTensor.ofRaw_grouped _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classContractionPrice_embedOldProduct _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classContractionPrice_one _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_embedOldProduct _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_intervalWire _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.contractNew_coeff_sum _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_le_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_one _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.pullbackSpectrum_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open HyperbolicObstruction
section
open SiteTensor

variable {F : Type*} [Field F]

theorem IsSpectralPrice.exists_finite_metric_realization {I : Type} [Fintype I] [Nontrivial I]
    {g : NonzeroProduct.{0} I F →+ ℝ} (hg : IsSpectralPrice unit_le_nonzeroClass g) :
    ∃ (A : FinitePriceSpace F) (p : I → A.carrier), Function.Surjective p ∧
      ∀ T : Raw.{0} I F, A.prices.price T p = classPrice g (ofRaw T) := by
  have hrep : ∃ (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I F → _ → _)) (c : ℝ),
      0 ≤ c ∧ ∀ T : Raw.{0} I F, rawLogPrice φ c T = classPrice g (ofRaw T) := by
    rcases hg with rfl | ⟨φ, c, hc, rfl⟩
    · exact ⟨(spectrum_nonempty I F).to_subtype.some, 0, le_rfl, fun _ ↦ by simp [rawLogPrice]⟩
    · exact ⟨φ, c, hc.le, fun _ ↦ (classPrice_scaled_log _ _ _).symm⟩
  obtain ⟨φ, c, hc, hφ⟩ := hrep
  obtain ⟨X, m, P, j, hj, _, he⟩ := exists_metric_price_realization φ c hc
  let A : FinitePriceSpace F := ⟨X, m, Finite.of_surjective j hj, P⟩
  refine ⟨A, j, hj, fun T ↦ ?_⟩
  have h := he T id
  rw [hφ, ofRaw_eq_iff.mpr (Raw.group_id_equivalent T)] at h
  exact h

variable {ι : Type} [Fintype ι] [Nonempty ι]

private instance instNontrivialSumQ682EF_p0 {α β : Type*} [Nonempty α] [Nonempty β] :
    Nontrivial (α ⊕ β) :=
  ⟨⟨Sum.inl (Classical.arbitrary α), Sum.inr (Classical.arbitrary β), Sum.inl_ne_inr⟩⟩

theorem exists_finite_realizedGridDoubling (H : SpectralPlacementPrices F (EuclideanSpace ℝ ι))
    (hflat : ∀ (S : Finset (EuclideanSpace ℝ ι)) (hS : S.Nonempty), H.diagonal S = meanWidth S hS) :
    ∃ (A : ℕ → FinitePriceSpace F), Nonempty (RealizedGridDoubling H (fun n ↦ (A n).prices)) := by
  let g (n : ℕ) := (exists_selected_gridPrice H hflat n).some
  have : Nonempty (coordinateCubeCorners ι 1) := (coordinateCubeCorners_nonempty ι 1).to_subtype
  choose A p _ hp using fun n ↦ (g n).spectral.exists_finite_metric_realization
  exact ⟨A, ⟨realizedGridDoublingOfSelected (fun n ↦ (A n).prices) g p hp⟩⟩

theorem exists_catZero_realizedGridDoubling (H : SpectralPlacementPrices F (EuclideanSpace ℝ ι))
    (hflat : ∀ (S : Finset (EuclideanSpace ℝ ι)) (hS : S.Nonempty), H.diagonal S = meanWidth S hS)
    (extendPrice : ∀ (A : FinitePriceSpace F), Nonempty A.carrier →
      ∃ (Y : Type) (_ : MetricSpace Y) (Q : SpectralPlacementPrices F Y),
        CATZero Y ∧ Nonempty (PriceEmbedding A.prices Q)) :
    ∃ (X : ℕ → Type) (_ : ∀ n, MetricSpace (X n)) (Q : ∀ n, SpectralPlacementPrices F (X n)),
      (∀ n, CATZero (X n)) ∧ Nonempty (RealizedGridDoubling H Q) := by
  obtain ⟨A, ⟨G⟩⟩ := exists_finite_realizedGridDoubling H hflat
  choose X m Q hc embed using fun n ↦ extendPrice (A n) ⟨G.place n gridCenter⟩
  let e n := (embed n).some
  let p n := (e n).map ∘ G.place n
  refine ⟨X, m, Q, hc, ⟨⟨p, ?_, ?_, ?_⟩⟩⟩
  · exact fun n T ht ↦ ((e n).price T _).le.trans (G.upper n T ht)
  · exact fun n k T ht hs ↦ ((e n).price T _).trans (G.private_eq n k T ht hs)
  · exact fun n ↦ ((e n).price _ _).trans (G.joint_eq n)

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.FinitePolyhedron.Voltage.totalSpace_t2 _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

open Filter Set HyperbolicObstruction
open scoped Topology Classical

section

variable {F ι Y : Type} [Field F] [Fintype ι] [MetricSpace Y]

variable {X : ℕ → Type} [∀ n, MetricSpace (X n)]

theorem SpectralPlacementPrices.metricLimit_jointlyConvexDiagonal
    (U : Ultrafilter ℕ) (Q : ∀ n, SpectralPlacementPrices F (X n)) {o : ∀ n, X n}
    (hX : ∀ n, CATZero (X n)) (hQ : ∀ n, (Q n).JointlyConvexDiagonal (hX n)) :
    (metricLimit (o := o) U Q).JointlyConvexDiagonal (MetricLimit.catZero hX) := by
  intro I _ _ p q t ht
  let D := SiteTensor.Raw.diagonal I F (Fin 2)
  have eq (v : I → MetricLimit.Space (U := U) (o := o)) :
      (metricLimit U Q).price D v = metricLimitPrice (fun n ↦ (Q n).price D) v := by
    choose r hr using fun i ↦ SeparationQuotient.surjective_mk (v i)
    have he : MetricLimit.point ∘ r = v := funext hr
    rw [← he]
    exact tendsto_nhds_unique (metricLimit_price_tendsto U Q D r)
      (tendsto_metricLimitPrice _ _ (fun n ↦ (Q n).collapsed D) (fun n ↦ (Q n).transport D) r)
  change (metricLimit U Q).price D _ ≤ (1 - t) * (metricLimit U Q).price D p +
    t * (metricLimit U Q).price D q
  simpa only [eq] using! (metricLimitPrice_jointConvex hX _ (fun n ↦ (Q n).price D)
    (fun n ↦ (Q n).collapsed D) (fun n ↦ (Q n).transport D) (fun n ↦ hQ n) p q ht)

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.BinPackingGames.Foundations.PCP.InitialGraph.vertexNonempty _root_.OAI.LinearAlgebra.SpectralBooks.UniformDecorations.instNonemptyTag
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Filter HyperbolicObstruction

section

variable {F ι : Type} [Field F] [Fintype ι] [Nonempty ι]

theorem exists_spectralCubeCharts_of_flat (H : SpectralPlacementPrices F (EuclideanSpace ℝ ι))
    (hflat : ∀ (S : Finset (EuclideanSpace ℝ ι)) (hS : S.Nonempty), H.diagonal S = meanWidth S hS)
    (extendPrice : ∀ (A : FinitePriceSpace F), Nonempty A.carrier →
      ∃ (Y : Type) (_ : MetricSpace Y) (Q : SpectralPlacementPrices F Y),
        CATZero Y ∧ Nonempty (PriceEmbedding A.prices Q))
    (hjoint : ∀ {Y : Type} [MetricSpace Y] (P : SpectralPlacementPrices F Y) (hY : CATZero Y),
      P.JointlyConvexDiagonal hY) :
    ∃ (Y : Type) (_ : MetricSpace Y) (P : SpectralPlacementPrices F Y) (hY : CATZero Y),
      P.JointlyConvexDiagonal hY ∧ Nonempty (SpectralCubeCharts ι P) := by
  obtain ⟨X, m, Q, hX, ⟨G⟩⟩ := exists_catZero_realizedGridDoubling H hflat extendPrice
  let U := Ultrafilter.of (atTop : Filter ℕ)
  let o n := G.place n gridCenter
  let P := SpectralPlacementPrices.metricLimit (o := o) U Q
  refine ⟨MetricLimit.Space (U := U) (o := o), inferInstance, P, MetricLimit.catZero hX, ?_, ?_⟩
  · exact SpectralPlacementPrices.metricLimit_jointlyConvexDiagonal U Q hX (fun n ↦ hjoint (Q n) (hX n))
  · exact ⟨G.spectralCubeCharts hflat U (Ultrafilter.of_le _) hX⟩

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open HyperbolicObstruction
section

theorem HasFiniteMidpointExtensions.exists_catZero_extension {F : Type*} [Field F]
    (h : HasFiniteMidpointExtensions F)
    (hCN : ∀ (Y : Type) [MetricSpace Y] [CompleteSpace Y], SpectralPlacementPrices F Y → IsGeodesic Y → CATZero Y)
    (A : FinitePriceSpace F) (hne : Nonempty A.carrier) :
    ∃ (Y : Type) (_ : MetricSpace Y) (Q : SpectralPlacementPrices F Y), CATZero Y ∧ Nonempty (PriceEmbedding A.prices Q) := by
  obtain ⟨Y, m, Q, e, complete, geo⟩ := h.complete_geodesic_extension A hne.some
  exact ⟨Y, m, Q, hCN Y Q geo, e⟩

theorem exists_spectralCubeCharts_of_midpointExtensions {F ι : Type} [Field F] [Fintype ι] [Nonempty ι]
    (H : SpectralPlacementPrices F (EuclideanSpace ℝ ι)) (hmid : HasFiniteMidpointExtensions F)
    (hCN : ∀ (Y : Type) [MetricSpace Y] [CompleteSpace Y], SpectralPlacementPrices F Y → IsGeodesic Y → CATZero Y)
    (hjoint : ∀ {Y : Type} [MetricSpace Y] (P : SpectralPlacementPrices F Y) (hY : CATZero Y),
      P.JointlyConvexDiagonal hY) :
    ∃ (Y : Type) (_ : MetricSpace Y) (Q : SpectralPlacementPrices F Y) (hY : CATZero Y),
      Q.JointlyConvexDiagonal hY ∧ Nonempty (SpectralCubeCharts ι Q) := by
  apply exists_spectralCubeCharts_of_flat H _ (hmid.exists_catZero_extension hCN) hjoint
  intro S hS
  have hE := innerProductSpace_catZero (EuclideanSpace ℝ ι)
  simpa using H.flatDiagonalLaw_isometry hE (hjoint H hE) isometry_id S hS

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p0
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
section

open scoped Classical NNReal

theorem rectangularRankBound_of_same_characteristic {E F : Type*} [Field E] [Field F]
    (hchar : ringChar E = ringChar F)
    (h : ∀ x y z : ℕ, 0 < x → 0 < y → 0 < z →
      RadicalTest (loads (Real.logb 2 x) (Real.logb 2 y) (Real.logb 2 z))
        (Real.logb 2 (asymptoticRank (matrixTensor E x y z)))) :
    RectangularRankBound F := by
  intro x y z hx hy hz
  dsimp only
  have ha := h x y z hx hy hz
  rw [asymptoticRank_matrixTensor_eq_of_ringChar_eq E F hchar] at ha
  have hn : 0 < max (z * x) (max (x * y) (y * z)) :=
    lt_of_lt_of_le (Nat.mul_pos hz hx) (le_max_left _ _)
  have hp := (Nat.cast_pos.mpr hn).trans_le (matrix_flattening_le_asymptoticRank F hx hy hz)
  have hlog (q : ℕ) (hq : 0 < q) := Real.logb_nonneg (by norm_num : (1:ℝ) < 2)
    (Nat.one_le_cast.mpr hq)
  have hm := loads_nonneg (hlog x hx) (hlog y hy) (hlog z hz)
  have hcomp := asymptoticRank_le_geometricBorderRank (matrixTensor F x y z)
  have hb := (ha.heightTest hm).mono (Real.logb_le_logb_of_le (by norm_num) hp hcomp)
  exact ⟨ha, hb.radicalTest hm, (hb.mono (Real.logb_le_logb_of_le (by norm_num)
    (hp.trans_le hcomp) (Nat.cast_le.mpr (geometricBorderRank_le_tensorRank _)))).radicalTest hm⟩

theorem RectangularRankBound.of_ringChar_eq {E F : Type*} [Field E] [Field F]
    (h : RectangularRankBound E) (hchar : ringChar E = ringChar F) : RectangularRankBound F :=
  rectangularRankBound_of_same_characteristic hchar (fun x y z hx hy hz => (h x y z hx hy hz).1)

theorem RectangularRankBound.square_exponents {F : Type*} [Field F] (h : RectangularRankBound F) :
    3 / Real.sqrt 2 ≤ formalOmega F 1 1 1 ∧ 3 / Real.sqrt 2 ≤ divisionOmega F 1 1 1 := by
  have hω := formalOmega_square_lower_bound_of_rank_bound
    (fun x y z hx hy hz => (h x y z hx hy hz).2.2)
  exact ⟨hω, (divisionOmega_square_eq_formalOmega F).symm ▸ hω⟩

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.BinPackingGames.Foundations.PCP.InitialGraph.vertexNonempty _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.UniformDecorations.instNonemptyTag
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
section

open HyperbolicObstruction
open scoped Classical

variable {K ι : Type} [Field K] [Fintype ι] [DecidableEq ι]

theorem exists_book_prices_of_flat
    (H : SpectralPlacementPrices K (EuclideanSpace ℝ (Option ι)))
    (hCN : ∀ (Y : Type) [MetricSpace Y] [CompleteSpace Y],
      SpectralPlacementPrices K Y → IsGeodesic Y → CATZero Y) :
    Nonempty (SpectralPlacementPrices K (Book (EuclideanSpace ℝ ι))) := by
  obtain ⟨Y, m, P, hY, hP, ⟨C⟩⟩ :=
    exists_spectralCubeCharts_of_midpointExtensions H
      SpectralPlacementPrices.exists_finite_midpoint_extension hCN
      (fun P hY => P.jointlyConvexDiagonal_of_raw hY (SiteTensor.rawDiagonalJointConvexity K))
  exact exists_book_prices_of_doubled_cubes_q683 P hY hP (C.chart false) (C.chart true)
    (C.dist_eq false) (C.dist_eq true) C.agree C.corner_union

theorem exists_planarBook_prices_of_plane
    (H : SpectralPlacementPrices K (EuclideanSpace ℝ (Option Unit)))
    (hCN : ∀ (Y : Type) [MetricSpace Y] [CompleteSpace Y],
      SpectralPlacementPrices K Y → IsGeodesic Y → CATZero Y) :
    Nonempty (SpectralPlacementPrices K (Book ℝ)) := by
  obtain ⟨Q⟩ := exists_book_prices_of_flat H hCN
  exact ⟨Q.pullback (planarBookEquiv Unit) (planarBookEquiv Unit).isometry⟩

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open HyperbolicObstruction

theorem rectangularRankBound_of_spectral_plane {K : Type} [Field K]
    (plane : SpectralPlacementPrices K (EuclideanSpace ℝ (Fin 2))) :
    RectangularRankBound K := by
  let e : Option Unit ≃ Fin 2 := Fintype.equivOfCardEq (by simp)
  let E := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e
  obtain ⟨book⟩ := exists_planarBook_prices_of_plane (plane.pullback E E.isometry)
    (fun _ _ _ Q hg => Q.catZero_q683 hg)
  exact book.toPlanarBookPrices.rectangularRankBound

theorem rank_and_exponent_of_spectral_plane {K : Type} [Field K]
    (plane : SpectralPlacementPrices K (EuclideanSpace ℝ (Fin 2)))
    (F : Type*) [Field F] (hchar : ringChar K = ringChar F) :
    RectangularRankBound F ∧ 3 / Real.sqrt 2 ≤ formalOmega F 1 1 1 ∧
      3 / Real.sqrt 2 ≤ divisionOmega F 1 1 1 := by
  have hr := (rectangularRankBound_of_spectral_plane plane).of_ringChar_eq hchar
  exact ⟨hr, hr.square_exponents⟩

theorem rank_and_exponent_of_nonTreeWireMetric_q683_oai {K : Type} [Field K]
    (hw : HasNonTreeWireMetric K) (F : Type*) [Field F] (hchar : ringChar K = ringChar F) :
    RectangularRankBound F ∧ 3 / Real.sqrt 2 ≤ formalOmega F 1 1 1 ∧
      3 / Real.sqrt 2 ≤ divisionOmega F 1 1 1 := by
  obtain ⟨P, _⟩ := exists_jointly_convex_spectral_plane_q683 hw
  exact rank_and_exponent_of_spectral_plane P F hchar

end SpectralBooks
end LinearAlgebra
end OAI
end

theorem solution.{u_1} : type_of% @OAI.LinearAlgebra.SpectralBooks.rank_and_exponent_of_nonTreeWireMetric_q683_oai.{u_1} := @OAI.LinearAlgebra.SpectralBooks.rank_and_exponent_of_nonTreeWireMetric_q683_oai.{u_1}
