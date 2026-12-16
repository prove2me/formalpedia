-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_9416_1_1342_s841
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T13:28:59.096678+00:00
-- url     : https://prove2.me/submissions/05de178d-cd06-49dc-a1b7-45738957a313

import Lean
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Ring.Finite
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sym.Card
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.Order.Filter.Basic
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.DeriveFintype
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Instances.Matrix
import Definitions.hex_1c.hex_2c.Def_OAIQ841OZ012
import Theorems.hex_78.hex_16.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_mul_rules_s841

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Mobile_Scales
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Scale comparisons, format estimates and terminal compilation -/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix
open PolyAction MatrixApprox Compiler
open Real (exp log)

variable (e : Layout) [Big e]

/-! ## Rank losses -/

/-! ## Precision costs at the sample scale -/

private theorem ec99905_9416_1_316 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9416_1_290 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) a → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9416_1_290 e) a)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9416_1_290 e) → @LT.lt Real Real.instLT a (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9416_1_290 e) a) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec99905_9416_1_290 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) a → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9416_1_290 e) a) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec99905_9416_1_290 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT a (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9416_1_290 e) a)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9416_1_290 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) a → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9416_1_290 e) a)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9416_1_290 e) → @LE.le Real Real.instLE a (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9416_1_290 e) a) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_9416_1_290 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) a → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9416_1_290 e) a) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_9416_1_290 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE a (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9416_1_290 e) a)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9416_1_290 e) → @LE.le Real Real.instLE (ec99905_9416_1_290 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9416_1_290 e) a) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) a → @LE.le Real Real.instLE a (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9416_1_290 e) a) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9416_1_290 e) a) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9416_1_290 e) a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9416_1_290 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false a))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9416_1_290 e) a) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9416_1_290 e) a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9416_1_290 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false a))))))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (ec99905_9416_1_290 e) a

private theorem ec99905_9416_1_1237 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9416_1_290 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) a → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9416_1_290 e) a)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9416_1_290 e) → @LT.lt Real Real.instLT a (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9416_1_290 e) a) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec99905_9416_1_290 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) a → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9416_1_290 e) a) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec99905_9416_1_290 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT a (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9416_1_290 e) a)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9416_1_290 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) a → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9416_1_290 e) a)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9416_1_290 e) → @LE.le Real Real.instLE a (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9416_1_290 e) a) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_9416_1_290 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) a → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9416_1_290 e) a) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_9416_1_290 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE a (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9416_1_290 e) a)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9416_1_290 e) → @LE.le Real Real.instLE (ec99905_9416_1_290 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9416_1_290 e) a) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) a → @LE.le Real Real.instLE a (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9416_1_290 e) a) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9416_1_290 e) a) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9416_1_290 e) a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9416_1_290 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false a))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9416_1_290 e) a) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9416_1_290 e) a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9416_1_290 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false a))))))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_316 e a

private theorem ec99905_9416_1_1342_s841_oai :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9416_1_290 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) a → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9416_1_290 e) a)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9416_1_290 e) → @LT.lt Real Real.instLT a (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9416_1_290 e) a) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec99905_9416_1_290 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) a → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9416_1_290 e) a) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec99905_9416_1_290 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT a (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9416_1_290 e) a)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9416_1_290 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) a → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9416_1_290 e) a)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9416_1_290 e) → @LE.le Real Real.instLE a (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9416_1_290 e) a) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_9416_1_290 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) a → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9416_1_290 e) a) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_9416_1_290 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE a (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9416_1_290 e) a)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9416_1_290 e) → @LE.le Real Real.instLE (ec99905_9416_1_290 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9416_1_290 e) a) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) a → @LE.le Real Real.instLE a (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9416_1_290 e) a) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9416_1_290 e) a) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9416_1_290 e) a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9416_1_290 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false a))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9416_1_290 e) a) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9416_1_290 e) a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9416_1_290 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false a))))))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_1237 e a

/-! ## Terminal compilation -/

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

theorem solution : type_of% @OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_9416_1_1342_s841_oai := @OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_9416_1_1342_s841_oai
