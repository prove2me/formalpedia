-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_9416_1_1102_s841
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T14:02:42.817215+00:00
-- url     : https://prove2.me/submissions/bb549084-f415-4709-b5d5-69f290b53222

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
import Definitions.hex_65.hex_3c.Def_OAIQ841OZ019
import Theorems.hex_08.hex_8d.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomM_s841
import Theorems.hex_59.hex_aa.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomP_s841
import Theorems.hex_64.hex_60.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_full_s841
import Theorems.hex_8f.hex_84.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_mul_s841
import Theorems.hex_36.hex_29.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofLE_s841
import Theorems.hex_ca.hex_d6.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_sum_s841
import Theorems.hex_66.hex_4b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_tail_s841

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

private theorem ec99905_9416_1_880 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1106804644422573106560) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1106804644422573106560) ec99905_9416_1_424 (ec99905_9416_1_878 e a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1106804644422573106560) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1106804644422573106560) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1106804644422573106560) ec99905_9416_1_424 (ec99905_9416_1_878 e a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_9416_1_424 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 1106804644422573106560) ec99905_9416_1_424 (ec99905_9416_1_878 e a)

private theorem ec99905_9416_1_881 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1106804644422573106560) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1106804644422573106560) ec99905_9416_1_424 (ec99905_9416_1_878 e a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1106804644422573106560) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1106804644422573106560) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1106804644422573106560) ec99905_9416_1_424 (ec99905_9416_1_878 e a)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9416_1_424 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 1106804644422573106560) ec99905_9416_1_424 (ec99905_9416_1_878 e a)

private theorem ec99905_9416_1_882 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1106804644422573106560) ec99905_9416_1_424 (ec99905_9416_1_878 e a) ec99905_9416_1_424 (ec99905_9416_1_878 e a) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 1106804644422573106560) ec99905_9416_1_424 (ec99905_9416_1_878 e a)

private theorem ec99905_9416_1_883 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1106804644422573106560) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1106804644422573106560) ec99905_9416_1_424 (ec99905_9416_1_878 e a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1106804644422573106560) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1106804644422573106560) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1106804644422573106560) ec99905_9416_1_424 (ec99905_9416_1_878 e a) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 1106804644422573106560) ec99905_9416_1_424 (ec99905_9416_1_878 e a)

private theorem ec99905_9416_1_885 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9416_1_879 e a) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9416_1_879 e a) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec99905_9416_1_879 e a)

private theorem ec99905_9416_1_886 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9416_1_879 e a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9416_1_879 e a) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9416_1_879 e a) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec99905_9416_1_879 e a)

private theorem ec99905_9416_1_888 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9416_1_879 e a) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9416_1_879 e a) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9416_1_879 e a) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_9416_1_879 e a)

private theorem ec99905_9416_1_917 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1106804644422573106560) ec99905_9416_1_424 (ec99905_9416_1_878 e a) ec99905_9416_1_416 (ec99905_9416_1_876 e a) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_883 e a ec99905_9416_1_416 (ec99905_9416_1_453 e a) (ec99905_9416_1_876 e a) (ec99905_9416_1_882 e a)

private theorem ec99905_9416_1_934 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1106804644422573106560) ec99905_9416_1_424 (ec99905_9416_1_878 e a) ec99905_9416_1_390 (ec99905_9416_1_872 e a) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_883 e a ec99905_9416_1_390 (ec99905_9416_1_541 e a) (ec99905_9416_1_872 e a) (ec99905_9416_1_917 e a)

private theorem ec99905_9416_1_943 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1106804644422573106560) ec99905_9416_1_424 (ec99905_9416_1_878 e a) ec99905_9416_1_381 (ec99905_9416_1_867 e a) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_883 e a ec99905_9416_1_381 (ec99905_9416_1_455 e a) (ec99905_9416_1_867 e a) (ec99905_9416_1_934 e a)

private theorem ec99905_9416_1_947 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1106804644422573106560) ec99905_9416_1_424 (ec99905_9416_1_878 e a) ec99905_9416_1_346 (ec99905_9416_1_864 e a) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_883 e a ec99905_9416_1_346 (ec99905_9416_1_528 e a) (ec99905_9416_1_864 e a) (ec99905_9416_1_943 e a)

private theorem ec99905_9416_1_948 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1106804644422573106560) ec99905_9416_1_424 (ec99905_9416_1_878 e a) ec99905_9416_1_327 (ec99905_9416_1_861 e a) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_883 e a ec99905_9416_1_327 (ec99905_9416_1_145 e a) (ec99905_9416_1_861 e a) (ec99905_9416_1_947 e a)

private theorem ec99905_9416_1_949 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1106804644422573106560) ec99905_9416_1_424 (ec99905_9416_1_878 e a) ec99905_9416_1_308 (ec99905_9416_1_857 e a) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_883 e a ec99905_9416_1_308 (ec99905_9416_1_297 e a) (ec99905_9416_1_857 e a) (ec99905_9416_1_948 e a)

private theorem ec99905_9416_1_962 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1106804644422573106560) ec99905_9416_1_424 (ec99905_9416_1_878 e a) ec99905_9416_1_284 (ec99905_9416_1_824 e a) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_883 e a ec99905_9416_1_284 (ec99905_9416_1_581 e a) (ec99905_9416_1_824 e a) (ec99905_9416_1_949 e a)

private theorem ec99905_9416_1_977 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1106804644422573106560) ec99905_9416_1_424 (ec99905_9416_1_878 e a) ec99905_9416_1_263 (ec99905_9416_1_798 e a) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_883 e a ec99905_9416_1_263 (ec99905_9416_1_374 e a) (ec99905_9416_1_798 e a) (ec99905_9416_1_962 e a)

private theorem ec99905_9416_1_996 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1106804644422573106560) ec99905_9416_1_424 (ec99905_9416_1_878 e a) ec99905_9416_1_243 (ec99905_9416_1_779 e a) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_883 e a ec99905_9416_1_243 a (ec99905_9416_1_779 e a) (ec99905_9416_1_977 e a)

private theorem ec99905_9416_1_997 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1106804644422573106560) ec99905_9416_1_424 (ec99905_9416_1_878 e a)) a (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9416_1_424 ec99905_9416_1_243) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_881 e a ec99905_9416_1_243 a (ec99905_9416_1_779 e a) (ec99905_9416_1_977 e a)

private theorem ec99905_9416_1_1008 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1106804644422573106560) ec99905_9416_1_424 (ec99905_9416_1_878 e a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Mobile.Layout.quota e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_9416_1_424 ec99905_9416_1_227) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_880 e a ec99905_9416_1_227 (OAI.NumberTheory.Transcendence.Mobile.Layout.quota e) (ec99905_9416_1_772 e a) (ec99905_9416_1_996 e a)

private theorem ec99905_9416_1_1010 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9416_1_879 e a) a ec99905_9416_1_545 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Mobile.Layout.quota e) a → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9416_1_879 e a) (Nat.add ec99905_9416_1_539 ec99905_9416_1_545) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_886 e a (OAI.NumberTheory.Transcendence.Mobile.Layout.quota e) a ec99905_9416_1_539 ec99905_9416_1_545 (ec99905_9416_1_1008 e a)

private theorem ec99905_9416_1_1089 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Mobile.Layout.quota e) a → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9416_1_879 e a) (Nat.add ec99905_9416_1_539 ec99905_9416_1_545) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_1010 e a (ec99905_9416_1_997 e a)

private theorem ec99905_9416_1_1090 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Mobile.Layout.quota e) a → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9416_1_879 e a) (Nat.add ec99905_9416_1_539 ec99905_9416_1_545) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) (h : @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Mobile.Layout.quota e) a) ↦ ec99905_9416_1_1089 e a h

private theorem ec99905_9416_1_1093 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Mobile.Layout.quota e) a → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9416_1_879 e a) (Nat.mul (Nat.succ (nat_lit 127)) ec99905_9416_1_709) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) (h : @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Mobile.Layout.quota e) a) ↦ ec99905_9416_1_885 e a ec99905_9416_1_709 Bool.false (nat_lit 127) (ec99905_9416_1_1090 e a h)

private theorem ec99905_9416_1_1102_s841_oai :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Mobile.Layout.quota e) a → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9416_1_879 e a) ec99905_9416_1_722 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9416_1_879 e a) (Nat.add ec99905_9416_1_712 ec99905_9416_1_722) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) (h : @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Mobile.Layout.quota e) a) ↦ ec99905_9416_1_888 e a ec99905_9416_1_712 ec99905_9416_1_722 Bool.false Bool.true (ec99905_9416_1_1093 e a h)

/-! ## Terminal compilation -/

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

theorem solution : type_of% @OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_9416_1_1102_s841_oai := @OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_9416_1_1102_s841_oai
