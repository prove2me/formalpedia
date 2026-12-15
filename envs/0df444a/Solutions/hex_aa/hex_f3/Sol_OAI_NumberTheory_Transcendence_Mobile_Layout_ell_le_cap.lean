-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.Mobile.Layout.ell_le_cap
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-15T14:44:06.918546+00:00
-- url     : https://prove2.me/submissions/b64dd77e-9ef7-4b6b-b1cc-b97b0019cb56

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
import Definitions.hex_f2.hex_69.Def_OAIQ840LP008
import Definitions.hex_9b.hex_0b.Def_OAIQ840LP009
import Theorems.hex_37.hex_67.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_realNLe
import Theorems.hex_46.hex_87.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addM
import Theorems.hex_92.hex_bf.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addP
import Theorems.hex_4b.hex_2d.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomM
import Theorems.hex_de.hex_ab.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomP
import Theorems.hex_7b.hex_0a.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_finish
import Theorems.hex_a6.hex_ca.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_full
import Theorems.hex_33.hex_46.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_mul
import Theorems.hex_4d.hex_23.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofEqRev
import Theorems.hex_74.hex_30.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofLE
import Theorems.hex_f8.hex_41.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofLT
import Theorems.hex_d8.hex_70.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_scaleM
import Theorems.hex_a3.hex_d2.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_scaleP
import Theorems.hex_b5.hex_dd.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_sum
import Theorems.hex_43.hex_a9.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_tail
import Theorems.hex_59.hex_1e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_zeroM
import Theorems.hex_57.hex_98.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_linear
import Theorems.hex_ef.hex_57.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_nat
import Theorems.hex_9d.hex_3b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_exp_false
import Theorems.hex_21.hex_b4.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_rules
import Theorems.hex_a9.hex_3b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_mul_rules
import Theorems.hex_f9.hex_06.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_npowLit
import Theorems.hex_7f.hex_cf.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_one_rule
import Theorems.hex_43.hex_75.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEven
import Theorems.hex_83.hex_be.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEvenRules
import Theorems.hex_85.hex_8f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainSW
import Theorems.hex_7c.hex_c5.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLe
import Theorems.hex_6f.hex_c7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLt
import Theorems.hex_25.hex_0f.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_ellScale

section
-- module Solutions.OAIQ840LP.Transcendence_Mobile_Scales
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.zhatFact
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

private theorem ec99905_9642_1_3 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ @OAI.NumberTheory.Transcendence.Mobile.Layout.ellScale e ec_h0

private theorem ec99905_9642_1_6 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_9642_1_3 e ec_h0).2

private theorem ec99905_9642_1_7 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_9642_1_6 e ec_h0).1

private theorem ec99905_9642_1_24 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9642_1_12 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_9642_1_12 e) ec99905_9642_1_10)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_9642_1_12 e) ec99905_9642_1_10)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec99905_9642_1_10 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9642_1_12 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9642_1_12 e) → @LE.le Real Real.instLE (ec99905_9642_1_12 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_9642_1_12 e) ec99905_9642_1_10) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec99905_9642_1_12 e) ec99905_9642_1_10 ((by decide +kernel))).2

private theorem ec99905_9642_1_29 :
    And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp ec99905_9642_1_26)) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp ec99905_9642_1_26)) ec99905_9642_1_26) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false ec99905_9642_1_26

private theorem ec99905_9642_1_35 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec99905_9642_1_32 e))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec99905_9642_1_32 e))) (ec99905_9642_1_32 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec99905_9642_1_32 e)

private theorem ec99905_9642_1_39 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec99905_9642_1_32 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_9642_1_35 e).1

private theorem ec99905_9642_1_47 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9642_1_33 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9642_1_5 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9642_1_33 e) (ec99905_9642_1_5 e))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9642_1_33 e) → @LT.lt Real Real.instLT (ec99905_9642_1_5 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9642_1_33 e) (ec99905_9642_1_5 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec99905_9642_1_33 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9642_1_5 e) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9642_1_33 e) (ec99905_9642_1_5 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec99905_9642_1_33 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec99905_9642_1_5 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9642_1_33 e) (ec99905_9642_1_5 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9642_1_33 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9642_1_5 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9642_1_33 e) (ec99905_9642_1_5 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9642_1_33 e) → @LE.le Real Real.instLE (ec99905_9642_1_5 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9642_1_33 e) (ec99905_9642_1_5 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_9642_1_33 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9642_1_5 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9642_1_33 e) (ec99905_9642_1_5 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_9642_1_33 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec99905_9642_1_5 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9642_1_33 e) (ec99905_9642_1_5 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9642_1_33 e) → @LE.le Real Real.instLE (ec99905_9642_1_33 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9642_1_33 e) (ec99905_9642_1_5 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9642_1_5 e) → @LE.le Real Real.instLE (ec99905_9642_1_5 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9642_1_33 e) (ec99905_9642_1_5 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9642_1_33 e) (ec99905_9642_1_5 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9642_1_33 e) (ec99905_9642_1_5 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9642_1_33 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9642_1_5 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9642_1_33 e) (ec99905_9642_1_5 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9642_1_33 e) (ec99905_9642_1_5 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9642_1_33 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9642_1_5 e)))))))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec99905_9642_1_33 e) (ec99905_9642_1_5 e)

private theorem ec99905_9642_1_100 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9642_1_33 e) (ec99905_9642_1_5 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_9642_1_47 e).1 ((ec99905_9642_1_24 e).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_9642_1_38 e) (ec99905_9642_1_12 e) (ec99905_9642_1_39 e) (ec99905_9642_1_7 e ec_h0))) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_9642_1_13 (ec99905_9642_1_5 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule (ec99905_9642_1_6 e ec_h0).2)

private theorem ec99905_9642_1_114 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 81003282480) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 81003282480) ec99905_9642_1_34 (ec99905_9642_1_112 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81003282480) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81003282480) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 81003282480) ec99905_9642_1_34 (ec99905_9642_1_112 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 81003282480) ec99905_9642_1_34 (ec99905_9642_1_112 e)

private theorem ec99905_9642_1_115 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 81003282480) ec99905_9642_1_34 (ec99905_9642_1_112 e) ec99905_9642_1_34 (ec99905_9642_1_112 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 81003282480) ec99905_9642_1_34 (ec99905_9642_1_112 e)

private theorem ec99905_9642_1_117 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 81003282480) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 81003282480) ec99905_9642_1_34 (ec99905_9642_1_112 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81003282480) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81003282480) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 81003282480) ec99905_9642_1_34 (ec99905_9642_1_112 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_9642_1_34 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 81003282480) ec99905_9642_1_34 (ec99905_9642_1_112 e)

private theorem ec99905_9642_1_118 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 81003282480) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 81003282480) ec99905_9642_1_34 (ec99905_9642_1_112 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81003282480) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81003282480) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 81003282480) ec99905_9642_1_34 (ec99905_9642_1_112 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9642_1_34 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 81003282480) ec99905_9642_1_34 (ec99905_9642_1_112 e)

private theorem ec99905_9642_1_119 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9642_1_116 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9642_1_116 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9642_1_116 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec99905_9642_1_116 e)

private theorem ec99905_9642_1_120 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9642_1_116 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9642_1_116 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9642_1_116 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99905_9642_1_116 e)

private theorem ec99905_9642_1_121 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9642_1_116 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9642_1_116 e) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9642_1_116 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec99905_9642_1_116 e)

private theorem ec99905_9642_1_122 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9642_1_116 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9642_1_116 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_9642_1_116 e)

private theorem ec99905_9642_1_123 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9642_1_116 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9642_1_116 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9642_1_116 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_9642_1_116 e)

private theorem ec99905_9642_1_124 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9642_1_116 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9642_1_116 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec99905_9642_1_116 e)

private theorem ec99905_9642_1_126 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 81003282480) ec99905_9642_1_34 (ec99905_9642_1_112 e) ec99905_9642_1_30 (ec99905_9642_1_110 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9642_1_114 e ec99905_9642_1_30 (ec99905_9642_1_63 e) (ec99905_9642_1_110 e) (ec99905_9642_1_115 e)

private theorem ec99905_9642_1_127 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 81003282480) ec99905_9642_1_34 (ec99905_9642_1_112 e) ec99905_9642_1_27 (ec99905_9642_1_109 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9642_1_114 e ec99905_9642_1_27 (ec99905_9642_1_32 e) (ec99905_9642_1_109 e) (ec99905_9642_1_126 e)

private theorem ec99905_9642_1_128 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 81003282480) ec99905_9642_1_34 (ec99905_9642_1_112 e) ec99905_9642_1_25 (ec99905_9642_1_105 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9642_1_114 e ec99905_9642_1_25 (ec99905_9642_1_44 e) (ec99905_9642_1_105 e) (ec99905_9642_1_127 e)

private theorem ec99905_9642_1_129 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 81003282480) ec99905_9642_1_34 (ec99905_9642_1_112 e) ec99905_9642_1_23 (ec99905_9642_1_104 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9642_1_114 e ec99905_9642_1_23 ec99905_9642_1_26 (ec99905_9642_1_104 e) (ec99905_9642_1_128 e)

private theorem ec99905_9642_1_130 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 81003282480) ec99905_9642_1_34 (ec99905_9642_1_112 e) ec99905_9642_1_22 (ec99905_9642_1_101 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9642_1_114 e ec99905_9642_1_22 ec99905_9642_1_31 (ec99905_9642_1_101 e) (ec99905_9642_1_129 e)

private theorem ec99905_9642_1_131 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 81003282480) ec99905_9642_1_34 (ec99905_9642_1_112 e) ec99905_9642_1_20 (ec99905_9642_1_96 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9642_1_114 e ec99905_9642_1_20 (ec99905_9642_1_18 e) (ec99905_9642_1_96 e) (ec99905_9642_1_130 e)

private theorem ec99905_9642_1_132 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 81003282480) ec99905_9642_1_34 (ec99905_9642_1_112 e) ec99905_9642_1_19 (ec99905_9642_1_93 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9642_1_114 e ec99905_9642_1_19 (ec99905_9642_1_17 e) (ec99905_9642_1_93 e) (ec99905_9642_1_131 e)

private theorem ec99905_9642_1_133 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 81003282480) ec99905_9642_1_34 (ec99905_9642_1_112 e) ec99905_9642_1_15 (ec99905_9642_1_77 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9642_1_114 e ec99905_9642_1_15 (ec99905_9642_1_42 e) (ec99905_9642_1_77 e) (ec99905_9642_1_132 e)

private theorem ec99905_9642_1_134 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 81003282480) ec99905_9642_1_34 (ec99905_9642_1_112 e) ec99905_9642_1_9 (ec99905_9642_1_72 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9642_1_114 e ec99905_9642_1_9 (ec99905_9642_1_8 e) (ec99905_9642_1_72 e) (ec99905_9642_1_133 e)

private theorem ec99905_9642_1_135 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 81003282480) ec99905_9642_1_34 (ec99905_9642_1_112 e)) ec99905_9642_1_13 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9642_1_34 ec99905_9642_1_1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9642_1_118 e ec99905_9642_1_1 ec99905_9642_1_13 (ec99905_9642_1_53 e) (ec99905_9642_1_134 e)

private theorem ec99905_9642_1_136 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 81003282480) ec99905_9642_1_34 (ec99905_9642_1_112 e) ec99905_9642_1_1 (ec99905_9642_1_53 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9642_1_114 e ec99905_9642_1_1 ec99905_9642_1_13 (ec99905_9642_1_53 e) (ec99905_9642_1_134 e)

private theorem ec99905_9642_1_137 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9642_1_116 e) (Nat.mul (Nat.succ (nat_lit 196607999)) ec99905_9642_1_81) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9642_1_124 e ec99905_9642_1_81 Bool.false (nat_lit 196607999) (ec99905_9642_1_121 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_9642_1_13) ec99905_9642_1_26 ec99905_9642_1_50 ec99905_9642_1_69 (ec99905_9642_1_122 e ec99905_9642_1_13 ec99905_9642_1_46 (nat_lit 100) (ec99905_9642_1_117 e ec99905_9642_1_1 ec99905_9642_1_13 (ec99905_9642_1_53 e) (ec99905_9642_1_134 e))) (ec99905_9642_1_118 e ec99905_9642_1_23 ec99905_9642_1_26 (ec99905_9642_1_104 e) (ec99905_9642_1_128 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec99905_9642_1_26 ec99905_9642_1_13 Bool.false (nat_lit 100) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 100))))

private theorem ec99905_9642_1_138 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_9642_1_42 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec99905_9642_1_17 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9642_1_116 e) (Nat.add ec99905_9642_1_62 ec99905_9642_1_54) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9642_1_121 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec99905_9642_1_17 e)) (ec99905_9642_1_42 e) ec99905_9642_1_62 ec99905_9642_1_54 (ec99905_9642_1_122 e (ec99905_9642_1_17 e) ec99905_9642_1_59 (nat_lit 1000) (ec99905_9642_1_117 e ec99905_9642_1_19 (ec99905_9642_1_17 e) (ec99905_9642_1_93 e) (ec99905_9642_1_131 e))) (ec99905_9642_1_118 e ec99905_9642_1_15 (ec99905_9642_1_42 e) (ec99905_9642_1_77 e) (ec99905_9642_1_132 e))

private theorem ec99905_9642_1_139 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9642_1_116 e) (Nat.add ec99905_9642_1_62 ec99905_9642_1_54) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9642_1_138 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec99905_9642_1_14 e) ec99905_9642_1_11 ((by decide +kernel))).2.2.1

private theorem ec99905_9642_1_140 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9642_1_116 e) (Nat.mul (Nat.succ (nat_lit 196607)) ec99905_9642_1_80) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9642_1_124 e ec99905_9642_1_80 Bool.false (nat_lit 196607) (ec99905_9642_1_139 e)

private theorem ec99905_9642_1_141 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_9642_1_43 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec99905_9642_1_18 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9642_1_116 e) (Nat.add ec99905_9642_1_67 ec99905_9642_1_40) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9642_1_121 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec99905_9642_1_18 e)) (ec99905_9642_1_43 e) ec99905_9642_1_67 ec99905_9642_1_40 (ec99905_9642_1_122 e (ec99905_9642_1_18 e) ec99905_9642_1_61 (nat_lit 3) (ec99905_9642_1_117 e ec99905_9642_1_20 (ec99905_9642_1_18 e) (ec99905_9642_1_96 e) (ec99905_9642_1_130 e))) (ec99905_9642_1_118 e (nat_lit 1) (ec99905_9642_1_43 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 81003282480)) (ec99905_9642_1_136 e))

private theorem ec99905_9642_1_142 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9642_1_116 e) (Nat.add ec99905_9642_1_67 ec99905_9642_1_40) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9642_1_141 e (ec99905_9642_1_24 e).2.1

private theorem ec99905_9642_1_143 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9642_1_116 e) ec99905_9642_1_102 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9642_1_116 e) (Nat.add ec99905_9642_1_82 ec99905_9642_1_102) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9642_1_123 e ec99905_9642_1_82 ec99905_9642_1_102 Bool.false Bool.false (ec99905_9642_1_140 e)

private theorem ec99905_9642_1_144 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9642_1_116 e) ec99905_9642_1_86 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9642_1_116 e) (Nat.add ec99905_9642_1_79 ec99905_9642_1_86) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9642_1_123 e ec99905_9642_1_79 ec99905_9642_1_86 Bool.false Bool.false (ec99905_9642_1_142 e)

private theorem ec99905_9642_1_145 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9642_1_116 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9642_1_43 e) (ec99905_9642_1_8 e))) (Nat.add ec99905_9642_1_41 ec99905_9642_1_52) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec99905_9642_1_116 e) (ec99905_9642_1_43 e) (ec99905_9642_1_8 e) ec99905_9642_1_41 ec99905_9642_1_52 (ec99905_9642_1_117 e (nat_lit 1) (ec99905_9642_1_43 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 81003282480)) (ec99905_9642_1_136 e)) (ec99905_9642_1_117 e ec99905_9642_1_9 (ec99905_9642_1_8 e) (ec99905_9642_1_72 e) (ec99905_9642_1_133 e))

private theorem ec99905_9642_1_146 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9642_1_116 e) (ec99905_9642_1_63 e) ec99905_9642_1_75 → @Eq Real (ec99905_9642_1_63 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9642_1_43 e) (ec99905_9642_1_8 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9642_1_116 e) (Nat.add ec99905_9642_1_78 ec99905_9642_1_75) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9642_1_121 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9642_1_43 e) (ec99905_9642_1_8 e)) (ec99905_9642_1_63 e) ec99905_9642_1_78 ec99905_9642_1_75 (ec99905_9642_1_145 e)

private theorem ec99905_9642_1_147 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_9642_1_63 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9642_1_43 e) (ec99905_9642_1_8 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9642_1_116 e) (Nat.add ec99905_9642_1_78 ec99905_9642_1_75) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9642_1_146 e (ec99905_9642_1_118 e ec99905_9642_1_30 (ec99905_9642_1_63 e) (ec99905_9642_1_110 e) (ec99905_9642_1_115 e))

private theorem ec99905_9642_1_148 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9642_1_116 e) (Nat.add ec99905_9642_1_78 ec99905_9642_1_75) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9642_1_147 e ((ec99905_9642_1_47 e).2.2.2.2.2.2.2.2.2.2.1 (ec99905_9642_1_100 e ec_h0))

private theorem ec99905_9642_1_149 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec99905_9642_1_42 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9642_1_32 e) ec99905_9642_1_16) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9642_1_116 e) (Nat.add ec99905_9642_1_58 ec99905_9642_1_85) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9642_1_120 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec99905_9642_1_42 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9642_1_32 e) ec99905_9642_1_16) ec99905_9642_1_58 ec99905_9642_1_85 (ec99905_9642_1_122 e (ec99905_9642_1_42 e) ec99905_9642_1_55 (nat_lit 65536) (ec99905_9642_1_117 e ec99905_9642_1_15 (ec99905_9642_1_42 e) (ec99905_9642_1_77 e) (ec99905_9642_1_132 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec99905_9642_1_116 e) (ec99905_9642_1_32 e) ec99905_9642_1_16 ec99905_9642_1_74 ec99905_9642_1_48 (ec99905_9642_1_118 e ec99905_9642_1_27 (ec99905_9642_1_32 e) (ec99905_9642_1_109 e) (ec99905_9642_1_126 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_9642_1_116 e) ec99905_9642_1_13 ec99905_9642_1_45 (nat_lit 1048576) (ec99905_9642_1_135 e)))

private theorem ec99905_9642_1_150 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9642_1_116 e) (Nat.add ec99905_9642_1_58 ec99905_9642_1_85) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9642_1_149 e ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec99905_9642_1_32 e)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec99905_9642_1_14 e) ec99905_9642_1_11 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 500))).1)

private theorem ec99905_9642_1_151 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9642_1_116 e) (Nat.mul (Nat.succ (nat_lit 2)) ec99905_9642_1_97) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9642_1_124 e ec99905_9642_1_97 Bool.true (nat_lit 2) (ec99905_9642_1_150 e)

private theorem ec99905_9642_1_152 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9642_1_116 e) ec99905_9642_1_95 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9642_1_116 e) (Nat.add ec99905_9642_1_99 ec99905_9642_1_95) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9642_1_123 e ec99905_9642_1_99 ec99905_9642_1_95 Bool.true Bool.false (ec99905_9642_1_151 e)

private theorem ec99905_9642_1_153 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9642_1_116 e) (Nat.add ec99905_9642_1_94 ec99905_9642_1_84) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9642_1_123 e ec99905_9642_1_94 ec99905_9642_1_84 Bool.false Bool.false (ec99905_9642_1_124 e ec99905_9642_1_92 Bool.false (nat_lit 2) (ec99905_9642_1_121 e (ec99905_9642_1_32 e) (ec99905_9642_1_44 e) ec99905_9642_1_73 ec99905_9642_1_70 (ec99905_9642_1_117 e ec99905_9642_1_27 (ec99905_9642_1_32 e) (ec99905_9642_1_109 e) (ec99905_9642_1_126 e)) (ec99905_9642_1_118 e ec99905_9642_1_25 (ec99905_9642_1_44 e) (ec99905_9642_1_105 e) (ec99905_9642_1_127 e)) (ec99905_9642_1_35 e).2)) (ec99905_9642_1_137 e)

private theorem ec99905_9642_1_154 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9642_1_116 e) (Nat.add ec99905_9642_1_79 ec99905_9642_1_86) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9642_1_144 e (ec99905_9642_1_124 e ec99905_9642_1_83 Bool.false (nat_lit 196607999) (ec99905_9642_1_119 e ec99905_9642_1_31 (ec99905_9642_1_17 e) ec99905_9642_1_66 ec99905_9642_1_57 (ec99905_9642_1_117 e ec99905_9642_1_22 ec99905_9642_1_31 (ec99905_9642_1_101 e) (ec99905_9642_1_129 e)) (ec99905_9642_1_118 e ec99905_9642_1_19 (ec99905_9642_1_17 e) (ec99905_9642_1_93 e) (ec99905_9642_1_131 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec99905_9642_1_28 (ec99905_9642_1_14 e) (ec99905_9642_1_3 e ec_h0).1 ec99905_9642_1_29.1)))

private theorem ec99905_9642_1_155 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9642_1_116 e) (Nat.add ec99905_9642_1_90 ec99905_9642_1_103) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9642_1_123 e ec99905_9642_1_90 ec99905_9642_1_103 Bool.false Bool.false (ec99905_9642_1_124 e ec99905_9642_1_88 Bool.false (nat_lit 196607999) (ec99905_9642_1_121 e ec99905_9642_1_26 ec99905_9642_1_31 ec99905_9642_1_68 ec99905_9642_1_65 (ec99905_9642_1_117 e ec99905_9642_1_23 ec99905_9642_1_26 (ec99905_9642_1_104 e) (ec99905_9642_1_128 e)) (ec99905_9642_1_118 e ec99905_9642_1_22 ec99905_9642_1_31 (ec99905_9642_1_101 e) (ec99905_9642_1_129 e)) ec99905_9642_1_29.2)) (ec99905_9642_1_153 e)

private theorem ec99905_9642_1_156 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9642_1_116 e) (Nat.add ec99905_9642_1_99 ec99905_9642_1_95) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9642_1_152 e (ec99905_9642_1_148 e ec_h0)

private theorem ec99905_9642_1_157 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9642_1_116 e) (Nat.add ec99905_9642_1_82 ec99905_9642_1_102) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9642_1_143 e (ec99905_9642_1_154 e ec_h0)

private theorem ec99905_9642_1_158 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9642_1_116 e) ec99905_9642_1_111 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9642_1_116 e) (Nat.add ec99905_9642_1_106 ec99905_9642_1_111) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9642_1_123 e ec99905_9642_1_106 ec99905_9642_1_111 Bool.false Bool.true (ec99905_9642_1_157 e ec_h0)

private theorem ec99905_9642_1_159 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9642_1_116 e) (Nat.add ec99905_9642_1_91 ec99905_9642_1_107) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9642_1_123 e ec99905_9642_1_91 ec99905_9642_1_107 Bool.false Bool.true (ec99905_9642_1_124 e ec99905_9642_1_89 Bool.false (nat_lit 2) (ec99905_9642_1_119 e (ec99905_9642_1_44 e) (ec99905_9642_1_18 e) ec99905_9642_1_71 ec99905_9642_1_64 (ec99905_9642_1_117 e ec99905_9642_1_25 (ec99905_9642_1_44 e) (ec99905_9642_1_105 e) (ec99905_9642_1_127 e)) (ec99905_9642_1_118 e ec99905_9642_1_20 (ec99905_9642_1_18 e) (ec99905_9642_1_96 e) (ec99905_9642_1_130 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec99905_9642_1_38 e) (ec99905_9642_1_12 e) (ec99905_9642_1_7 e ec_h0) (ec99905_9642_1_39 e)))) (ec99905_9642_1_156 e ec_h0)

private theorem ec99905_9642_1_160 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9642_1_116 e) (Nat.add ec99905_9642_1_106 ec99905_9642_1_111) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9642_1_158 e ec_h0 (ec99905_9642_1_159 e ec_h0)

private theorem ec99905_9642_1_161 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → Not (@LE.le Real Real.instLE (ec99905_9642_1_5 e) (ec99905_9642_1_60 e)) → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (h : Not (@LE.le Real Real.instLE (ec99905_9642_1_5 e) (ec99905_9642_1_60 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 81003282480) ec99905_9642_1_34 (ec99905_9642_1_112 e) (Nat.add ec99905_9642_1_113 ec99905_9642_1_125) (ec99905_9642_1_123 e ec99905_9642_1_113 ec99905_9642_1_125 Bool.true Bool.true (ec99905_9642_1_123 e ec99905_9642_1_98 ec99905_9642_1_108 Bool.true Bool.false (ec99905_9642_1_123 e ec99905_9642_1_87 ec99905_9642_1_56 Bool.true Bool.true (ec99905_9642_1_120 e (ec99905_9642_1_63 e) (ec99905_9642_1_8 e) ec99905_9642_1_76 ec99905_9642_1_49 (ec99905_9642_1_117 e ec99905_9642_1_30 (ec99905_9642_1_63 e) (ec99905_9642_1_110 e) (ec99905_9642_1_115 e)) (ec99905_9642_1_118 e ec99905_9642_1_9 (ec99905_9642_1_8 e) (ec99905_9642_1_72 e) (ec99905_9642_1_133 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec99905_9642_1_60 e) (ec99905_9642_1_5 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec99905_9642_1_5 e) (ec99905_9642_1_60 e) h) (ec99905_9642_1_100 e ec_h0))) (ec99905_9642_1_124 e ec99905_9642_1_51 Bool.true (nat_lit 19657654271) (ec99905_9642_1_120 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_9642_1_13 (nat_lit 0) ec99905_9642_1_45 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec99905_9642_1_116 e)) (ec99905_9642_1_135 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (ec99905_9642_1_155 e)) (ec99905_9642_1_160 e ec_h0)) ((by decide +kernel))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma ell_le_cap_oai : e.ℓ ≤ e.cap := by exact (by rename_i ec_h0; exact (@Classical.byContradiction (@LE.le Real Real.instLE (ec99905_9642_1_5 e) (ec99905_9642_1_60 e)) (ec99905_9642_1_161 e ec_h0)))

/-! ## Terminal compilation -/

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

theorem solution : type_of% @OAI.NumberTheory.Transcendence.Mobile.Layout.ell_le_cap_oai := @OAI.NumberTheory.Transcendence.Mobile.Layout.ell_le_cap_oai
