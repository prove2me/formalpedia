-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.Mobile.Layout.bits_le_quota
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-15T14:39:35.580594+00:00
-- url     : https://prove2.me/submissions/35bba53a-ed30-4c76-9d10-610c67995732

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
import Definitions.hex_9b.hex_0b.Def_OAIQ840LP009
import Theorems.hex_37.hex_67.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_realNLe
import Theorems.hex_46.hex_87.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addM
import Theorems.hex_92.hex_bf.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addP
import Theorems.hex_4b.hex_2d.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomM
import Theorems.hex_de.hex_ab.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomP
import Theorems.hex_7b.hex_0a.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_finish
import Theorems.hex_a6.hex_ca.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_full
import Theorems.hex_33.hex_46.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_mul
import Theorems.hex_8e.hex_43.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofEq
import Theorems.hex_4d.hex_23.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofEqRev
import Theorems.hex_74.hex_30.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofLE
import Theorems.hex_f8.hex_41.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofLT
import Theorems.hex_d8.hex_70.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_scaleM
import Theorems.hex_a3.hex_d2.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_scaleP
import Theorems.hex_b5.hex_dd.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_sum
import Theorems.hex_43.hex_a9.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_tail
import Theorems.hex_59.hex_1e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_zeroM
import Theorems.hex_39.hex_b6.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_weaken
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
import Theorems.hex_28.hex_e7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainWS
import Theorems.hex_7c.hex_c5.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLe
import Theorems.hex_6f.hex_c7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLt
import Theorems.hex_2b.hex_9d.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_bit_size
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

private theorem ec99905_8566_1_0 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ @OAI.NumberTheory.Transcendence.Mobile.Layout.ellScale e ec_h0

private theorem ec99905_8566_1_6 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_8566_1_0 e ec_h0).2

private theorem ec99905_8566_1_7 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_8566_1_6 e ec_h0).1

private theorem ec99905_8566_1_20 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8566_1_15 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_8566_1_15 e) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8566_1_15 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_8566_1_15 e) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_8566_1_15 e) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8566_1_15 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8566_1_15 e) → @LE.le Real Real.instLE (ec99905_8566_1_15 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_8566_1_15 e) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec99905_8566_1_15 e)

private theorem ec99905_8566_1_28 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_8566_1_1 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_8566_1_14 (ec99905_8566_1_1 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule (ec99905_8566_1_6 e ec_h0).2

private theorem ec99905_8566_1_29 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8566_1_15 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_8566_1_15 e) ec99905_8566_1_8)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_8566_1_15 e) ec99905_8566_1_8)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec99905_8566_1_8 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8566_1_15 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8566_1_15 e) → @LE.le Real Real.instLE (ec99905_8566_1_15 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_8566_1_15 e) ec99905_8566_1_8) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_8566_1_20 e ec99905_8566_1_8 ((by decide +kernel))).2

private theorem ec99905_8566_1_34 :
    And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp ec99905_8566_1_32)) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp ec99905_8566_1_32)) ec99905_8566_1_32) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false ec99905_8566_1_32

private theorem ec99905_8566_1_42 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec99905_8566_1_41 e))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec99905_8566_1_41 e))) (ec99905_8566_1_41 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec99905_8566_1_41 e)

private theorem ec99905_8566_1_44 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec99905_8566_1_41 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_8566_1_42 e).1

private theorem ec99905_8566_1_51 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8566_1_39 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8566_1_1 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8566_1_39 e) (ec99905_8566_1_1 e))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8566_1_39 e) → @LT.lt Real Real.instLT (ec99905_8566_1_1 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8566_1_39 e) (ec99905_8566_1_1 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec99905_8566_1_39 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8566_1_1 e) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8566_1_39 e) (ec99905_8566_1_1 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec99905_8566_1_39 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec99905_8566_1_1 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8566_1_39 e) (ec99905_8566_1_1 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8566_1_39 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8566_1_1 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8566_1_39 e) (ec99905_8566_1_1 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8566_1_39 e) → @LE.le Real Real.instLE (ec99905_8566_1_1 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8566_1_39 e) (ec99905_8566_1_1 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_8566_1_39 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8566_1_1 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8566_1_39 e) (ec99905_8566_1_1 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_8566_1_39 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec99905_8566_1_1 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8566_1_39 e) (ec99905_8566_1_1 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8566_1_39 e) → @LE.le Real Real.instLE (ec99905_8566_1_39 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8566_1_39 e) (ec99905_8566_1_1 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8566_1_1 e) → @LE.le Real Real.instLE (ec99905_8566_1_1 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8566_1_39 e) (ec99905_8566_1_1 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8566_1_39 e) (ec99905_8566_1_1 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8566_1_39 e) (ec99905_8566_1_1 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8566_1_39 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8566_1_1 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8566_1_39 e) (ec99905_8566_1_1 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8566_1_39 e) (ec99905_8566_1_1 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8566_1_39 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8566_1_1 e)))))))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec99905_8566_1_39 e) (ec99905_8566_1_1 e)

private theorem ec99905_8566_1_56 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8566_1_39 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8566_1_1 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8566_1_39 e) (ec99905_8566_1_1 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8566_1_39 e) → @LE.le Real Real.instLE (ec99905_8566_1_1 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8566_1_39 e) (ec99905_8566_1_1 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_8566_1_39 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8566_1_1 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8566_1_39 e) (ec99905_8566_1_1 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_8566_1_39 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec99905_8566_1_1 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8566_1_39 e) (ec99905_8566_1_1 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8566_1_39 e) → @LE.le Real Real.instLE (ec99905_8566_1_39 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8566_1_39 e) (ec99905_8566_1_1 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8566_1_1 e) → @LE.le Real Real.instLE (ec99905_8566_1_1 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8566_1_39 e) (ec99905_8566_1_1 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8566_1_39 e) (ec99905_8566_1_1 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8566_1_39 e) (ec99905_8566_1_1 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8566_1_39 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8566_1_1 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8566_1_39 e) (ec99905_8566_1_1 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8566_1_39 e) (ec99905_8566_1_1 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8566_1_39 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8566_1_1 e)))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_8566_1_51 e).2.2.2.2

private theorem ec99905_8566_1_116 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8566_1_39 e) (ec99905_8566_1_1 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_8566_1_51 e).1 ((ec99905_8566_1_29 e).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_8566_1_43 e) (ec99905_8566_1_15 e) (ec99905_8566_1_44 e) (ec99905_8566_1_7 e ec_h0))) (ec99905_8566_1_28 e ec_h0)

private theorem ec99905_8566_1_138 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 216008753276) ec99905_8566_1_50 (ec99905_8566_1_136 e) ec99905_8566_1_50 (ec99905_8566_1_136 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 216008753276) ec99905_8566_1_50 (ec99905_8566_1_136 e)

private theorem ec99905_8566_1_140 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 216008753276) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 216008753276) ec99905_8566_1_50 (ec99905_8566_1_136 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 216008753276) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 216008753276) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 216008753276) ec99905_8566_1_50 (ec99905_8566_1_136 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 216008753276) ec99905_8566_1_50 (ec99905_8566_1_136 e)

private theorem ec99905_8566_1_141 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 216008753276) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 216008753276) ec99905_8566_1_50 (ec99905_8566_1_136 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 216008753276) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 216008753276) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 216008753276) ec99905_8566_1_50 (ec99905_8566_1_136 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8566_1_50 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 216008753276) ec99905_8566_1_50 (ec99905_8566_1_136 e)

private theorem ec99905_8566_1_142 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 216008753276) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 216008753276) ec99905_8566_1_50 (ec99905_8566_1_136 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 216008753276) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 216008753276) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 216008753276) ec99905_8566_1_50 (ec99905_8566_1_136 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8566_1_50 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 216008753276) ec99905_8566_1_50 (ec99905_8566_1_136 e)

private theorem ec99905_8566_1_143 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8566_1_139 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8566_1_139 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8566_1_139 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_8566_1_139 e)

private theorem ec99905_8566_1_144 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8566_1_139 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8566_1_139 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec99905_8566_1_139 e)

private theorem ec99905_8566_1_145 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8566_1_139 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8566_1_139 e) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8566_1_139 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec99905_8566_1_139 e)

private theorem ec99905_8566_1_146 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8566_1_139 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8566_1_139 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8566_1_139 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99905_8566_1_139 e)

private theorem ec99905_8566_1_147 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8566_1_139 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8566_1_139 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_8566_1_139 e)

private theorem ec99905_8566_1_148 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8566_1_139 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8566_1_139 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_8566_1_139 e)

private theorem ec99905_8566_1_149 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8566_1_139 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8566_1_139 e) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8566_1_139 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec99905_8566_1_139 e)

private theorem ec99905_8566_1_150 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8566_1_139 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8566_1_139 e) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8566_1_139 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec99905_8566_1_139 e)

private theorem ec99905_8566_1_151 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8566_1_139 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8566_1_139 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8566_1_139 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec99905_8566_1_139 e)

private theorem ec99905_8566_1_153 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 216008753276) ec99905_8566_1_50 (ec99905_8566_1_136 e)) (ec99905_8566_1_19 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8566_1_50 ec99905_8566_1_45) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8566_1_141 e ec99905_8566_1_45 (ec99905_8566_1_19 e) (ec99905_8566_1_134 e) (ec99905_8566_1_138 e)

private theorem ec99905_8566_1_154 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 216008753276) ec99905_8566_1_50 (ec99905_8566_1_136 e) ec99905_8566_1_45 (ec99905_8566_1_134 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8566_1_140 e ec99905_8566_1_45 (ec99905_8566_1_19 e) (ec99905_8566_1_134 e) (ec99905_8566_1_138 e)

private theorem ec99905_8566_1_155 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 216008753276) ec99905_8566_1_50 (ec99905_8566_1_136 e) ec99905_8566_1_38 (ec99905_8566_1_133 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8566_1_140 e ec99905_8566_1_38 (ec99905_8566_1_21 e) (ec99905_8566_1_133 e) (ec99905_8566_1_154 e)

private theorem ec99905_8566_1_156 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 216008753276) ec99905_8566_1_50 (ec99905_8566_1_136 e) ec99905_8566_1_36 (ec99905_8566_1_132 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8566_1_140 e ec99905_8566_1_36 (ec99905_8566_1_46 e) (ec99905_8566_1_132 e) (ec99905_8566_1_155 e)

private theorem ec99905_8566_1_157 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 216008753276) ec99905_8566_1_50 (ec99905_8566_1_136 e) ec99905_8566_1_33 (ec99905_8566_1_131 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8566_1_140 e ec99905_8566_1_33 (ec99905_8566_1_47 e) (ec99905_8566_1_131 e) (ec99905_8566_1_156 e)

private theorem ec99905_8566_1_158 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 216008753276) ec99905_8566_1_50 (ec99905_8566_1_136 e) ec99905_8566_1_30 (ec99905_8566_1_127 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8566_1_140 e ec99905_8566_1_30 (ec99905_8566_1_68 e) (ec99905_8566_1_127 e) (ec99905_8566_1_157 e)

private theorem ec99905_8566_1_159 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 216008753276) ec99905_8566_1_50 (ec99905_8566_1_136 e) ec99905_8566_1_27 (ec99905_8566_1_126 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8566_1_140 e ec99905_8566_1_27 (ec99905_8566_1_12 e) (ec99905_8566_1_126 e) (ec99905_8566_1_158 e)

private theorem ec99905_8566_1_160 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 216008753276) ec99905_8566_1_50 (ec99905_8566_1_136 e) ec99905_8566_1_26 (ec99905_8566_1_122 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8566_1_140 e ec99905_8566_1_26 (ec99905_8566_1_48 e) (ec99905_8566_1_122 e) (ec99905_8566_1_159 e)

private theorem ec99905_8566_1_161 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 216008753276) ec99905_8566_1_50 (ec99905_8566_1_136 e) ec99905_8566_1_24 (ec99905_8566_1_119 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8566_1_140 e ec99905_8566_1_24 (ec99905_8566_1_70 e) (ec99905_8566_1_119 e) (ec99905_8566_1_160 e)

private theorem ec99905_8566_1_162 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 216008753276) ec99905_8566_1_50 (ec99905_8566_1_136 e) ec99905_8566_1_22 (ec99905_8566_1_110 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8566_1_140 e ec99905_8566_1_22 (ec99905_8566_1_41 e) (ec99905_8566_1_110 e) (ec99905_8566_1_161 e)

private theorem ec99905_8566_1_163 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 216008753276) ec99905_8566_1_50 (ec99905_8566_1_136 e) ec99905_8566_1_17 ec99905_8566_1_94 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8566_1_140 e ec99905_8566_1_17 (ec99905_8566_1_49 e) ec99905_8566_1_94 (ec99905_8566_1_162 e)

private theorem ec99905_8566_1_164 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 216008753276) ec99905_8566_1_50 (ec99905_8566_1_136 e) ec99905_8566_1_11 ec99905_8566_1_73 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8566_1_140 e ec99905_8566_1_11 ec99905_8566_1_32 ec99905_8566_1_73 (ec99905_8566_1_163 e)

private theorem ec99905_8566_1_165 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 216008753276) ec99905_8566_1_50 (ec99905_8566_1_136 e) ec99905_8566_1_4 ec99905_8566_1_23 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8566_1_140 e ec99905_8566_1_4 ec99905_8566_1_37 ec99905_8566_1_23 (ec99905_8566_1_164 e)

private theorem ec99905_8566_1_166 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 216008753276) ec99905_8566_1_50 (ec99905_8566_1_136 e)) ec99905_8566_1_14 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8566_1_50 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8566_1_141 e (nat_lit 1) ec99905_8566_1_14 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 216008753276)) (ec99905_8566_1_165 e)

private theorem ec99905_8566_1_167 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec99905_8566_1_49 e) (ec99905_8566_1_19 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8566_1_139 e) (Nat.add ec99905_8566_1_69 ec99905_8566_1_90) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8566_1_151 e (ec99905_8566_1_49 e) (ec99905_8566_1_19 e) ec99905_8566_1_69 ec99905_8566_1_90 (ec99905_8566_1_142 e ec99905_8566_1_17 (ec99905_8566_1_49 e) ec99905_8566_1_94 (ec99905_8566_1_162 e)) (ec99905_8566_1_153 e)

private theorem ec99905_8566_1_168 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8566_1_139 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8566_1_47 e) (ec99905_8566_1_12 e)) (Nat.add ec99905_8566_1_83 ec99905_8566_1_78) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8566_1_150 e (ec99905_8566_1_47 e) (ec99905_8566_1_12 e) ec99905_8566_1_83 ec99905_8566_1_78 (ec99905_8566_1_141 e ec99905_8566_1_33 (ec99905_8566_1_47 e) (ec99905_8566_1_131 e) (ec99905_8566_1_156 e)) (ec99905_8566_1_141 e ec99905_8566_1_27 (ec99905_8566_1_12 e) (ec99905_8566_1_126 e) (ec99905_8566_1_158 e))

private theorem ec99905_8566_1_169 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8566_1_139 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec99905_8566_1_14) (Nat.mul (nat_lit 1048576) ec99905_8566_1_55) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8566_1_148 e ec99905_8566_1_14 ec99905_8566_1_55 (nat_lit 1048576) (ec99905_8566_1_166 e)

private theorem ec99905_8566_1_170 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8566_1_139 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_8566_1_14)) (Nat.mul (nat_lit 100) ec99905_8566_1_54) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8566_1_147 e ec99905_8566_1_14 ec99905_8566_1_54 (nat_lit 100) (ec99905_8566_1_142 e (nat_lit 1) ec99905_8566_1_14 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 216008753276)) (ec99905_8566_1_165 e))

private theorem ec99905_8566_1_171 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8566_1_139 e) (Nat.add ec99905_8566_1_69 ec99905_8566_1_90) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8566_1_167 e (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec99905_8566_1_43 e) (ec99905_8566_1_15 e) (ec99905_8566_1_7 e ec_h0) (ec99905_8566_1_44 e))

private theorem ec99905_8566_1_172 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_8566_1_14 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8566_1_139 e) (Nat.add (nat_lit 0) ec99905_8566_1_55) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8566_1_146 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_8566_1_14 (nat_lit 0) ec99905_8566_1_55 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec99905_8566_1_139 e)) (ec99905_8566_1_166 e)

private theorem ec99905_8566_1_173 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8566_1_139 e) (Nat.add (nat_lit 0) ec99905_8566_1_55) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8566_1_172 e OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

private theorem ec99905_8566_1_174 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8566_1_139 e) ec99905_8566_1_32 ec99905_8566_1_62 → @Eq Real ec99905_8566_1_32 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_8566_1_14) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8566_1_139 e) (Nat.add ec99905_8566_1_59 ec99905_8566_1_62) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8566_1_145 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_8566_1_14) ec99905_8566_1_32 ec99905_8566_1_59 ec99905_8566_1_62 (ec99905_8566_1_170 e)

private theorem ec99905_8566_1_175 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8566_1_139 e) (Nat.mul (Nat.succ (nat_lit 7)) ec99905_8566_1_106) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8566_1_144 e ec99905_8566_1_106 Bool.false (nat_lit 7) (ec99905_8566_1_171 e ec_h0)

private theorem ec99905_8566_1_176 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8566_1_139 e) (Nat.mul (Nat.succ (nat_lit 52420411391)) ec99905_8566_1_57) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8566_1_144 e ec99905_8566_1_57 Bool.true (nat_lit 52420411391) (ec99905_8566_1_173 e)

private theorem ec99905_8566_1_177 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8566_1_139 e) ec99905_8566_1_117 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8566_1_139 e) (Nat.add ec99905_8566_1_108 ec99905_8566_1_117) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8566_1_143 e ec99905_8566_1_108 ec99905_8566_1_117 Bool.false Bool.true (ec99905_8566_1_175 e ec_h0)

private theorem ec99905_8566_1_178 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8566_1_139 e) ec99905_8566_1_97 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8566_1_139 e) (Nat.add ec99905_8566_1_66 ec99905_8566_1_97) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8566_1_143 e ec99905_8566_1_66 ec99905_8566_1_97 Bool.true Bool.false (ec99905_8566_1_176 e)

private theorem ec99905_8566_1_179 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE ec99905_8566_1_37 (ec99905_8566_1_21 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8566_1_139 e) (Nat.add ec99905_8566_1_61 ec99905_8566_1_88) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8566_1_151 e ec99905_8566_1_37 (ec99905_8566_1_21 e) ec99905_8566_1_61 ec99905_8566_1_88 (ec99905_8566_1_142 e ec99905_8566_1_4 ec99905_8566_1_37 ec99905_8566_1_23 (ec99905_8566_1_164 e)) (ec99905_8566_1_141 e ec99905_8566_1_38 (ec99905_8566_1_21 e) (ec99905_8566_1_133 e) (ec99905_8566_1_154 e))

private theorem ec99905_8566_1_180 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8566_1_139 e) (Nat.add ec99905_8566_1_61 ec99905_8566_1_88) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8566_1_179 e (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec99905_8566_1_35 (ec99905_8566_1_13 e) (ec99905_8566_1_0 e ec_h0).1 ec99905_8566_1_34.1)

private theorem ec99905_8566_1_181 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (ec99905_8566_1_70 e) (ec99905_8566_1_68 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8566_1_139 e) (Nat.add ec99905_8566_1_74 ec99905_8566_1_80) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8566_1_146 e (ec99905_8566_1_70 e) (ec99905_8566_1_68 e) ec99905_8566_1_74 ec99905_8566_1_80 (ec99905_8566_1_142 e ec99905_8566_1_24 (ec99905_8566_1_70 e) (ec99905_8566_1_119 e) (ec99905_8566_1_160 e)) (ec99905_8566_1_141 e ec99905_8566_1_30 (ec99905_8566_1_68 e) (ec99905_8566_1_127 e) (ec99905_8566_1_157 e))

private theorem ec99905_8566_1_182 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8566_1_139 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8566_1_48 e) (ec99905_8566_1_12 e))) (Nat.add ec99905_8566_1_76 ec99905_8566_1_79) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec99905_8566_1_139 e) (ec99905_8566_1_48 e) (ec99905_8566_1_12 e) ec99905_8566_1_76 ec99905_8566_1_79 (ec99905_8566_1_142 e ec99905_8566_1_26 (ec99905_8566_1_48 e) (ec99905_8566_1_122 e) (ec99905_8566_1_159 e)) (ec99905_8566_1_142 e ec99905_8566_1_27 (ec99905_8566_1_12 e) (ec99905_8566_1_126 e) (ec99905_8566_1_158 e))

private theorem ec99905_8566_1_183 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8566_1_139 e) (Nat.mul (Nat.succ (nat_lit 524287999)) ec99905_8566_1_102) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8566_1_144 e ec99905_8566_1_102 Bool.false (nat_lit 524287999) (ec99905_8566_1_180 e ec_h0)

private theorem ec99905_8566_1_184 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8566_1_139 e) (ec99905_8566_1_70 e) ec99905_8566_1_75 → @Eq Real (ec99905_8566_1_70 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8566_1_48 e) (ec99905_8566_1_12 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8566_1_139 e) (Nat.add ec99905_8566_1_103 ec99905_8566_1_75) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8566_1_145 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8566_1_48 e) (ec99905_8566_1_12 e)) (ec99905_8566_1_70 e) ec99905_8566_1_103 ec99905_8566_1_75 (ec99905_8566_1_182 e)

private theorem ec99905_8566_1_185 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_8566_1_68 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8566_1_47 e) (ec99905_8566_1_12 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8566_1_139 e) (Nat.add ec99905_8566_1_81 ec99905_8566_1_107) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8566_1_149 e (ec99905_8566_1_68 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8566_1_47 e) (ec99905_8566_1_12 e)) ec99905_8566_1_81 ec99905_8566_1_107 (ec99905_8566_1_142 e ec99905_8566_1_30 (ec99905_8566_1_68 e) (ec99905_8566_1_127 e) (ec99905_8566_1_157 e)) (ec99905_8566_1_168 e)

private theorem ec99905_8566_1_186 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_8566_1_49 e) (ec99905_8566_1_41 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8566_1_139 e) (Nat.add ec99905_8566_1_71 ec99905_8566_1_67) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8566_1_145 e (ec99905_8566_1_41 e) (ec99905_8566_1_49 e) ec99905_8566_1_71 ec99905_8566_1_67 (ec99905_8566_1_142 e ec99905_8566_1_22 (ec99905_8566_1_41 e) (ec99905_8566_1_110 e) (ec99905_8566_1_161 e)) (ec99905_8566_1_141 e ec99905_8566_1_17 (ec99905_8566_1_49 e) ec99905_8566_1_94 (ec99905_8566_1_162 e))

private theorem ec99905_8566_1_187 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8566_1_139 e) (Nat.add ec99905_8566_1_71 ec99905_8566_1_67) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8566_1_186 e (ec99905_8566_1_42 e).2

private theorem ec99905_8566_1_188 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8566_1_139 e) (Nat.mul (Nat.succ (nat_lit 7)) ec99905_8566_1_100) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8566_1_144 e ec99905_8566_1_100 Bool.false (nat_lit 7) (ec99905_8566_1_187 e)

private theorem ec99905_8566_1_189 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8566_1_139 e) ec99905_8566_1_121 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8566_1_139 e) (Nat.add ec99905_8566_1_101 ec99905_8566_1_121) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8566_1_143 e ec99905_8566_1_101 ec99905_8566_1_121 Bool.false Bool.false (ec99905_8566_1_188 e)

private theorem ec99905_8566_1_190 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8566_1_139 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8566_1_41 e) ec99905_8566_1_18) (Nat.add ec99905_8566_1_72 ec99905_8566_1_60) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8566_1_150 e (ec99905_8566_1_41 e) ec99905_8566_1_18 ec99905_8566_1_72 ec99905_8566_1_60 (ec99905_8566_1_141 e ec99905_8566_1_22 (ec99905_8566_1_41 e) (ec99905_8566_1_110 e) (ec99905_8566_1_161 e)) (ec99905_8566_1_169 e)

private theorem ec99905_8566_1_191 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec99905_8566_1_37 ec99905_8566_1_32 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8566_1_139 e) (Nat.add ec99905_8566_1_64 ec99905_8566_1_58) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8566_1_145 e ec99905_8566_1_32 ec99905_8566_1_37 ec99905_8566_1_64 ec99905_8566_1_58 (ec99905_8566_1_142 e ec99905_8566_1_11 ec99905_8566_1_32 ec99905_8566_1_73 (ec99905_8566_1_163 e)) (ec99905_8566_1_141 e ec99905_8566_1_4 ec99905_8566_1_37 ec99905_8566_1_23 (ec99905_8566_1_164 e))

private theorem ec99905_8566_1_192 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8566_1_139 e) (Nat.add ec99905_8566_1_64 ec99905_8566_1_58) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8566_1_191 e ec99905_8566_1_34.2

private theorem ec99905_8566_1_193 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8566_1_139 e) (Nat.mul (Nat.succ (nat_lit 524287999)) ec99905_8566_1_95) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8566_1_144 e ec99905_8566_1_95 Bool.false (nat_lit 524287999) (ec99905_8566_1_192 e)

private theorem ec99905_8566_1_194 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec99905_8566_1_32 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_8566_1_14) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8566_1_139 e) (Nat.add ec99905_8566_1_59 ec99905_8566_1_62) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8566_1_174 e (ec99905_8566_1_141 e ec99905_8566_1_11 ec99905_8566_1_32 ec99905_8566_1_73 (ec99905_8566_1_163 e))

private theorem ec99905_8566_1_195 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8566_1_139 e) (Nat.add ec99905_8566_1_59 ec99905_8566_1_62) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8566_1_194 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec99905_8566_1_32 ec99905_8566_1_14 Bool.false (nat_lit 100) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 100)))

private theorem ec99905_8566_1_196 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_8566_1_70 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8566_1_48 e) (ec99905_8566_1_12 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8566_1_139 e) (Nat.add ec99905_8566_1_103 ec99905_8566_1_75) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8566_1_184 e (ec99905_8566_1_141 e ec99905_8566_1_24 (ec99905_8566_1_70 e) (ec99905_8566_1_119 e) (ec99905_8566_1_160 e))

private theorem ec99905_8566_1_197 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8566_1_139 e) (Nat.mul (Nat.succ (nat_lit 524287999)) ec99905_8566_1_96) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8566_1_144 e ec99905_8566_1_96 Bool.false (nat_lit 524287999) (ec99905_8566_1_195 e)

private theorem ec99905_8566_1_198 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8566_1_139 e) (Nat.add ec99905_8566_1_112 ec99905_8566_1_105) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8566_1_143 e ec99905_8566_1_112 ec99905_8566_1_105 Bool.false Bool.false (ec99905_8566_1_149 e (ec99905_8566_1_47 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec99905_8566_1_19 e)) ec99905_8566_1_82 ec99905_8566_1_93 (ec99905_8566_1_142 e ec99905_8566_1_33 (ec99905_8566_1_47 e) (ec99905_8566_1_131 e) (ec99905_8566_1_156 e)) (ec99905_8566_1_148 e (ec99905_8566_1_19 e) ec99905_8566_1_90 (nat_lit 2) (ec99905_8566_1_153 e)) (ec99905_8566_1_20 e ec99905_8566_1_10 ((by decide +kernel))).2.2.1) (ec99905_8566_1_183 e ec_h0)

private theorem ec99905_8566_1_199 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8566_1_139 e) (Nat.add ec99905_8566_1_103 ec99905_8566_1_75) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8566_1_196 e ((ec99905_8566_1_56 e).2.2.2.2.2.2.1 (ec99905_8566_1_116 e ec_h0))

private theorem ec99905_8566_1_200 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8566_1_139 e) ec99905_8566_1_114 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8566_1_139 e) (Nat.add ec99905_8566_1_98 ec99905_8566_1_114) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8566_1_143 e ec99905_8566_1_98 ec99905_8566_1_114 Bool.false Bool.false (ec99905_8566_1_197 e)

private theorem ec99905_8566_1_201 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8566_1_139 e) ec99905_8566_1_120 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8566_1_139 e) (Nat.add ec99905_8566_1_118 ec99905_8566_1_120) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8566_1_143 e ec99905_8566_1_118 ec99905_8566_1_120 Bool.false Bool.false (ec99905_8566_1_199 e ec_h0)

private theorem ec99905_8566_1_202 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec99905_8566_1_46 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8566_1_41 e) ec99905_8566_1_18) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8566_1_139 e) (Nat.add ec99905_8566_1_86 ec99905_8566_1_99) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8566_1_146 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec99905_8566_1_46 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8566_1_41 e) ec99905_8566_1_18) ec99905_8566_1_86 ec99905_8566_1_99 (ec99905_8566_1_147 e (ec99905_8566_1_46 e) ec99905_8566_1_85 (nat_lit 65536) (ec99905_8566_1_142 e ec99905_8566_1_36 (ec99905_8566_1_46 e) (ec99905_8566_1_132 e) (ec99905_8566_1_155 e))) (ec99905_8566_1_190 e)

private theorem ec99905_8566_1_203 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8566_1_139 e) (Nat.add ec99905_8566_1_86 ec99905_8566_1_99) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8566_1_202 e ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec99905_8566_1_41 e)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec99905_8566_1_13 e) ec99905_8566_1_9 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 500))).1)

private theorem ec99905_8566_1_204 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8566_1_139 e) (Nat.mul (Nat.succ (nat_lit 7)) ec99905_8566_1_115) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8566_1_144 e ec99905_8566_1_115 Bool.true (nat_lit 7) (ec99905_8566_1_203 e)

private theorem ec99905_8566_1_205 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8566_1_139 e) (Nat.add ec99905_8566_1_98 ec99905_8566_1_114) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8566_1_200 e (ec99905_8566_1_144 e ec99905_8566_1_111 Bool.false (nat_lit 524287) (ec99905_8566_1_145 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec99905_8566_1_21 e)) (ec99905_8566_1_46 e) ec99905_8566_1_91 ec99905_8566_1_84 (ec99905_8566_1_147 e (ec99905_8566_1_21 e) ec99905_8566_1_87 (nat_lit 1000) (ec99905_8566_1_142 e ec99905_8566_1_38 (ec99905_8566_1_21 e) (ec99905_8566_1_133 e) (ec99905_8566_1_154 e))) (ec99905_8566_1_141 e ec99905_8566_1_36 (ec99905_8566_1_46 e) (ec99905_8566_1_132 e) (ec99905_8566_1_155 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec99905_8566_1_13 e) ec99905_8566_1_9 ((by decide +kernel))).2.2.1))

private theorem ec99905_8566_1_206 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8566_1_139 e) (Nat.add ec99905_8566_1_109 ec99905_8566_1_124) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8566_1_143 e ec99905_8566_1_109 ec99905_8566_1_124 Bool.false Bool.false (ec99905_8566_1_145 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec99905_8566_1_19 e)) (ec99905_8566_1_48 e) ec99905_8566_1_92 ec99905_8566_1_77 (ec99905_8566_1_147 e (ec99905_8566_1_19 e) ec99905_8566_1_89 (nat_lit 10) (ec99905_8566_1_142 e ec99905_8566_1_45 (ec99905_8566_1_19 e) (ec99905_8566_1_134 e) (ec99905_8566_1_138 e))) (ec99905_8566_1_141 e ec99905_8566_1_26 (ec99905_8566_1_48 e) (ec99905_8566_1_122 e) (ec99905_8566_1_159 e)) (ec99905_8566_1_29 e).2.1) (ec99905_8566_1_198 e ec_h0)

private theorem ec99905_8566_1_207 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8566_1_139 e) (Nat.add ec99905_8566_1_66 ec99905_8566_1_97) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8566_1_178 e (ec99905_8566_1_193 e)

private theorem ec99905_8566_1_208 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8566_1_139 e) ec99905_8566_1_137 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8566_1_139 e) (Nat.add ec99905_8566_1_130 ec99905_8566_1_137) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8566_1_143 e ec99905_8566_1_130 ec99905_8566_1_137 Bool.false Bool.true (ec99905_8566_1_206 e ec_h0)

private theorem ec99905_8566_1_209 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8566_1_139 e) (Nat.add ec99905_8566_1_108 ec99905_8566_1_117) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8566_1_177 e ec_h0 (ec99905_8566_1_204 e)

private theorem ec99905_8566_1_210 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8566_1_139 e) ec99905_8566_1_129 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8566_1_139 e) (Nat.add ec99905_8566_1_125 ec99905_8566_1_129) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8566_1_143 e ec99905_8566_1_125 ec99905_8566_1_129 Bool.true Bool.false (ec99905_8566_1_209 e ec_h0)

private theorem ec99905_8566_1_211 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8566_1_139 e) (Nat.add ec99905_8566_1_101 ec99905_8566_1_121) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8566_1_189 e (ec99905_8566_1_205 e)

private theorem ec99905_8566_1_212 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec99905_8566_1_63 e) (ec99905_8566_1_65 e)) → @LT.lt Real Real.instLT (ec99905_8566_1_65 e) (ec99905_8566_1_63 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (h : Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec99905_8566_1_63 e) (ec99905_8566_1_65 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec99905_8566_1_63 e) (ec99905_8566_1_65 e) h

private theorem ec99905_8566_1_213 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec99905_8566_1_63 e) (ec99905_8566_1_65 e)) → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (h : Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec99905_8566_1_63 e) (ec99905_8566_1_65 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 216008753276) ec99905_8566_1_50 (ec99905_8566_1_136 e) (Nat.add ec99905_8566_1_135 ec99905_8566_1_152) (ec99905_8566_1_143 e ec99905_8566_1_135 ec99905_8566_1_152 Bool.true Bool.true (ec99905_8566_1_143 e ec99905_8566_1_123 ec99905_8566_1_128 Bool.true Bool.false (ec99905_8566_1_143 e ec99905_8566_1_104 ec99905_8566_1_113 Bool.true Bool.true (ec99905_8566_1_181 e (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec99905_8566_1_65 e) (ec99905_8566_1_63 e) (ec99905_8566_1_212 e h) (ec99905_8566_1_116 e ec_h0))) (ec99905_8566_1_207 e)) (ec99905_8566_1_211 e)) (ec99905_8566_1_208 e ec_h0 (ec99905_8566_1_210 e ec_h0 (ec99905_8566_1_201 e ec_h0 (ec99905_8566_1_185 e ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec99905_8566_1_40 e) (ec99905_8566_1_1 e)).2.2.2.2.2.2.2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_8566_1_65 e) (ec99905_8566_1_63 e) ((ec99905_8566_1_56 e).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec99905_8566_1_15 e) ec99905_8566_1_8 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 5))).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_8566_1_1 e) (ec99905_8566_1_28 e ec_h0))) (ec99905_8566_1_212 e h)))))))) ((by decide +kernel))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma bits_le_quota_oai : e.bits ≤ e.quota :=
  e.bit_size.trans (by 
                         exact (by rename_i ec_h0; exact (@Classical.byContradiction (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec99905_8566_1_63 e) (ec99905_8566_1_65 e)) (ec99905_8566_1_213 e ec_h0))))

/-! ## Terminal compilation -/

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

theorem solution : type_of% @OAI.NumberTheory.Transcendence.Mobile.Layout.bits_le_quota_oai := @OAI.NumberTheory.Transcendence.Mobile.Layout.bits_le_quota_oai
