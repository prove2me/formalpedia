-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.Mobile.Layout.precision_room
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-15T14:40:34.442524+00:00
-- url     : https://prove2.me/submissions/088ce076-ca19-47c5-9bdb-02df0f8b8109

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
import Definitions.hex_7d.hex_43.Def_OAIQ840LP014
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
import Theorems.hex_aa.hex_6f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_K2
import Theorems.hex_94.hex_cc.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_Kpower
import Theorems.hex_98.hex_1e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_Kproduct
import Theorems.hex_fc.hex_88.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_enclose
import Theorems.hex_dd.hex_3e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_left
import Theorems.hex_72.hex_64.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_lift
import Theorems.hex_57.hex_98.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_linear
import Theorems.hex_ef.hex_57.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_nat
import Theorems.hex_9d.hex_3b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_exp_false
import Theorems.hex_21.hex_b4.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_rules
import Theorems.hex_73.hex_f9.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_two_false
import Theorems.hex_a9.hex_3b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_mul_rules
import Theorems.hex_f9.hex_06.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_npowLit
import Theorems.hex_7f.hex_cf.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_one_rule
import Theorems.hex_43.hex_75.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEven
import Theorems.hex_83.hex_be.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEvenRules
import Theorems.hex_85.hex_8f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainSW
import Theorems.hex_28.hex_e7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainWS
import Theorems.hex_7c.hex_c5.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLe
import Theorems.hex_6f.hex_c7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLt
import Theorems.hex_25.hex_0f.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_ellScale
import Theorems.hex_26.hex_af.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_large
import Theorems.hex_a9.hex_1c.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_quota_pos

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

private theorem ec99905_9818_1_4 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ @OAI.NumberTheory.Transcendence.Mobile.Layout.ellScale e ec_h0

private theorem ec99905_9818_1_6 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_9818_1_4 e ec_h0).2

private theorem ec99905_9818_1_7 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_9818_1_6 e ec_h0).1

private theorem ec99905_9818_1_17 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9818_1_14 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_9818_1_14 e) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9818_1_14 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_9818_1_14 e) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_9818_1_14 e) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9818_1_14 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9818_1_14 e) → @LE.le Real Real.instLE (ec99905_9818_1_14 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_9818_1_14 e) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec99905_9818_1_14 e)

private theorem ec99905_9818_1_27 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_9818_1_2 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_9818_1_13 (ec99905_9818_1_2 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule (ec99905_9818_1_6 e ec_h0).2

private theorem ec99905_9818_1_28 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9818_1_14 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_9818_1_14 e) ec99905_9818_1_9)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_9818_1_14 e) ec99905_9818_1_9)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec99905_9818_1_9 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9818_1_14 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9818_1_14 e) → @LE.le Real Real.instLE (ec99905_9818_1_14 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_9818_1_14 e) ec99905_9818_1_9) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_9818_1_17 e ec99905_9818_1_9 ((by decide +kernel))).2

private theorem ec99905_9818_1_34 :
    And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp ec99905_9818_1_32)) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp ec99905_9818_1_32)) ec99905_9818_1_32) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false ec99905_9818_1_32

private theorem ec99905_9818_1_41 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec99905_9818_1_37 e))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec99905_9818_1_37 e))) (ec99905_9818_1_37 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec99905_9818_1_37 e)

private theorem ec99905_9818_1_43 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec99905_9818_1_37 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_9818_1_41 e).1

private theorem ec99905_9818_1_51 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9818_1_38 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9818_1_2 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9818_1_38 e) (ec99905_9818_1_2 e))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9818_1_38 e) → @LT.lt Real Real.instLT (ec99905_9818_1_2 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9818_1_38 e) (ec99905_9818_1_2 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec99905_9818_1_38 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9818_1_2 e) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9818_1_38 e) (ec99905_9818_1_2 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec99905_9818_1_38 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec99905_9818_1_2 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9818_1_38 e) (ec99905_9818_1_2 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9818_1_38 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9818_1_2 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9818_1_38 e) (ec99905_9818_1_2 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9818_1_38 e) → @LE.le Real Real.instLE (ec99905_9818_1_2 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9818_1_38 e) (ec99905_9818_1_2 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_9818_1_38 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9818_1_2 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9818_1_38 e) (ec99905_9818_1_2 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_9818_1_38 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec99905_9818_1_2 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9818_1_38 e) (ec99905_9818_1_2 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9818_1_38 e) → @LE.le Real Real.instLE (ec99905_9818_1_38 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9818_1_38 e) (ec99905_9818_1_2 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9818_1_2 e) → @LE.le Real Real.instLE (ec99905_9818_1_2 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9818_1_38 e) (ec99905_9818_1_2 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9818_1_38 e) (ec99905_9818_1_2 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9818_1_38 e) (ec99905_9818_1_2 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9818_1_38 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9818_1_2 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9818_1_38 e) (ec99905_9818_1_2 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9818_1_38 e) (ec99905_9818_1_2 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9818_1_38 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9818_1_2 e)))))))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec99905_9818_1_38 e) (ec99905_9818_1_2 e)

private theorem ec99905_9818_1_55 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9818_1_38 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9818_1_2 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9818_1_38 e) (ec99905_9818_1_2 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9818_1_38 e) → @LE.le Real Real.instLE (ec99905_9818_1_2 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9818_1_38 e) (ec99905_9818_1_2 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_9818_1_38 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9818_1_2 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9818_1_38 e) (ec99905_9818_1_2 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_9818_1_38 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec99905_9818_1_2 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9818_1_38 e) (ec99905_9818_1_2 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9818_1_38 e) → @LE.le Real Real.instLE (ec99905_9818_1_38 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9818_1_38 e) (ec99905_9818_1_2 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9818_1_2 e) → @LE.le Real Real.instLE (ec99905_9818_1_2 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9818_1_38 e) (ec99905_9818_1_2 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9818_1_38 e) (ec99905_9818_1_2 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9818_1_38 e) (ec99905_9818_1_2 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9818_1_38 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9818_1_2 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9818_1_38 e) (ec99905_9818_1_2 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9818_1_38 e) (ec99905_9818_1_2 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9818_1_38 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9818_1_2 e)))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_9818_1_51 e).2.2.2.2

private theorem ec99905_9818_1_115 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9818_1_38 e) (ec99905_9818_1_2 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_9818_1_51 e).1 ((ec99905_9818_1_28 e).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_9818_1_42 e) (ec99905_9818_1_14 e) (ec99905_9818_1_43 e) (ec99905_9818_1_7 e ec_h0))) (ec99905_9818_1_27 e ec_h0)

private theorem ec99905_9818_1_137 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26731083214500) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26731083214500) ec99905_9818_1_49 (ec99905_9818_1_135 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26731083214500) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26731083214500) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26731083214500) ec99905_9818_1_49 (ec99905_9818_1_135 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_9818_1_49 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 26731083214500) ec99905_9818_1_49 (ec99905_9818_1_135 e)

private theorem ec99905_9818_1_138 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26731083214500) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26731083214500) ec99905_9818_1_49 (ec99905_9818_1_135 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26731083214500) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26731083214500) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26731083214500) ec99905_9818_1_49 (ec99905_9818_1_135 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 26731083214500) ec99905_9818_1_49 (ec99905_9818_1_135 e)

private theorem ec99905_9818_1_139 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26731083214500) ec99905_9818_1_49 (ec99905_9818_1_135 e) ec99905_9818_1_49 (ec99905_9818_1_135 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 26731083214500) ec99905_9818_1_49 (ec99905_9818_1_135 e)

private theorem ec99905_9818_1_140 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26731083214500) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26731083214500) ec99905_9818_1_49 (ec99905_9818_1_135 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26731083214500) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26731083214500) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26731083214500) ec99905_9818_1_49 (ec99905_9818_1_135 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9818_1_49 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 26731083214500) ec99905_9818_1_49 (ec99905_9818_1_135 e)

private theorem ec99905_9818_1_142 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9818_1_141 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9818_1_141 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_9818_1_141 e)

private theorem ec99905_9818_1_143 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_9818_1_141 e)

private theorem ec99905_9818_1_144 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9818_1_141 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9818_1_141 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99905_9818_1_141 e)

private theorem ec99905_9818_1_145 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9818_1_141 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9818_1_141 e) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9818_1_141 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec99905_9818_1_141 e)

private theorem ec99905_9818_1_146 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9818_1_141 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9818_1_141 e) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec99905_9818_1_141 e)

private theorem ec99905_9818_1_147 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9818_1_141 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9818_1_141 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_9818_1_141 e)

private theorem ec99905_9818_1_148 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9818_1_141 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9818_1_141 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec99905_9818_1_141 e)

private theorem ec99905_9818_1_149 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9818_1_141 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9818_1_141 e) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec99905_9818_1_141 e)

private theorem ec99905_9818_1_150 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec99905_9818_1_141 e)

private theorem ec99905_9818_1_152 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26731083214500) ec99905_9818_1_49 (ec99905_9818_1_135 e) ec99905_9818_1_46 (ec99905_9818_1_133 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_138 e ec99905_9818_1_46 (ec99905_9818_1_18 e) (ec99905_9818_1_133 e) (ec99905_9818_1_139 e)

private theorem ec99905_9818_1_153 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26731083214500) ec99905_9818_1_49 (ec99905_9818_1_135 e)) (ec99905_9818_1_18 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9818_1_49 ec99905_9818_1_46) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_140 e ec99905_9818_1_46 (ec99905_9818_1_18 e) (ec99905_9818_1_133 e) (ec99905_9818_1_139 e)

private theorem ec99905_9818_1_154 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26731083214500) ec99905_9818_1_49 (ec99905_9818_1_135 e) ec99905_9818_1_39 (ec99905_9818_1_132 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_138 e ec99905_9818_1_39 (ec99905_9818_1_20 e) (ec99905_9818_1_132 e) (ec99905_9818_1_152 e)

private theorem ec99905_9818_1_155 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26731083214500) ec99905_9818_1_49 (ec99905_9818_1_135 e) ec99905_9818_1_35 (ec99905_9818_1_131 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_138 e ec99905_9818_1_35 (ec99905_9818_1_45 e) (ec99905_9818_1_131 e) (ec99905_9818_1_154 e)

private theorem ec99905_9818_1_156 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26731083214500) ec99905_9818_1_49 (ec99905_9818_1_135 e) ec99905_9818_1_31 (ec99905_9818_1_130 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_138 e ec99905_9818_1_31 (ec99905_9818_1_47 e) (ec99905_9818_1_130 e) (ec99905_9818_1_155 e)

private theorem ec99905_9818_1_157 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26731083214500) ec99905_9818_1_49 (ec99905_9818_1_135 e) ec99905_9818_1_29 (ec99905_9818_1_126 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_138 e ec99905_9818_1_29 (ec99905_9818_1_68 e) (ec99905_9818_1_126 e) (ec99905_9818_1_156 e)

private theorem ec99905_9818_1_158 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26731083214500) ec99905_9818_1_49 (ec99905_9818_1_135 e) ec99905_9818_1_26 (ec99905_9818_1_125 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_138 e ec99905_9818_1_26 (ec99905_9818_1_11 e) (ec99905_9818_1_125 e) (ec99905_9818_1_157 e)

private theorem ec99905_9818_1_159 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26731083214500) ec99905_9818_1_49 (ec99905_9818_1_135 e) ec99905_9818_1_25 (ec99905_9818_1_121 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_138 e ec99905_9818_1_25 (ec99905_9818_1_44 e) (ec99905_9818_1_121 e) (ec99905_9818_1_158 e)

private theorem ec99905_9818_1_160 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26731083214500) ec99905_9818_1_49 (ec99905_9818_1_135 e) ec99905_9818_1_23 (ec99905_9818_1_118 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_138 e ec99905_9818_1_23 (ec99905_9818_1_67 e) (ec99905_9818_1_118 e) (ec99905_9818_1_159 e)

private theorem ec99905_9818_1_161 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26731083214500) ec99905_9818_1_49 (ec99905_9818_1_135 e) ec99905_9818_1_21 (ec99905_9818_1_109 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_138 e ec99905_9818_1_21 (ec99905_9818_1_37 e) (ec99905_9818_1_109 e) (ec99905_9818_1_160 e)

private theorem ec99905_9818_1_162 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26731083214500) ec99905_9818_1_49 (ec99905_9818_1_135 e) ec99905_9818_1_15 ec99905_9818_1_93 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_138 e ec99905_9818_1_15 (ec99905_9818_1_48 e) ec99905_9818_1_93 (ec99905_9818_1_161 e)

private theorem ec99905_9818_1_163 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26731083214500) ec99905_9818_1_49 (ec99905_9818_1_135 e) ec99905_9818_1_10 ec99905_9818_1_72 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_138 e ec99905_9818_1_10 ec99905_9818_1_32 ec99905_9818_1_72 (ec99905_9818_1_162 e)

private theorem ec99905_9818_1_164 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26731083214500) ec99905_9818_1_49 (ec99905_9818_1_135 e) ec99905_9818_1_3 ec99905_9818_1_22 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_138 e ec99905_9818_1_3 ec99905_9818_1_36 ec99905_9818_1_22 (ec99905_9818_1_163 e)

private theorem ec99905_9818_1_165 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26731083214500) ec99905_9818_1_49 (ec99905_9818_1_135 e)) ec99905_9818_1_13 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9818_1_49 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_140 e (nat_lit 1) ec99905_9818_1_13 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 26731083214500)) (ec99905_9818_1_164 e)

private theorem ec99905_9818_1_166 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec99905_9818_1_48 e) (ec99905_9818_1_18 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.add ec99905_9818_1_69 ec99905_9818_1_88) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_148 e (ec99905_9818_1_48 e) (ec99905_9818_1_18 e) ec99905_9818_1_69 ec99905_9818_1_88 (ec99905_9818_1_137 e ec99905_9818_1_15 (ec99905_9818_1_48 e) ec99905_9818_1_93 (ec99905_9818_1_161 e)) (ec99905_9818_1_153 e)

private theorem ec99905_9818_1_167 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9818_1_141 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9818_1_47 e) (ec99905_9818_1_11 e)) (Nat.add ec99905_9818_1_82 ec99905_9818_1_77) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_145 e (ec99905_9818_1_47 e) (ec99905_9818_1_11 e) ec99905_9818_1_82 ec99905_9818_1_77 (ec99905_9818_1_140 e ec99905_9818_1_31 (ec99905_9818_1_47 e) (ec99905_9818_1_130 e) (ec99905_9818_1_155 e)) (ec99905_9818_1_140 e ec99905_9818_1_26 (ec99905_9818_1_11 e) (ec99905_9818_1_125 e) (ec99905_9818_1_157 e))

private theorem ec99905_9818_1_168 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9818_1_141 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec99905_9818_1_13) (Nat.mul (nat_lit 1048576) ec99905_9818_1_54) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_147 e ec99905_9818_1_13 ec99905_9818_1_54 (nat_lit 1048576) (ec99905_9818_1_165 e)

private theorem ec99905_9818_1_169 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9818_1_141 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_9818_1_13)) (Nat.mul (nat_lit 100) ec99905_9818_1_53) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_142 e ec99905_9818_1_13 ec99905_9818_1_53 (nat_lit 100) (ec99905_9818_1_137 e (nat_lit 1) ec99905_9818_1_13 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 26731083214500)) (ec99905_9818_1_164 e))

private theorem ec99905_9818_1_170 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.add ec99905_9818_1_69 ec99905_9818_1_88) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9818_1_166 e (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec99905_9818_1_42 e) (ec99905_9818_1_14 e) (ec99905_9818_1_7 e ec_h0) (ec99905_9818_1_43 e))

private theorem ec99905_9818_1_171 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_9818_1_13 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.add (nat_lit 0) ec99905_9818_1_54) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_144 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_9818_1_13 (nat_lit 0) ec99905_9818_1_54 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec99905_9818_1_141 e)) (ec99905_9818_1_165 e)

private theorem ec99905_9818_1_172 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.add (nat_lit 0) ec99905_9818_1_54) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_171 e OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

private theorem ec99905_9818_1_173 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9818_1_141 e) ec99905_9818_1_32 ec99905_9818_1_62 → @Eq Real ec99905_9818_1_32 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_9818_1_13) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.add ec99905_9818_1_59 ec99905_9818_1_62) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_149 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_9818_1_13) ec99905_9818_1_32 ec99905_9818_1_59 ec99905_9818_1_62 (ec99905_9818_1_169 e)

private theorem ec99905_9818_1_174 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.mul (Nat.succ (nat_lit 989)) ec99905_9818_1_105) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9818_1_150 e ec99905_9818_1_105 Bool.false (nat_lit 989) (ec99905_9818_1_170 e ec_h0)

private theorem ec99905_9818_1_175 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.mul (Nat.succ (nat_lit 6487025909759)) ec99905_9818_1_58) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_150 e ec99905_9818_1_58 Bool.true (nat_lit 6487025909759) (ec99905_9818_1_172 e)

private theorem ec99905_9818_1_176 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) ec99905_9818_1_116 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.add ec99905_9818_1_107 ec99905_9818_1_116) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9818_1_143 e ec99905_9818_1_107 ec99905_9818_1_116 Bool.false Bool.true (ec99905_9818_1_174 e ec_h0)

private theorem ec99905_9818_1_177 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) ec99905_9818_1_97 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.add ec99905_9818_1_65 ec99905_9818_1_97) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_143 e ec99905_9818_1_65 ec99905_9818_1_97 Bool.true Bool.false (ec99905_9818_1_175 e)

private theorem ec99905_9818_1_178 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE ec99905_9818_1_36 (ec99905_9818_1_20 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.add ec99905_9818_1_60 ec99905_9818_1_87) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_148 e ec99905_9818_1_36 (ec99905_9818_1_20 e) ec99905_9818_1_60 ec99905_9818_1_87 (ec99905_9818_1_137 e ec99905_9818_1_3 ec99905_9818_1_36 ec99905_9818_1_22 (ec99905_9818_1_163 e)) (ec99905_9818_1_140 e ec99905_9818_1_39 (ec99905_9818_1_20 e) (ec99905_9818_1_132 e) (ec99905_9818_1_152 e))

private theorem ec99905_9818_1_179 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.add ec99905_9818_1_60 ec99905_9818_1_87) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9818_1_178 e (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec99905_9818_1_33 (ec99905_9818_1_12 e) (ec99905_9818_1_4 e ec_h0).1 ec99905_9818_1_34.1)

private theorem ec99905_9818_1_180 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (ec99905_9818_1_67 e) (ec99905_9818_1_68 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.add ec99905_9818_1_74 ec99905_9818_1_80) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_144 e (ec99905_9818_1_67 e) (ec99905_9818_1_68 e) ec99905_9818_1_74 ec99905_9818_1_80 (ec99905_9818_1_137 e ec99905_9818_1_23 (ec99905_9818_1_67 e) (ec99905_9818_1_118 e) (ec99905_9818_1_159 e)) (ec99905_9818_1_140 e ec99905_9818_1_29 (ec99905_9818_1_68 e) (ec99905_9818_1_126 e) (ec99905_9818_1_156 e))

private theorem ec99905_9818_1_181 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9818_1_141 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9818_1_44 e) (ec99905_9818_1_11 e))) (Nat.add ec99905_9818_1_76 ec99905_9818_1_78) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec99905_9818_1_141 e) (ec99905_9818_1_44 e) (ec99905_9818_1_11 e) ec99905_9818_1_76 ec99905_9818_1_78 (ec99905_9818_1_137 e ec99905_9818_1_25 (ec99905_9818_1_44 e) (ec99905_9818_1_121 e) (ec99905_9818_1_158 e)) (ec99905_9818_1_137 e ec99905_9818_1_26 (ec99905_9818_1_11 e) (ec99905_9818_1_125 e) (ec99905_9818_1_157 e))

private theorem ec99905_9818_1_182 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.mul (Nat.succ (nat_lit 64880639999)) ec99905_9818_1_101) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9818_1_150 e ec99905_9818_1_101 Bool.false (nat_lit 64880639999) (ec99905_9818_1_179 e ec_h0)

private theorem ec99905_9818_1_183 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9818_1_141 e) (ec99905_9818_1_67 e) ec99905_9818_1_73 → @Eq Real (ec99905_9818_1_67 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9818_1_44 e) (ec99905_9818_1_11 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.add ec99905_9818_1_102 ec99905_9818_1_73) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_149 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9818_1_44 e) (ec99905_9818_1_11 e)) (ec99905_9818_1_67 e) ec99905_9818_1_102 ec99905_9818_1_73 (ec99905_9818_1_181 e)

private theorem ec99905_9818_1_184 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_9818_1_68 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9818_1_47 e) (ec99905_9818_1_11 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.add ec99905_9818_1_79 ec99905_9818_1_106) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_146 e (ec99905_9818_1_68 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9818_1_47 e) (ec99905_9818_1_11 e)) ec99905_9818_1_79 ec99905_9818_1_106 (ec99905_9818_1_137 e ec99905_9818_1_29 (ec99905_9818_1_68 e) (ec99905_9818_1_126 e) (ec99905_9818_1_156 e)) (ec99905_9818_1_167 e)

private theorem ec99905_9818_1_185 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_9818_1_48 e) (ec99905_9818_1_37 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.add ec99905_9818_1_71 ec99905_9818_1_66) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_149 e (ec99905_9818_1_37 e) (ec99905_9818_1_48 e) ec99905_9818_1_71 ec99905_9818_1_66 (ec99905_9818_1_137 e ec99905_9818_1_21 (ec99905_9818_1_37 e) (ec99905_9818_1_109 e) (ec99905_9818_1_160 e)) (ec99905_9818_1_140 e ec99905_9818_1_15 (ec99905_9818_1_48 e) ec99905_9818_1_93 (ec99905_9818_1_161 e))

private theorem ec99905_9818_1_186 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.add ec99905_9818_1_71 ec99905_9818_1_66) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_185 e (ec99905_9818_1_41 e).2

private theorem ec99905_9818_1_187 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.mul (Nat.succ (nat_lit 989)) ec99905_9818_1_99) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_150 e ec99905_9818_1_99 Bool.false (nat_lit 989) (ec99905_9818_1_186 e)

private theorem ec99905_9818_1_188 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) ec99905_9818_1_120 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.add ec99905_9818_1_100 ec99905_9818_1_120) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_143 e ec99905_9818_1_100 ec99905_9818_1_120 Bool.false Bool.false (ec99905_9818_1_187 e)

private theorem ec99905_9818_1_189 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9818_1_141 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9818_1_37 e) ec99905_9818_1_19) (Nat.add ec99905_9818_1_70 ec99905_9818_1_56) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_145 e (ec99905_9818_1_37 e) ec99905_9818_1_19 ec99905_9818_1_70 ec99905_9818_1_56 (ec99905_9818_1_140 e ec99905_9818_1_21 (ec99905_9818_1_37 e) (ec99905_9818_1_109 e) (ec99905_9818_1_160 e)) (ec99905_9818_1_168 e)

private theorem ec99905_9818_1_190 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec99905_9818_1_36 ec99905_9818_1_32 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.add ec99905_9818_1_63 ec99905_9818_1_57) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_149 e ec99905_9818_1_32 ec99905_9818_1_36 ec99905_9818_1_63 ec99905_9818_1_57 (ec99905_9818_1_137 e ec99905_9818_1_10 ec99905_9818_1_32 ec99905_9818_1_72 (ec99905_9818_1_162 e)) (ec99905_9818_1_140 e ec99905_9818_1_3 ec99905_9818_1_36 ec99905_9818_1_22 (ec99905_9818_1_163 e))

private theorem ec99905_9818_1_191 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.add ec99905_9818_1_63 ec99905_9818_1_57) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_190 e ec99905_9818_1_34.2

private theorem ec99905_9818_1_192 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.mul (Nat.succ (nat_lit 64880639999)) ec99905_9818_1_95) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_150 e ec99905_9818_1_95 Bool.false (nat_lit 64880639999) (ec99905_9818_1_191 e)

private theorem ec99905_9818_1_193 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec99905_9818_1_32 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_9818_1_13) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.add ec99905_9818_1_59 ec99905_9818_1_62) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_173 e (ec99905_9818_1_140 e ec99905_9818_1_10 ec99905_9818_1_32 ec99905_9818_1_72 (ec99905_9818_1_162 e))

private theorem ec99905_9818_1_194 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.add ec99905_9818_1_59 ec99905_9818_1_62) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_193 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec99905_9818_1_32 ec99905_9818_1_13 Bool.false (nat_lit 100) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 100)))

private theorem ec99905_9818_1_195 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_9818_1_67 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9818_1_44 e) (ec99905_9818_1_11 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.add ec99905_9818_1_102 ec99905_9818_1_73) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_183 e (ec99905_9818_1_140 e ec99905_9818_1_23 (ec99905_9818_1_67 e) (ec99905_9818_1_118 e) (ec99905_9818_1_159 e))

private theorem ec99905_9818_1_196 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.mul (Nat.succ (nat_lit 64880639999)) ec99905_9818_1_94) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_150 e ec99905_9818_1_94 Bool.false (nat_lit 64880639999) (ec99905_9818_1_194 e)

private theorem ec99905_9818_1_197 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.add ec99905_9818_1_111 ec99905_9818_1_104) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9818_1_143 e ec99905_9818_1_111 ec99905_9818_1_104 Bool.false Bool.false (ec99905_9818_1_146 e (ec99905_9818_1_47 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec99905_9818_1_18 e)) ec99905_9818_1_81 ec99905_9818_1_92 (ec99905_9818_1_137 e ec99905_9818_1_31 (ec99905_9818_1_47 e) (ec99905_9818_1_130 e) (ec99905_9818_1_155 e)) (ec99905_9818_1_147 e (ec99905_9818_1_18 e) ec99905_9818_1_88 (nat_lit 10) (ec99905_9818_1_153 e)) (ec99905_9818_1_17 e ec99905_9818_1_8 ((by decide +kernel))).2.2.1) (ec99905_9818_1_182 e ec_h0)

private theorem ec99905_9818_1_198 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.add ec99905_9818_1_102 ec99905_9818_1_73) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9818_1_195 e ((ec99905_9818_1_55 e).2.2.2.2.2.2.1 (ec99905_9818_1_115 e ec_h0))

private theorem ec99905_9818_1_199 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) ec99905_9818_1_113 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.add ec99905_9818_1_96 ec99905_9818_1_113) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_143 e ec99905_9818_1_96 ec99905_9818_1_113 Bool.false Bool.false (ec99905_9818_1_196 e)

private theorem ec99905_9818_1_200 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) ec99905_9818_1_119 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.add ec99905_9818_1_117 ec99905_9818_1_119) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9818_1_143 e ec99905_9818_1_117 ec99905_9818_1_119 Bool.false Bool.false (ec99905_9818_1_198 e ec_h0)

private theorem ec99905_9818_1_201 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec99905_9818_1_45 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9818_1_37 e) ec99905_9818_1_19) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.add ec99905_9818_1_86 ec99905_9818_1_98) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_144 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec99905_9818_1_45 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9818_1_37 e) ec99905_9818_1_19) ec99905_9818_1_86 ec99905_9818_1_98 (ec99905_9818_1_142 e (ec99905_9818_1_45 e) ec99905_9818_1_83 (nat_lit 65536) (ec99905_9818_1_137 e ec99905_9818_1_35 (ec99905_9818_1_45 e) (ec99905_9818_1_131 e) (ec99905_9818_1_154 e))) (ec99905_9818_1_189 e)

private theorem ec99905_9818_1_202 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.add ec99905_9818_1_86 ec99905_9818_1_98) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_201 e ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec99905_9818_1_37 e)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec99905_9818_1_12 e) ec99905_9818_1_9 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 500))).1)

private theorem ec99905_9818_1_203 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.mul (Nat.succ (nat_lit 989)) ec99905_9818_1_114) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_150 e ec99905_9818_1_114 Bool.true (nat_lit 989) (ec99905_9818_1_202 e)

private theorem ec99905_9818_1_204 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.add ec99905_9818_1_96 ec99905_9818_1_113) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_199 e (ec99905_9818_1_150 e ec99905_9818_1_112 Bool.false (nat_lit 64880639) (ec99905_9818_1_149 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec99905_9818_1_20 e)) (ec99905_9818_1_45 e) ec99905_9818_1_89 ec99905_9818_1_84 (ec99905_9818_1_142 e (ec99905_9818_1_20 e) ec99905_9818_1_85 (nat_lit 1000) (ec99905_9818_1_137 e ec99905_9818_1_39 (ec99905_9818_1_20 e) (ec99905_9818_1_132 e) (ec99905_9818_1_152 e))) (ec99905_9818_1_140 e ec99905_9818_1_35 (ec99905_9818_1_45 e) (ec99905_9818_1_131 e) (ec99905_9818_1_154 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec99905_9818_1_12 e) ec99905_9818_1_9 ((by decide +kernel))).2.2.1))

private theorem ec99905_9818_1_205 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.add ec99905_9818_1_108 ec99905_9818_1_123) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9818_1_143 e ec99905_9818_1_108 ec99905_9818_1_123 Bool.false Bool.false (ec99905_9818_1_149 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec99905_9818_1_18 e)) (ec99905_9818_1_44 e) ec99905_9818_1_91 ec99905_9818_1_75 (ec99905_9818_1_142 e (ec99905_9818_1_18 e) ec99905_9818_1_90 (nat_lit 1000) (ec99905_9818_1_137 e ec99905_9818_1_46 (ec99905_9818_1_18 e) (ec99905_9818_1_133 e) (ec99905_9818_1_139 e))) (ec99905_9818_1_140 e ec99905_9818_1_25 (ec99905_9818_1_44 e) (ec99905_9818_1_121 e) (ec99905_9818_1_158 e)) (ec99905_9818_1_28 e).2.1) (ec99905_9818_1_197 e ec_h0)

private theorem ec99905_9818_1_206 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.add ec99905_9818_1_65 ec99905_9818_1_97) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_177 e (ec99905_9818_1_192 e)

private theorem ec99905_9818_1_207 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) ec99905_9818_1_136 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.add ec99905_9818_1_129 ec99905_9818_1_136) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9818_1_143 e ec99905_9818_1_129 ec99905_9818_1_136 Bool.false Bool.true (ec99905_9818_1_205 e ec_h0)

private theorem ec99905_9818_1_208 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.add ec99905_9818_1_107 ec99905_9818_1_116) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9818_1_176 e ec_h0 (ec99905_9818_1_203 e)

private theorem ec99905_9818_1_209 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) ec99905_9818_1_128 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.add ec99905_9818_1_124 ec99905_9818_1_128) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9818_1_143 e ec99905_9818_1_124 ec99905_9818_1_128 Bool.true Bool.false (ec99905_9818_1_208 e ec_h0)

private theorem ec99905_9818_1_210 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.add ec99905_9818_1_100 ec99905_9818_1_120) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_188 e (ec99905_9818_1_204 e)

private theorem ec99905_9818_1_211 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), Not (@LE.le Real Real.instLE (ec99905_9818_1_64 e) (ec99905_9818_1_61 e)) → @LT.lt Real Real.instLT (ec99905_9818_1_61 e) (ec99905_9818_1_64 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (h : Not (@LE.le Real Real.instLE (ec99905_9818_1_64 e) (ec99905_9818_1_61 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec99905_9818_1_64 e) (ec99905_9818_1_61 e) h

private theorem ec99905_9818_1_212 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → Not (@LE.le Real Real.instLE (ec99905_9818_1_64 e) (ec99905_9818_1_61 e)) → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (h : Not (@LE.le Real Real.instLE (ec99905_9818_1_64 e) (ec99905_9818_1_61 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 26731083214500) ec99905_9818_1_49 (ec99905_9818_1_135 e) (Nat.add ec99905_9818_1_134 ec99905_9818_1_151) (ec99905_9818_1_143 e ec99905_9818_1_134 ec99905_9818_1_151 Bool.true Bool.true (ec99905_9818_1_143 e ec99905_9818_1_122 ec99905_9818_1_127 Bool.true Bool.false (ec99905_9818_1_143 e ec99905_9818_1_103 ec99905_9818_1_110 Bool.true Bool.true (ec99905_9818_1_180 e (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec99905_9818_1_61 e) (ec99905_9818_1_64 e) (ec99905_9818_1_211 e h) (ec99905_9818_1_115 e ec_h0))) (ec99905_9818_1_206 e)) (ec99905_9818_1_210 e)) (ec99905_9818_1_207 e ec_h0 (ec99905_9818_1_209 e ec_h0 (ec99905_9818_1_200 e ec_h0 (ec99905_9818_1_184 e ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec99905_9818_1_40 e) (ec99905_9818_1_2 e)).2.2.2.2.2.2.2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_9818_1_61 e) (ec99905_9818_1_64 e) ((ec99905_9818_1_55 e).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec99905_9818_1_14 e) ec99905_9818_1_9 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 500))).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_9818_1_2 e) (ec99905_9818_1_27 e ec_h0))) (ec99905_9818_1_211 e h)))))))) ((by decide +kernel))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma quota_le_goodPrec : e.quota ≤ e.goodPrec := by
  exact (by rename_i ec_h0; exact (@Classical.byContradiction (@LE.le Real Real.instLE (ec99905_9818_1_64 e) (ec99905_9818_1_61 e)) (ec99905_9818_1_212 e ec_h0)))

/-! ## Terminal compilation -/

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Mobile_Steps
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The three local collapse steps

We start with a machine for a unit specialization of the source. The
de Rham vectors are also assumed reasonably small. There is a trail
(with controlled rank and precision costs) to a down gate:

* Bridge: exact gauge change, then perturb.
* Terminal: remark exactly, localize, invoke the terminal criterion.
* Archimedean: remark exactly, localize, nudge via clock gauge, undo
  the localization, and perturb samples.

No boundedness of any intermediate machine is needed.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix
open PolyAction MatrixApprox Compiler
open Real (exp log)
open Arith

variable {e : Layout} {w w' : e.WorldData} {z z' : e.SampleData}
  {G : Strategy e.setup} {t r : ℝ} {K : Type} [NormedField K] [CharZero K]

variable [Big e]

lemma charge_floor (hw : w.Valid) : e.quota ≤ w.H := e.quota_le_goodPrec.trans hw.H_ge

private theorem ec48820_1754_1_0 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Mobile.Layout.quota e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ @OAI.NumberTheory.Transcendence.Mobile.Layout.quota_pos e ec_h0

private theorem ec48820_1754_1_10 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @OAI.NumberTheory.Transcendence.Mobile.World.Valid (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.decB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e) (OAI.NumberTheory.Transcendence.Mobile.Layout.J e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finJ e) w → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Mobile.Layout.quota e) (@OAI.NumberTheory.Transcendence.Mobile.World.H (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.decB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e) (OAI.NumberTheory.Transcendence.Mobile.Layout.J e) w) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (hw : @OAI.NumberTheory.Transcendence.Mobile.World.Valid (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.decB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e) (OAI.NumberTheory.Transcendence.Mobile.Layout.J e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finJ e) w) ↦ @OAI.NumberTheory.Transcendence.Mobile.Layout.charge_floor e w ec_h0 hw

private theorem ec48820_1754_1_29 :
    And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp ec48820_1754_1_27)) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp ec48820_1754_1_27)) ec48820_1754_1_27) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false ec48820_1754_1_27

private theorem ec48820_1754_1_36 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec48820_1754_1_35 e))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec48820_1754_1_35 e))) (ec48820_1754_1_35 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec48820_1754_1_35 e)

private theorem ec48820_1754_1_58 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48820_1754_1_37 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48820_1754_1_22 e w) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_1754_1_37 e) (ec48820_1754_1_22 e w))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48820_1754_1_37 e) → @LT.lt Real Real.instLT (ec48820_1754_1_22 e w) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_1754_1_37 e) (ec48820_1754_1_22 e w)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec48820_1754_1_37 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48820_1754_1_22 e w) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_1754_1_37 e) (ec48820_1754_1_22 e w)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec48820_1754_1_37 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec48820_1754_1_22 e w) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_1754_1_37 e) (ec48820_1754_1_22 e w))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48820_1754_1_37 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48820_1754_1_22 e w) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_1754_1_37 e) (ec48820_1754_1_22 e w))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48820_1754_1_37 e) → @LE.le Real Real.instLE (ec48820_1754_1_22 e w) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_1754_1_37 e) (ec48820_1754_1_22 e w)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec48820_1754_1_37 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48820_1754_1_22 e w) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_1754_1_37 e) (ec48820_1754_1_22 e w)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec48820_1754_1_37 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec48820_1754_1_22 e w) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_1754_1_37 e) (ec48820_1754_1_22 e w))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48820_1754_1_37 e) → @LE.le Real Real.instLE (ec48820_1754_1_37 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_1754_1_37 e) (ec48820_1754_1_22 e w)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48820_1754_1_22 e w) → @LE.le Real Real.instLE (ec48820_1754_1_22 e w) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_1754_1_37 e) (ec48820_1754_1_22 e w)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_1754_1_37 e) (ec48820_1754_1_22 e w)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_1754_1_37 e) (ec48820_1754_1_22 e w))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec48820_1754_1_37 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec48820_1754_1_22 e w)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_1754_1_37 e) (ec48820_1754_1_22 e w)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_1754_1_37 e) (ec48820_1754_1_22 e w))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec48820_1754_1_37 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec48820_1754_1_22 e w)))))))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec48820_1754_1_37 e) (ec48820_1754_1_22 e w)

private theorem ec48820_1754_1_104 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @OAI.NumberTheory.Transcendence.Mobile.World.Valid (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.decB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e) (OAI.NumberTheory.Transcendence.Mobile.Layout.J e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finJ e) w → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_1754_1_37 e) (ec48820_1754_1_22 e w)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (hw : @OAI.NumberTheory.Transcendence.Mobile.World.Valid (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.decB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e) (OAI.NumberTheory.Transcendence.Mobile.Layout.J e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finJ e) w) ↦ (ec48820_1754_1_58 e w).1 (ec48820_1754_1_36 e).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Mobile.Layout.quota e) (ec48820_1754_1_22 e w) (ec48820_1754_1_0 e ec_h0) (ec48820_1754_1_10 e w ec_h0 hw))

private theorem ec48820_1754_1_158 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3459462894000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3459462894000) ec48820_1754_1_46 (ec48820_1754_1_156 e w) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3459462894000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3459462894000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3459462894000) ec48820_1754_1_46 (ec48820_1754_1_156 e w)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48820_1754_1_46 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 3459462894000) ec48820_1754_1_46 (ec48820_1754_1_156 e w)

private theorem ec48820_1754_1_159 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3459462894000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3459462894000) ec48820_1754_1_46 (ec48820_1754_1_156 e w) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3459462894000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3459462894000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3459462894000) ec48820_1754_1_46 (ec48820_1754_1_156 e w)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48820_1754_1_46 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 3459462894000) ec48820_1754_1_46 (ec48820_1754_1_156 e w)

private theorem ec48820_1754_1_160 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3459462894000) ec48820_1754_1_46 (ec48820_1754_1_156 e w) ec48820_1754_1_46 (ec48820_1754_1_156 e w) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 3459462894000) ec48820_1754_1_46 (ec48820_1754_1_156 e w)

private theorem ec48820_1754_1_162 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3459462894000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3459462894000) ec48820_1754_1_46 (ec48820_1754_1_156 e w) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3459462894000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3459462894000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3459462894000) ec48820_1754_1_46 (ec48820_1754_1_156 e w) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 3459462894000) ec48820_1754_1_46 (ec48820_1754_1_156 e w)

private theorem ec48820_1754_1_163 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec48820_1754_1_161 e w)

private theorem ec48820_1754_1_164 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_1754_1_161 e w) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_1754_1_161 e w) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec48820_1754_1_161 e w)

private theorem ec48820_1754_1_165 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_1754_1_161 e w) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_1754_1_161 e w) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec48820_1754_1_161 e w)

private theorem ec48820_1754_1_166 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_1754_1_161 e w) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_1754_1_161 e w) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec48820_1754_1_161 e w)

private theorem ec48820_1754_1_167 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_1754_1_161 e w) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_1754_1_161 e w) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec48820_1754_1_161 e w)

private theorem ec48820_1754_1_168 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_1754_1_161 e w) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_1754_1_161 e w) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec48820_1754_1_161 e w)

private theorem ec48820_1754_1_169 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec48820_1754_1_161 e w)

private theorem ec48820_1754_1_170 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_1754_1_161 e w) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_1754_1_161 e w) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec48820_1754_1_161 e w)

private theorem ec48820_1754_1_171 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_1754_1_161 e w) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_1754_1_161 e w) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_1754_1_161 e w) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec48820_1754_1_161 e w)

private theorem ec48820_1754_1_172 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_1754_1_161 e w) ec48820_1754_1_12 ec48820_1754_1_49 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_1754_1_161 e w) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec48820_1754_1_12) (Nat.mul n ec48820_1754_1_49) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_170 e w ec48820_1754_1_12 ec48820_1754_1_49

private theorem ec48820_1754_1_175 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3459462894000) ec48820_1754_1_46 (ec48820_1754_1_156 e w) ec48820_1754_1_45 (ec48820_1754_1_155 e w) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_162 e w ec48820_1754_1_45 ec48820_1754_1_8 (ec48820_1754_1_155 e w) (ec48820_1754_1_160 e w)

private theorem ec48820_1754_1_176 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3459462894000) ec48820_1754_1_46 (ec48820_1754_1_156 e w) ec48820_1754_1_43 (ec48820_1754_1_153 e w) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_162 e w ec48820_1754_1_43 ec48820_1754_1_7 (ec48820_1754_1_153 e w) (ec48820_1754_1_175 e w)

private theorem ec48820_1754_1_177 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3459462894000) ec48820_1754_1_46 (ec48820_1754_1_156 e w) ec48820_1754_1_41 (ec48820_1754_1_152 e w) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_162 e w ec48820_1754_1_41 ec48820_1754_1_6 (ec48820_1754_1_152 e w) (ec48820_1754_1_176 e w)

private theorem ec48820_1754_1_178 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3459462894000) ec48820_1754_1_46 (ec48820_1754_1_156 e w) ec48820_1754_1_39 (ec48820_1754_1_150 e w) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_162 e w ec48820_1754_1_39 ec48820_1754_1_4 (ec48820_1754_1_150 e w) (ec48820_1754_1_177 e w)

private theorem ec48820_1754_1_179 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3459462894000) ec48820_1754_1_46 (ec48820_1754_1_156 e w) ec48820_1754_1_34 (ec48820_1754_1_149 e w) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_162 e w ec48820_1754_1_34 (ec48820_1754_1_44 e) (ec48820_1754_1_149 e w) (ec48820_1754_1_178 e w)

private theorem ec48820_1754_1_180 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3459462894000) ec48820_1754_1_46 (ec48820_1754_1_156 e w) ec48820_1754_1_32 (ec48820_1754_1_148 e w) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_162 e w ec48820_1754_1_32 (ec48820_1754_1_5 e) (ec48820_1754_1_148 e w) (ec48820_1754_1_179 e w)

private theorem ec48820_1754_1_181 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3459462894000) ec48820_1754_1_46 (ec48820_1754_1_156 e w) ec48820_1754_1_28 (ec48820_1754_1_145 e w) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_162 e w ec48820_1754_1_28 (ec48820_1754_1_18 e) (ec48820_1754_1_145 e w) (ec48820_1754_1_180 e w)

private theorem ec48820_1754_1_182 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3459462894000) ec48820_1754_1_46 (ec48820_1754_1_156 e w) ec48820_1754_1_26 (ec48820_1754_1_143 e w) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_162 e w ec48820_1754_1_26 (ec48820_1754_1_38 e) (ec48820_1754_1_143 e w) (ec48820_1754_1_181 e w)

private theorem ec48820_1754_1_183 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3459462894000) ec48820_1754_1_46 (ec48820_1754_1_156 e w) ec48820_1754_1_25 (ec48820_1754_1_140 e w) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_162 e w ec48820_1754_1_25 (ec48820_1754_1_35 e) (ec48820_1754_1_140 e w) (ec48820_1754_1_182 e w)

private theorem ec48820_1754_1_184 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_1754_1_161 e w) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48820_1754_1_35 e) ec48820_1754_1_17) ec48820_1754_1_105 → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec48820_1754_1_38 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48820_1754_1_35 e) ec48820_1754_1_17) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add ec48820_1754_1_78 ec48820_1754_1_105) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_166 e w (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec48820_1754_1_38 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48820_1754_1_35 e) ec48820_1754_1_17) ec48820_1754_1_78 ec48820_1754_1_105 (ec48820_1754_1_167 e w (ec48820_1754_1_38 e) ec48820_1754_1_76 (nat_lit 65536) (ec48820_1754_1_158 e w ec48820_1754_1_26 (ec48820_1754_1_38 e) (ec48820_1754_1_143 e w) (ec48820_1754_1_181 e w)))

private theorem ec48820_1754_1_185 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_1754_1_161 e w) ec48820_1754_1_17 ec48820_1754_1_56 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_1754_1_161 e w) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48820_1754_1_35 e) ec48820_1754_1_17) (Nat.add ec48820_1754_1_75 ec48820_1754_1_56) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_171 e w (ec48820_1754_1_35 e) ec48820_1754_1_17 ec48820_1754_1_75 ec48820_1754_1_56 (ec48820_1754_1_159 e w ec48820_1754_1_25 (ec48820_1754_1_35 e) (ec48820_1754_1_140 e w) (ec48820_1754_1_182 e w))

private theorem ec48820_1754_1_186 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_1754_1_161 e w) (ec48820_1754_1_40 e) ec48820_1754_1_71 → @Eq Real (ec48820_1754_1_40 e) (ec48820_1754_1_35 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add ec48820_1754_1_74 ec48820_1754_1_71) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_168 e w (ec48820_1754_1_35 e) (ec48820_1754_1_40 e) ec48820_1754_1_74 ec48820_1754_1_71 (ec48820_1754_1_158 e w ec48820_1754_1_25 (ec48820_1754_1_35 e) (ec48820_1754_1_140 e w) (ec48820_1754_1_182 e w))

private theorem ec48820_1754_1_187 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3459462894000) ec48820_1754_1_46 (ec48820_1754_1_156 e w)) (ec48820_1754_1_24 e w) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48820_1754_1_46 ec48820_1754_1_23) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_159 e w ec48820_1754_1_23 (ec48820_1754_1_24 e w) (ec48820_1754_1_137 e w) (ec48820_1754_1_183 e w)

private theorem ec48820_1754_1_188 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3459462894000) ec48820_1754_1_46 (ec48820_1754_1_156 e w) ec48820_1754_1_23 (ec48820_1754_1_137 e w) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_162 e w ec48820_1754_1_23 (ec48820_1754_1_24 e w) (ec48820_1754_1_137 e w) (ec48820_1754_1_183 e w)

private theorem ec48820_1754_1_189 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3459462894000) ec48820_1754_1_46 (ec48820_1754_1_156 e w)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec48820_1754_1_24 e w)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48820_1754_1_46 ec48820_1754_1_23) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_158 e w ec48820_1754_1_23 (ec48820_1754_1_24 e w) (ec48820_1754_1_137 e w) (ec48820_1754_1_183 e w)

private theorem ec48820_1754_1_190 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3459462894000) ec48820_1754_1_46 (ec48820_1754_1_156 e w) ec48820_1754_1_20 (ec48820_1754_1_130 e w) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_162 e w ec48820_1754_1_20 (ec48820_1754_1_40 e) (ec48820_1754_1_130 e w) (ec48820_1754_1_188 e w)

private theorem ec48820_1754_1_191 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3459462894000) ec48820_1754_1_46 (ec48820_1754_1_156 e w)) (ec48820_1754_1_40 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48820_1754_1_46 ec48820_1754_1_20) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_159 e w ec48820_1754_1_20 (ec48820_1754_1_40 e) (ec48820_1754_1_130 e w) (ec48820_1754_1_188 e w)

private theorem ec48820_1754_1_192 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3459462894000) ec48820_1754_1_46 (ec48820_1754_1_156 e w)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec48820_1754_1_40 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48820_1754_1_46 ec48820_1754_1_20) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_158 e w ec48820_1754_1_20 (ec48820_1754_1_40 e) (ec48820_1754_1_130 e w) (ec48820_1754_1_188 e w)

private theorem ec48820_1754_1_193 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_1754_1_161 e w) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec48820_1754_1_24 e w)) ec48820_1754_1_73 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_1754_1_161 e w) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48820_1754_1_40 e) (ec48820_1754_1_24 e w))) (Nat.add ec48820_1754_1_69 ec48820_1754_1_73) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec48820_1754_1_161 e w) (ec48820_1754_1_40 e) (ec48820_1754_1_24 e w) ec48820_1754_1_69 ec48820_1754_1_73 (ec48820_1754_1_192 e w)

private theorem ec48820_1754_1_194 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3459462894000) ec48820_1754_1_46 (ec48820_1754_1_156 e w) ec48820_1754_1_19 ec48820_1754_1_108 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_162 e w ec48820_1754_1_19 (ec48820_1754_1_70 e w) ec48820_1754_1_108 (ec48820_1754_1_190 e w)

private theorem ec48820_1754_1_195 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3459462894000) ec48820_1754_1_46 (ec48820_1754_1_156 e w)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec48820_1754_1_70 e w)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48820_1754_1_46 ec48820_1754_1_19) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_158 e w ec48820_1754_1_19 (ec48820_1754_1_70 e w) ec48820_1754_1_108 (ec48820_1754_1_190 e w)

private theorem ec48820_1754_1_196 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3459462894000) ec48820_1754_1_46 (ec48820_1754_1_156 e w)) (ec48820_1754_1_70 e w) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48820_1754_1_46 ec48820_1754_1_19) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_159 e w ec48820_1754_1_19 (ec48820_1754_1_70 e w) ec48820_1754_1_108 (ec48820_1754_1_190 e w)

private theorem ec48820_1754_1_197 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_1754_1_161 e w) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48820_1754_1_5 e) ec48820_1754_1_4) (Nat.add ec48820_1754_1_81 ec48820_1754_1_87) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_171 e w (ec48820_1754_1_5 e) ec48820_1754_1_4 ec48820_1754_1_81 ec48820_1754_1_87 (ec48820_1754_1_159 e w ec48820_1754_1_32 (ec48820_1754_1_5 e) (ec48820_1754_1_148 e w) (ec48820_1754_1_179 e w)) (ec48820_1754_1_159 e w ec48820_1754_1_39 ec48820_1754_1_4 (ec48820_1754_1_150 e w) (ec48820_1754_1_177 e w))

private theorem ec48820_1754_1_198 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3459462894000) ec48820_1754_1_46 (ec48820_1754_1_156 e w)) ec48820_1754_1_27 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48820_1754_1_46 ec48820_1754_1_16) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_159 e w ec48820_1754_1_16 ec48820_1754_1_27 ec48820_1754_1_95 (ec48820_1754_1_194 e w)

private theorem ec48820_1754_1_199 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3459462894000) ec48820_1754_1_46 (ec48820_1754_1_156 e w)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec48820_1754_1_27) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48820_1754_1_46 ec48820_1754_1_16) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_158 e w ec48820_1754_1_16 ec48820_1754_1_27 ec48820_1754_1_95 (ec48820_1754_1_194 e w)

private theorem ec48820_1754_1_200 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3459462894000) ec48820_1754_1_46 (ec48820_1754_1_156 e w) ec48820_1754_1_16 ec48820_1754_1_95 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_162 e w ec48820_1754_1_16 ec48820_1754_1_27 ec48820_1754_1_95 (ec48820_1754_1_194 e w)

private theorem ec48820_1754_1_201 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_1754_1_161 e w) (ec48820_1754_1_44 e) ec48820_1754_1_85 → @LT.lt Real Real.instLT (ec48820_1754_1_70 e w) (ec48820_1754_1_44 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add ec48820_1754_1_67 ec48820_1754_1_85) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_166 e w (ec48820_1754_1_70 e w) (ec48820_1754_1_44 e) ec48820_1754_1_67 ec48820_1754_1_85 (ec48820_1754_1_195 e w)

private theorem ec48820_1754_1_202 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3459462894000) ec48820_1754_1_46 (ec48820_1754_1_156 e w) ec48820_1754_1_11 ec48820_1754_1_53 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_162 e w ec48820_1754_1_11 ec48820_1754_1_33 ec48820_1754_1_53 (ec48820_1754_1_200 e w)

private theorem ec48820_1754_1_203 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3459462894000) ec48820_1754_1_46 (ec48820_1754_1_156 e w)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec48820_1754_1_33) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48820_1754_1_46 ec48820_1754_1_11) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_158 e w ec48820_1754_1_11 ec48820_1754_1_33 ec48820_1754_1_53 (ec48820_1754_1_200 e w)

private theorem ec48820_1754_1_204 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3459462894000) ec48820_1754_1_46 (ec48820_1754_1_156 e w)) ec48820_1754_1_33 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48820_1754_1_46 ec48820_1754_1_11) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_159 e w ec48820_1754_1_11 ec48820_1754_1_33 ec48820_1754_1_53 (ec48820_1754_1_200 e w)

private theorem ec48820_1754_1_205 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_1754_1_161 e w) ec48820_1754_1_33 ec48820_1754_1_62 → @Eq Real ec48820_1754_1_33 ec48820_1754_1_27 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add ec48820_1754_1_64 ec48820_1754_1_62) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_168 e w ec48820_1754_1_27 ec48820_1754_1_33 ec48820_1754_1_64 ec48820_1754_1_62 (ec48820_1754_1_199 e w)

private theorem ec48820_1754_1_206 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3459462894000) ec48820_1754_1_46 (ec48820_1754_1_156 e w)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec48820_1754_1_31) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48820_1754_1_46 ec48820_1754_1_3) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_158 e w ec48820_1754_1_3 ec48820_1754_1_31 ec48820_1754_1_21 (ec48820_1754_1_202 e w)

private theorem ec48820_1754_1_207 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3459462894000) ec48820_1754_1_46 (ec48820_1754_1_156 e w) ec48820_1754_1_3 ec48820_1754_1_21 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_162 e w ec48820_1754_1_3 ec48820_1754_1_31 ec48820_1754_1_21 (ec48820_1754_1_202 e w)

private theorem ec48820_1754_1_208 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3459462894000) ec48820_1754_1_46 (ec48820_1754_1_156 e w)) ec48820_1754_1_31 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48820_1754_1_46 ec48820_1754_1_3) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_159 e w ec48820_1754_1_3 ec48820_1754_1_31 ec48820_1754_1_21 (ec48820_1754_1_202 e w)

private theorem ec48820_1754_1_209 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), @Eq Real ec48820_1754_1_4 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec48820_1754_1_14 ec48820_1754_1_7) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add ec48820_1754_1_86 ec48820_1754_1_123) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_164 e w ec48820_1754_1_4 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec48820_1754_1_14 ec48820_1754_1_7) ec48820_1754_1_86 ec48820_1754_1_123 (ec48820_1754_1_158 e w ec48820_1754_1_39 ec48820_1754_1_4 (ec48820_1754_1_150 e w) (ec48820_1754_1_177 e w)) (ec48820_1754_1_171 e w ec48820_1754_1_14 ec48820_1754_1_7 ec48820_1754_1_90 ec48820_1754_1_91 (ec48820_1754_1_170 e w ec48820_1754_1_6 ec48820_1754_1_88 (nat_lit 2) (ec48820_1754_1_159 e w ec48820_1754_1_41 ec48820_1754_1_6 (ec48820_1754_1_152 e w) (ec48820_1754_1_176 e w))) (ec48820_1754_1_159 e w ec48820_1754_1_43 ec48820_1754_1_7 (ec48820_1754_1_153 e w) (ec48820_1754_1_175 e w)))

private theorem ec48820_1754_1_210 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add ec48820_1754_1_86 ec48820_1754_1_123) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_209 e w (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 100) (nat_lit 2) (nat_lit 2) (nat_lit 25) ((by decide +kernel)) ((by decide +kernel)))

private theorem ec48820_1754_1_211 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_1754_1_161 e w) (ec48820_1754_1_18 e) ec48820_1754_1_79 → @LE.le Real Real.instLE ec48820_1754_1_33 (ec48820_1754_1_18 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add ec48820_1754_1_60 ec48820_1754_1_79) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_165 e w ec48820_1754_1_33 (ec48820_1754_1_18 e) ec48820_1754_1_60 ec48820_1754_1_79 (ec48820_1754_1_203 e w)

private theorem ec48820_1754_1_212 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3459462894000) ec48820_1754_1_46 (ec48820_1754_1_156 e w)) ec48820_1754_1_12 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48820_1754_1_46 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_159 e w (nat_lit 1) ec48820_1754_1_12 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3459462894000)) (ec48820_1754_1_207 e w)

private theorem ec48820_1754_1_213 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3459462894000) ec48820_1754_1_46 (ec48820_1754_1_156 e w)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec48820_1754_1_12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48820_1754_1_46 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_158 e w (nat_lit 1) ec48820_1754_1_12 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3459462894000)) (ec48820_1754_1_207 e w)

private theorem ec48820_1754_1_214 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_1754_1_161 e w) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) ec48820_1754_1_31) (Nat.mul (nat_lit 595) ec48820_1754_1_54) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_170 e w ec48820_1754_1_31 ec48820_1754_1_54 (nat_lit 595) (ec48820_1754_1_208 e w)

private theorem ec48820_1754_1_215 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_1754_1_161 e w) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec48820_1754_1_31)) (Nat.mul (nat_lit 100) ec48820_1754_1_55) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_167 e w ec48820_1754_1_31 ec48820_1754_1_55 (nat_lit 100) (ec48820_1754_1_206 e w)

private theorem ec48820_1754_1_216 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.mul (Nat.succ (nat_lit 12799)) ec48820_1754_1_136) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_169 e w ec48820_1754_1_136 Bool.false (nat_lit 12799) (ec48820_1754_1_210 e w)

private theorem ec48820_1754_1_217 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_1754_1_161 e w) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec48820_1754_1_12) (Nat.mul (nat_lit 1048576) ec48820_1754_1_49) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_172 e w (nat_lit 1048576) (ec48820_1754_1_212 e w)

private theorem ec48820_1754_1_218 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_1754_1_161 e w) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec48820_1754_1_12) (Nat.mul (nat_lit 70) ec48820_1754_1_49) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_172 e w (nat_lit 70) (ec48820_1754_1_212 e w)

private theorem ec48820_1754_1_219 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_1754_1_161 e w) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec48820_1754_1_12)) (Nat.mul (nat_lit 100) ec48820_1754_1_50) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_167 e w ec48820_1754_1_12 ec48820_1754_1_50 (nat_lit 100) (ec48820_1754_1_213 e w)

private theorem ec48820_1754_1_220 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_1754_1_161 e w) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec48820_1754_1_12) ec48820_1754_1_52 → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec48820_1754_1_31) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec48820_1754_1_12) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add ec48820_1754_1_59 ec48820_1754_1_52) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_166 e w (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec48820_1754_1_31) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec48820_1754_1_12) ec48820_1754_1_59 ec48820_1754_1_52 (ec48820_1754_1_215 e w)

private theorem ec48820_1754_1_221 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48820_1754_1_12 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add (nat_lit 0) ec48820_1754_1_49) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_166 e w OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48820_1754_1_12 (nat_lit 0) ec48820_1754_1_49 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec48820_1754_1_161 e w)) (ec48820_1754_1_212 e w)

private theorem ec48820_1754_1_222 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add (nat_lit 0) ec48820_1754_1_49) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_221 e w OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

private theorem ec48820_1754_1_223 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_1754_1_161 e w) ec48820_1754_1_27 ec48820_1754_1_65 → @Eq Real ec48820_1754_1_27 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec48820_1754_1_12) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add ec48820_1754_1_51 ec48820_1754_1_65) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_168 e w (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec48820_1754_1_12) ec48820_1754_1_27 ec48820_1754_1_51 ec48820_1754_1_65 (ec48820_1754_1_219 e w)

private theorem ec48820_1754_1_224 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.mul (Nat.succ (nat_lit 825438967629)) ec48820_1754_1_57) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_169 e w ec48820_1754_1_57 Bool.true (nat_lit 825438967629) (ec48820_1754_1_222 e w)

private theorem ec48820_1754_1_225 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec48820_1754_1_8) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) ec48820_1754_1_31) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add ec48820_1754_1_97 ec48820_1754_1_61) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_165 e w (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec48820_1754_1_8) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) ec48820_1754_1_31) ec48820_1754_1_97 ec48820_1754_1_61 (ec48820_1754_1_167 e w ec48820_1754_1_8 ec48820_1754_1_94 (nat_lit 256) (ec48820_1754_1_158 e w ec48820_1754_1_45 ec48820_1754_1_8 (ec48820_1754_1_155 e w) (ec48820_1754_1_160 e w))) (ec48820_1754_1_214 e w)

private theorem ec48820_1754_1_226 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add ec48820_1754_1_97 ec48820_1754_1_61) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_225 e w (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).2

private theorem ec48820_1754_1_227 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), @Eq Real (ec48820_1754_1_38 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec48820_1754_1_18 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add ec48820_1754_1_83 ec48820_1754_1_77) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_168 e w (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec48820_1754_1_18 e)) (ec48820_1754_1_38 e) ec48820_1754_1_83 ec48820_1754_1_77 (ec48820_1754_1_167 e w (ec48820_1754_1_18 e) ec48820_1754_1_80 (nat_lit 10) (ec48820_1754_1_158 e w ec48820_1754_1_28 (ec48820_1754_1_18 e) (ec48820_1754_1_145 e w) (ec48820_1754_1_180 e w))) (ec48820_1754_1_159 e w ec48820_1754_1_26 (ec48820_1754_1_38 e) (ec48820_1754_1_143 e w) (ec48820_1754_1_181 e w))

private theorem ec48820_1754_1_228 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add ec48820_1754_1_83 ec48820_1754_1_77) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_227 e w (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec48820_1754_1_13 e) ec48820_1754_1_9 ((by decide +kernel))).2.2.1

private theorem ec48820_1754_1_229 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), @LE.le Real Real.instLE (ec48820_1754_1_5 e) (ec48820_1754_1_24 e w) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add ec48820_1754_1_82 ec48820_1754_1_72) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_165 e w (ec48820_1754_1_5 e) (ec48820_1754_1_24 e w) ec48820_1754_1_82 ec48820_1754_1_72 (ec48820_1754_1_158 e w ec48820_1754_1_32 (ec48820_1754_1_5 e) (ec48820_1754_1_148 e w) (ec48820_1754_1_179 e w)) (ec48820_1754_1_187 e w)

private theorem ec48820_1754_1_230 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @OAI.NumberTheory.Transcendence.Mobile.World.Valid (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.decB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e) (OAI.NumberTheory.Transcendence.Mobile.Layout.J e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finJ e) w → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add ec48820_1754_1_82 ec48820_1754_1_72) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (hw : @OAI.NumberTheory.Transcendence.Mobile.World.Valid (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.decB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e) (OAI.NumberTheory.Transcendence.Mobile.Layout.J e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finJ e) w) ↦ ec48820_1754_1_229 e w (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (OAI.NumberTheory.Transcendence.Mobile.Layout.quota e) (ec48820_1754_1_22 e w) (ec48820_1754_1_10 e w ec_h0 hw) (ec48820_1754_1_0 e ec_h0))

private theorem ec48820_1754_1_231 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.mul (Nat.succ (nat_lit 99)) ec48820_1754_1_118) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_169 e w ec48820_1754_1_118 Bool.false (nat_lit 99) (ec48820_1754_1_226 e w)

private theorem ec48820_1754_1_232 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), @Eq Real ec48820_1754_1_6 ec48820_1754_1_31 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add ec48820_1754_1_89 ec48820_1754_1_54) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_164 e w ec48820_1754_1_6 ec48820_1754_1_31 ec48820_1754_1_89 ec48820_1754_1_54 (ec48820_1754_1_158 e w ec48820_1754_1_41 ec48820_1754_1_6 (ec48820_1754_1_152 e w) (ec48820_1754_1_176 e w)) (ec48820_1754_1_208 e w)

private theorem ec48820_1754_1_233 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add ec48820_1754_1_89 ec48820_1754_1_54) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_232 e w (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)

private theorem ec48820_1754_1_234 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), @LT.lt Real Real.instLT (ec48820_1754_1_70 e w) (ec48820_1754_1_44 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add ec48820_1754_1_67 ec48820_1754_1_85) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_201 e w (ec48820_1754_1_159 e w ec48820_1754_1_34 (ec48820_1754_1_44 e) (ec48820_1754_1_149 e w) (ec48820_1754_1_178 e w))

private theorem ec48820_1754_1_235 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.mul (Nat.succ (nat_lit 838860799)) ec48820_1754_1_119) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_169 e w ec48820_1754_1_119 Bool.false (nat_lit 838860799) (ec48820_1754_1_228 e w)

private theorem ec48820_1754_1_236 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @OAI.NumberTheory.Transcendence.Mobile.World.Valid (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.decB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e) (OAI.NumberTheory.Transcendence.Mobile.Layout.J e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finJ e) w → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.mul (Nat.succ (nat_lit 12799)) ec48820_1754_1_115) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (hw : @OAI.NumberTheory.Transcendence.Mobile.World.Valid (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.decB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e) (OAI.NumberTheory.Transcendence.Mobile.Layout.J e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finJ e) w) ↦ ec48820_1754_1_169 e w ec48820_1754_1_115 Bool.false (nat_lit 12799) (ec48820_1754_1_230 e w ec_h0 hw)

private theorem ec48820_1754_1_237 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) ec48820_1754_1_63 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add ec48820_1754_1_120 ec48820_1754_1_63) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_163 e w ec48820_1754_1_120 ec48820_1754_1_63 Bool.false Bool.true (ec48820_1754_1_231 e w)

private theorem ec48820_1754_1_238 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.mul (Nat.succ (nat_lit 25599)) ec48820_1754_1_112) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_169 e w ec48820_1754_1_112 Bool.false (nat_lit 25599) (ec48820_1754_1_233 e w)

private theorem ec48820_1754_1_239 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), @Eq Real (ec48820_1754_1_44 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48820_1754_1_5 e) ec48820_1754_1_4) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add ec48820_1754_1_84 ec48820_1754_1_122) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_164 e w (ec48820_1754_1_44 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48820_1754_1_5 e) ec48820_1754_1_4) ec48820_1754_1_84 ec48820_1754_1_122 (ec48820_1754_1_158 e w ec48820_1754_1_34 (ec48820_1754_1_44 e) (ec48820_1754_1_149 e w) (ec48820_1754_1_178 e w)) (ec48820_1754_1_197 e w)

private theorem ec48820_1754_1_240 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add ec48820_1754_1_84 ec48820_1754_1_122) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec48820_1754_1_239 e w ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec48820_1754_1_42 e) (OAI.NumberTheory.Transcendence.Mobile.Layout.quota e) Bool.false (nat_lit 100) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec48820_1754_1_27 (OAI.NumberTheory.Transcendence.Mobile.Layout.quota e) Bool.false (nat_lit 100) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 100))) ((by decide +kernel))).1 (ec48820_1754_1_0 e ec_h0))

private theorem ec48820_1754_1_241 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) ec48820_1754_1_138 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add ec48820_1754_1_121 ec48820_1754_1_138) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_163 e w ec48820_1754_1_121 ec48820_1754_1_138 Bool.false Bool.false (ec48820_1754_1_235 e w)

private theorem ec48820_1754_1_242 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) ec48820_1754_1_125 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add ec48820_1754_1_114 ec48820_1754_1_125) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_163 e w ec48820_1754_1_114 ec48820_1754_1_125 Bool.false Bool.false (ec48820_1754_1_238 e w)

private theorem ec48820_1754_1_243 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.mul (Nat.succ (nat_lit 12799)) ec48820_1754_1_133) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec48820_1754_1_169 e w ec48820_1754_1_133 Bool.false (nat_lit 12799) (ec48820_1754_1_240 e w ec_h0)

private theorem ec48820_1754_1_244 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), @Eq Real (ec48820_1754_1_40 e) (ec48820_1754_1_35 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add ec48820_1754_1_74 ec48820_1754_1_71) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_186 e w (ec48820_1754_1_191 e w)

private theorem ec48820_1754_1_245 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add ec48820_1754_1_74 ec48820_1754_1_71) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_244 e w (ec48820_1754_1_36 e).2

private theorem ec48820_1754_1_246 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), @LE.le Real Real.instLE ec48820_1754_1_33 (ec48820_1754_1_18 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add ec48820_1754_1_60 ec48820_1754_1_79) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_211 e w (ec48820_1754_1_159 e w ec48820_1754_1_28 (ec48820_1754_1_18 e) (ec48820_1754_1_145 e w) (ec48820_1754_1_180 e w))

private theorem ec48820_1754_1_247 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add ec48820_1754_1_60 ec48820_1754_1_79) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec48820_1754_1_246 e w (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec48820_1754_1_30 (ec48820_1754_1_13 e) (@OAI.NumberTheory.Transcendence.Mobile.Layout.large e ec_h0) ec48820_1754_1_29.1)

private theorem ec48820_1754_1_248 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.mul (Nat.succ (nat_lit 12799)) ec48820_1754_1_109) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_169 e w ec48820_1754_1_109 Bool.false (nat_lit 12799) (ec48820_1754_1_245 e w)

private theorem ec48820_1754_1_249 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_1754_1_161 e w) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48820_1754_1_40 e) (ec48820_1754_1_24 e w))) (Nat.add ec48820_1754_1_69 ec48820_1754_1_73) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_193 e w (ec48820_1754_1_189 e w)

private theorem ec48820_1754_1_250 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.mul (Nat.succ (nat_lit 8388607999)) ec48820_1754_1_107) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec48820_1754_1_169 e w ec48820_1754_1_107 Bool.false (nat_lit 8388607999) (ec48820_1754_1_247 e w ec_h0)

private theorem ec48820_1754_1_251 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_1754_1_161 e w) (ec48820_1754_1_70 e w) ec48820_1754_1_68 → @Eq Real (ec48820_1754_1_70 e w) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48820_1754_1_40 e) (ec48820_1754_1_24 e w)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add ec48820_1754_1_106 ec48820_1754_1_68) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_168 e w (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48820_1754_1_40 e) (ec48820_1754_1_24 e w)) (ec48820_1754_1_70 e w) ec48820_1754_1_106 ec48820_1754_1_68 (ec48820_1754_1_249 e w)

private theorem ec48820_1754_1_252 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) ec48820_1754_1_117 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add ec48820_1754_1_110 ec48820_1754_1_117) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec48820_1754_1_163 e w ec48820_1754_1_110 ec48820_1754_1_117 Bool.false Bool.false (ec48820_1754_1_250 e w ec_h0)

private theorem ec48820_1754_1_253 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_1754_1_161 e w) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48820_1754_1_35 e) ec48820_1754_1_17) (Nat.add ec48820_1754_1_75 ec48820_1754_1_56) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_185 e w (ec48820_1754_1_217 e w)

private theorem ec48820_1754_1_254 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), @Eq Real ec48820_1754_1_33 ec48820_1754_1_27 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add ec48820_1754_1_64 ec48820_1754_1_62) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_205 e w (ec48820_1754_1_204 e w)

private theorem ec48820_1754_1_255 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add ec48820_1754_1_64 ec48820_1754_1_62) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_254 e w ec48820_1754_1_29.2

private theorem ec48820_1754_1_256 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add ec48820_1754_1_114 ec48820_1754_1_125) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_242 e w (ec48820_1754_1_169 e w ec48820_1754_1_124 Bool.false (nat_lit 12799) (ec48820_1754_1_164 e w ec48820_1754_1_7 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec48820_1754_1_8) ec48820_1754_1_92 ec48820_1754_1_96 (ec48820_1754_1_158 e w ec48820_1754_1_43 ec48820_1754_1_7 (ec48820_1754_1_153 e w) (ec48820_1754_1_175 e w)) (ec48820_1754_1_170 e w ec48820_1754_1_8 ec48820_1754_1_93 (nat_lit 2) (ec48820_1754_1_159 e w ec48820_1754_1_45 ec48820_1754_1_8 (ec48820_1754_1_155 e w) (ec48820_1754_1_160 e w))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 25) (nat_lit 2) (nat_lit 5) ((by decide +kernel)))))

private theorem ec48820_1754_1_257 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.mul (Nat.succ (nat_lit 8388607999)) ec48820_1754_1_101) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_169 e w ec48820_1754_1_101 Bool.false (nat_lit 8388607999) (ec48820_1754_1_255 e w)

private theorem ec48820_1754_1_258 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) ec48820_1754_1_139 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add ec48820_1754_1_141 ec48820_1754_1_139) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_163 e w ec48820_1754_1_141 ec48820_1754_1_139 Bool.false Bool.false (ec48820_1754_1_256 e w)

private theorem ec48820_1754_1_259 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), @Eq Real ec48820_1754_1_27 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec48820_1754_1_12) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add ec48820_1754_1_51 ec48820_1754_1_65) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_223 e w (ec48820_1754_1_198 e w)

private theorem ec48820_1754_1_260 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add ec48820_1754_1_51 ec48820_1754_1_65) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_259 e w (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec48820_1754_1_27 ec48820_1754_1_12 Bool.false (nat_lit 100) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 100)))

private theorem ec48820_1754_1_261 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.mul (Nat.succ (nat_lit 8388607999)) ec48820_1754_1_99) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_169 e w ec48820_1754_1_99 Bool.false (nat_lit 8388607999) (ec48820_1754_1_260 e w)

private theorem ec48820_1754_1_262 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) ec48820_1754_1_111 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add ec48820_1754_1_102 ec48820_1754_1_111) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_163 e w ec48820_1754_1_102 ec48820_1754_1_111 Bool.false Bool.false (ec48820_1754_1_261 e w)

private theorem ec48820_1754_1_263 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec48820_1754_1_31) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec48820_1754_1_12) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add ec48820_1754_1_59 ec48820_1754_1_52) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_220 e w (ec48820_1754_1_218 e w)

private theorem ec48820_1754_1_264 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add ec48820_1754_1_59 ec48820_1754_1_52) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_263 e w OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2

private theorem ec48820_1754_1_265 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.mul (Nat.succ (nat_lit 850)) ec48820_1754_1_98) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_169 e w ec48820_1754_1_98 Bool.true (nat_lit 850) (ec48820_1754_1_264 e w)

private theorem ec48820_1754_1_266 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) ec48820_1754_1_103 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add ec48820_1754_1_100 ec48820_1754_1_103) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_163 e w ec48820_1754_1_100 ec48820_1754_1_103 Bool.true Bool.false (ec48820_1754_1_265 e w)

private theorem ec48820_1754_1_267 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add ec48820_1754_1_121 ec48820_1754_1_138) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_241 e w (ec48820_1754_1_216 e w)

private theorem ec48820_1754_1_268 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), @Eq Real (ec48820_1754_1_70 e w) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48820_1754_1_40 e) (ec48820_1754_1_24 e w)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add ec48820_1754_1_106 ec48820_1754_1_68) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_251 e w (ec48820_1754_1_196 e w)

private theorem ec48820_1754_1_269 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @OAI.NumberTheory.Transcendence.Mobile.World.Valid (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.decB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e) (OAI.NumberTheory.Transcendence.Mobile.Layout.J e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finJ e) w → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add ec48820_1754_1_106 ec48820_1754_1_68) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (hw : @OAI.NumberTheory.Transcendence.Mobile.World.Valid (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.decB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e) (OAI.NumberTheory.Transcendence.Mobile.Layout.J e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finJ e) w) ↦ ec48820_1754_1_268 e w ((ec48820_1754_1_58 e w).2.2.2.2.2.2.2.2.2.2.1 (ec48820_1754_1_104 e w ec_h0 hw))

private theorem ec48820_1754_1_270 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add ec48820_1754_1_120 ec48820_1754_1_63) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_237 e w (ec48820_1754_1_224 e w)

private theorem ec48820_1754_1_271 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec48820_1754_1_38 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48820_1754_1_35 e) ec48820_1754_1_17) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add ec48820_1754_1_78 ec48820_1754_1_105) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_184 e w (ec48820_1754_1_253 e w)

private theorem ec48820_1754_1_272 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add ec48820_1754_1_78 ec48820_1754_1_105) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_271 e w ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec48820_1754_1_35 e)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec48820_1754_1_13 e) ec48820_1754_1_9 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 5))).1)

private theorem ec48820_1754_1_273 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @OAI.NumberTheory.Transcendence.Mobile.World.Valid (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.decB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e) (OAI.NumberTheory.Transcendence.Mobile.Layout.J e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finJ e) w → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.mul (Nat.succ (nat_lit 12799)) ec48820_1754_1_126) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (hw : @OAI.NumberTheory.Transcendence.Mobile.World.Valid (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.decB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e) (OAI.NumberTheory.Transcendence.Mobile.Layout.J e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finJ e) w) ↦ ec48820_1754_1_169 e w ec48820_1754_1_126 Bool.false (nat_lit 12799) (ec48820_1754_1_269 e w ec_h0 hw)

private theorem ec48820_1754_1_274 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) ec48820_1754_1_132 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add ec48820_1754_1_131 ec48820_1754_1_132) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_163 e w ec48820_1754_1_131 ec48820_1754_1_132 Bool.true Bool.true (ec48820_1754_1_270 e w)

private theorem ec48820_1754_1_275 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.mul (Nat.succ (nat_lit 12799)) ec48820_1754_1_128) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_169 e w ec48820_1754_1_128 Bool.true (nat_lit 12799) (ec48820_1754_1_272 e w)

private theorem ec48820_1754_1_276 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) ec48820_1754_1_134 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add ec48820_1754_1_129 ec48820_1754_1_134) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_163 e w ec48820_1754_1_129 ec48820_1754_1_134 Bool.true Bool.false (ec48820_1754_1_275 e w)

private theorem ec48820_1754_1_277 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @OAI.NumberTheory.Transcendence.Mobile.World.Valid (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.decB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e) (OAI.NumberTheory.Transcendence.Mobile.Layout.J e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finJ e) w → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add ec48820_1754_1_110 ec48820_1754_1_117) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (hw : @OAI.NumberTheory.Transcendence.Mobile.World.Valid (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.decB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e) (OAI.NumberTheory.Transcendence.Mobile.Layout.J e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finJ e) w) ↦ ec48820_1754_1_252 e w ec_h0 (ec48820_1754_1_236 e w ec_h0 hw)

private theorem ec48820_1754_1_278 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add ec48820_1754_1_102 ec48820_1754_1_111) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_262 e w (ec48820_1754_1_248 e w)

private theorem ec48820_1754_1_279 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) ec48820_1754_1_144 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add ec48820_1754_1_135 ec48820_1754_1_144) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_163 e w ec48820_1754_1_135 ec48820_1754_1_144 Bool.false Bool.false (ec48820_1754_1_278 e w)

private theorem ec48820_1754_1_280 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add ec48820_1754_1_129 ec48820_1754_1_134) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec48820_1754_1_276 e w (ec48820_1754_1_243 e w ec_h0)

private theorem ec48820_1754_1_281 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) ec48820_1754_1_142 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add ec48820_1754_1_147 ec48820_1754_1_142) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec48820_1754_1_163 e w ec48820_1754_1_147 ec48820_1754_1_142 Bool.true Bool.true (ec48820_1754_1_280 e w ec_h0)

private theorem ec48820_1754_1_282 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add ec48820_1754_1_100 ec48820_1754_1_103) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_266 e w (ec48820_1754_1_257 e w)

private theorem ec48820_1754_1_283 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @OAI.NumberTheory.Transcendence.Mobile.World.Valid (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.decB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e) (OAI.NumberTheory.Transcendence.Mobile.Layout.J e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finJ e) w → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add ec48820_1754_1_141 ec48820_1754_1_139) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (hw : @OAI.NumberTheory.Transcendence.Mobile.World.Valid (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.decB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e) (OAI.NumberTheory.Transcendence.Mobile.Layout.J e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finJ e) w) ↦ ec48820_1754_1_258 e w (ec48820_1754_1_277 e w ec_h0 hw)

private theorem ec48820_1754_1_284 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @OAI.NumberTheory.Transcendence.Mobile.World.Valid (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.decB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e) (OAI.NumberTheory.Transcendence.Mobile.Layout.J e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finJ e) w → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) ec48820_1754_1_157 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add ec48820_1754_1_151 ec48820_1754_1_157) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (hw : @OAI.NumberTheory.Transcendence.Mobile.World.Valid (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.decB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e) (OAI.NumberTheory.Transcendence.Mobile.Layout.J e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finJ e) w) ↦ ec48820_1754_1_163 e w ec48820_1754_1_151 ec48820_1754_1_157 Bool.false Bool.true (ec48820_1754_1_283 e w ec_h0 hw)

private theorem ec48820_1754_1_285 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add ec48820_1754_1_135 ec48820_1754_1_144) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_279 e w (ec48820_1754_1_267 e w)

private theorem ec48820_1754_1_286 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add ec48820_1754_1_131 ec48820_1754_1_132) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_274 e w (ec48820_1754_1_282 e w)

private theorem ec48820_1754_1_287 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) ec48820_1754_1_154 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add ec48820_1754_1_146 ec48820_1754_1_154) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_163 e w ec48820_1754_1_146 ec48820_1754_1_154 Bool.true Bool.false (ec48820_1754_1_286 e w)

private theorem ec48820_1754_1_288 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add ec48820_1754_1_146 ec48820_1754_1_154) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_287 e w (ec48820_1754_1_285 e w)

private theorem ec48820_1754_1_289 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) ec48820_1754_1_174 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add ec48820_1754_1_173 ec48820_1754_1_174) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_163 e w ec48820_1754_1_173 ec48820_1754_1_174 Bool.true Bool.true (ec48820_1754_1_288 e w)

private theorem ec48820_1754_1_291 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @OAI.NumberTheory.Transcendence.Mobile.World.Valid (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.decB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e) (OAI.NumberTheory.Transcendence.Mobile.Layout.J e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finJ e) w → Not (@LE.le Real Real.instLE (ec48820_1754_1_42 e) (ec48820_1754_1_66 e w)) → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (hw : @OAI.NumberTheory.Transcendence.Mobile.World.Valid (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.decB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e) (OAI.NumberTheory.Transcendence.Mobile.Layout.J e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finJ e) w) (h : Not (@LE.le Real Real.instLE (ec48820_1754_1_42 e) (ec48820_1754_1_66 e w))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 3459462894000) ec48820_1754_1_46 (ec48820_1754_1_156 e w) (Nat.add ec48820_1754_1_173 ec48820_1754_1_174) (ec48820_1754_1_289 e w (ec48820_1754_1_284 e w ec_h0 hw (ec48820_1754_1_281 e w ec_h0 (ec48820_1754_1_163 e w ec48820_1754_1_116 ec48820_1754_1_127 Bool.true Bool.false (ec48820_1754_1_169 e w ec48820_1754_1_113 Bool.true (nat_lit 12799) (ec48820_1754_1_234 e w (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec48820_1754_1_290 e w) (ec48820_1754_1_42 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec48820_1754_1_42 e) (ec48820_1754_1_290 e w) h) (ec48820_1754_1_104 e w ec_h0 hw)))) (ec48820_1754_1_273 e w ec_h0 hw))))) ((by decide +kernel))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma precision_room_oai (hw : w.Valid) : 100 * e.quota ≤ e.stepPrec w.H := by
  exact (by rename_i ec_h0; exact (@Classical.byContradiction (@LE.le Real Real.instLE (ec48820_1754_1_42 e) (ec48820_1754_1_66 e w)) (ec48820_1754_1_291 e w ec_h0 hw)))

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

theorem solution : type_of% @OAI.NumberTheory.Transcendence.Mobile.Layout.precision_room_oai := @OAI.NumberTheory.Transcendence.Mobile.Layout.precision_room_oai
