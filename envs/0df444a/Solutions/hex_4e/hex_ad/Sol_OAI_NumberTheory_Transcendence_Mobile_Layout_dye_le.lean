-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.Mobile.Layout.dye_le
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-15T14:44:41.176021+00:00
-- url     : https://prove2.me/submissions/82961497-f82e-42d1-8715-f6a081106e51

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
import Definitions.hex_18.hex_ad.Def_OAIQ840LP007
import Definitions.hex_f2.hex_69.Def_OAIQ840LP008
import Definitions.hex_9b.hex_0b.Def_OAIQ840LP009
import Theorems.hex_37.hex_67.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_realNLe
import Theorems.hex_46.hex_87.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addM
import Theorems.hex_92.hex_bf.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addP
import Theorems.hex_4b.hex_2d.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomM
import Theorems.hex_de.hex_ab.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomP
import Theorems.hex_c7.hex_a6.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_concludeLT
import Theorems.hex_7b.hex_0a.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_finish
import Theorems.hex_a6.hex_ca.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_full
import Theorems.hex_33.hex_46.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_mul
import Theorems.hex_be.hex_7f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_negM
import Theorems.hex_8e.hex_43.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofEq
import Theorems.hex_4d.hex_23.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofEqRev
import Theorems.hex_74.hex_30.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofLE
import Theorems.hex_f8.hex_41.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofLT
import Theorems.hex_d8.hex_70.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_scaleM
import Theorems.hex_a3.hex_d2.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_scaleP
import Theorems.hex_b5.hex_dd.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_sum
import Theorems.hex_43.hex_a9.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_tail
import Theorems.hex_59.hex_1e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_zeroM
import Theorems.hex_cc.hex_39.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_zeroP
import Theorems.hex_aa.hex_6f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_K2
import Theorems.hex_98.hex_1e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_Kproduct
import Theorems.hex_fc.hex_88.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_enclose
import Theorems.hex_72.hex_64.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_lift
import Theorems.hex_57.hex_98.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_linear
import Theorems.hex_ef.hex_57.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_nat
import Theorems.hex_fc.hex_88.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_right
import Theorems.hex_9d.hex_3b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_exp_false
import Theorems.hex_21.hex_b4.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_rules
import Theorems.hex_73.hex_f9.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_two_false
import Theorems.hex_a9.hex_3b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_mul_rules
import Theorems.hex_f9.hex_06.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_npowLit
import Theorems.hex_7f.hex_cf.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_one_rule
import Theorems.hex_43.hex_75.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEven
import Theorems.hex_83.hex_be.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEvenRules
import Theorems.hex_85.hex_8f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainSW
import Theorems.hex_7c.hex_c5.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLe
import Theorems.hex_6f.hex_c7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLt
import Theorems.hex_d1.hex_c7.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_bScale
import Theorems.hex_2b.hex_9d.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_bit_size
import Theorems.hex_25.hex_0f.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_ellScale
import Theorems.hex_a9.hex_1c.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_quota_pos
import Theorems.hex_11.hex_15.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_toll_le

section
-- module Solutions.OAIQ840LP.Transcendence_Arith_Scl_Rules
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Inference rules for `scl`

First the log-linear rules, then some for asymptotics. Finally define
the shared metavocabulary for the solver (`Pf`, `Rule`, `Edges`, `LP`).

We use a single logarithm `L` globally within a problem. It transforms
products into sums; we choose its scale (base 2 or natural) according to
the input. Like Mathlib's logarithm, it is even and zero at zero.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Scl.Rules

variable {b : Bool} {x y : ℝ}

local prefix:75 "-ₗ " => RealTerm.neg

-- The shape of the following lemmas is used by a light-weight rule parser.
section

/-! ## Rational scaling
A compact path for literals and multiplications/divisions by them.
We do not aim to normalize arbitrary numerical expressions.
-/

namespace Scale

theorem inv (x : ℝ) (s : Bool) (n d : Nat) (h : Scale x 1 s n d) :
    Scale x⁻¹ 1 s d n := by
  unfold Scale at *
  rw [h]
  cases s <;> simp [sgn]

theorem Kinv (b : Bool) (d : Nat) :
    K b 1 d = -ₗ (K b d 1) := by simp [K, L_eq, RealTerm.neg, neg_div]

end Scale

end
end OAI.NumberTheory.Transcendence.Arith.Scl.Rules
end

/-!
# More inference rules: asymptotics

At a generic point, event hypotheses can be used directly, and
a function tending to +infinity can beat any finite collection of
terms in the outer context—even after taking logs any fixed number
of times. We use a common threshold `t` enveloping such terms.
-/

/-!
# Proof-producing linear solver interface

Compiles simplex oracle certificates into Lean proofs using Pack.
-/
end

section
-- module Solutions.OAIQ840LP.Transcendence_Mobile_Scales
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.zhatFact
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

private theorem ec99905_2041_1_350 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 10) (nat_lit 1) (nat_lit 2) (nat_lit 5) ((by decide +kernel)) ((by decide +kernel))

private theorem ec99905_2041_1_358 :
    @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) :=
  (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).2

/-! ## Rank losses -/

/-! ## Precision costs at the sample scale -/

private theorem ec99905_8828_1_6 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (And (@LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e))) (@LE.le Nat instLENat (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)) (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ @OAI.NumberTheory.Transcendence.Mobile.Layout.bScale e ec_h0

private theorem ec99905_8828_1_29 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (And (@LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e))) (@LE.le Nat instLENat (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)) (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_8828_1_6 e ec_h0).2

private theorem ec99905_8828_1_32 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (And (@LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e))) (@LE.le Nat instLENat (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)) (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_8828_1_29 e ec_h0).2

private theorem ec99905_8828_1_33 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_8828_1_29 e ec_h0).1

private theorem ec99905_8828_1_41 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_8828_1_32 e ec_h0).1

private theorem ec99905_8828_1_111 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_72 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_8828_1_72 e) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_72 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_8828_1_72 e) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_8828_1_72 e) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_72 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_72 e) → @LE.le Real Real.instLE (ec99905_8828_1_72 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_8828_1_72 e) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec99905_8828_1_72 e)

private theorem ec99905_8828_1_194 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_8828_1_13 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_8828_1_61 (ec99905_8828_1_13 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule (ec99905_8828_1_41 e ec_h0)

private theorem ec99905_8828_1_196 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_72 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_8828_1_72 e) ec99905_8828_1_44)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_8828_1_72 e) ec99905_8828_1_44)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec99905_8828_1_44 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_72 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_72 e) → @LE.le Real Real.instLE (ec99905_8828_1_72 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_8828_1_72 e) ec99905_8828_1_44) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_8828_1_111 e ec99905_8828_1_44 ((by decide +kernel))).2

private theorem ec99905_8828_1_271 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec99905_8828_1_252 e))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec99905_8828_1_252 e))) (ec99905_8828_1_252 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec99905_8828_1_252 e)

private theorem ec99905_8828_1_273 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec99905_8828_1_252 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_8828_1_271 e).1

private theorem ec99905_8828_1_302 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_247 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_13 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_247 e) (ec99905_8828_1_13 e))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_247 e) → @LT.lt Real Real.instLT (ec99905_8828_1_13 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_247 e) (ec99905_8828_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec99905_8828_1_247 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_13 e) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_247 e) (ec99905_8828_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec99905_8828_1_247 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec99905_8828_1_13 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_247 e) (ec99905_8828_1_13 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_247 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_13 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_247 e) (ec99905_8828_1_13 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_247 e) → @LE.le Real Real.instLE (ec99905_8828_1_13 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_247 e) (ec99905_8828_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_8828_1_247 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_13 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_247 e) (ec99905_8828_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_8828_1_247 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec99905_8828_1_13 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_247 e) (ec99905_8828_1_13 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_247 e) → @LE.le Real Real.instLE (ec99905_8828_1_247 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_247 e) (ec99905_8828_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_13 e) → @LE.le Real Real.instLE (ec99905_8828_1_13 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_247 e) (ec99905_8828_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_247 e) (ec99905_8828_1_13 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_247 e) (ec99905_8828_1_13 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_247 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_13 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_247 e) (ec99905_8828_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_247 e) (ec99905_8828_1_13 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_247 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_13 e)))))))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec99905_8828_1_247 e) (ec99905_8828_1_13 e)

private theorem ec99905_8828_1_512 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_8828_1_72 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_8828_1_267 e) (ec99905_8828_1_72 e) (ec99905_8828_1_273 e) (ec99905_8828_1_33 e ec_h0)

private theorem ec99905_8828_1_634 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_335 e) ec99905_8828_1_246) (ec99905_8828_1_335 e) Bool.false (nat_lit 1) (nat_lit 10) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.right (ec99905_8828_1_335 e) ec99905_8828_1_246 Bool.false (nat_lit 1) (nat_lit 10) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.inv ec99905_8828_1_217 Bool.false (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10)))

private theorem ec99905_8828_1_749 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_247 e) (ec99905_8828_1_13 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_8828_1_302 e).1 ((ec99905_8828_1_196 e).1 (ec99905_8828_1_512 e ec_h0)) (ec99905_8828_1_194 e ec_h0)

private theorem ec99905_8828_1_987 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_524 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_335 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1) (nat_lit 10))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec99905_8828_1_524 e) (ec99905_8828_1_335 e) Bool.false (nat_lit 1) (nat_lit 10) (ec99905_8828_1_634 e) ((by decide +kernel))).1 (ec99905_8828_1_749 e ec_h0)

private theorem ec99905_9030_1_3 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ @OAI.NumberTheory.Transcendence.Mobile.Layout.ellScale e ec_h0

private theorem ec99905_9030_1_8 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_9030_1_3 e ec_h0).2

private theorem ec99905_9030_1_9 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_9030_1_8 e ec_h0).1

private theorem ec99905_9030_1_31 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9030_1_21 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_9030_1_21 e) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9030_1_21 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_9030_1_21 e) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_9030_1_21 e) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9030_1_21 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9030_1_21 e) → @LE.le Real Real.instLE (ec99905_9030_1_21 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_9030_1_21 e) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec99905_9030_1_21 e)

private theorem ec99905_9030_1_43 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_9030_1_1 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_9030_1_22 (ec99905_9030_1_1 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule (ec99905_9030_1_8 e ec_h0).2

private theorem ec99905_9030_1_44 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9030_1_21 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_9030_1_21 e) ec99905_9030_1_14)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_9030_1_21 e) ec99905_9030_1_14)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec99905_9030_1_14 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9030_1_21 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9030_1_21 e) → @LE.le Real Real.instLE (ec99905_9030_1_21 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_9030_1_21 e) ec99905_9030_1_14) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_9030_1_31 e ec99905_9030_1_14 ((by decide +kernel))).2

private theorem ec99905_9030_1_45 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9030_1_21 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_9030_1_21 e) ec99905_9030_1_18)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_9030_1_21 e) ec99905_9030_1_18)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec99905_9030_1_18 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9030_1_21 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9030_1_21 e) → @LE.le Real Real.instLE (ec99905_9030_1_21 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_9030_1_21 e) ec99905_9030_1_18) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_9030_1_31 e ec99905_9030_1_18 ((by decide +kernel))).2

private theorem ec99905_9030_1_53 :
    And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp ec99905_9030_1_51)) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp ec99905_9030_1_51)) ec99905_9030_1_51) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false ec99905_9030_1_51

private theorem ec99905_9030_1_63 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec99905_9030_1_60 e))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec99905_9030_1_60 e))) (ec99905_9030_1_60 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec99905_9030_1_60 e)

private theorem ec99905_9030_1_65 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec99905_9030_1_60 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_9030_1_63 e).1

private theorem ec99905_9030_1_72 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9030_1_59 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9030_1_1 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9030_1_59 e) (ec99905_9030_1_1 e))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9030_1_59 e) → @LT.lt Real Real.instLT (ec99905_9030_1_1 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9030_1_59 e) (ec99905_9030_1_1 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec99905_9030_1_59 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9030_1_1 e) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9030_1_59 e) (ec99905_9030_1_1 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec99905_9030_1_59 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec99905_9030_1_1 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9030_1_59 e) (ec99905_9030_1_1 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9030_1_59 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9030_1_1 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9030_1_59 e) (ec99905_9030_1_1 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9030_1_59 e) → @LE.le Real Real.instLE (ec99905_9030_1_1 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9030_1_59 e) (ec99905_9030_1_1 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_9030_1_59 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9030_1_1 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9030_1_59 e) (ec99905_9030_1_1 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_9030_1_59 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec99905_9030_1_1 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9030_1_59 e) (ec99905_9030_1_1 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9030_1_59 e) → @LE.le Real Real.instLE (ec99905_9030_1_59 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9030_1_59 e) (ec99905_9030_1_1 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9030_1_1 e) → @LE.le Real Real.instLE (ec99905_9030_1_1 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9030_1_59 e) (ec99905_9030_1_1 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9030_1_59 e) (ec99905_9030_1_1 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9030_1_59 e) (ec99905_9030_1_1 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9030_1_59 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9030_1_1 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9030_1_59 e) (ec99905_9030_1_1 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9030_1_59 e) (ec99905_9030_1_1 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9030_1_59 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9030_1_1 e)))))))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec99905_9030_1_59 e) (ec99905_9030_1_1 e)

private theorem ec99905_9030_1_73 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9030_1_61 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9030_1_1 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9030_1_61 e) (ec99905_9030_1_1 e))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9030_1_61 e) → @LT.lt Real Real.instLT (ec99905_9030_1_1 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9030_1_61 e) (ec99905_9030_1_1 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec99905_9030_1_61 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9030_1_1 e) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9030_1_61 e) (ec99905_9030_1_1 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec99905_9030_1_61 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec99905_9030_1_1 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9030_1_61 e) (ec99905_9030_1_1 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9030_1_61 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9030_1_1 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9030_1_61 e) (ec99905_9030_1_1 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9030_1_61 e) → @LE.le Real Real.instLE (ec99905_9030_1_1 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9030_1_61 e) (ec99905_9030_1_1 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_9030_1_61 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9030_1_1 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9030_1_61 e) (ec99905_9030_1_1 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_9030_1_61 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec99905_9030_1_1 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9030_1_61 e) (ec99905_9030_1_1 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9030_1_61 e) → @LE.le Real Real.instLE (ec99905_9030_1_61 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9030_1_61 e) (ec99905_9030_1_1 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9030_1_1 e) → @LE.le Real Real.instLE (ec99905_9030_1_1 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9030_1_61 e) (ec99905_9030_1_1 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9030_1_61 e) (ec99905_9030_1_1 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9030_1_61 e) (ec99905_9030_1_1 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9030_1_61 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9030_1_1 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9030_1_61 e) (ec99905_9030_1_1 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9030_1_61 e) (ec99905_9030_1_1 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9030_1_61 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9030_1_1 e)))))))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec99905_9030_1_61 e) (ec99905_9030_1_1 e)

private theorem ec99905_9030_1_115 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_9030_1_21 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_9030_1_64 e) (ec99905_9030_1_21 e) (ec99905_9030_1_65 e) (ec99905_9030_1_9 e ec_h0)

private theorem ec99905_9030_1_144 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9030_1_78 e) ec99905_9030_1_57) (ec99905_9030_1_78 e) Bool.false (nat_lit 1) (nat_lit 10) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.right (ec99905_9030_1_78 e) ec99905_9030_1_57 Bool.false (nat_lit 1) (nat_lit 10) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.inv ec99905_9030_1_49 Bool.false (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10)))

private theorem ec99905_9030_1_159 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec99905_9030_1_19 (ec99905_9030_1_154 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec99905_9030_1_19 (ec99905_9030_1_154 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9030_1_19 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 44) ec99905_9030_1_19 (ec99905_9030_1_154 e)

private theorem ec99905_9030_1_160 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec99905_9030_1_19 (ec99905_9030_1_154 e) ec99905_9030_1_19 (ec99905_9030_1_154 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 44) ec99905_9030_1_19 (ec99905_9030_1_154 e)

private theorem ec99905_9030_1_161 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec99905_9030_1_19 (ec99905_9030_1_154 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec99905_9030_1_19 (ec99905_9030_1_154 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_9030_1_19 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 44) ec99905_9030_1_19 (ec99905_9030_1_154 e)

private theorem ec99905_9030_1_166 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9030_1_59 e) (ec99905_9030_1_1 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_9030_1_72 e).1 ((ec99905_9030_1_45 e).1 (ec99905_9030_1_115 e ec_h0)) (ec99905_9030_1_43 e ec_h0)

private theorem ec99905_9030_1_204 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec99905_9030_1_19 (ec99905_9030_1_154 e) ec99905_9030_1_4 (ec99905_9030_1_127 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 44) ec99905_9030_1_19 (ec99905_9030_1_154 e) ec99905_9030_1_4 (ec99905_9030_1_78 e) (ec99905_9030_1_127 e) (ec99905_9030_1_160 e)

private theorem ec99905_9030_1_222 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5529824084718000) ec99905_9030_1_83 (ec99905_9030_1_221 e) ec99905_9030_1_83 (ec99905_9030_1_221 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 5529824084718000) ec99905_9030_1_83 (ec99905_9030_1_221 e)

private theorem ec99905_9030_1_224 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5529824084718000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5529824084718000) ec99905_9030_1_83 (ec99905_9030_1_221 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5529824084718000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5529824084718000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5529824084718000) ec99905_9030_1_83 (ec99905_9030_1_221 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9030_1_83 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 5529824084718000) ec99905_9030_1_83 (ec99905_9030_1_221 e)

private theorem ec99905_9030_1_225 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5529824084718000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5529824084718000) ec99905_9030_1_83 (ec99905_9030_1_221 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5529824084718000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5529824084718000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5529824084718000) ec99905_9030_1_83 (ec99905_9030_1_221 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_9030_1_83 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 5529824084718000) ec99905_9030_1_83 (ec99905_9030_1_221 e)

private theorem ec99905_9030_1_226 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5529824084718000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5529824084718000) ec99905_9030_1_83 (ec99905_9030_1_221 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5529824084718000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5529824084718000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5529824084718000) ec99905_9030_1_83 (ec99905_9030_1_221 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 5529824084718000) ec99905_9030_1_83 (ec99905_9030_1_221 e)

private theorem ec99905_9030_1_227 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec99905_9030_1_223 e)

private theorem ec99905_9030_1_228 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9030_1_223 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9030_1_223 e) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9030_1_223 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec99905_9030_1_223 e)

private theorem ec99905_9030_1_229 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9030_1_223 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9030_1_223 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99905_9030_1_223 e)

private theorem ec99905_9030_1_230 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9030_1_223 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9030_1_223 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_9030_1_223 e)

private theorem ec99905_9030_1_231 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9030_1_223 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9030_1_223 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9030_1_223 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec99905_9030_1_223 e)

private theorem ec99905_9030_1_232 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9030_1_223 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9030_1_223 e) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec99905_9030_1_223 e)

private theorem ec99905_9030_1_233 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_9030_1_223 e)

private theorem ec99905_9030_1_234 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9030_1_223 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9030_1_223 e) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec99905_9030_1_223 e)

private theorem ec99905_9030_1_235 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9030_1_223 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9030_1_223 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_9030_1_223 e)

private theorem ec99905_9030_1_236 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9030_1_223 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9030_1_223 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec99905_9030_1_223 e)

private theorem ec99905_9030_1_237 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9030_1_223 e) ec99905_9030_1_22 ec99905_9030_1_87 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9030_1_223 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec99905_9030_1_22) (Nat.mul n ec99905_9030_1_87) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_235 e ec99905_9030_1_22 ec99905_9030_1_87

private theorem ec99905_9030_1_241 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5529824084718000) ec99905_9030_1_83 (ec99905_9030_1_221 e) ec99905_9030_1_82 (ec99905_9030_1_220 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_226 e ec99905_9030_1_82 ec99905_9030_1_13 (ec99905_9030_1_220 e) (ec99905_9030_1_222 e)

private theorem ec99905_9030_1_242 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5529824084718000) ec99905_9030_1_83 (ec99905_9030_1_221 e) ec99905_9030_1_79 (ec99905_9030_1_218 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_226 e ec99905_9030_1_79 ec99905_9030_1_10 (ec99905_9030_1_218 e) (ec99905_9030_1_241 e)

private theorem ec99905_9030_1_243 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5529824084718000) ec99905_9030_1_83 (ec99905_9030_1_221 e) ec99905_9030_1_76 (ec99905_9030_1_217 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_226 e ec99905_9030_1_76 ec99905_9030_1_11 (ec99905_9030_1_217 e) (ec99905_9030_1_242 e)

private theorem ec99905_9030_1_244 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5529824084718000) ec99905_9030_1_83 (ec99905_9030_1_221 e) ec99905_9030_1_75 (ec99905_9030_1_214 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_226 e ec99905_9030_1_75 (ec99905_9030_1_123 e) (ec99905_9030_1_214 e) (ec99905_9030_1_243 e)

private theorem ec99905_9030_1_245 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5529824084718000) ec99905_9030_1_83 (ec99905_9030_1_221 e) ec99905_9030_1_74 (ec99905_9030_1_213 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_226 e ec99905_9030_1_74 (ec99905_9030_1_29 e) (ec99905_9030_1_213 e) (ec99905_9030_1_244 e)

private theorem ec99905_9030_1_246 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5529824084718000) ec99905_9030_1_83 (ec99905_9030_1_221 e)) (ec99905_9030_1_29 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9030_1_83 ec99905_9030_1_74) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_224 e ec99905_9030_1_74 (ec99905_9030_1_29 e) (ec99905_9030_1_213 e) (ec99905_9030_1_244 e)

private theorem ec99905_9030_1_247 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5529824084718000) ec99905_9030_1_83 (ec99905_9030_1_221 e) ec99905_9030_1_71 (ec99905_9030_1_212 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_226 e ec99905_9030_1_71 (ec99905_9030_1_69 e) (ec99905_9030_1_212 e) (ec99905_9030_1_245 e)

private theorem ec99905_9030_1_248 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9030_1_223 e) (ec99905_9030_1_69 e) ec99905_9030_1_128 → @Eq Real (ec99905_9030_1_69 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec99905_9030_1_29 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_132 ec99905_9030_1_128) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_234 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec99905_9030_1_29 e)) (ec99905_9030_1_69 e) ec99905_9030_1_132 ec99905_9030_1_128 (ec99905_9030_1_230 e (ec99905_9030_1_29 e) ec99905_9030_1_131 (nat_lit 10) (ec99905_9030_1_225 e ec99905_9030_1_74 (ec99905_9030_1_29 e) (ec99905_9030_1_213 e) (ec99905_9030_1_244 e)))

private theorem ec99905_9030_1_249 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9030_1_223 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_9030_1_16 e)) ec99905_9030_1_113 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9030_1_223 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9030_1_69 e) (ec99905_9030_1_16 e))) (Nat.add ec99905_9030_1_129 ec99905_9030_1_113) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_231 e (ec99905_9030_1_69 e) (ec99905_9030_1_16 e) ec99905_9030_1_129 ec99905_9030_1_113 (ec99905_9030_1_225 e ec99905_9030_1_71 (ec99905_9030_1_69 e) (ec99905_9030_1_212 e) (ec99905_9030_1_245 e))

private theorem ec99905_9030_1_250 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5529824084718000) ec99905_9030_1_83 (ec99905_9030_1_221 e)) (ec99905_9030_1_80 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9030_1_83 ec99905_9030_1_68) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_224 e ec99905_9030_1_68 (ec99905_9030_1_80 e) (ec99905_9030_1_209 e) (ec99905_9030_1_247 e)

private theorem ec99905_9030_1_251 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5529824084718000) ec99905_9030_1_83 (ec99905_9030_1_221 e) ec99905_9030_1_68 (ec99905_9030_1_209 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_226 e ec99905_9030_1_68 (ec99905_9030_1_80 e) (ec99905_9030_1_209 e) (ec99905_9030_1_247 e)

private theorem ec99905_9030_1_252 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5529824084718000) ec99905_9030_1_83 (ec99905_9030_1_221 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_9030_1_80 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_9030_1_83 ec99905_9030_1_68) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_225 e ec99905_9030_1_68 (ec99905_9030_1_80 e) (ec99905_9030_1_209 e) (ec99905_9030_1_247 e)

private theorem ec99905_9030_1_253 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec99905_9030_1_11 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_9030_1_10) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_139 ec99905_9030_1_137) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_234 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_9030_1_10) ec99905_9030_1_11 ec99905_9030_1_139 ec99905_9030_1_137 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec99905_9030_1_223 e) ec99905_9030_1_10 ec99905_9030_1_139 (ec99905_9030_1_224 e ec99905_9030_1_79 ec99905_9030_1_10 (ec99905_9030_1_218 e) (ec99905_9030_1_241 e))) (ec99905_9030_1_224 e ec99905_9030_1_76 ec99905_9030_1_11 (ec99905_9030_1_217 e) (ec99905_9030_1_242 e))

private theorem ec99905_9030_1_254 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_139 ec99905_9030_1_137) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_253 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kinv Bool.false (nat_lit 10))

private theorem ec99905_9030_1_255 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9030_1_223 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_9030_1_11) ec99905_9030_1_136 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9030_1_223 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9030_1_80 e) ec99905_9030_1_11)) (Nat.add ec99905_9030_1_125 ec99905_9030_1_136) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_231 e (ec99905_9030_1_80 e) ec99905_9030_1_11 ec99905_9030_1_125 ec99905_9030_1_136 (ec99905_9030_1_252 e)

private theorem ec99905_9030_1_256 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5529824084718000) ec99905_9030_1_83 (ec99905_9030_1_221 e) ec99905_9030_1_62 (ec99905_9030_1_207 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_226 e ec99905_9030_1_62 (ec99905_9030_1_32 e) (ec99905_9030_1_207 e) (ec99905_9030_1_251 e)

private theorem ec99905_9030_1_257 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5529824084718000) ec99905_9030_1_83 (ec99905_9030_1_221 e)) (ec99905_9030_1_32 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9030_1_83 ec99905_9030_1_62) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_224 e ec99905_9030_1_62 (ec99905_9030_1_32 e) (ec99905_9030_1_207 e) (ec99905_9030_1_251 e)

private theorem ec99905_9030_1_258 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5529824084718000) ec99905_9030_1_83 (ec99905_9030_1_221 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_9030_1_32 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_9030_1_83 ec99905_9030_1_62) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_225 e ec99905_9030_1_62 (ec99905_9030_1_32 e) (ec99905_9030_1_207 e) (ec99905_9030_1_251 e)

private theorem ec99905_9030_1_259 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.mul (Nat.succ (nat_lit 25599)) ec99905_9030_1_182) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_227 e ec99905_9030_1_182 Bool.false (nat_lit 25599) (ec99905_9030_1_254 e)

private theorem ec99905_9030_1_260 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9030_1_223 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec99905_9030_1_32 e))) (Nat.mul (nat_lit 1000) ec99905_9030_1_120) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_230 e (ec99905_9030_1_32 e) ec99905_9030_1_120 (nat_lit 1000) (ec99905_9030_1_258 e)

private theorem ec99905_9030_1_261 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5529824084718000) ec99905_9030_1_83 (ec99905_9030_1_221 e) ec99905_9030_1_56 (ec99905_9030_1_203 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_226 e ec99905_9030_1_56 (ec99905_9030_1_66 e) (ec99905_9030_1_203 e) (ec99905_9030_1_256 e)

private theorem ec99905_9030_1_262 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5529824084718000) ec99905_9030_1_83 (ec99905_9030_1_221 e)) (ec99905_9030_1_66 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9030_1_83 ec99905_9030_1_56) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_224 e ec99905_9030_1_56 (ec99905_9030_1_66 e) (ec99905_9030_1_203 e) (ec99905_9030_1_256 e)

private theorem ec99905_9030_1_263 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5529824084718000) ec99905_9030_1_83 (ec99905_9030_1_221 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_9030_1_66 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_9030_1_83 ec99905_9030_1_56) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_225 e ec99905_9030_1_56 (ec99905_9030_1_66 e) (ec99905_9030_1_203 e) (ec99905_9030_1_256 e)

private theorem ec99905_9030_1_264 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) ec99905_9030_1_194 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_183 ec99905_9030_1_194) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_233 e ec99905_9030_1_183 ec99905_9030_1_194 Bool.false Bool.false (ec99905_9030_1_259 e)

private theorem ec99905_9030_1_265 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9030_1_223 e) (ec99905_9030_1_66 e) ec99905_9030_1_117 → @Eq Real (ec99905_9030_1_66 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec99905_9030_1_32 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_126 ec99905_9030_1_117) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_234 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec99905_9030_1_32 e)) (ec99905_9030_1_66 e) ec99905_9030_1_126 ec99905_9030_1_117 (ec99905_9030_1_260 e)

private theorem ec99905_9030_1_266 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9030_1_223 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec99905_9030_1_66 e))) (Nat.mul (nat_lit 65536) ec99905_9030_1_116) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_230 e (ec99905_9030_1_66 e) ec99905_9030_1_116 (nat_lit 65536) (ec99905_9030_1_263 e)

private theorem ec99905_9030_1_267 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5529824084718000) ec99905_9030_1_83 (ec99905_9030_1_221 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_9030_1_16 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_9030_1_83 ec99905_9030_1_48) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_225 e ec99905_9030_1_48 (ec99905_9030_1_16 e) (ec99905_9030_1_201 e) (ec99905_9030_1_261 e)

private theorem ec99905_9030_1_268 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5529824084718000) ec99905_9030_1_83 (ec99905_9030_1_221 e) ec99905_9030_1_48 (ec99905_9030_1_201 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_226 e ec99905_9030_1_48 (ec99905_9030_1_16 e) (ec99905_9030_1_201 e) (ec99905_9030_1_261 e)

private theorem ec99905_9030_1_269 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5529824084718000) ec99905_9030_1_83 (ec99905_9030_1_221 e)) (ec99905_9030_1_16 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9030_1_83 ec99905_9030_1_48) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_224 e ec99905_9030_1_48 (ec99905_9030_1_16 e) (ec99905_9030_1_201 e) (ec99905_9030_1_261 e)

private theorem ec99905_9030_1_270 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9030_1_223 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9030_1_60 e) ec99905_9030_1_30) ec99905_9030_1_152 → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec99905_9030_1_66 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9030_1_60 e) ec99905_9030_1_30) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_122 ec99905_9030_1_152) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_229 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec99905_9030_1_66 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9030_1_60 e) ec99905_9030_1_30) ec99905_9030_1_122 ec99905_9030_1_152 (ec99905_9030_1_266 e)

private theorem ec99905_9030_1_271 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5529824084718000) ec99905_9030_1_83 (ec99905_9030_1_221 e)) (ec99905_9030_1_67 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9030_1_83 ec99905_9030_1_46) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_224 e ec99905_9030_1_46 (ec99905_9030_1_67 e) (ec99905_9030_1_199 e) (ec99905_9030_1_268 e)

private theorem ec99905_9030_1_272 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5529824084718000) ec99905_9030_1_83 (ec99905_9030_1_221 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_9030_1_67 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_9030_1_83 ec99905_9030_1_46) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_225 e ec99905_9030_1_46 (ec99905_9030_1_67 e) (ec99905_9030_1_199 e) (ec99905_9030_1_268 e)

private theorem ec99905_9030_1_273 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5529824084718000) ec99905_9030_1_83 (ec99905_9030_1_221 e) ec99905_9030_1_46 (ec99905_9030_1_199 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_226 e ec99905_9030_1_46 (ec99905_9030_1_67 e) (ec99905_9030_1_199 e) (ec99905_9030_1_268 e)

private theorem ec99905_9030_1_274 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9030_1_223 e) (ec99905_9030_1_16 e) ec99905_9030_1_114 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9030_1_223 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9030_1_67 e) (ec99905_9030_1_16 e)) (Nat.add ec99905_9030_1_111 ec99905_9030_1_114) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_228 e (ec99905_9030_1_67 e) (ec99905_9030_1_16 e) ec99905_9030_1_111 ec99905_9030_1_114 (ec99905_9030_1_271 e)

private theorem ec99905_9030_1_275 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9030_1_223 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec99905_9030_1_29 e)) ec99905_9030_1_135 → @Eq Real (ec99905_9030_1_67 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec99905_9030_1_29 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_112 ec99905_9030_1_135) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_232 e (ec99905_9030_1_67 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec99905_9030_1_29 e)) ec99905_9030_1_112 ec99905_9030_1_135 (ec99905_9030_1_272 e)

private theorem ec99905_9030_1_276 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5529824084718000) ec99905_9030_1_83 (ec99905_9030_1_221 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_9030_1_81 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_9030_1_83 ec99905_9030_1_42) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_225 e ec99905_9030_1_42 (ec99905_9030_1_81 e) (ec99905_9030_1_189 e) (ec99905_9030_1_273 e)

private theorem ec99905_9030_1_277 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5529824084718000) ec99905_9030_1_83 (ec99905_9030_1_221 e) ec99905_9030_1_42 (ec99905_9030_1_189 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_226 e ec99905_9030_1_42 (ec99905_9030_1_81 e) (ec99905_9030_1_189 e) (ec99905_9030_1_273 e)

private theorem ec99905_9030_1_278 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5529824084718000) ec99905_9030_1_83 (ec99905_9030_1_221 e)) (ec99905_9030_1_81 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9030_1_83 ec99905_9030_1_42) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_224 e ec99905_9030_1_42 (ec99905_9030_1_81 e) (ec99905_9030_1_189 e) (ec99905_9030_1_273 e)

private theorem ec99905_9030_1_279 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9030_1_223 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9030_1_80 e) ec99905_9030_1_11)) (Nat.add ec99905_9030_1_125 ec99905_9030_1_136) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_255 e (ec99905_9030_1_225 e ec99905_9030_1_76 ec99905_9030_1_11 (ec99905_9030_1_217 e) (ec99905_9030_1_242 e))

private theorem ec99905_9030_1_280 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5529824084718000) ec99905_9030_1_83 (ec99905_9030_1_221 e) ec99905_9030_1_41 (ec99905_9030_1_181 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_226 e ec99905_9030_1_41 (ec99905_9030_1_60 e) (ec99905_9030_1_181 e) (ec99905_9030_1_277 e)

private theorem ec99905_9030_1_281 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5529824084718000) ec99905_9030_1_83 (ec99905_9030_1_221 e)) (ec99905_9030_1_60 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9030_1_83 ec99905_9030_1_41) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_224 e ec99905_9030_1_41 (ec99905_9030_1_60 e) (ec99905_9030_1_181 e) (ec99905_9030_1_277 e)

private theorem ec99905_9030_1_282 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5529824084718000) ec99905_9030_1_83 (ec99905_9030_1_221 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_9030_1_60 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_9030_1_83 ec99905_9030_1_41) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_225 e ec99905_9030_1_41 (ec99905_9030_1_60 e) (ec99905_9030_1_181 e) (ec99905_9030_1_277 e)

private theorem ec99905_9030_1_283 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9030_1_223 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9030_1_67 e) (ec99905_9030_1_16 e)) ec99905_9030_1_164 → @Eq Real (ec99905_9030_1_81 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9030_1_67 e) (ec99905_9030_1_16 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_109 ec99905_9030_1_164) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_232 e (ec99905_9030_1_81 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9030_1_67 e) (ec99905_9030_1_16 e)) ec99905_9030_1_109 ec99905_9030_1_164 (ec99905_9030_1_276 e)

private theorem ec99905_9030_1_284 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9030_1_223 e) (ec99905_9030_1_123 e) ec99905_9030_1_134 → @Eq Real (ec99905_9030_1_123 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9030_1_80 e) ec99905_9030_1_11) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_179 ec99905_9030_1_134) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_234 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9030_1_80 e) ec99905_9030_1_11) (ec99905_9030_1_123 e) ec99905_9030_1_179 ec99905_9030_1_134 (ec99905_9030_1_279 e)

private theorem ec99905_9030_1_285 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9030_1_223 e) ec99905_9030_1_30 ec99905_9030_1_88 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9030_1_223 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9030_1_60 e) ec99905_9030_1_30) (Nat.add ec99905_9030_1_107 ec99905_9030_1_88) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_228 e (ec99905_9030_1_60 e) ec99905_9030_1_30 ec99905_9030_1_107 ec99905_9030_1_88 (ec99905_9030_1_281 e)

private theorem ec99905_9030_1_286 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5529824084718000) ec99905_9030_1_83 (ec99905_9030_1_221 e) ec99905_9030_1_37 ec99905_9030_1_157 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_226 e ec99905_9030_1_37 (ec99905_9030_1_70 e) ec99905_9030_1_157 (ec99905_9030_1_280 e)

private theorem ec99905_9030_1_287 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5529824084718000) ec99905_9030_1_83 (ec99905_9030_1_221 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_9030_1_70 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_9030_1_83 ec99905_9030_1_37) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_225 e ec99905_9030_1_37 (ec99905_9030_1_70 e) ec99905_9030_1_157 (ec99905_9030_1_280 e)

private theorem ec99905_9030_1_288 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5529824084718000) ec99905_9030_1_83 (ec99905_9030_1_221 e)) (ec99905_9030_1_70 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9030_1_83 ec99905_9030_1_37) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_224 e ec99905_9030_1_37 (ec99905_9030_1_70 e) ec99905_9030_1_157 (ec99905_9030_1_280 e)

private theorem ec99905_9030_1_289 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9030_1_223 e) (ec99905_9030_1_70 e) ec99905_9030_1_106 → @Eq Real (ec99905_9030_1_70 e) (ec99905_9030_1_60 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_108 ec99905_9030_1_106) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_234 e (ec99905_9030_1_60 e) (ec99905_9030_1_70 e) ec99905_9030_1_108 ec99905_9030_1_106 (ec99905_9030_1_282 e)

private theorem ec99905_9030_1_290 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5529824084718000) ec99905_9030_1_83 (ec99905_9030_1_221 e)) ec99905_9030_1_51 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9030_1_83 ec99905_9030_1_35) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_224 e ec99905_9030_1_35 ec99905_9030_1_51 ec99905_9030_1_142 (ec99905_9030_1_286 e)

private theorem ec99905_9030_1_291 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5529824084718000) ec99905_9030_1_83 (ec99905_9030_1_221 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_9030_1_51) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_9030_1_83 ec99905_9030_1_35) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_225 e ec99905_9030_1_35 ec99905_9030_1_51 ec99905_9030_1_142 (ec99905_9030_1_286 e)

private theorem ec99905_9030_1_292 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5529824084718000) ec99905_9030_1_83 (ec99905_9030_1_221 e) ec99905_9030_1_35 ec99905_9030_1_142 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_226 e ec99905_9030_1_35 ec99905_9030_1_51 ec99905_9030_1_142 (ec99905_9030_1_286 e)

private theorem ec99905_9030_1_293 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9030_1_223 e) (ec99905_9030_1_29 e) ec99905_9030_1_130 → @LE.le Real Real.instLE (ec99905_9030_1_70 e) (ec99905_9030_1_29 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_105 ec99905_9030_1_130) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_236 e (ec99905_9030_1_70 e) (ec99905_9030_1_29 e) ec99905_9030_1_105 ec99905_9030_1_130 (ec99905_9030_1_287 e)

private theorem ec99905_9030_1_294 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_9030_1_69 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec99905_9030_1_29 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_132 ec99905_9030_1_128) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_248 e (ec99905_9030_1_224 e ec99905_9030_1_71 (ec99905_9030_1_69 e) (ec99905_9030_1_212 e) (ec99905_9030_1_245 e))

private theorem ec99905_9030_1_295 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_132 ec99905_9030_1_128) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_294 e (ec99905_9030_1_45 e).2.1

private theorem ec99905_9030_1_296 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5529824084718000) ec99905_9030_1_83 (ec99905_9030_1_221 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_9030_1_58) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_9030_1_83 ec99905_9030_1_27) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_225 e ec99905_9030_1_27 ec99905_9030_1_58 ec99905_9030_1_102 (ec99905_9030_1_292 e)

private theorem ec99905_9030_1_297 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5529824084718000) ec99905_9030_1_83 (ec99905_9030_1_221 e) ec99905_9030_1_27 ec99905_9030_1_102 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_226 e ec99905_9030_1_27 ec99905_9030_1_58 ec99905_9030_1_102 (ec99905_9030_1_292 e)

private theorem ec99905_9030_1_298 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5529824084718000) ec99905_9030_1_83 (ec99905_9030_1_221 e)) ec99905_9030_1_58 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9030_1_83 ec99905_9030_1_27) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_224 e ec99905_9030_1_27 ec99905_9030_1_58 ec99905_9030_1_102 (ec99905_9030_1_292 e)

private theorem ec99905_9030_1_299 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9030_1_223 e) ec99905_9030_1_58 ec99905_9030_1_98 → @Eq Real ec99905_9030_1_58 ec99905_9030_1_51 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_104 ec99905_9030_1_98) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_234 e ec99905_9030_1_51 ec99905_9030_1_58 ec99905_9030_1_104 ec99905_9030_1_98 (ec99905_9030_1_291 e)

private theorem ec99905_9030_1_300 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.mul (Nat.succ (nat_lit 25599)) ec99905_9030_1_178) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_227 e ec99905_9030_1_178 Bool.false (nat_lit 25599) (ec99905_9030_1_295 e)

private theorem ec99905_9030_1_301 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5529824084718000) ec99905_9030_1_83 (ec99905_9030_1_221 e) ec99905_9030_1_15 ec99905_9030_1_54 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_226 e ec99905_9030_1_15 ec99905_9030_1_55 ec99905_9030_1_54 (ec99905_9030_1_297 e)

private theorem ec99905_9030_1_302 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5529824084718000) ec99905_9030_1_83 (ec99905_9030_1_221 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_9030_1_55) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_9030_1_83 ec99905_9030_1_15) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_225 e ec99905_9030_1_15 ec99905_9030_1_55 ec99905_9030_1_54 (ec99905_9030_1_297 e)

private theorem ec99905_9030_1_303 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5529824084718000) ec99905_9030_1_83 (ec99905_9030_1_221 e)) ec99905_9030_1_55 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9030_1_83 ec99905_9030_1_15) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_224 e ec99905_9030_1_15 ec99905_9030_1_55 ec99905_9030_1_54 (ec99905_9030_1_297 e)

private theorem ec99905_9030_1_304 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9030_1_223 e) (ec99905_9030_1_32 e) ec99905_9030_1_121 → @LE.le Real Real.instLE ec99905_9030_1_58 (ec99905_9030_1_32 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_101 ec99905_9030_1_121) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_236 e ec99905_9030_1_58 (ec99905_9030_1_32 e) ec99905_9030_1_101 ec99905_9030_1_121 (ec99905_9030_1_296 e)

private theorem ec99905_9030_1_305 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5529824084718000) ec99905_9030_1_83 (ec99905_9030_1_221 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_9030_1_12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_9030_1_83 ec99905_9030_1_7) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_225 e ec99905_9030_1_7 ec99905_9030_1_12 ec99905_9030_1_39 (ec99905_9030_1_301 e)

private theorem ec99905_9030_1_306 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5529824084718000) ec99905_9030_1_83 (ec99905_9030_1_221 e)) ec99905_9030_1_12 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9030_1_83 ec99905_9030_1_7) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_224 e ec99905_9030_1_7 ec99905_9030_1_12 ec99905_9030_1_39 (ec99905_9030_1_301 e)

private theorem ec99905_9030_1_307 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5529824084718000) ec99905_9030_1_83 (ec99905_9030_1_221 e) ec99905_9030_1_7 ec99905_9030_1_39 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_226 e ec99905_9030_1_7 ec99905_9030_1_12 ec99905_9030_1_39 (ec99905_9030_1_301 e)

private theorem ec99905_9030_1_308 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9030_1_223 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_9030_1_55)) (Nat.mul (nat_lit 100) ec99905_9030_1_96) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_230 e ec99905_9030_1_55 ec99905_9030_1_96 (nat_lit 100) (ec99905_9030_1_302 e)

private theorem ec99905_9030_1_309 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9030_1_223 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) ec99905_9030_1_55) (Nat.mul (nat_lit 595) ec99905_9030_1_94) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_235 e ec99905_9030_1_55 ec99905_9030_1_94 (nat_lit 595) (ec99905_9030_1_303 e)

private theorem ec99905_9030_1_310 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5529824084718000) ec99905_9030_1_83 (ec99905_9030_1_221 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_9030_1_22) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_9030_1_83 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_225 e (nat_lit 1) ec99905_9030_1_22 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5529824084718000)) (ec99905_9030_1_307 e)

private theorem ec99905_9030_1_311 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5529824084718000) ec99905_9030_1_83 (ec99905_9030_1_221 e)) ec99905_9030_1_22 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9030_1_83 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_224 e (nat_lit 1) ec99905_9030_1_22 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5529824084718000)) (ec99905_9030_1_307 e)

private theorem ec99905_9030_1_312 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9030_1_223 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec99905_9030_1_12)) (Nat.mul (nat_lit 256) ec99905_9030_1_92) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_230 e ec99905_9030_1_12 ec99905_9030_1_92 (nat_lit 256) (ec99905_9030_1_305 e)

private theorem ec99905_9030_1_313 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9030_1_223 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec99905_9030_1_22) ec99905_9030_1_89 → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_9030_1_55) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec99905_9030_1_22) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_99 ec99905_9030_1_89) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_229 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_9030_1_55) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec99905_9030_1_22) ec99905_9030_1_99 ec99905_9030_1_89 (ec99905_9030_1_308 e)

private theorem ec99905_9030_1_314 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9030_1_223 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec99905_9030_1_22) (Nat.mul (nat_lit 1048576) ec99905_9030_1_87) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_237 e (nat_lit 1048576) (ec99905_9030_1_311 e)

private theorem ec99905_9030_1_315 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9030_1_223 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec99905_9030_1_22) (Nat.mul (nat_lit 70) ec99905_9030_1_87) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_237 e (nat_lit 70) (ec99905_9030_1_311 e)

private theorem ec99905_9030_1_316 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9030_1_223 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_9030_1_22)) (Nat.mul (nat_lit 100) ec99905_9030_1_86) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_230 e ec99905_9030_1_22 ec99905_9030_1_86 (nat_lit 100) (ec99905_9030_1_310 e)

private theorem ec99905_9030_1_317 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9030_1_223 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) ec99905_9030_1_55) ec99905_9030_1_100 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec99905_9030_1_12) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) ec99905_9030_1_55) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_95 ec99905_9030_1_100) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_236 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec99905_9030_1_12) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) ec99905_9030_1_55) ec99905_9030_1_95 ec99905_9030_1_100 (ec99905_9030_1_312 e)

private theorem ec99905_9030_1_318 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (ec99905_9030_1_123 e) (ec99905_9030_1_81 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_133 ec99905_9030_1_110) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_229 e (ec99905_9030_1_123 e) (ec99905_9030_1_81 e) ec99905_9030_1_133 ec99905_9030_1_110 (ec99905_9030_1_225 e ec99905_9030_1_75 (ec99905_9030_1_123 e) (ec99905_9030_1_214 e) (ec99905_9030_1_243 e)) (ec99905_9030_1_278 e)

private theorem ec99905_9030_1_319 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_9030_1_22 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add (nat_lit 0) ec99905_9030_1_87) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_229 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_9030_1_22 (nat_lit 0) ec99905_9030_1_87 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec99905_9030_1_223 e)) (ec99905_9030_1_311 e)

private theorem ec99905_9030_1_320 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add (nat_lit 0) ec99905_9030_1_87) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_319 e OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

private theorem ec99905_9030_1_321 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec99905_9030_1_13 ec99905_9030_1_55 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_140 ec99905_9030_1_94) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_232 e ec99905_9030_1_13 ec99905_9030_1_55 ec99905_9030_1_140 ec99905_9030_1_94 (ec99905_9030_1_225 e ec99905_9030_1_82 ec99905_9030_1_13 (ec99905_9030_1_220 e) (ec99905_9030_1_222 e)) (ec99905_9030_1_303 e)

private theorem ec99905_9030_1_322 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_140 ec99905_9030_1_94) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_321 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)

private theorem ec99905_9030_1_323 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9030_1_223 e) ec99905_9030_1_51 ec99905_9030_1_103 → @Eq Real ec99905_9030_1_51 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_9030_1_22) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_90 ec99905_9030_1_103) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_234 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_9030_1_22) ec99905_9030_1_51 ec99905_9030_1_90 ec99905_9030_1_103 (ec99905_9030_1_316 e)

private theorem ec99905_9030_1_324 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9030_1_223 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9030_1_69 e) (ec99905_9030_1_16 e))) (Nat.add ec99905_9030_1_129 ec99905_9030_1_113) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_249 e (ec99905_9030_1_267 e)

private theorem ec99905_9030_1_325 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_9030_1_123 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9030_1_80 e) ec99905_9030_1_11) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_179 ec99905_9030_1_134) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_284 e (ec99905_9030_1_224 e ec99905_9030_1_75 (ec99905_9030_1_123 e) (ec99905_9030_1_214 e) (ec99905_9030_1_243 e))

private theorem ec99905_9030_1_326 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.mul (Nat.succ (nat_lit 1341962531575629)) ec99905_9030_1_91) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_227 e ec99905_9030_1_91 Bool.true (nat_lit 1341962531575629) (ec99905_9030_1_320 e)

private theorem ec99905_9030_1_327 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.mul (Nat.succ (nat_lit 25599)) ec99905_9030_1_168) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_227 e ec99905_9030_1_168 Bool.false (nat_lit 25599) (ec99905_9030_1_322 e)

private theorem ec99905_9030_1_328 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_9030_1_67 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec99905_9030_1_29 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_112 ec99905_9030_1_135) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_275 e (ec99905_9030_1_235 e (ec99905_9030_1_29 e) ec99905_9030_1_130 (nat_lit 2) (ec99905_9030_1_246 e))

private theorem ec99905_9030_1_329 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_112 ec99905_9030_1_135) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_328 e (ec99905_9030_1_44 e).2.1

private theorem ec99905_9030_1_330 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_179 ec99905_9030_1_134) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9030_1_325 e ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec99905_9030_1_119 e) (ec99905_9030_1_78 e) Bool.false (nat_lit 1) (nat_lit 10) (ec99905_9030_1_144 e) ((by decide +kernel))).1 (ec99905_9030_1_166 e ec_h0))

private theorem ec99905_9030_1_331 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9030_1_223 e) (ec99905_9030_1_80 e) ec99905_9030_1_124 → @Eq Real (ec99905_9030_1_80 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9030_1_69 e) (ec99905_9030_1_16 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_171 ec99905_9030_1_124) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_234 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9030_1_69 e) (ec99905_9030_1_16 e)) (ec99905_9030_1_80 e) ec99905_9030_1_171 ec99905_9030_1_124 (ec99905_9030_1_324 e)

private theorem ec99905_9030_1_332 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9030_1_223 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99905_9030_1_23 ec99905_9030_1_12) (Nat.add ec99905_9030_1_143 ec99905_9030_1_93) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_228 e ec99905_9030_1_23 ec99905_9030_1_12 ec99905_9030_1_143 ec99905_9030_1_93 (ec99905_9030_1_235 e ec99905_9030_1_13 ec99905_9030_1_141 (nat_lit 1) (ec99905_9030_1_224 e ec99905_9030_1_82 ec99905_9030_1_13 (ec99905_9030_1_220 e) (ec99905_9030_1_222 e))) (ec99905_9030_1_306 e)

private theorem ec99905_9030_1_333 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.mul (Nat.succ (nat_lit 25599)) ec99905_9030_1_174) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_227 e ec99905_9030_1_174 Bool.false (nat_lit 25599) (ec99905_9030_1_329 e)

private theorem ec99905_9030_1_334 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) ec99905_9030_1_197 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_170 ec99905_9030_1_197) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_233 e ec99905_9030_1_170 ec99905_9030_1_197 Bool.false Bool.false (ec99905_9030_1_327 e)

private theorem ec99905_9030_1_335 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.mul (Nat.succ (nat_lit 25599)) ec99905_9030_1_196) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9030_1_227 e ec99905_9030_1_196 Bool.false (nat_lit 25599) (ec99905_9030_1_330 e ec_h0)

private theorem ec99905_9030_1_336 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_9030_1_66 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec99905_9030_1_32 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_126 ec99905_9030_1_117) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_265 e (ec99905_9030_1_262 e)

private theorem ec99905_9030_1_337 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_126 ec99905_9030_1_117) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_336 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec99905_9030_1_20 e) ec99905_9030_1_17 ((by decide +kernel))).2.2.1

private theorem ec99905_9030_1_338 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) ec99905_9030_1_180 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_177 ec99905_9030_1_180) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_233 e ec99905_9030_1_177 ec99905_9030_1_180 Bool.false Bool.false (ec99905_9030_1_333 e)

private theorem ec99905_9030_1_339 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec99905_9030_1_70 e) (ec99905_9030_1_29 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_105 ec99905_9030_1_130) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_293 e (ec99905_9030_1_246 e)

private theorem ec99905_9030_1_340 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_105 ec99905_9030_1_130) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9030_1_339 e (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec99905_9030_1_64 e) (ec99905_9030_1_21 e) (ec99905_9030_1_9 e ec_h0) (ec99905_9030_1_65 e))

private theorem ec99905_9030_1_341 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.mul (Nat.succ (nat_lit 13421772799)) ec99905_9030_1_173) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_227 e ec99905_9030_1_173 Bool.false (nat_lit 13421772799) (ec99905_9030_1_337 e)

private theorem ec99905_9030_1_342 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.mul (Nat.succ (nat_lit 204799)) ec99905_9030_1_165) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9030_1_227 e ec99905_9030_1_165 Bool.false (nat_lit 204799) (ec99905_9030_1_340 e ec_h0)

private theorem ec99905_9030_1_343 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) ec99905_9030_1_200 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_175 ec99905_9030_1_200) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_233 e ec99905_9030_1_175 ec99905_9030_1_200 Bool.false Bool.false (ec99905_9030_1_341 e)

private theorem ec99905_9030_1_344 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) ec99905_9030_1_185 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_169 ec99905_9030_1_185) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9030_1_233 e ec99905_9030_1_169 ec99905_9030_1_185 Bool.false Bool.true (ec99905_9030_1_342 e ec_h0)

private theorem ec99905_9030_1_345 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9030_1_223 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9030_1_67 e) (ec99905_9030_1_16 e)) (Nat.add ec99905_9030_1_111 ec99905_9030_1_114) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_274 e (ec99905_9030_1_269 e)

private theorem ec99905_9030_1_346 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec99905_9030_1_10 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99905_9030_1_23 ec99905_9030_1_12) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_138 ec99905_9030_1_167) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_232 e ec99905_9030_1_10 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99905_9030_1_23 ec99905_9030_1_12) ec99905_9030_1_138 ec99905_9030_1_167 (ec99905_9030_1_225 e ec99905_9030_1_79 ec99905_9030_1_10 (ec99905_9030_1_218 e) (ec99905_9030_1_241 e)) (ec99905_9030_1_332 e)

private theorem ec99905_9030_1_347 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_138 ec99905_9030_1_167) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_346 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 10) (nat_lit 1) (nat_lit 2) (nat_lit 5) ((by decide +kernel)) ((by decide +kernel)))

private theorem ec99905_9030_1_348 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.mul (Nat.succ (nat_lit 25599)) ec99905_9030_1_193) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_227 e ec99905_9030_1_193 Bool.false (nat_lit 25599) (ec99905_9030_1_347 e)

private theorem ec99905_9030_1_349 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE ec99905_9030_1_58 (ec99905_9030_1_32 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_101 ec99905_9030_1_121) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_304 e (ec99905_9030_1_257 e)

private theorem ec99905_9030_1_350 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_101 ec99905_9030_1_121) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9030_1_349 e (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec99905_9030_1_52 (ec99905_9030_1_20 e) (ec99905_9030_1_3 e ec_h0).1 ec99905_9030_1_53.1)

private theorem ec99905_9030_1_351 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.mul (Nat.succ (nat_lit 13421772799999)) ec99905_9030_1_158) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9030_1_227 e ec99905_9030_1_158 Bool.false (nat_lit 13421772799999) (ec99905_9030_1_350 e ec_h0)

private theorem ec99905_9030_1_352 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_9030_1_80 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9030_1_69 e) (ec99905_9030_1_16 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_171 ec99905_9030_1_124) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_331 e (ec99905_9030_1_250 e)

private theorem ec99905_9030_1_353 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_9030_1_70 e) (ec99905_9030_1_60 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_108 ec99905_9030_1_106) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_289 e (ec99905_9030_1_288 e)

private theorem ec99905_9030_1_354 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_108 ec99905_9030_1_106) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_353 e (ec99905_9030_1_63 e).2

private theorem ec99905_9030_1_355 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_171 ec99905_9030_1_124) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9030_1_352 e ((ec99905_9030_1_72 e).2.2.2.2.2.2.2.2.2.2.1 (ec99905_9030_1_166 e ec_h0))

private theorem ec99905_9030_1_356 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.mul (Nat.succ (nat_lit 204799)) ec99905_9030_1_155) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_227 e ec99905_9030_1_155 Bool.false (nat_lit 204799) (ec99905_9030_1_354 e)

private theorem ec99905_9030_1_357 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.mul (Nat.succ (nat_lit 25599)) ec99905_9030_1_190) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9030_1_227 e ec99905_9030_1_190 Bool.false (nat_lit 25599) (ec99905_9030_1_355 e ec_h0)

private theorem ec99905_9030_1_358 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) ec99905_9030_1_150 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_156 ec99905_9030_1_150) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_233 e ec99905_9030_1_156 ec99905_9030_1_150 Bool.false Bool.false (ec99905_9030_1_356 e)

private theorem ec99905_9030_1_359 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) ec99905_9030_1_198 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_192 ec99905_9030_1_198) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9030_1_233 e ec99905_9030_1_192 ec99905_9030_1_198 Bool.false Bool.false (ec99905_9030_1_357 e ec_h0)

private theorem ec99905_9030_1_360 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec99905_9030_1_58 ec99905_9030_1_51 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_104 ec99905_9030_1_98) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_299 e (ec99905_9030_1_298 e)

private theorem ec99905_9030_1_361 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_104 ec99905_9030_1_98) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_360 e ec99905_9030_1_53.2

private theorem ec99905_9030_1_362 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.mul (Nat.succ (nat_lit 13421772799999)) ec99905_9030_1_151) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_227 e ec99905_9030_1_151 Bool.false (nat_lit 13421772799999) (ec99905_9030_1_361 e)

private theorem ec99905_9030_1_363 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9030_1_223 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9030_1_60 e) ec99905_9030_1_30) (Nat.add ec99905_9030_1_107 ec99905_9030_1_88) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_285 e (ec99905_9030_1_314 e)

private theorem ec99905_9030_1_364 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec99905_9030_1_51 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_9030_1_22) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_90 ec99905_9030_1_103) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_323 e (ec99905_9030_1_290 e)

private theorem ec99905_9030_1_365 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_90 ec99905_9030_1_103) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_364 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec99905_9030_1_51 ec99905_9030_1_22 Bool.false (nat_lit 100) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 100)))

private theorem ec99905_9030_1_366 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.mul (Nat.succ (nat_lit 13421772799999)) ec99905_9030_1_147) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_227 e ec99905_9030_1_147 Bool.false (nat_lit 13421772799999) (ec99905_9030_1_365 e)

private theorem ec99905_9030_1_367 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_183 ec99905_9030_1_194) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_264 e (ec99905_9030_1_348 e)

private theorem ec99905_9030_1_368 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec99905_9030_1_12) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) ec99905_9030_1_55) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_95 ec99905_9030_1_100) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_317 e (ec99905_9030_1_309 e)

private theorem ec99905_9030_1_369 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_95 ec99905_9030_1_100) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_368 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).2

private theorem ec99905_9030_1_370 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_9030_1_55) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec99905_9030_1_22) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_99 ec99905_9030_1_89) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_313 e (ec99905_9030_1_315 e)

private theorem ec99905_9030_1_371 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_99 ec99905_9030_1_89) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_370 e OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2

private theorem ec99905_9030_1_372 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.mul (Nat.succ (nat_lit 99)) ec99905_9030_1_146) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_227 e ec99905_9030_1_146 Bool.false (nat_lit 99) (ec99905_9030_1_369 e)

private theorem ec99905_9030_1_373 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) ec99905_9030_1_205 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_206 ec99905_9030_1_205) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_233 e ec99905_9030_1_206 ec99905_9030_1_205 Bool.false Bool.false (ec99905_9030_1_367 e)

private theorem ec99905_9030_1_374 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.mul (Nat.succ (nat_lit 850)) ec99905_9030_1_145) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_227 e ec99905_9030_1_145 Bool.true (nat_lit 850) (ec99905_9030_1_371 e)

private theorem ec99905_9030_1_375 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) ec99905_9030_1_163 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_149 ec99905_9030_1_163) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_233 e ec99905_9030_1_149 ec99905_9030_1_163 Bool.false Bool.false (ec99905_9030_1_372 e)

private theorem ec99905_9030_1_376 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_9030_1_81 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9030_1_67 e) (ec99905_9030_1_16 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_109 ec99905_9030_1_164) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_283 e (ec99905_9030_1_345 e)

private theorem ec99905_9030_1_377 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_177 ec99905_9030_1_180) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_338 e (ec99905_9030_1_300 e)

private theorem ec99905_9030_1_378 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_109 ec99905_9030_1_164) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9030_1_376 e ((ec99905_9030_1_73 e).2.2.2.2.2.2.2.2.2.2.1 ((ec99905_9030_1_73 e).1 ((ec99905_9030_1_44 e).1 (ec99905_9030_1_115 e ec_h0)) (ec99905_9030_1_43 e ec_h0)))

private theorem ec99905_9030_1_379 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) ec99905_9030_1_153 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_148 ec99905_9030_1_153) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_233 e ec99905_9030_1_148 ec99905_9030_1_153 Bool.true Bool.false (ec99905_9030_1_374 e)

private theorem ec99905_9030_1_380 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.mul (Nat.succ (nat_lit 25599)) ec99905_9030_1_186) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9030_1_227 e ec99905_9030_1_186 Bool.false (nat_lit 25599) (ec99905_9030_1_378 e ec_h0)

private theorem ec99905_9030_1_381 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) ec99905_9030_1_211 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_187 ec99905_9030_1_211) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9030_1_233 e ec99905_9030_1_187 ec99905_9030_1_211 Bool.false Bool.false (ec99905_9030_1_380 e ec_h0)

private theorem ec99905_9030_1_382 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec99905_9030_1_66 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9030_1_60 e) ec99905_9030_1_30) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_122 ec99905_9030_1_152) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_270 e (ec99905_9030_1_363 e)

private theorem ec99905_9030_1_383 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_122 ec99905_9030_1_152) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_382 e ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec99905_9030_1_60 e)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec99905_9030_1_20 e) ec99905_9030_1_17 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 500))).1)

private theorem ec99905_9030_1_384 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.mul (Nat.succ (nat_lit 204799)) ec99905_9030_1_184) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_227 e ec99905_9030_1_184 Bool.true (nat_lit 204799) (ec99905_9030_1_383 e)

private theorem ec99905_9030_1_385 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_192 ec99905_9030_1_198) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9030_1_359 e ec_h0 (ec99905_9030_1_335 e ec_h0)

private theorem ec99905_9030_1_386 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_175 ec99905_9030_1_200) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_343 e (ec99905_9030_1_377 e)

private theorem ec99905_9030_1_387 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_149 ec99905_9030_1_163) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9030_1_375 e (ec99905_9030_1_351 e ec_h0)

private theorem ec99905_9030_1_388 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_156 ec99905_9030_1_150) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_358 e (ec99905_9030_1_366 e)

private theorem ec99905_9030_1_389 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) ec99905_9030_1_210 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_195 ec99905_9030_1_210) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_233 e ec99905_9030_1_195 ec99905_9030_1_210 Bool.false Bool.false (ec99905_9030_1_388 e)

private theorem ec99905_9030_1_390 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_169 ec99905_9030_1_185) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9030_1_344 e ec_h0 (ec99905_9030_1_384 e)

private theorem ec99905_9030_1_391 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) ec99905_9030_1_215 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_202 ec99905_9030_1_215) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9030_1_233 e ec99905_9030_1_202 ec99905_9030_1_215 Bool.true Bool.false (ec99905_9030_1_390 e ec_h0)

private theorem ec99905_9030_1_392 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_148 ec99905_9030_1_153) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_379 e (ec99905_9030_1_362 e)

private theorem ec99905_9030_1_393 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_170 ec99905_9030_1_197) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9030_1_334 e (ec99905_9030_1_387 e ec_h0)

private theorem ec99905_9030_1_394 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_187 ec99905_9030_1_211) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9030_1_381 e ec_h0 (ec99905_9030_1_385 e ec_h0)

private theorem ec99905_9030_1_395 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_206 ec99905_9030_1_205) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9030_1_373 e (ec99905_9030_1_393 e ec_h0)

private theorem ec99905_9030_1_396 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) ec99905_9030_1_238 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_219 ec99905_9030_1_238) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9030_1_233 e ec99905_9030_1_219 ec99905_9030_1_238 Bool.false Bool.true (ec99905_9030_1_395 e ec_h0)

private theorem ec99905_9030_1_397 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_195 ec99905_9030_1_210) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_389 e (ec99905_9030_1_386 e)

private theorem ec99905_9030_1_398 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_202 ec99905_9030_1_215) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9030_1_391 e ec_h0 (ec99905_9030_1_394 e ec_h0)

private theorem ec99905_9030_1_399 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_219 ec99905_9030_1_238) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9030_1_396 e ec_h0 (ec99905_9030_1_398 e ec_h0)

private theorem ec99905_9030_1_400 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec99905_9030_1_77 e) (ec99905_9030_1_118 e)) → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (h : Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec99905_9030_1_77 e) (ec99905_9030_1_118 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 5529824084718000) ec99905_9030_1_83 (ec99905_9030_1_221 e) (Nat.add ec99905_9030_1_239 ec99905_9030_1_240) (ec99905_9030_1_233 e ec99905_9030_1_239 ec99905_9030_1_240 Bool.true Bool.true (ec99905_9030_1_233 e ec99905_9030_1_208 ec99905_9030_1_216 Bool.true Bool.false (ec99905_9030_1_233 e ec99905_9030_1_188 ec99905_9030_1_191 Bool.true Bool.true (ec99905_9030_1_233 e ec99905_9030_1_176 ec99905_9030_1_97 Bool.true Bool.true (ec99905_9030_1_227 e ec99905_9030_1_172 Bool.true (nat_lit 25599) (ec99905_9030_1_318 e (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec99905_9030_1_119 e) (ec99905_9030_1_77 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec99905_9030_1_77 e) (ec99905_9030_1_118 e) h) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 44) ec99905_9030_1_19 (ec99905_9030_1_154 e) (Nat.add ec99905_9030_1_38 ec99905_9030_1_50) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_9030_1_119 e) (nat_lit 0) (ec99905_9030_1_25 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec99905_9030_1_162 e)) (ec99905_9030_1_161 e (nat_lit 1) (ec99905_9030_1_119 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) (ec99905_9030_1_204 e)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_9030_1_162 e) ec99905_9030_1_38 ec99905_9030_1_50 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99905_9030_1_162 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_9030_1_78 e) (nat_lit 0) ec99905_9030_1_33 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec99905_9030_1_162 e)) (ec99905_9030_1_159 e ec99905_9030_1_4 (ec99905_9030_1_78 e) (ec99905_9030_1_127 e) (ec99905_9030_1_160 e)) (ec99905_9030_1_166 e ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec99905_9030_1_162 e) (ec99905_9030_1_78 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec99905_9030_1_119 e)) ec99905_9030_1_36 ec99905_9030_1_34 (ec99905_9030_1_161 e ec99905_9030_1_4 (ec99905_9030_1_78 e) (ec99905_9030_1_127 e) (ec99905_9030_1_160 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_9030_1_162 e) (ec99905_9030_1_119 e) ec99905_9030_1_26 (nat_lit 10) (ec99905_9030_1_159 e (nat_lit 1) (ec99905_9030_1_119 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) (ec99905_9030_1_204 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec99905_9030_1_119 e) (ec99905_9030_1_78 e) Bool.false (nat_lit 1) (nat_lit 9) (ec99905_9030_1_144 e)))))))) (ec99905_9030_1_326 e)) (ec99905_9030_1_392 e)) (ec99905_9030_1_397 e)) (ec99905_9030_1_399 e ec_h0)) ((by decide +kernel))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma dye_le_oai {a : ℝ} (h : a ≤ e.cap) :
    e.dye a ≤ e.quota := by
  have hb : e.bits ≤ e.quota / 10 := e.bit_size.trans
    (by 
          exact (by rename_i ec_h0; exact (@Classical.byContradiction (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec99905_9030_1_77 e) (ec99905_9030_1_118 e)) (ec99905_9030_1_400 e ec_h0))))
  unfold dye; linarith [e.toll_le h, e.quota_pos]

/-! ## Terminal compilation -/

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

theorem solution : type_of% @OAI.NumberTheory.Transcendence.Mobile.Layout.dye_le_oai := @OAI.NumberTheory.Transcendence.Mobile.Layout.dye_le_oai
