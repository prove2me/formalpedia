-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.Mobile.Layout.setup_valid
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-15T14:40:31.822667+00:00
-- url     : https://prove2.me/submissions/a6e28b6c-767b-46a8-b31f-ce855510a6db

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
import Definitions.hex_08.hex_9f.Def_OAIQ840LP004
import Definitions.hex_2e.hex_cc.Def_OAIQ840LP006
import Theorems.hex_60.hex_8b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_natLe
import Theorems.hex_42.hex_fc.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_natLt
import Theorems.hex_37.hex_67.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_realNLe
import Theorems.hex_2c.hex_60.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_add
import Theorems.hex_70.hex_8e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_dist
import Theorems.hex_95.hex_f0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_join
import Theorems.hex_bc.hex_78.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_left
import Theorems.hex_92.hex_31.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_merge
import Theorems.hex_67.hex_d9.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_right
import Theorems.hex_87.hex_03.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_scale
import Theorems.hex_64.hex_99.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_single
import Theorems.hex_7c.hex_64.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_takeL
import Theorems.hex_d3.hex_74.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_takeR
import Theorems.hex_46.hex_87.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addM
import Theorems.hex_92.hex_bf.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addP
import Theorems.hex_4b.hex_2d.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomM
import Theorems.hex_de.hex_ab.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomP
import Theorems.hex_d5.hex_06.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_concludeLE
import Theorems.hex_c7.hex_a6.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_concludeLT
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
import Theorems.hex_cc.hex_39.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_zeroP
import Theorems.hex_1f.hex_e4.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Project_posLe
import Theorems.hex_4c.hex_a2.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_eqGe
import Theorems.hex_76.hex_22.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_eqLe
import Theorems.hex_05.hex_5e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_notLe
import Theorems.hex_39.hex_b6.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_weaken
import Theorems.hex_aa.hex_6f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_K2
import Theorems.hex_98.hex_1e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_Kproduct
import Theorems.hex_fc.hex_88.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_enclose
import Theorems.hex_dd.hex_3e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_left
import Theorems.hex_72.hex_64.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_lift
import Theorems.hex_57.hex_98.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_linear
import Theorems.hex_ef.hex_57.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_nat
import Theorems.hex_a2.hex_8e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_zeroLinear
import Theorems.hex_ce.hex_47.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_add_rule
import Theorems.hex_1b.hex_29.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_compareLe
import Theorems.hex_2e.hex_f1.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_compareLt
import Theorems.hex_9d.hex_3b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_exp_false
import Theorems.hex_10.hex_80.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_one_rule
import Theorems.hex_21.hex_b4.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_rules
import Theorems.hex_73.hex_f9.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_two_false
import Theorems.hex_a9.hex_3b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_mul_rules
import Theorems.hex_b6.hex_21.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_nat_add
import Theorems.hex_29.hex_e7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_nat_rules
import Theorems.hex_f9.hex_06.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_npowLit
import Theorems.hex_7f.hex_cf.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_one_rule
import Theorems.hex_43.hex_75.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEven
import Theorems.hex_83.hex_be.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEvenRules
import Theorems.hex_8e.hex_45.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_pow_rules
import Theorems.hex_48.hex_7e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_weak_le
import Theorems.hex_85.hex_8f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainSW
import Theorems.hex_28.hex_e7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainWS
import Theorems.hex_7d.hex_26.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainWW
import Theorems.hex_7c.hex_c5.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLe
import Theorems.hex_6f.hex_c7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLt
import Theorems.hex_f4.hex_48.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_revEq
import Theorems.hex_e4.hex_c8.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_revLe
import Theorems.hex_ec.hex_55.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_skipGuard
import Theorems.hex_d1.hex_c7.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_bScale
import Theorems.hex_40.hex_9d.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_idle_size
import Theorems.hex_b7.hex_a6.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_kScale
import Theorems.hex_26.hex_af.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_large

section
-- module Solutions.OAIQ840LP.Transcendence_Arith_Scl_Generate
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Generating the log-linear diagram for `scl`

Given real comparisons, introduce LP variables for real expressions occurring
in them and for auxiliary expressions including logarithms. Add guarded
linear constraints (rules) by applying theorems about supported operations.

* `Gen.M`: builder monad. Intern real expressions as variables. Some light
  head normalization by *definitional* equality. Otherwise syntactic,
  except that definitional equality is also tried on apparent matches up to
  implicit/proof arguments.
* `lemmaAt`: apply rule theorem(s) based on the syntax. We assume standard
  instances, numerals etc. Proof checking up to Lean as usual.
* `visit`: emit rules based on the syntax, which can introduce more terms.
  E.g., a product will generally introduce logs — important for cancellation
  across inequalities with common factors. `close`: breadth-first expansion.
* Numerical coefficients: recognize some syntax trees as syntactically
  evaluating to rational numbers and shortcut this expansion (for speed
  and simplicity). In particular, multiplying by the coefficient gives
  a linear equation, recorded without conditions or auxiliary quantities.
  Preserve the log aspect too, with approximation of logs of constants.
* `deepen`: heuristically add more logs, increasing coverage where log
  cuts could help.
* `Monomial`: short AC product keys with proofs.
* `Expand`:
  * lift "rewrites" such as x = y + z (a rule on linear terms, possibly
    guarded) to products: from a product involving x add the corresponding
    products involving y and z, and a rule by distributivity. Don't go
    for full expansion; do some of it when it seems affordable.
  * create explicit "gap" terms (`gapsFor`), especially for asymptotics
    with exponents known strictly ordered. E.g., with a < b, this can
    help show that b log x beats a log x by a lot.
-/


/-!
# Distributivity

The diagram already supports scale-separated inequalities through
logs even without using distributivity explicitly. Here we target
tighter ones and exact cancellation, by lifting linear relations
to products. A particularly important case: the law of exponents
`L(x^(a+b)) = (a+b)*Lx = a*Lx + b*Lx`.
-/

namespace OAI.NumberTheory.Transcendence.Arith.Scl.Monomial

section

namespace Proof

theorem rfl' (x : ℝ) : x = x := rfl

end Proof

end
end OAI.NumberTheory.Transcendence.Arith.Scl.Monomial
end

section
-- module Solutions.OAIQ840LP.Transcendence_Mobile_Scales
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.zhatFact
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

omit [Big e] in
lemma idle_pos : 0 < Fintype.card e.Idle := Fintype.card_pos

private theorem ec99905_1801_1_2 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ @OAI.NumberTheory.Transcendence.Mobile.Layout.large e ec_h0

private theorem ec99905_1801_1_19 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false (nat_lit 0)

private theorem ec99905_1801_1_54 :
    ∀ (b c : Real), @LE.le Real Real.instLE ec99905_1801_1_41 b → @LE.le Real Real.instLE b c → @LE.le Real Real.instLE ec99905_1801_1_41 c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWW ec99905_1801_1_41

private theorem ec99905_1801_1_98 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_1801_1_22 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_1801_1_22 e) ec99905_1801_1_20)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_1801_1_22 e) ec99905_1801_1_20)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec99905_1801_1_20 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1801_1_22 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_1801_1_22 e) → @LE.le Real Real.instLE (ec99905_1801_1_22 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_1801_1_22 e) ec99905_1801_1_20) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec99905_1801_1_22 e) ec99905_1801_1_20 ((by decide +kernel))).2

private theorem ec99905_1801_1_109 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_1801_1_22 e) ec99905_1801_1_20)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec99905_1801_1_20 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1801_1_22 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_1801_1_98 e).2.1

private theorem ec99905_1801_1_121 :
    And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp ec99905_1801_1_114)) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp ec99905_1801_1_114)) ec99905_1801_1_114) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false ec99905_1801_1_114

private theorem ec99905_1801_1_123 :
    @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp ec99905_1801_1_114) :=
  ec99905_1801_1_121.1

private theorem ec99905_1801_1_124 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp ec99905_1801_1_114)) ec99905_1801_1_114 :=
  ec99905_1801_1_121.2

private theorem ec99905_1801_1_160 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec99905_1801_1_114) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 100) ec99905_1801_1_25)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec99905_1801_1_114 ec99905_1801_1_25 Bool.false (nat_lit 100) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 100))

private theorem ec99905_1801_1_174 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec99905_1801_1_18 ec99905_1801_1_165 ec99905_1801_1_18 ec99905_1801_1_165 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 404) ec99905_1801_1_18 ec99905_1801_1_165

private theorem ec99905_1801_1_175 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec99905_1801_1_18 ec99905_1801_1_165 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec99905_1801_1_18 ec99905_1801_1_165) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_1801_1_18 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 404) ec99905_1801_1_18 ec99905_1801_1_165

private theorem ec99905_1801_1_176 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec99905_1801_1_18 ec99905_1801_1_165 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec99905_1801_1_18 ec99905_1801_1_165) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_1801_1_18 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 404) ec99905_1801_1_18 ec99905_1801_1_165

private theorem ec99905_1801_1_181 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec99905_1801_1_15 ec99905_1801_1_167 ec99905_1801_1_15 ec99905_1801_1_167 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 680) ec99905_1801_1_15 ec99905_1801_1_167

private theorem ec99905_1801_1_182 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec99905_1801_1_15 ec99905_1801_1_167 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec99905_1801_1_15 ec99905_1801_1_167) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_1801_1_15 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 680) ec99905_1801_1_15 ec99905_1801_1_167

private theorem ec99905_1801_1_184 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec99905_1801_1_15 ec99905_1801_1_167 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec99905_1801_1_15 ec99905_1801_1_167) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_1801_1_15 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 680) ec99905_1801_1_15 ec99905_1801_1_167

private theorem ec99905_1801_1_186 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_1801_1_185 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_1801_1_185 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec99905_1801_1_185

private theorem ec99905_1801_1_187 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_1801_1_185 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_1801_1_185 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec99905_1801_1_185

private theorem ec99905_1801_1_195 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_1801_1_122) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1801_1_22 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec99905_1801_1_122 (ec99905_1801_1_22 e) (ec99905_1801_1_2 e ec_h0) ec99905_1801_1_123

private theorem ec99905_1801_1_205 :
    @LE.le Real Real.instLE ec99905_1801_1_114 ec99905_1801_1_133 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec99905_1801_1_133 ec99905_1801_1_114 ec99905_1801_1_124

private theorem ec99905_1801_1_206 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1216) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1216) ec99905_1801_1_35 (ec99905_1801_1_201 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1216) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1216) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1216) ec99905_1801_1_35 (ec99905_1801_1_201 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_1801_1_35 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1216) ec99905_1801_1_35 (ec99905_1801_1_201 e)

private theorem ec99905_1801_1_207 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1216) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1216) ec99905_1801_1_35 (ec99905_1801_1_201 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1216) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1216) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1216) ec99905_1801_1_35 (ec99905_1801_1_201 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_1801_1_35 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1216) ec99905_1801_1_35 (ec99905_1801_1_201 e)

private theorem ec99905_1801_1_208 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1216) ec99905_1801_1_35 (ec99905_1801_1_201 e) ec99905_1801_1_35 (ec99905_1801_1_201 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1216) ec99905_1801_1_35 (ec99905_1801_1_201 e)

private theorem ec99905_1801_1_209 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1216) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1216) ec99905_1801_1_35 (ec99905_1801_1_201 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1216) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1216) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1216) ec99905_1801_1_35 (ec99905_1801_1_201 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1216) ec99905_1801_1_35 (ec99905_1801_1_201 e)

private theorem ec99905_1801_1_213 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1801_1_210 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1801_1_210 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_1801_1_210 e)

private theorem ec99905_1801_1_216 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_1801_1_22 e) ec99905_1801_1_20) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_1801_1_98 e).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_1801_1_122 (ec99905_1801_1_22 e) ec99905_1801_1_123 (ec99905_1801_1_2 e ec_h0))

private theorem ec99905_1801_1_225 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14640) ec99905_1801_1_53 (ec99905_1801_1_221 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14640) ec99905_1801_1_53 (ec99905_1801_1_221 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_1801_1_53 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 14640) ec99905_1801_1_53 (ec99905_1801_1_221 e)

private theorem ec99905_1801_1_226 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14640) ec99905_1801_1_53 (ec99905_1801_1_221 e) ec99905_1801_1_53 (ec99905_1801_1_221 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 14640) ec99905_1801_1_53 (ec99905_1801_1_221 e)

private theorem ec99905_1801_1_228 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14640) ec99905_1801_1_53 (ec99905_1801_1_221 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14640) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14640) ec99905_1801_1_53 (ec99905_1801_1_221 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 14640) ec99905_1801_1_53 (ec99905_1801_1_221 e)

private theorem ec99905_1801_1_229 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14640) ec99905_1801_1_53 (ec99905_1801_1_221 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14640) ec99905_1801_1_53 (ec99905_1801_1_221 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_1801_1_53 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 14640) ec99905_1801_1_53 (ec99905_1801_1_221 e)

private theorem ec99905_1801_1_230 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1801_1_227 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1801_1_227 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec99905_1801_1_227 e)

private theorem ec99905_1801_1_231 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1801_1_227 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1801_1_227 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_1801_1_227 e)

private theorem ec99905_1801_1_232 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1801_1_227 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1801_1_227 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1801_1_227 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99905_1801_1_227 e)

private theorem ec99905_1801_1_233 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1801_1_227 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1801_1_227 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1801_1_227 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_1801_1_227 e)

private theorem ec99905_1801_1_234 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1801_1_227 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1801_1_227 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1801_1_227 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec99905_1801_1_227 e)

private theorem ec99905_1801_1_235 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1801_1_227 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1801_1_227 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_1801_1_227 e)

private theorem ec99905_1801_1_239 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec99905_1801_1_18 ec99905_1801_1_165 ec99905_1801_1_0 ec99905_1801_1_67 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 404) ec99905_1801_1_18 ec99905_1801_1_165 ec99905_1801_1_0 ec99905_1801_1_114 ec99905_1801_1_67 ec99905_1801_1_174

private theorem ec99905_1801_1_240 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec99905_1801_1_15 ec99905_1801_1_167 ec99905_1801_1_11 ec99905_1801_1_65 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 680) ec99905_1801_1_15 ec99905_1801_1_167 ec99905_1801_1_11 ec99905_1801_1_128 ec99905_1801_1_65 ec99905_1801_1_181

private theorem ec99905_1801_1_249 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1216) ec99905_1801_1_35 (ec99905_1801_1_201 e) ec99905_1801_1_21 (ec99905_1801_1_170 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1801_1_209 e ec99905_1801_1_21 (ec99905_1801_1_38 e) (ec99905_1801_1_170 e) (ec99905_1801_1_208 e)

private theorem ec99905_1801_1_251 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42200) ec99905_1801_1_92 (ec99905_1801_1_248 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 42200) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 42200) ec99905_1801_1_92 (ec99905_1801_1_248 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_1801_1_92 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 42200) ec99905_1801_1_92 (ec99905_1801_1_248 e)

private theorem ec99905_1801_1_252 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42200) ec99905_1801_1_92 (ec99905_1801_1_248 e) ec99905_1801_1_92 (ec99905_1801_1_248 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 42200) ec99905_1801_1_92 (ec99905_1801_1_248 e)

private theorem ec99905_1801_1_253 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42200) ec99905_1801_1_92 (ec99905_1801_1_248 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 42200) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42200) ec99905_1801_1_92 (ec99905_1801_1_248 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 42200) ec99905_1801_1_92 (ec99905_1801_1_248 e)

private theorem ec99905_1801_1_254 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42200) ec99905_1801_1_92 (ec99905_1801_1_248 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 42200) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 42200) ec99905_1801_1_92 (ec99905_1801_1_248 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_1801_1_92 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 42200) ec99905_1801_1_92 (ec99905_1801_1_248 e)

private theorem ec99905_1801_1_256 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1801_1_255 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1801_1_255 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_1801_1_255 e)

private theorem ec99905_1801_1_257 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1801_1_255 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1801_1_255 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_1801_1_255 e)

private theorem ec99905_1801_1_258 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1801_1_255 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1801_1_255 e) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1801_1_255 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec99905_1801_1_255 e)

private theorem ec99905_1801_1_259 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1801_1_255 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1801_1_255 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec99905_1801_1_255 e)

private theorem ec99905_1801_1_260 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1801_1_255 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1801_1_255 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1801_1_255 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_1801_1_255 e)

private theorem ec99905_1801_1_261 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1801_1_255 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1801_1_255 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1801_1_255 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99905_1801_1_255 e)

private theorem ec99905_1801_1_262 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1801_1_255 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1801_1_255 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1801_1_255 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec99905_1801_1_255 e)

private theorem ec99905_1801_1_263 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73786976294838206512) ec99905_1801_1_77 (ec99905_1801_1_250 e) ec99905_1801_1_77 (ec99905_1801_1_250 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 73786976294838206512) ec99905_1801_1_77 (ec99905_1801_1_250 e)

private theorem ec99905_1801_1_264 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 73786976294838206512) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73786976294838206512) ec99905_1801_1_77 (ec99905_1801_1_250 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73786976294838206512) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 73786976294838206512) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 73786976294838206512) ec99905_1801_1_77 (ec99905_1801_1_250 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_1801_1_77 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 73786976294838206512) ec99905_1801_1_77 (ec99905_1801_1_250 e)

private theorem ec99905_1801_1_266 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 73786976294838206512) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73786976294838206512) ec99905_1801_1_77 (ec99905_1801_1_250 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73786976294838206512) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 73786976294838206512) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 73786976294838206512) ec99905_1801_1_77 (ec99905_1801_1_250 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_1801_1_77 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 73786976294838206512) ec99905_1801_1_77 (ec99905_1801_1_250 e)

private theorem ec99905_1801_1_267 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 73786976294838206512) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73786976294838206512) ec99905_1801_1_77 (ec99905_1801_1_250 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73786976294838206512) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 73786976294838206512) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73786976294838206512) ec99905_1801_1_77 (ec99905_1801_1_250 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 73786976294838206512) ec99905_1801_1_77 (ec99905_1801_1_250 e)

private theorem ec99905_1801_1_268 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1801_1_265 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1801_1_265 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1801_1_265 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_1801_1_265 e)

private theorem ec99905_1801_1_269 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1801_1_265 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1801_1_265 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_1801_1_265 e)

private theorem ec99905_1801_1_270 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1801_1_265 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1801_1_265 e) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1801_1_265 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec99905_1801_1_265 e)

private theorem ec99905_1801_1_271 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1801_1_265 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1801_1_265 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec99905_1801_1_265 e)

private theorem ec99905_1801_1_272 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1801_1_265 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1801_1_265 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1801_1_265 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99905_1801_1_265 e)

private theorem ec99905_1801_1_273 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1801_1_265 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1801_1_265 e) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1801_1_265 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec99905_1801_1_265 e)

private theorem ec99905_1801_1_275 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14640) ec99905_1801_1_53 (ec99905_1801_1_221 e) ec99905_1801_1_30 ec99905_1801_1_197 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1801_1_228 e ec99905_1801_1_30 (ec99905_1801_1_146 e) ec99905_1801_1_197 (ec99905_1801_1_226 e)

private theorem ec99905_1801_1_276 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1216) ec99905_1801_1_35 (ec99905_1801_1_201 e) ec99905_1801_1_6 ec99905_1801_1_66 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1801_1_209 e ec99905_1801_1_6 (ec99905_1801_1_146 e) ec99905_1801_1_66 (ec99905_1801_1_249 e)

private theorem ec99905_1801_1_277 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14640) ec99905_1801_1_53 (ec99905_1801_1_221 e) ec99905_1801_1_14 ec99905_1801_1_144 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1801_1_228 e ec99905_1801_1_14 ec99905_1801_1_128 ec99905_1801_1_144 (ec99905_1801_1_275 e)

private theorem ec99905_1801_1_278 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14640) ec99905_1801_1_53 (ec99905_1801_1_221 e) ec99905_1801_1_3 ec99905_1801_1_64 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1801_1_228 e ec99905_1801_1_3 ec99905_1801_1_43 ec99905_1801_1_64 (ec99905_1801_1_277 e)

private theorem ec99905_1801_1_279 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42200) ec99905_1801_1_92 (ec99905_1801_1_248 e) ec99905_1801_1_83 (ec99905_1801_1_245 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1801_1_253 e ec99905_1801_1_83 (ec99905_1801_1_60 e) (ec99905_1801_1_245 e) (ec99905_1801_1_252 e)

private theorem ec99905_1801_1_280 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73786976294838206512) ec99905_1801_1_77 (ec99905_1801_1_250 e) ec99905_1801_1_69 (ec99905_1801_1_244 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1801_1_267 e ec99905_1801_1_69 (ec99905_1801_1_163 e) (ec99905_1801_1_244 e) (ec99905_1801_1_263 e)

private theorem ec99905_1801_1_281 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14640) ec99905_1801_1_53 (ec99905_1801_1_221 e)) ec99905_1801_1_25 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_1801_1_53 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1801_1_225 e (nat_lit 1) ec99905_1801_1_25 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 14640)) (ec99905_1801_1_278 e)

private theorem ec99905_1801_1_282 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 42200) ec99905_1801_1_92 (ec99905_1801_1_248 e)) (ec99905_1801_1_38 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_1801_1_92 ec99905_1801_1_63) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1801_1_251 e ec99905_1801_1_63 (ec99905_1801_1_38 e) (ec99905_1801_1_241 e) (ec99905_1801_1_279 e)

private theorem ec99905_1801_1_283 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42200) ec99905_1801_1_92 (ec99905_1801_1_248 e) ec99905_1801_1_63 (ec99905_1801_1_241 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1801_1_253 e ec99905_1801_1_63 (ec99905_1801_1_38 e) (ec99905_1801_1_241 e) (ec99905_1801_1_279 e)

private theorem ec99905_1801_1_284 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73786976294838206512) ec99905_1801_1_77 (ec99905_1801_1_250 e) ec99905_1801_1_57 (ec99905_1801_1_238 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1801_1_267 e ec99905_1801_1_57 ec99905_1801_1_114 (ec99905_1801_1_238 e) (ec99905_1801_1_280 e)

private theorem ec99905_1801_1_285 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42200) ec99905_1801_1_92 (ec99905_1801_1_248 e) ec99905_1801_1_56 ec99905_1801_1_224 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1801_1_253 e ec99905_1801_1_56 (ec99905_1801_1_146 e) ec99905_1801_1_224 (ec99905_1801_1_283 e)

private theorem ec99905_1801_1_286 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73786976294838206512) ec99905_1801_1_77 (ec99905_1801_1_250 e) ec99905_1801_1_28 (ec99905_1801_1_199 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1801_1_267 e ec99905_1801_1_28 (ec99905_1801_1_192 e) (ec99905_1801_1_199 e) (ec99905_1801_1_284 e)

private theorem ec99905_1801_1_287 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42200) ec99905_1801_1_92 (ec99905_1801_1_248 e) ec99905_1801_1_34 ec99905_1801_1_212 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1801_1_253 e ec99905_1801_1_34 ec99905_1801_1_114 ec99905_1801_1_212 (ec99905_1801_1_285 e)

private theorem ec99905_1801_1_288 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 73786976294838206512) ec99905_1801_1_77 (ec99905_1801_1_250 e)) (ec99905_1801_1_136 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_1801_1_77 ec99905_1801_1_13) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1801_1_266 e ec99905_1801_1_13 (ec99905_1801_1_136 e) (ec99905_1801_1_143 e) (ec99905_1801_1_286 e)

private theorem ec99905_1801_1_289 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73786976294838206512) ec99905_1801_1_77 (ec99905_1801_1_250 e) ec99905_1801_1_13 (ec99905_1801_1_143 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1801_1_267 e ec99905_1801_1_13 (ec99905_1801_1_136 e) (ec99905_1801_1_143 e) (ec99905_1801_1_286 e)

private theorem ec99905_1801_1_290 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73786976294838206512) ec99905_1801_1_77 (ec99905_1801_1_250 e) ec99905_1801_1_1 ec99905_1801_1_70 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1801_1_267 e ec99905_1801_1_1 (ec99905_1801_1_44 e) ec99905_1801_1_70 (ec99905_1801_1_289 e)

private theorem ec99905_1801_1_291 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 73786976294838206512) ec99905_1801_1_77 (ec99905_1801_1_250 e)) (ec99905_1801_1_44 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_1801_1_77 ec99905_1801_1_1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1801_1_266 e ec99905_1801_1_1 (ec99905_1801_1_44 e) ec99905_1801_1_70 (ec99905_1801_1_289 e)

private theorem ec99905_1801_1_292 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42200) ec99905_1801_1_92 (ec99905_1801_1_248 e) ec99905_1801_1_16 ec99905_1801_1_166 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1801_1_253 e ec99905_1801_1_16 ec99905_1801_1_133 ec99905_1801_1_166 (ec99905_1801_1_287 e)

private theorem ec99905_1801_1_293 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 73786976294838206512) ec99905_1801_1_77 (ec99905_1801_1_250 e)) ec99905_1801_1_25 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_1801_1_77 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1801_1_266 e (nat_lit 1) ec99905_1801_1_25 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 73786976294838206512)) (ec99905_1801_1_290 e)

private theorem ec99905_1801_1_294 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42200) ec99905_1801_1_92 (ec99905_1801_1_248 e) ec99905_1801_1_12 ec99905_1801_1_75 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1801_1_253 e ec99905_1801_1_12 ec99905_1801_1_128 ec99905_1801_1_75 (ec99905_1801_1_292 e)

private theorem ec99905_1801_1_295 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 42200) ec99905_1801_1_92 (ec99905_1801_1_248 e)) ec99905_1801_1_25 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_1801_1_92 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1801_1_251 e (nat_lit 1) ec99905_1801_1_25 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 42200)) (ec99905_1801_1_294 e)

private theorem ec99905_1801_1_296 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT ec99905_1801_1_161 (ec99905_1801_1_146 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 14640) ec99905_1801_1_53 (ec99905_1801_1_221 e) (Nat.add ec99905_1801_1_198 ec99905_1801_1_193) ec99905_1801_1_161 (ec99905_1801_1_146 e) (Nat.add ec99905_1801_1_82 ec99905_1801_1_104) (ec99905_1801_1_61 ec99905_1801_1_30) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec99905_1801_1_227 e) ec99905_1801_1_43 ec99905_1801_1_139 ec99905_1801_1_82 ec99905_1801_1_104 (ec99905_1801_1_225 e ec99905_1801_1_3 ec99905_1801_1_43 ec99905_1801_1_64 (ec99905_1801_1_277 e)) (ec99905_1801_1_235 e ec99905_1801_1_128 ec99905_1801_1_91 (nat_lit 64) (ec99905_1801_1_225 e ec99905_1801_1_14 ec99905_1801_1_128 ec99905_1801_1_144 (ec99905_1801_1_275 e)))) (ec99905_1801_1_229 e ec99905_1801_1_30 (ec99905_1801_1_146 e) ec99905_1801_1_197 (ec99905_1801_1_226 e)) (nat_lit 9) ((by decide +kernel)) (ec99905_1801_1_233 e ec99905_1801_1_198 ec99905_1801_1_193 Bool.true Bool.true (ec99905_1801_1_233 e ec99905_1801_1_110 ec99905_1801_1_162 Bool.false Bool.true (ec99905_1801_1_230 e ec99905_1801_1_94 Bool.false (nat_lit 9) (ec99905_1801_1_234 e ec99905_1801_1_43 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_1801_1_80 (nat_lit 0) (ec99905_1801_1_229 e ec99905_1801_1_3 ec99905_1801_1_43 ec99905_1801_1_64 (ec99905_1801_1_277 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec99905_1801_1_227 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec99905_1801_1_43 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)))) (ec99905_1801_1_230 e ec99905_1801_1_158 Bool.true (nat_lit 63) (ec99905_1801_1_232 e ec99905_1801_1_138 ec99905_1801_1_42 ec99905_1801_1_106 ec99905_1801_1_78 (ec99905_1801_1_231 e ec99905_1801_1_128 ec99905_1801_1_88 (nat_lit 10) (ec99905_1801_1_229 e ec99905_1801_1_14 ec99905_1801_1_128 ec99905_1801_1_144 (ec99905_1801_1_275 e))) (ec99905_1801_1_235 e ec99905_1801_1_25 ec99905_1801_1_73 (nat_lit 7) (ec99905_1801_1_281 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 680) ec99905_1801_1_15 ec99905_1801_1_167 (Nat.add ec99905_1801_1_68 ec99905_1801_1_48) ec99905_1801_1_138 ec99905_1801_1_42 (Nat.mul (nat_lit 10) ec99905_1801_1_50) (Nat.mul (nat_lit 7) ec99905_1801_1_32) (ec99905_1801_1_186 ec99905_1801_1_128 ec99905_1801_1_50 (nat_lit 10) (ec99905_1801_1_184 ec99905_1801_1_11 ec99905_1801_1_128 ec99905_1801_1_65 ec99905_1801_1_181)) (ec99905_1801_1_187 ec99905_1801_1_25 ec99905_1801_1_32 (nat_lit 7) (ec99905_1801_1_182 (nat_lit 1) ec99905_1801_1_25 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec99905_1801_1_240)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec99905_1801_1_185 ec99905_1801_1_134 ec99905_1801_1_37 ec99905_1801_1_68 ec99905_1801_1_48 (ec99905_1801_1_187 ec99905_1801_1_128 ec99905_1801_1_49 (nat_lit 100) (ec99905_1801_1_182 ec99905_1801_1_11 ec99905_1801_1_128 ec99905_1801_1_65 ec99905_1801_1_181)) (ec99905_1801_1_186 ec99905_1801_1_25 ec99905_1801_1_33 (nat_lit 70) (ec99905_1801_1_184 (nat_lit 1) ec99905_1801_1_25 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec99905_1801_1_240)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2))))) (ec99905_1801_1_233 e ec99905_1801_1_164 ec99905_1801_1_96 Bool.false Bool.true (ec99905_1801_1_230 e ec99905_1801_1_159 Bool.false (nat_lit 9) (ec99905_1801_1_234 e ec99905_1801_1_39 (ec99905_1801_1_146 e) ec99905_1801_1_79 ec99905_1801_1_101 (ec99905_1801_1_231 e ec99905_1801_1_25 ec99905_1801_1_72 (nat_lit 300) (ec99905_1801_1_229 e (nat_lit 1) ec99905_1801_1_25 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 14640)) (ec99905_1801_1_278 e))) (ec99905_1801_1_225 e ec99905_1801_1_30 (ec99905_1801_1_146 e) ec99905_1801_1_197 (ec99905_1801_1_226 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 1216) ec99905_1801_1_35 (ec99905_1801_1_201 e) (Nat.add ec99905_1801_1_154 ec99905_1801_1_151) ec99905_1801_1_39 (ec99905_1801_1_146 e) (Nat.mul (nat_lit 300) ec99905_1801_1_55) (ec99905_1801_1_40 ec99905_1801_1_6) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_1801_1_210 e) ec99905_1801_1_25 ec99905_1801_1_55 (nat_lit 300) (ec99905_1801_1_207 e (nat_lit 1) ec99905_1801_1_25 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1216)) (ec99905_1801_1_276 e))) (ec99905_1801_1_206 e ec99905_1801_1_6 (ec99905_1801_1_146 e) ec99905_1801_1_66 (ec99905_1801_1_249 e)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_1801_1_210 e) ec99905_1801_1_154 ec99905_1801_1_151 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec99905_1801_1_210 e) ec99905_1801_1_145 Bool.false (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec99905_1801_1_210 e) ec99905_1801_1_41 (ec99905_1801_1_38 e) ec99905_1801_1_71 ec99905_1801_1_81 (ec99905_1801_1_213 e ec99905_1801_1_25 ec99905_1801_1_58 (nat_lit 100) (ec99905_1801_1_206 e (nat_lit 1) ec99905_1801_1_25 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1216)) (ec99905_1801_1_276 e))) (ec99905_1801_1_207 e ec99905_1801_1_21 (ec99905_1801_1_38 e) (ec99905_1801_1_170 e) (ec99905_1801_1_208 e)) (ec99905_1801_1_54 ec99905_1801_1_133 (ec99905_1801_1_38 e) (ec99905_1801_1_54 ec99905_1801_1_114 ec99905_1801_1_133 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec99905_1801_1_114 ec99905_1801_1_41 ec99905_1801_1_160) ec99905_1801_1_205) (ec99905_1801_1_195 e ec_h0)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec99905_1801_1_210 e) (ec99905_1801_1_59 e) (ec99905_1801_1_146 e) ec99905_1801_1_89 ec99905_1801_1_74 (ec99905_1801_1_213 e (ec99905_1801_1_38 e) ec99905_1801_1_84 (nat_lit 3) (ec99905_1801_1_206 e ec99905_1801_1_21 (ec99905_1801_1_38 e) (ec99905_1801_1_170 e) (ec99905_1801_1_208 e))) (ec99905_1801_1_207 e ec99905_1801_1_6 (ec99905_1801_1_146 e) ec99905_1801_1_66 (ec99905_1801_1_249 e)) (ec99905_1801_1_109 e)))))) (ec99905_1801_1_230 e ec99905_1801_1_85 Bool.true (nat_lit 2551) (ec99905_1801_1_232 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_1801_1_25 (nat_lit 0) ec99905_1801_1_73 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec99905_1801_1_227 e)) (ec99905_1801_1_281 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))))

private theorem ec99905_1801_1_297 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec99905_1801_1_136 e) ec99905_1801_1_46 → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec99905_1801_1_136 e) ec99905_1801_1_46) (ec99905_1801_1_146 e) ec99905_1801_1_161 (ec99905_1801_1_19 (nat_lit 64) (ec99905_1801_1_136 e) ec99905_1801_1_25 (ec99905_1801_1_216 e ec_h0)) (ec99905_1801_1_296 e ec_h0)

private theorem ec99905_1801_1_298 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT ec99905_1801_1_46 (ec99905_1801_1_136 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec99905_1801_1_136 e) ec99905_1801_1_46 (ec99905_1801_1_297 e ec_h0)

private theorem ec99905_1801_1_299 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1801_1_265 e) (Nat.add ec99905_1801_1_108 ec99905_1801_1_111) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_1801_1_272 e ec99905_1801_1_46 (ec99905_1801_1_136 e) ec99905_1801_1_108 ec99905_1801_1_111 (ec99905_1801_1_269 e ec99905_1801_1_25 ec99905_1801_1_90 (nat_lit 18446744073709551616) (ec99905_1801_1_264 e (nat_lit 1) ec99905_1801_1_25 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 73786976294838206512)) (ec99905_1801_1_290 e))) (ec99905_1801_1_288 e) (ec99905_1801_1_298 e ec_h0)

private theorem ec99905_1801_1_300 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1801_1_255 e) (Nat.add ec99905_1801_1_218 ec99905_1801_1_223) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_1801_1_260 e ec99905_1801_1_218 ec99905_1801_1_223 Bool.true Bool.true (ec99905_1801_1_260 e ec99905_1801_1_196 ec99905_1801_1_132 Bool.false Bool.true (ec99905_1801_1_259 e ec99905_1801_1_191 Bool.false (nat_lit 99) (ec99905_1801_1_262 e ec99905_1801_1_133 (ec99905_1801_1_38 e) ec99905_1801_1_127 ec99905_1801_1_153 (ec99905_1801_1_254 e ec99905_1801_1_16 ec99905_1801_1_133 ec99905_1801_1_166 (ec99905_1801_1_287 e)) (ec99905_1801_1_282 e) (ec99905_1801_1_195 e ec_h0))) (ec99905_1801_1_259 e ec99905_1801_1_116 Bool.true (nat_lit 9929) (ec99905_1801_1_261 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_1801_1_25 (nat_lit 0) ec99905_1801_1_107 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec99905_1801_1_255 e)) (ec99905_1801_1_295 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (ec99905_1801_1_260 e ec99905_1801_1_173 ec99905_1801_1_190 Bool.true Bool.false (ec99905_1801_1_261 e ec99905_1801_1_134 ec99905_1801_1_37 ec99905_1801_1_130 ec99905_1801_1_119 (ec99905_1801_1_256 e ec99905_1801_1_128 ec99905_1801_1_115 (nat_lit 100) (ec99905_1801_1_254 e ec99905_1801_1_12 ec99905_1801_1_128 ec99905_1801_1_75 (ec99905_1801_1_292 e))) (ec99905_1801_1_257 e ec99905_1801_1_25 ec99905_1801_1_107 (nat_lit 70) (ec99905_1801_1_295 e)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2) (ec99905_1801_1_259 e ec99905_1801_1_188 Bool.false (nat_lit 99) (ec99905_1801_1_258 e ec99905_1801_1_114 ec99905_1801_1_133 ec99905_1801_1_140 ec99905_1801_1_131 (ec99905_1801_1_254 e ec99905_1801_1_34 ec99905_1801_1_114 ec99905_1801_1_212 (ec99905_1801_1_285 e)) (ec99905_1801_1_251 e ec99905_1801_1_16 ec99905_1801_1_133 ec99905_1801_1_166 (ec99905_1801_1_287 e)) ec99905_1801_1_124)))

private theorem ec99905_1801_1_301 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1801_1_255 e) ec99905_1801_1_274 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1801_1_255 e) (Nat.add ec99905_1801_1_247 ec99905_1801_1_274) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_1801_1_260 e ec99905_1801_1_247 ec99905_1801_1_274 Bool.true Bool.false (ec99905_1801_1_300 e ec_h0)

private theorem ec99905_1801_1_302 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1801_1_265 e) (Nat.add ec99905_1801_1_217 ec99905_1801_1_168) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_1801_1_268 e ec99905_1801_1_217 ec99905_1801_1_168 Bool.false Bool.true (ec99905_1801_1_271 e ec99905_1801_1_214 Bool.false (nat_lit 1) (ec99905_1801_1_273 e (ec99905_1801_1_163 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99905_1801_1_114 (ec99905_1801_1_44 e)) ec99905_1801_1_149 ec99905_1801_1_169 (ec99905_1801_1_264 e ec99905_1801_1_69 (ec99905_1801_1_163 e) (ec99905_1801_1_244 e) (ec99905_1801_1_263 e)) (ec99905_1801_1_270 e ec99905_1801_1_114 (ec99905_1801_1_44 e) ec99905_1801_1_135 ec99905_1801_1_102 (ec99905_1801_1_266 e ec99905_1801_1_57 ec99905_1801_1_114 (ec99905_1801_1_238 e) (ec99905_1801_1_280 e)) (ec99905_1801_1_291 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule ec99905_1801_1_114 (ec99905_1801_1_44 e)))) (ec99905_1801_1_299 e ec_h0)

private theorem ec99905_1801_1_303 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1801_1_265 e) (Nat.add ec99905_1801_1_180 ec99905_1801_1_237) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_1801_1_268 e ec99905_1801_1_180 ec99905_1801_1_237 Bool.false Bool.true (ec99905_1801_1_271 e ec99905_1801_1_172 Bool.false (nat_lit 1) (ec99905_1801_1_273 e ec99905_1801_1_114 ec99905_1801_1_41 ec99905_1801_1_141 ec99905_1801_1_103 (ec99905_1801_1_264 e ec99905_1801_1_57 ec99905_1801_1_114 (ec99905_1801_1_238 e) (ec99905_1801_1_280 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_1801_1_265 e) ec99905_1801_1_25 ec99905_1801_1_93 (nat_lit 100) (ec99905_1801_1_293 e)) ec99905_1801_1_160)) (ec99905_1801_1_302 e ec_h0)

private theorem ec99905_1801_1_304 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → Not (@LE.le Real Real.instLE (ec99905_1801_1_192 e) (ec99905_1801_1_136 e)) → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (h : Not (@LE.le Real Real.instLE (ec99905_1801_1_192 e) (ec99905_1801_1_136 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 42200) ec99905_1801_1_92 (ec99905_1801_1_248 e) (Nat.add ec99905_1801_1_247 ec99905_1801_1_274) (ec99905_1801_1_301 e ec_h0 (ec99905_1801_1_260 e ec99905_1801_1_236 ec99905_1801_1_243 Bool.false Bool.false (ec99905_1801_1_260 e ec99905_1801_1_203 ec99905_1801_1_189 Bool.false Bool.false (ec99905_1801_1_259 e ec99905_1801_1_200 Bool.false (nat_lit 49) (ec99905_1801_1_258 e (ec99905_1801_1_59 e) (ec99905_1801_1_146 e) ec99905_1801_1_156 ec99905_1801_1_150 (ec99905_1801_1_256 e (ec99905_1801_1_38 e) ec99905_1801_1_152 (nat_lit 3) (ec99905_1801_1_254 e ec99905_1801_1_63 (ec99905_1801_1_38 e) (ec99905_1801_1_241 e) (ec99905_1801_1_279 e))) (ec99905_1801_1_251 e ec99905_1801_1_56 (ec99905_1801_1_146 e) ec99905_1801_1_224 (ec99905_1801_1_283 e)) (ec99905_1801_1_109 e))) (ec99905_1801_1_259 e ec99905_1801_1_179 Bool.false (nat_lit 99) (ec99905_1801_1_258 e ec99905_1801_1_41 ec99905_1801_1_114 ec99905_1801_1_117 ec99905_1801_1_142 (ec99905_1801_1_256 e ec99905_1801_1_25 ec99905_1801_1_105 (nat_lit 100) (ec99905_1801_1_254 e (nat_lit 1) ec99905_1801_1_25 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 42200)) (ec99905_1801_1_294 e))) (ec99905_1801_1_251 e ec99905_1801_1_34 ec99905_1801_1_114 ec99905_1801_1_212 (ec99905_1801_1_285 e)) ec99905_1801_1_160))) (ec99905_1801_1_260 e ec99905_1801_1_204 ec99905_1801_1_220 Bool.false Bool.false (ec99905_1801_1_259 e ec99905_1801_1_202 Bool.false (nat_lit 49) (ec99905_1801_1_262 e (ec99905_1801_1_60 e) (ec99905_1801_1_38 e) ec99905_1801_1_155 ec99905_1801_1_153 (ec99905_1801_1_254 e ec99905_1801_1_83 (ec99905_1801_1_60 e) (ec99905_1801_1_245 e) (ec99905_1801_1_252 e)) (ec99905_1801_1_282 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.weak_le Bool.false (ec99905_1801_1_44 e) (ec99905_1801_1_22 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (ec99905_1801_1_17 e) (ec99905_1801_1_7 e) (@OAI.NumberTheory.Transcendence.Mobile.Config.Valid.b_le (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e) (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.valid e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec99905_1801_1_17 e)).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_1801_1_38 e) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_1801_1_133 (ec99905_1801_1_38 e) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_1801_1_114 ec99905_1801_1_133 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 404) ec99905_1801_1_18 ec99905_1801_1_165 (Nat.add ec99905_1801_1_76 ec99905_1801_1_112) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_1801_1_114 (nat_lit 0) (ec99905_1801_1_27 ec99905_1801_1_0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec99905_1801_1_177) (ec99905_1801_1_176 ec99905_1801_1_0 ec99905_1801_1_114 ec99905_1801_1_67 ec99905_1801_1_174) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec99905_1801_1_177 ec99905_1801_1_76 ec99905_1801_1_112 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec99905_1801_1_177 ec99905_1801_1_51 Bool.true (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec99905_1801_1_177 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_1801_1_25 (nat_lit 0) ec99905_1801_1_29 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec99905_1801_1_177) (ec99905_1801_1_175 (nat_lit 1) ec99905_1801_1_25 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404)) ec99905_1801_1_239) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec99905_1801_1_177 ec99905_1801_1_41 ec99905_1801_1_114 ec99905_1801_1_52 ec99905_1801_1_47 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec99905_1801_1_177 ec99905_1801_1_25 ec99905_1801_1_36 (nat_lit 100) (ec99905_1801_1_176 (nat_lit 1) ec99905_1801_1_25 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404)) ec99905_1801_1_239)) (ec99905_1801_1_175 ec99905_1801_1_0 ec99905_1801_1_114 ec99905_1801_1_67 ec99905_1801_1_174) ec99905_1801_1_160))) ec99905_1801_1_205) (ec99905_1801_1_195 e ec_h0)))))) (ec99905_1801_1_259 e ec99905_1801_1_219 Bool.false (nat_lit 49) (ec99905_1801_1_262 e (ec99905_1801_1_146 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_1801_1_60 e) ec99905_1801_1_137) ec99905_1801_1_147 ec99905_1801_1_194 (ec99905_1801_1_254 e ec99905_1801_1_56 (ec99905_1801_1_146 e) ec99905_1801_1_224 (ec99905_1801_1_283 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec99905_1801_1_255 e) (ec99905_1801_1_60 e) ec99905_1801_1_137 ec99905_1801_1_157 ec99905_1801_1_126 (ec99905_1801_1_251 e ec99905_1801_1_83 (ec99905_1801_1_60 e) (ec99905_1801_1_245 e) (ec99905_1801_1_252 e)) (ec99905_1801_1_257 e ec99905_1801_1_128 ec99905_1801_1_113 (nat_lit 2) (ec99905_1801_1_251 e ec99905_1801_1_12 ec99905_1801_1_128 ec99905_1801_1_75 (ec99905_1801_1_292 e)))) (ec99905_1801_1_19 (nat_lit 2) (ec99905_1801_1_136 e) (ec99905_1801_1_44 e) (ec99905_1801_1_216 e ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 73786976294838206512) ec99905_1801_1_77 (ec99905_1801_1_250 e) (Nat.add ec99905_1801_1_242 ec99905_1801_1_246) (ec99905_1801_1_136 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec99905_1801_1_44 e)) ec99905_1801_1_111 (Nat.mul (nat_lit 4) ec99905_1801_1_100) (ec99905_1801_1_288 e) (ec99905_1801_1_269 e (ec99905_1801_1_44 e) ec99905_1801_1_100 (nat_lit 4) (ec99905_1801_1_264 e ec99905_1801_1_1 (ec99905_1801_1_44 e) ec99905_1801_1_70 (ec99905_1801_1_289 e))) (nat_lit 0) ((by decide +kernel)) Bool.true (ec99905_1801_1_268 e ec99905_1801_1_242 ec99905_1801_1_246 Bool.true Bool.true (ec99905_1801_1_268 e ec99905_1801_1_183 ec99905_1801_1_222 Bool.true Bool.true (ec99905_1801_1_271 e ec99905_1801_1_171 Bool.true (nat_lit 1) (ec99905_1801_1_272 e (ec99905_1801_1_136 e) (ec99905_1801_1_192 e) ec99905_1801_1_118 ec99905_1801_1_125 (ec99905_1801_1_264 e ec99905_1801_1_13 (ec99905_1801_1_136 e) (ec99905_1801_1_143 e) (ec99905_1801_1_286 e)) (ec99905_1801_1_266 e ec99905_1801_1_28 (ec99905_1801_1_192 e) (ec99905_1801_1_199 e) (ec99905_1801_1_284 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec99905_1801_1_192 e) (ec99905_1801_1_136 e) h))) (ec99905_1801_1_268 e ec99905_1801_1_120 ec99905_1801_1_215 Bool.true Bool.false (ec99905_1801_1_271 e ec99905_1801_1_99 Bool.true (nat_lit 18446744073709551415) (ec99905_1801_1_272 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_1801_1_25 (nat_lit 0) ec99905_1801_1_93 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec99905_1801_1_265 e)) (ec99905_1801_1_293 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec99905_1801_1_271 e ec99905_1801_1_211 Bool.false (nat_lit 1) (ec99905_1801_1_273 e (ec99905_1801_1_192 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_1801_1_163 e) (ec99905_1801_1_44 e)) ec99905_1801_1_129 ec99905_1801_1_178 (ec99905_1801_1_264 e ec99905_1801_1_28 (ec99905_1801_1_192 e) (ec99905_1801_1_199 e) (ec99905_1801_1_284 e)) (ec99905_1801_1_270 e (ec99905_1801_1_163 e) (ec99905_1801_1_44 e) ec99905_1801_1_148 ec99905_1801_1_102 (ec99905_1801_1_266 e ec99905_1801_1_69 (ec99905_1801_1_163 e) (ec99905_1801_1_244 e) (ec99905_1801_1_263 e)) (ec99905_1801_1_291 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec99905_1801_1_163 e) (ec99905_1801_1_44 e)))))) (ec99905_1801_1_303 e ec_h0))))))))) ((by decide +kernel))

private theorem ec99905_1892_1_0 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ @OAI.NumberTheory.Transcendence.Mobile.Layout.kScale e ec_h0

private theorem ec99905_1892_1_5 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_1892_1_0 e ec_h0).1

private theorem ec99905_1892_1_19 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_1892_1_12 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_1892_1_12 e) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_1892_1_12 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_1892_1_12 e) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_1892_1_12 e) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1892_1_12 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_1892_1_12 e) → @LE.le Real Real.instLE (ec99905_1892_1_12 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_1892_1_12 e) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec99905_1892_1_12 e)

private theorem ec99905_1892_1_33 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_1892_1_12 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_1892_1_12 e) ec99905_1892_1_10)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_1892_1_12 e) ec99905_1892_1_10)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec99905_1892_1_10 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1892_1_12 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_1892_1_12 e) → @LE.le Real Real.instLE (ec99905_1892_1_12 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_1892_1_12 e) ec99905_1892_1_10) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_1892_1_19 e ec99905_1892_1_10 ((by decide +kernel))).2

private theorem ec99905_1892_1_42 :
    And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp ec99905_1892_1_39)) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp ec99905_1892_1_39)) ec99905_1892_1_39) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false ec99905_1892_1_39

private theorem ec99905_1892_1_43 :
    @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp ec99905_1892_1_39) :=
  ec99905_1892_1_42.1

private theorem ec99905_1892_1_56 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec99905_1892_1_51 e))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec99905_1892_1_51 e))) (ec99905_1892_1_51 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec99905_1892_1_51 e)

private theorem ec99905_1892_1_57 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec99905_1892_1_51 e))) (ec99905_1892_1_51 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_1892_1_56 e).2

private theorem ec99905_1892_1_89 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1892_1_55 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1892_1_11 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec99905_1892_1_55 e) (ec99905_1892_1_11 e) (ec99905_1892_1_0 e ec_h0).2 (ec99905_1892_1_56 e).1

private theorem ec99905_1892_1_93 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_1892_1_12 e) ec99905_1892_1_10) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_1892_1_33 e).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_1892_1_41 (ec99905_1892_1_12 e) ec99905_1892_1_43 (ec99905_1892_1_5 e ec_h0))

private theorem ec99905_1892_1_97 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_1892_1_14 (ec99905_1892_1_95 e) ec99905_1892_1_14 (ec99905_1892_1_95 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec99905_1892_1_14 (ec99905_1892_1_95 e)

private theorem ec99905_1892_1_98 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_1892_1_14 (ec99905_1892_1_95 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_1892_1_14 (ec99905_1892_1_95 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec99905_1892_1_14 (ec99905_1892_1_95 e)

private theorem ec99905_1892_1_99 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_1892_1_14 (ec99905_1892_1_95 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_1892_1_14 (ec99905_1892_1_95 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_1892_1_14 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec99905_1892_1_14 (ec99905_1892_1_95 e)

private theorem ec99905_1892_1_100 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_1892_1_14 (ec99905_1892_1_95 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_1892_1_14 (ec99905_1892_1_95 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_1892_1_14 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec99905_1892_1_14 (ec99905_1892_1_95 e)

private theorem ec99905_1892_1_111 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_1892_1_14 (ec99905_1892_1_95 e) ec99905_1892_1_8 (ec99905_1892_1_79 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1892_1_98 e ec99905_1892_1_8 (ec99905_1892_1_51 e) (ec99905_1892_1_79 e) (ec99905_1892_1_97 e)

private theorem ec99905_1892_1_113 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 290012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 290012) ec99905_1892_1_34 (ec99905_1892_1_112 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 290012) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 290012) ec99905_1892_1_34 (ec99905_1892_1_112 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 290012) ec99905_1892_1_34 (ec99905_1892_1_112 e)

private theorem ec99905_1892_1_115 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 290012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 290012) ec99905_1892_1_34 (ec99905_1892_1_112 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 290012) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 290012) ec99905_1892_1_34 (ec99905_1892_1_112 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_1892_1_34 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 290012) ec99905_1892_1_34 (ec99905_1892_1_112 e)

private theorem ec99905_1892_1_116 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 290012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 290012) ec99905_1892_1_34 (ec99905_1892_1_112 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 290012) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 290012) ec99905_1892_1_34 (ec99905_1892_1_112 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_1892_1_34 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 290012) ec99905_1892_1_34 (ec99905_1892_1_112 e)

private theorem ec99905_1892_1_117 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 290012) ec99905_1892_1_34 (ec99905_1892_1_112 e) ec99905_1892_1_34 (ec99905_1892_1_112 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 290012) ec99905_1892_1_34 (ec99905_1892_1_112 e)

private theorem ec99905_1892_1_118 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1892_1_114 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1892_1_114 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_1892_1_114 e)

private theorem ec99905_1892_1_119 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1892_1_114 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1892_1_114 e) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1892_1_114 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec99905_1892_1_114 e)

private theorem ec99905_1892_1_120 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1892_1_114 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1892_1_114 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1892_1_114 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_1892_1_114 e)

private theorem ec99905_1892_1_121 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1892_1_114 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1892_1_114 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec99905_1892_1_114 e)

private theorem ec99905_1892_1_122 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1892_1_114 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1892_1_114 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_1892_1_114 e)

private theorem ec99905_1892_1_123 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1892_1_114 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1892_1_114 e) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1892_1_114 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec99905_1892_1_114 e)

private theorem ec99905_1892_1_124 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1892_1_114 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1892_1_114 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1892_1_114 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99905_1892_1_114 e)

private theorem ec99905_1892_1_125 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1892_1_114 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1892_1_114 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1892_1_114 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec99905_1892_1_114 e)

private theorem ec99905_1892_1_127 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_1892_1_14 (ec99905_1892_1_95 e) ec99905_1892_1_2 (ec99905_1892_1_30 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1892_1_98 e ec99905_1892_1_2 (ec99905_1892_1_64 e) (ec99905_1892_1_30 e) (ec99905_1892_1_111 e)

private theorem ec99905_1892_1_128 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 290012) ec99905_1892_1_34 (ec99905_1892_1_112 e) ec99905_1892_1_32 (ec99905_1892_1_109 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1892_1_113 e ec99905_1892_1_32 (ec99905_1892_1_78 e) (ec99905_1892_1_109 e) (ec99905_1892_1_117 e)

private theorem ec99905_1892_1_129 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 290012) ec99905_1892_1_34 (ec99905_1892_1_112 e) ec99905_1892_1_29 (ec99905_1892_1_107 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1892_1_113 e ec99905_1892_1_29 ec99905_1892_1_39 (ec99905_1892_1_107 e) (ec99905_1892_1_128 e)

private theorem ec99905_1892_1_130 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 290012) ec99905_1892_1_34 (ec99905_1892_1_112 e) ec99905_1892_1_27 (ec99905_1892_1_105 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1892_1_113 e ec99905_1892_1_27 ec99905_1892_1_48 (ec99905_1892_1_105 e) (ec99905_1892_1_129 e)

private theorem ec99905_1892_1_131 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 290012) ec99905_1892_1_34 (ec99905_1892_1_112 e) ec99905_1892_1_22 (ec99905_1892_1_102 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1892_1_113 e ec99905_1892_1_22 (ec99905_1892_1_24 e) (ec99905_1892_1_102 e) (ec99905_1892_1_130 e)

private theorem ec99905_1892_1_132 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 290012) ec99905_1892_1_34 (ec99905_1892_1_112 e)) (ec99905_1892_1_20 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_1892_1_34 ec99905_1892_1_15) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1892_1_116 e ec99905_1892_1_15 (ec99905_1892_1_20 e) (ec99905_1892_1_94 e) (ec99905_1892_1_131 e)

private theorem ec99905_1892_1_133 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 290012) ec99905_1892_1_34 (ec99905_1892_1_112 e) ec99905_1892_1_15 (ec99905_1892_1_94 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1892_1_113 e ec99905_1892_1_15 (ec99905_1892_1_20 e) (ec99905_1892_1_94 e) (ec99905_1892_1_131 e)

private theorem ec99905_1892_1_134 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 290012) ec99905_1892_1_34 (ec99905_1892_1_112 e) ec99905_1892_1_9 (ec99905_1892_1_77 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1892_1_113 e ec99905_1892_1_9 (ec99905_1892_1_58 e) (ec99905_1892_1_77 e) (ec99905_1892_1_133 e)

private theorem ec99905_1892_1_135 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 290012) ec99905_1892_1_34 (ec99905_1892_1_112 e) ec99905_1892_1_1 (ec99905_1892_1_71 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1892_1_113 e ec99905_1892_1_1 ec99905_1892_1_13 (ec99905_1892_1_71 e) (ec99905_1892_1_134 e)

private theorem ec99905_1892_1_136 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1892_1_114 e) (Nat.add ec99905_1892_1_87 ec99905_1892_1_82) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1892_1_120 e ec99905_1892_1_87 ec99905_1892_1_82 Bool.false Bool.false (ec99905_1892_1_121 e ec99905_1892_1_84 Bool.false (nat_lit 699) (ec99905_1892_1_123 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_1892_1_13) ec99905_1892_1_39 ec99905_1892_1_50 ec99905_1892_1_73 (ec99905_1892_1_122 e ec99905_1892_1_13 ec99905_1892_1_47 (nat_lit 100) (ec99905_1892_1_115 e ec99905_1892_1_1 ec99905_1892_1_13 (ec99905_1892_1_71 e) (ec99905_1892_1_134 e))) (ec99905_1892_1_116 e ec99905_1892_1_29 ec99905_1892_1_39 (ec99905_1892_1_107 e) (ec99905_1892_1_128 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec99905_1892_1_39 ec99905_1892_1_13 Bool.false (nat_lit 100) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 100))))) (ec99905_1892_1_123 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec99905_1892_1_20 e)) (ec99905_1892_1_58 e) ec99905_1892_1_65 ec99905_1892_1_49 (ec99905_1892_1_122 e (ec99905_1892_1_20 e) ec99905_1892_1_60 (nat_lit 1000) (ec99905_1892_1_115 e ec99905_1892_1_15 (ec99905_1892_1_20 e) (ec99905_1892_1_94 e) (ec99905_1892_1_131 e))) (ec99905_1892_1_116 e ec99905_1892_1_9 (ec99905_1892_1_58 e) (ec99905_1892_1_77 e) (ec99905_1892_1_133 e)) (ec99905_1892_1_33 e).2.1)

private theorem ec99905_1892_1_137 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1892_1_114 e) ec99905_1892_1_108 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1892_1_114 e) (Nat.add ec99905_1892_1_104 ec99905_1892_1_108) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1892_1_120 e ec99905_1892_1_104 ec99905_1892_1_108 Bool.false Bool.false (ec99905_1892_1_136 e)

private theorem ec99905_1892_1_138 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1892_1_114 e) (Nat.add ec99905_1892_1_88 ec99905_1892_1_83) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_1892_1_120 e ec99905_1892_1_88 ec99905_1892_1_83 Bool.false Bool.false (ec99905_1892_1_121 e ec99905_1892_1_86 Bool.false (nat_lit 699) (ec99905_1892_1_125 e ec99905_1892_1_48 (ec99905_1892_1_20 e) ec99905_1892_1_70 ec99905_1892_1_62 (ec99905_1892_1_115 e ec99905_1892_1_27 ec99905_1892_1_48 (ec99905_1892_1_105 e) (ec99905_1892_1_129 e)) (ec99905_1892_1_132 e) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec99905_1892_1_41 (ec99905_1892_1_12 e) (ec99905_1892_1_5 e ec_h0) ec99905_1892_1_43))) (ec99905_1892_1_125 e (ec99905_1892_1_58 e) (ec99905_1892_1_24 e) ec99905_1892_1_52 ec99905_1892_1_67 (ec99905_1892_1_115 e ec99905_1892_1_9 (ec99905_1892_1_58 e) (ec99905_1892_1_77 e) (ec99905_1892_1_133 e)) (ec99905_1892_1_116 e ec99905_1892_1_22 (ec99905_1892_1_24 e) (ec99905_1892_1_102 e) (ec99905_1892_1_130 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false (nat_lit 0) (nat_lit 0) (ec99905_1892_1_51 e) (ec99905_1892_1_18 e) (ec99905_1892_1_93 e ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 12) ec99905_1892_1_14 (ec99905_1892_1_95 e) (Nat.add ec99905_1892_1_61 ec99905_1892_1_46) (ec99905_1892_1_51 e) (ec99905_1892_1_18 e) (ec99905_1892_1_21 ec99905_1892_1_8) (ec99905_1892_1_17 (nat_lit 1)) (ec99905_1892_1_99 e ec99905_1892_1_8 (ec99905_1892_1_51 e) (ec99905_1892_1_79 e) (ec99905_1892_1_97 e)) (ec99905_1892_1_100 e (nat_lit 1) (ec99905_1892_1_18 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec99905_1892_1_127 e)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_1892_1_96 e) ec99905_1892_1_61 ec99905_1892_1_46 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec99905_1892_1_96 e) (ec99905_1892_1_51 e) (ec99905_1892_1_64 e) ec99905_1892_1_31 ec99905_1892_1_26 (ec99905_1892_1_100 e ec99905_1892_1_8 (ec99905_1892_1_51 e) (ec99905_1892_1_79 e) (ec99905_1892_1_97 e)) (ec99905_1892_1_99 e ec99905_1892_1_2 (ec99905_1892_1_64 e) (ec99905_1892_1_30 e) (ec99905_1892_1_111 e)) (ec99905_1892_1_57 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec99905_1892_1_96 e) (ec99905_1892_1_64 e) (ec99905_1892_1_18 e) ec99905_1892_1_25 ec99905_1892_1_23 (ec99905_1892_1_100 e ec99905_1892_1_2 (ec99905_1892_1_64 e) (ec99905_1892_1_30 e) (ec99905_1892_1_111 e)) (ec99905_1892_1_99 e (nat_lit 1) (ec99905_1892_1_18 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec99905_1892_1_127 e)) (ec99905_1892_1_89 e ec_h0))))))

private theorem ec99905_1892_1_139 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1892_1_114 e) (Nat.add ec99905_1892_1_81 ec99905_1892_1_103) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_1892_1_120 e ec99905_1892_1_81 ec99905_1892_1_103 Bool.false Bool.false (ec99905_1892_1_121 e ec99905_1892_1_80 Bool.false (nat_lit 99) (ec99905_1892_1_119 e (ec99905_1892_1_59 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec99905_1892_1_20 e)) ec99905_1892_1_38 ec99905_1892_1_66 (ec99905_1892_1_115 e (nat_lit 1) (ec99905_1892_1_59 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 290012)) (ec99905_1892_1_135 e)) (ec99905_1892_1_118 e (ec99905_1892_1_20 e) ec99905_1892_1_62 (nat_lit 3) (ec99905_1892_1_132 e)) (ec99905_1892_1_19 e ec99905_1892_1_7 ((by decide +kernel))).2.2.1)) (ec99905_1892_1_138 e ec_h0)

private theorem ec99905_1892_1_140 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1892_1_114 e) (Nat.add ec99905_1892_1_104 ec99905_1892_1_108) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_1892_1_137 e (ec99905_1892_1_139 e ec_h0)

private theorem ec99905_1892_1_141 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → Not (@LE.le Real Real.instLE (ec99905_1892_1_76 e) (ec99905_1892_1_16 e)) → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (h : Not (@LE.le Real Real.instLE (ec99905_1892_1_76 e) (ec99905_1892_1_16 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 290012) ec99905_1892_1_34 (ec99905_1892_1_112 e) (Nat.add ec99905_1892_1_110 ec99905_1892_1_126) (ec99905_1892_1_120 e ec99905_1892_1_110 ec99905_1892_1_126 Bool.true Bool.false (ec99905_1892_1_120 e ec99905_1892_1_101 ec99905_1892_1_106 Bool.true Bool.false (ec99905_1892_1_120 e ec99905_1892_1_90 ec99905_1892_1_63 Bool.true Bool.true (ec99905_1892_1_124 e (ec99905_1892_1_24 e) (ec99905_1892_1_78 e) ec99905_1892_1_68 ec99905_1892_1_74 (ec99905_1892_1_115 e ec99905_1892_1_22 (ec99905_1892_1_24 e) (ec99905_1892_1_102 e) (ec99905_1892_1_130 e)) (ec99905_1892_1_116 e ec99905_1892_1_32 (ec99905_1892_1_78 e) (ec99905_1892_1_109 e) (ec99905_1892_1_117 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec99905_1892_1_18 e) (ec99905_1892_1_76 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec99905_1892_1_76 e) (ec99905_1892_1_16 e) h) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_1892_1_64 e) (ec99905_1892_1_18 e) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_1892_1_51 e) (ec99905_1892_1_64 e) (ec99905_1892_1_93 e ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec99905_1892_1_64 e) (ec99905_1892_1_51 e) (ec99905_1892_1_57 e))) (ec99905_1892_1_89 e ec_h0)))) (ec99905_1892_1_121 e ec99905_1892_1_54 Bool.true (nat_lit 69999) (ec99905_1892_1_124 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_1892_1_13 (nat_lit 0) ec99905_1892_1_45 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec99905_1892_1_114 e)) (ec99905_1892_1_116 e ec99905_1892_1_1 ec99905_1892_1_13 (ec99905_1892_1_71 e) (ec99905_1892_1_134 e)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (ec99905_1892_1_120 e ec99905_1892_1_92 ec99905_1892_1_85 Bool.false Bool.false (ec99905_1892_1_121 e ec99905_1892_1_91 Bool.false (nat_lit 699) (ec99905_1892_1_123 e ec99905_1892_1_39 ec99905_1892_1_48 ec99905_1892_1_72 ec99905_1892_1_69 (ec99905_1892_1_115 e ec99905_1892_1_29 ec99905_1892_1_39 (ec99905_1892_1_107 e) (ec99905_1892_1_128 e)) (ec99905_1892_1_116 e ec99905_1892_1_27 ec99905_1892_1_48 (ec99905_1892_1_105 e) (ec99905_1892_1_129 e)) ec99905_1892_1_42.2)) (ec99905_1892_1_119 e (ec99905_1892_1_78 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (ec99905_1892_1_59 e)) ec99905_1892_1_75 ec99905_1892_1_44 (ec99905_1892_1_115 e ec99905_1892_1_32 (ec99905_1892_1_78 e) (ec99905_1892_1_109 e) (ec99905_1892_1_117 e)) (ec99905_1892_1_118 e (ec99905_1892_1_59 e) ec99905_1892_1_40 (nat_lit 100) (ec99905_1892_1_116 e (nat_lit 1) (ec99905_1892_1_59 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 290012)) (ec99905_1892_1_135 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec99905_1892_1_53 e) ec99905_1892_1_6 ((by decide +kernel))).2.2.1))) (ec99905_1892_1_140 e ec_h0)) ((by decide +kernel))

private theorem ec99905_2041_1_14 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (And (@LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e))) (@LE.le Nat instLENat (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)) (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ @OAI.NumberTheory.Transcendence.Mobile.Layout.bScale e ec_h0

private theorem ec99905_2041_1_40 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (And (@LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e))) (@LE.le Nat instLENat (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)) (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_2041_1_14 e ec_h0).2

private theorem ec99905_2041_1_41 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_2041_1_14 e ec_h0).1

private theorem ec99905_2041_1_43 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (And (@LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e))) (@LE.le Nat instLENat (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)) (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_2041_1_40 e ec_h0).2

private theorem ec99905_2041_1_44 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_2041_1_40 e ec_h0).1

private theorem ec99905_2041_1_76 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false (nat_lit 0)

private theorem ec99905_2041_1_85 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (ec99905_2041_1_64 e) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast Real Real.instNatCast (ec99905_2041_1_64 e)) (@Nat.cast Real Real.instNatCast n)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_add (ec99905_2041_1_64 e)

private theorem ec99905_2041_1_90 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec99905_2041_1_64 e))) (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec99905_2041_1_64 e)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@Nat.cast Real Real.instNatCast (ec99905_2041_1_64 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec99905_2041_1_64 e)

private theorem ec99905_2041_1_96 :
    ∀ (b : Nat), @LT.lt Nat instLTNat ec99905_2041_1_49 b → And (@LT.lt Real Real.instLT (@Nat.cast Real Real.instNatCast ec99905_2041_1_49) (@Nat.cast Real Real.instNatCast b)) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast Real Real.instNatCast ec99905_2041_1_49) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@Nat.cast Real Real.instNatCast b)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLt ec99905_2041_1_49

private theorem ec99905_2041_1_157 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_93 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_2041_1_93 e) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_93 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_2041_1_93 e) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_2041_1_93 e) n)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast n) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_93 e)))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_2041_1_93 e) n) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_93 e) → @LE.le Real Real.instLE (ec99905_2041_1_93 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast n) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_2041_1_93 e) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.pow_rules Bool.false (ec99905_2041_1_93 e)

private theorem ec99905_2041_1_158 :
    ∀ (y : Real), @LE.le Real Real.instLE ec99905_2041_1_88 y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec99905_2041_1_88 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_2041_1_88) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec99905_2041_1_88

private theorem ec99905_2041_1_179 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18446744073709591462088) ec99905_2041_1_124) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18446744073709591462088) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18446744073709591462088) ec99905_2041_1_124 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18446744073709591462088) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18446744073709591462088) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18446744073709591462088) ec99905_2041_1_124 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_124 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 18446744073709591462088) ec99905_2041_1_124

private theorem ec99905_2041_1_182 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat) (x y : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_138 e) x) y → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_138 e) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast n) x)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast n) y) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.scale (ec99905_2041_1_138 e)

private theorem ec99905_2041_1_184 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18446744073709591462088) ec99905_2041_1_124), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18446744073709591462088) ec99905_2041_1_124 s ec99905_2041_1_124 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 18446744073709591462088) ec99905_2041_1_124

private theorem ec99905_2041_1_186 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 737869762948382064684) ec99905_2041_1_130), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 737869762948382064684) ec99905_2041_1_130 s ec99905_2041_1_130 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 737869762948382064684) ec99905_2041_1_130

private theorem ec99905_2041_1_191 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_2041_1_106) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_2041_1_106 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_2041_1_106 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec99905_2041_1_106 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_2041_1_106 slots) k s → @LE.le Real Real.instLE x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 12) ec99905_2041_1_106

private theorem ec99905_2041_1_192 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18446744073709591462088) ec99905_2041_1_124) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18446744073709591462088) ec99905_2041_1_124 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18446744073709591462088) ec99905_2041_1_124 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 18446744073709591462088) ec99905_2041_1_124 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18446744073709591462088) ec99905_2041_1_124 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 18446744073709591462088) ec99905_2041_1_124

private theorem ec99905_2041_1_197 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 737869762948382064684) ec99905_2041_1_130) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 737869762948382064684) ec99905_2041_1_130 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 737869762948382064684) ec99905_2041_1_130 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 737869762948382064684) ec99905_2041_1_130 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 737869762948382064684) ec99905_2041_1_130 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 737869762948382064684) ec99905_2041_1_130

private theorem ec99905_2041_1_198 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y a b : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_138 e) x) a → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_138 e) y) b → @Eq Real x y → @Eq Real a b :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec99905_2041_1_138 e)

private theorem ec99905_2041_1_200 :
    ∀ (b c : Real), @LT.lt Real Real.instLT ec99905_2041_1_156 b → @LE.le Real Real.instLE b c → @LT.lt Real Real.instLT ec99905_2041_1_156 c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainSW ec99905_2041_1_156

private theorem ec99905_2041_1_203 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 737869762948382064684) ec99905_2041_1_130) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 737869762948382064684) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 737869762948382064684) ec99905_2041_1_130 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 737869762948382064684) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 737869762948382064684) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 737869762948382064684) ec99905_2041_1_130 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 737869762948382064684) ec99905_2041_1_130

private theorem ec99905_2041_1_204 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18446744073709591462088) ec99905_2041_1_124) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18446744073709591462088) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18446744073709591462088) ec99905_2041_1_124 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18446744073709591462088) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18446744073709591462088) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18446744073709591462088) ec99905_2041_1_124 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_124 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 18446744073709591462088) ec99905_2041_1_124

private theorem ec99905_2041_1_209 :
    ∀ (b c : Real), @LT.lt Real Real.instLT ec99905_2041_1_163 b → @LE.le Real Real.instLE b c → @LT.lt Real Real.instLT ec99905_2041_1_163 c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainSW ec99905_2041_1_163

private theorem ec99905_2041_1_216 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_2041_1_106) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_2041_1_106 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_2041_1_106 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_106 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec99905_2041_1_106

private theorem ec99905_2041_1_219 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_2041_1_106) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_2041_1_106 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_2041_1_106 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec99905_2041_1_106

private theorem ec99905_2041_1_221 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 737869762948382064684) ec99905_2041_1_130) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 737869762948382064684) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 737869762948382064684) ec99905_2041_1_130 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 737869762948382064684) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 737869762948382064684) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 737869762948382064684) ec99905_2041_1_130 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_130 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 737869762948382064684) ec99905_2041_1_130

private theorem ec99905_2041_1_228 :
    ∀ (b c : Real), @LE.le Real Real.instLE ec99905_2041_1_167 b → @LE.le Real Real.instLE b c → @LE.le Real Real.instLE ec99905_2041_1_167 c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWW ec99905_2041_1_167

private theorem ec99905_2041_1_231 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_2041_1_106) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_2041_1_106 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_2041_1_106 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_106 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec99905_2041_1_106

private theorem ec99905_2041_1_233 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (y a b c : Real), @Eq Real (ec99905_2041_1_138 e) a → @Eq Real y b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_138 e) y) c :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec99905_2041_1_138 e)

private theorem ec99905_2041_1_236 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18446744073709591462088) ec99905_2041_1_124) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18446744073709591462088) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18446744073709591462088) ec99905_2041_1_124 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18446744073709591462088) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18446744073709591462088) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18446744073709591462088) ec99905_2041_1_124 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 18446744073709591462088) ec99905_2041_1_124

private theorem ec99905_2041_1_241 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 737869762948382064684) ec99905_2041_1_130) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 737869762948382064684) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 737869762948382064684) ec99905_2041_1_130 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 737869762948382064684) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 737869762948382064684) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 737869762948382064684) ec99905_2041_1_130 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_130 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 737869762948382064684) ec99905_2041_1_130

private theorem ec99905_2041_1_242 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_2041_1_138 e) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_138 e) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec99905_2041_1_138 e)

private theorem ec99905_2041_1_246 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_2041_1_106), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_2041_1_106 s ec99905_2041_1_106 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec99905_2041_1_106

private theorem ec99905_2041_1_261 :
    ∀ (c : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_2041_1_139 → @LE.le Real Real.instLE ec99905_2041_1_139 c → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_2041_1_139

private theorem ec99905_2041_1_268 :
    ∀ (c : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_2041_1_152 → @LT.lt Real Real.instLT ec99905_2041_1_152 c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_2041_1_152

private theorem ec99905_2041_1_273 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_93 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_13 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_93 e) (ec99905_2041_1_13 e))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_93 e) → @LT.lt Real Real.instLT (ec99905_2041_1_13 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_93 e) (ec99905_2041_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec99905_2041_1_93 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_13 e) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_93 e) (ec99905_2041_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec99905_2041_1_93 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec99905_2041_1_13 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_93 e) (ec99905_2041_1_13 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_93 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_13 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_93 e) (ec99905_2041_1_13 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_93 e) → @LE.le Real Real.instLE (ec99905_2041_1_13 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_93 e) (ec99905_2041_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_2041_1_93 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_13 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_93 e) (ec99905_2041_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_2041_1_93 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec99905_2041_1_13 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_93 e) (ec99905_2041_1_13 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_93 e) → @LE.le Real Real.instLE (ec99905_2041_1_93 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_93 e) (ec99905_2041_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_13 e) → @LE.le Real Real.instLE (ec99905_2041_1_13 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_93 e) (ec99905_2041_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_93 e) (ec99905_2041_1_13 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_93 e) (ec99905_2041_1_13 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_93 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_13 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_93 e) (ec99905_2041_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_93 e) (ec99905_2041_1_13 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_93 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_13 e)))))))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec99905_2041_1_93 e) (ec99905_2041_1_13 e)

private theorem ec99905_2041_1_339 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (@Nat.cast Real Real.instNatCast (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (ec99905_2041_1_64 e) ec99905_2041_1_62)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast Real Real.instNatCast (ec99905_2041_1_64 e)) (@Nat.cast Real Real.instNatCast ec99905_2041_1_62)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_85 e ec99905_2041_1_62

private theorem ec99905_2041_1_350 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 10) (nat_lit 1) (nat_lit 2) (nat_lit 5) ((by decide +kernel)) ((by decide +kernel))

private theorem ec99905_2041_1_352 :
    @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_2041_1_139 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec99905_2041_1_139 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)

private theorem ec99905_2041_1_358 :
    @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) :=
  (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).2

private theorem ec99905_2041_1_423 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_2041_1_84 e) ec99905_2041_1_70) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec99905_2041_1_84 e) ec99905_2041_1_70 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 500))).1

private theorem ec99905_2041_1_457 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LT.lt Real Real.instLT (@Nat.cast Real Real.instNatCast ec99905_2041_1_49) (@Nat.cast Real Real.instNatCast (ec99905_2041_1_64 e))) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast Real Real.instNatCast ec99905_2041_1_49) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@Nat.cast Real Real.instNatCast (ec99905_2041_1_64 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_96 (ec99905_2041_1_64 e) (ec99905_2041_1_43 e ec_h0).2.1

private theorem ec99905_2041_1_458 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_93 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_2041_1_93 e) ec99905_2041_1_62)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_2041_1_93 e) ec99905_2041_1_62)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec99905_2041_1_62 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_93 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_93 e) → @LE.le Real Real.instLE (ec99905_2041_1_93 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_2041_1_93 e) ec99905_2041_1_62) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec99905_2041_1_93 e) ec99905_2041_1_62 ((by decide +kernel))).2

private theorem ec99905_2041_1_459 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_84 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_2041_1_84 e) ec99905_2041_1_70)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_2041_1_84 e) ec99905_2041_1_70)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec99905_2041_1_70 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_84 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_84 e) → @LE.le Real Real.instLE (ec99905_2041_1_84 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_2041_1_84 e) ec99905_2041_1_70) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec99905_2041_1_84 e) ec99905_2041_1_70 ((by decide +kernel))).2

private theorem ec99905_2041_1_460 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_2041_1_13 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_2041_1_88 (ec99905_2041_1_13 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule (ec99905_2041_1_43 e ec_h0).1

private theorem ec99905_2041_1_490 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (y a b : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_138 e) (ec99905_2041_1_154 e)) a → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_138 e) y) b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_138 e) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec99905_2041_1_154 e) y)) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) a b) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.add (ec99905_2041_1_138 e) (ec99905_2041_1_154 e)

private theorem ec99905_2041_1_493 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_2041_1_93 e) ec99905_2041_1_62)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec99905_2041_1_62 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_93 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_2041_1_458 e).2.1

private theorem ec99905_2041_1_498 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_138 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_154 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_138 e) (ec99905_2041_1_154 e))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_138 e) → @LT.lt Real Real.instLT (ec99905_2041_1_154 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_138 e) (ec99905_2041_1_154 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec99905_2041_1_138 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_154 e) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_138 e) (ec99905_2041_1_154 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec99905_2041_1_138 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec99905_2041_1_154 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_138 e) (ec99905_2041_1_154 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_138 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_154 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_138 e) (ec99905_2041_1_154 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_138 e) → @LE.le Real Real.instLE (ec99905_2041_1_154 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_138 e) (ec99905_2041_1_154 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_2041_1_138 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_154 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_138 e) (ec99905_2041_1_154 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_2041_1_138 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec99905_2041_1_154 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_138 e) (ec99905_2041_1_154 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_138 e) → @LE.le Real Real.instLE (ec99905_2041_1_138 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_138 e) (ec99905_2041_1_154 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_154 e) → @LE.le Real Real.instLE (ec99905_2041_1_154 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_138 e) (ec99905_2041_1_154 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_138 e) (ec99905_2041_1_154 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_138 e) (ec99905_2041_1_154 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_138 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_154 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_138 e) (ec99905_2041_1_154 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_138 e) (ec99905_2041_1_154 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_138 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_154 e)))))))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec99905_2041_1_138 e) (ec99905_2041_1_154 e)

private theorem ec99905_2041_1_515 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_138 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_154 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_138 e) (ec99905_2041_1_154 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_138 e) → @LE.le Real Real.instLE (ec99905_2041_1_154 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_138 e) (ec99905_2041_1_154 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_2041_1_138 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_154 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_138 e) (ec99905_2041_1_154 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_2041_1_138 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec99905_2041_1_154 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_138 e) (ec99905_2041_1_154 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_138 e) → @LE.le Real Real.instLE (ec99905_2041_1_138 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_138 e) (ec99905_2041_1_154 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_154 e) → @LE.le Real Real.instLE (ec99905_2041_1_154 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_138 e) (ec99905_2041_1_154 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_138 e) (ec99905_2041_1_154 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_138 e) (ec99905_2041_1_154 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_138 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_154 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_138 e) (ec99905_2041_1_154 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_138 e) (ec99905_2041_1_154 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_138 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_154 e)))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_2041_1_498 e).2.2.2.2

private theorem ec99905_2041_1_518 :
    And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp ec99905_2041_1_504)) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp ec99905_2041_1_504)) ec99905_2041_1_504) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false ec99905_2041_1_504

private theorem ec99905_2041_1_520 :
    @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp ec99905_2041_1_504) :=
  ec99905_2041_1_518.1

private theorem ec99905_2041_1_523 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_2041_1_517 e) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_517 e) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec99905_2041_1_517 e)

private theorem ec99905_2041_1_526 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_2041_1_516 e) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_516 e) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec99905_2041_1_516 e)

private theorem ec99905_2041_1_531 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_521 e) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (ec99905_2041_1_521 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec99905_2041_1_521 e)

private theorem ec99905_2041_1_550 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_2041_1_548 e) (ec99905_2041_1_548 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec99905_2041_1_548 e)

private theorem ec99905_2041_1_554 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec99905_2041_1_155) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 10) ec99905_2041_1_88)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec99905_2041_1_155 ec99905_2041_1_88 Bool.false (nat_lit 10) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec99905_2041_1_62)

private theorem ec99905_2041_1_562 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec99905_2041_1_545 e))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec99905_2041_1_545 e))) (ec99905_2041_1_545 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec99905_2041_1_545 e)

private theorem ec99905_2041_1_563 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_2041_1_534 e) (ec99905_2041_1_534 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec99905_2041_1_534 e)

private theorem ec99905_2041_1_564 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_2041_1_540 e) (ec99905_2041_1_540 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec99905_2041_1_540 e)

private theorem ec99905_2041_1_566 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec99905_2041_1_545 e))) (ec99905_2041_1_545 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_2041_1_562 e).2

private theorem ec99905_2041_1_567 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec99905_2041_1_545 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_2041_1_562 e).1

private theorem ec99905_2041_1_586 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_93 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_2041_1_93 e) (ec99905_2041_1_467 e))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_93 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_2041_1_93 e) (ec99905_2041_1_467 e))) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_2041_1_93 e) (ec99905_2041_1_467 e))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec99905_2041_1_467 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_93 e)))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (ec99905_2041_1_467 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_2041_1_93 e) (ec99905_2041_1_467 e)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_93 e) → @LE.le Real Real.instLE (ec99905_2041_1_93 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec99905_2041_1_467 e)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_2041_1_93 e) (ec99905_2041_1_467 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_157 e (ec99905_2041_1_467 e)

private theorem ec99905_2041_1_588 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_93 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_2041_1_93 e) (ec99905_2041_1_471 e))) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_2041_1_93 e) (ec99905_2041_1_471 e))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec99905_2041_1_471 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_93 e)))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (ec99905_2041_1_471 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_2041_1_93 e) (ec99905_2041_1_471 e)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_93 e) → @LE.le Real Real.instLE (ec99905_2041_1_93 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec99905_2041_1_471 e)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_2041_1_93 e) (ec99905_2041_1_471 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_2041_1_157 e (ec99905_2041_1_471 e)).2

private theorem ec99905_2041_1_591 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_2041_1_93 e) (ec99905_2041_1_471 e))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec99905_2041_1_471 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_93 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_2041_1_588 e).2.1

private theorem ec99905_2041_1_592 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_2041_1_93 e) (ec99905_2041_1_467 e))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec99905_2041_1_467 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_93 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_2041_1_586 e).2.2.1

private theorem ec99905_2041_1_608 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_547 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_13 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_547 e) (ec99905_2041_1_13 e))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_547 e) → @LT.lt Real Real.instLT (ec99905_2041_1_13 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_547 e) (ec99905_2041_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec99905_2041_1_547 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_13 e) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_547 e) (ec99905_2041_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec99905_2041_1_547 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec99905_2041_1_13 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_547 e) (ec99905_2041_1_13 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_547 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_13 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_547 e) (ec99905_2041_1_13 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_547 e) → @LE.le Real Real.instLE (ec99905_2041_1_13 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_547 e) (ec99905_2041_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_2041_1_547 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_13 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_547 e) (ec99905_2041_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_2041_1_547 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec99905_2041_1_13 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_547 e) (ec99905_2041_1_13 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_547 e) → @LE.le Real Real.instLE (ec99905_2041_1_547 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_547 e) (ec99905_2041_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_13 e) → @LE.le Real Real.instLE (ec99905_2041_1_13 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_547 e) (ec99905_2041_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_547 e) (ec99905_2041_1_13 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_547 e) (ec99905_2041_1_13 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_547 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_13 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_547 e) (ec99905_2041_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_547 e) (ec99905_2041_1_13 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_547 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_13 e)))))))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec99905_2041_1_547 e) (ec99905_2041_1_13 e)

private theorem ec99905_2041_1_621 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_547 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_13 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_547 e) (ec99905_2041_1_13 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_547 e) → @LE.le Real Real.instLE (ec99905_2041_1_13 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_547 e) (ec99905_2041_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_2041_1_547 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_13 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_547 e) (ec99905_2041_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_2041_1_547 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec99905_2041_1_13 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_547 e) (ec99905_2041_1_13 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_547 e) → @LE.le Real Real.instLE (ec99905_2041_1_547 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_547 e) (ec99905_2041_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_13 e) → @LE.le Real Real.instLE (ec99905_2041_1_13 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_547 e) (ec99905_2041_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_547 e) (ec99905_2041_1_13 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_547 e) (ec99905_2041_1_13 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_547 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_13 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_547 e) (ec99905_2041_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_547 e) (ec99905_2041_1_13 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_547 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_13 e)))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_2041_1_608 e).2.2.2.2

private theorem ec99905_2041_1_627 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26210205700) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26210205700) ec99905_2041_1_67 (ec99905_2041_1_551 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26210205700) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26210205700) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26210205700) ec99905_2041_1_67 (ec99905_2041_1_551 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_67 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 26210205700) ec99905_2041_1_67 (ec99905_2041_1_551 e)

private theorem ec99905_2041_1_629 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26210205700) ec99905_2041_1_67 (ec99905_2041_1_551 e) ec99905_2041_1_67 (ec99905_2041_1_551 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 26210205700) ec99905_2041_1_67 (ec99905_2041_1_551 e)

private theorem ec99905_2041_1_631 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26210205700) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26210205700) ec99905_2041_1_67 (ec99905_2041_1_551 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26210205700) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26210205700) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26210205700) ec99905_2041_1_67 (ec99905_2041_1_551 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_67 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 26210205700) ec99905_2041_1_67 (ec99905_2041_1_551 e)

private theorem ec99905_2041_1_639 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_635 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_635 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_635 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99905_2041_1_635 e)

private theorem ec99905_2041_1_662 :
    @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_2041_1_152 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec99905_2041_1_152 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.zeroLinear ec99905_2041_1_152 ec99905_2041_1_88 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec99905_2041_1_49))

private theorem ec99905_2041_1_761 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec99905_2041_1_73 ec99905_2041_1_703 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec99905_2041_1_73 ec99905_2041_1_703) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_73 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 680) ec99905_2041_1_73 ec99905_2041_1_703

private theorem ec99905_2041_1_763 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec99905_2041_1_73 ec99905_2041_1_703 ec99905_2041_1_73 ec99905_2041_1_703 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 680) ec99905_2041_1_73 ec99905_2041_1_703

private theorem ec99905_2041_1_764 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec99905_2041_1_73 ec99905_2041_1_703 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec99905_2041_1_73 ec99905_2041_1_703) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_73 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 680) ec99905_2041_1_73 ec99905_2041_1_703

private theorem ec99905_2041_1_768 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_2041_1_765 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_2041_1_765 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec99905_2041_1_765

private theorem ec99905_2041_1_771 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_2041_1_765 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_2041_1_765 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec99905_2041_1_765

private theorem ec99905_2041_1_787 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_2041_1_106 (ec99905_2041_1_738 e) ec99905_2041_1_106 (ec99905_2041_1_738 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_246 (ec99905_2041_1_738 e)

private theorem ec99905_2041_1_790 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_2041_1_106 (ec99905_2041_1_738 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_2041_1_106 (ec99905_2041_1_738 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_219 (ec99905_2041_1_738 e)

private theorem ec99905_2041_1_792 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_2041_1_106 (ec99905_2041_1_738 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_2041_1_106 (ec99905_2041_1_738 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_106 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_231 (ec99905_2041_1_738 e)

private theorem ec99905_2041_1_795 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_2041_1_106 (ec99905_2041_1_738 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_2041_1_106 (ec99905_2041_1_738 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_106 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_216 (ec99905_2041_1_738 e)

private theorem ec99905_2041_1_802 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_794 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_794 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_794 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec99905_2041_1_794 e)

private theorem ec99905_2041_1_840 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 109096) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 109096) ec99905_2041_1_232 ec99905_2041_1_762 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 109096) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 109096) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 109096) ec99905_2041_1_232 ec99905_2041_1_762) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_232 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 109096) ec99905_2041_1_232 ec99905_2041_1_762

private theorem ec99905_2041_1_842 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 109096) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 109096) ec99905_2041_1_232 ec99905_2041_1_762 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 109096) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 109096) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 109096) ec99905_2041_1_232 ec99905_2041_1_762) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_232 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 109096) ec99905_2041_1_232 ec99905_2041_1_762

private theorem ec99905_2041_1_844 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 109096) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 109096) ec99905_2041_1_232 ec99905_2041_1_762 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 109096) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 109096) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 109096) ec99905_2041_1_232 ec99905_2041_1_762 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 109096) ec99905_2041_1_232 ec99905_2041_1_762

private theorem ec99905_2041_1_846 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 109096) ec99905_2041_1_232 ec99905_2041_1_762 ec99905_2041_1_232 ec99905_2041_1_762 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 109096) ec99905_2041_1_232 ec99905_2041_1_762

private theorem ec99905_2041_1_847 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec99905_2041_1_836 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec99905_2041_1_836 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec99905_2041_1_836 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec99905_2041_1_836

private theorem ec99905_2041_1_848 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_2041_1_836 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_2041_1_836 y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec99905_2041_1_836 (Nat.add k l) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec99905_2041_1_836

private theorem ec99905_2041_1_850 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_2041_1_836 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_2041_1_836 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec99905_2041_1_836

private theorem ec99905_2041_1_852 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec99905_2041_1_836 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec99905_2041_1_836 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec99905_2041_1_836

private theorem ec99905_2041_1_853 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_2041_1_836 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_2041_1_836 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec99905_2041_1_836

private theorem ec99905_2041_1_856 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec99905_2041_1_115 ec99905_2041_1_791 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108) ec99905_2041_1_115 ec99905_2041_1_791) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_115 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 108) ec99905_2041_1_115 ec99905_2041_1_791

private theorem ec99905_2041_1_858 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 50700) ec99905_2041_1_129 ec99905_2041_1_793 ec99905_2041_1_129 ec99905_2041_1_793 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 50700) ec99905_2041_1_129 ec99905_2041_1_793

private theorem ec99905_2041_1_860 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 50700) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 50700) ec99905_2041_1_129 ec99905_2041_1_793 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50700) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 50700) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 50700) ec99905_2041_1_129 ec99905_2041_1_793 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 50700) ec99905_2041_1_129 ec99905_2041_1_793

private theorem ec99905_2041_1_861 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec99905_2041_1_115 ec99905_2041_1_791 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec99905_2041_1_115 ec99905_2041_1_791 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 108) ec99905_2041_1_115 ec99905_2041_1_791

private theorem ec99905_2041_1_863 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec99905_2041_1_115 ec99905_2041_1_791 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108) ec99905_2041_1_115 ec99905_2041_1_791) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_115 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 108) ec99905_2041_1_115 ec99905_2041_1_791

private theorem ec99905_2041_1_864 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec99905_2041_1_115 ec99905_2041_1_791 ec99905_2041_1_115 ec99905_2041_1_791 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 108) ec99905_2041_1_115 ec99905_2041_1_791

private theorem ec99905_2041_1_865 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 50700) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 50700) ec99905_2041_1_129 ec99905_2041_1_793 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50700) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 50700) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 50700) ec99905_2041_1_129 ec99905_2041_1_793) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_129 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 50700) ec99905_2041_1_129 ec99905_2041_1_793

private theorem ec99905_2041_1_868 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 50700) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 50700) ec99905_2041_1_129 ec99905_2041_1_793 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50700) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 50700) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 50700) ec99905_2041_1_129 ec99905_2041_1_793) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_129 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 50700) ec99905_2041_1_129 ec99905_2041_1_793

private theorem ec99905_2041_1_869 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec99905_2041_1_857 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec99905_2041_1_857 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec99905_2041_1_857

private theorem ec99905_2041_1_870 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_2041_1_857 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_2041_1_857 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec99905_2041_1_857

private theorem ec99905_2041_1_871 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_2041_1_857 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_2041_1_857 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec99905_2041_1_857

private theorem ec99905_2041_1_872 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_2041_1_859 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_2041_1_859 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec99905_2041_1_859

private theorem ec99905_2041_1_874 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_2041_1_859 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_2041_1_859 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec99905_2041_1_859

private theorem ec99905_2041_1_882 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_552 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_93 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec99905_2041_1_552 e) (ec99905_2041_1_93 e) (ec99905_2041_1_44 e ec_h0) (ec99905_2041_1_567 e)

private theorem ec99905_2041_1_883 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_2041_1_93 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_2041_1_552 e) (ec99905_2041_1_93 e) (ec99905_2041_1_567 e) (ec99905_2041_1_44 e ec_h0)

private theorem ec99905_2041_1_893 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 737869762948382064684) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 737869762948382064684) ec99905_2041_1_130 (ec99905_2041_1_835 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 737869762948382064684) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 737869762948382064684) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 737869762948382064684) ec99905_2041_1_130 (ec99905_2041_1_835 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_130 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_221 (ec99905_2041_1_835 e)

private theorem ec99905_2041_1_894 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 737869762948382064684) ec99905_2041_1_130 (ec99905_2041_1_835 e) ec99905_2041_1_130 (ec99905_2041_1_835 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_186 (ec99905_2041_1_835 e)

private theorem ec99905_2041_1_897 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 737869762948382064684) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 737869762948382064684) ec99905_2041_1_130 (ec99905_2041_1_835 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 737869762948382064684) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 737869762948382064684) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 737869762948382064684) ec99905_2041_1_130 (ec99905_2041_1_835 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_203 (ec99905_2041_1_835 e)

private theorem ec99905_2041_1_899 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 737869762948382064684) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 737869762948382064684) ec99905_2041_1_130 (ec99905_2041_1_835 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 737869762948382064684) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 737869762948382064684) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 737869762948382064684) ec99905_2041_1_130 (ec99905_2041_1_835 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_130 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_241 (ec99905_2041_1_835 e)

private theorem ec99905_2041_1_901 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_896 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_896 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_2041_1_896 e)

private theorem ec99905_2041_1_902 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 737869762948382064684) ec99905_2041_1_130 (ec99905_2041_1_849 e) ec99905_2041_1_130 (ec99905_2041_1_849 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_186 (ec99905_2041_1_849 e)

private theorem ec99905_2041_1_903 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 737869762948382064684) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 737869762948382064684) ec99905_2041_1_130 (ec99905_2041_1_849 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 737869762948382064684) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 737869762948382064684) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 737869762948382064684) ec99905_2041_1_130 (ec99905_2041_1_849 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_130 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_221 (ec99905_2041_1_849 e)

private theorem ec99905_2041_1_904 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 737869762948382064684) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 737869762948382064684) ec99905_2041_1_130 (ec99905_2041_1_849 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 737869762948382064684) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 737869762948382064684) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 737869762948382064684) ec99905_2041_1_130 (ec99905_2041_1_849 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_203 (ec99905_2041_1_849 e)

private theorem ec99905_2041_1_908 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec99905_2041_1_105 (ec99905_2041_1_851 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404004) ec99905_2041_1_105 (ec99905_2041_1_851 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_105 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 404004) ec99905_2041_1_105 (ec99905_2041_1_851 e)

private theorem ec99905_2041_1_909 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec99905_2041_1_105 (ec99905_2041_1_851 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec99905_2041_1_105 (ec99905_2041_1_851 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 404004) ec99905_2041_1_105 (ec99905_2041_1_851 e)

private theorem ec99905_2041_1_911 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 737869762948382064684) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 737869762948382064684) ec99905_2041_1_130 (ec99905_2041_1_849 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 737869762948382064684) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 737869762948382064684) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 737869762948382064684) ec99905_2041_1_130 (ec99905_2041_1_849 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_130 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_241 (ec99905_2041_1_849 e)

private theorem ec99905_2041_1_912 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec99905_2041_1_105 (ec99905_2041_1_851 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404004) ec99905_2041_1_105 (ec99905_2041_1_851 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_105 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 404004) ec99905_2041_1_105 (ec99905_2041_1_851 e)

private theorem ec99905_2041_1_913 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec99905_2041_1_105 (ec99905_2041_1_851 e) ec99905_2041_1_105 (ec99905_2041_1_851 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 404004) ec99905_2041_1_105 (ec99905_2041_1_851 e)

private theorem ec99905_2041_1_914 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_906 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_906 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_2041_1_906 e)

private theorem ec99905_2041_1_915 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_905 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_905 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_2041_1_905 e)

private theorem ec99905_2041_1_918 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_2041_1_154 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_268 (ec99905_2041_1_154 e) ec99905_2041_1_662 (ec99905_2041_1_457 e ec_h0).1

private theorem ec99905_2041_1_920 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_2041_1_84 e) ec99905_2041_1_70) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_2041_1_459 e).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_2041_1_514 (ec99905_2041_1_84 e) ec99905_2041_1_520 (ec99905_2041_1_41 e ec_h0))

private theorem ec99905_2041_1_927 :
    ∀ (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_2041_1_836 ec99905_2041_1_88 ec99905_2041_1_345 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_2041_1_836 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec99905_2041_1_88) (Nat.mul n ec99905_2041_1_345) :=
  ec99905_2041_1_853 ec99905_2041_1_88 ec99905_2041_1_345

private theorem ec99905_2041_1_928 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18446744073709591462088) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18446744073709591462088) ec99905_2041_1_124 (ec99905_2041_1_910 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18446744073709591462088) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18446744073709591462088) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18446744073709591462088) ec99905_2041_1_124 (ec99905_2041_1_910 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_124 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_204 (ec99905_2041_1_910 e)

private theorem ec99905_2041_1_929 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18446744073709591462088) ec99905_2041_1_124 (ec99905_2041_1_910 e) ec99905_2041_1_124 (ec99905_2041_1_910 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_184 (ec99905_2041_1_910 e)

private theorem ec99905_2041_1_931 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18446744073709591462088) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18446744073709591462088) ec99905_2041_1_124 (ec99905_2041_1_910 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18446744073709591462088) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18446744073709591462088) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18446744073709591462088) ec99905_2041_1_124 (ec99905_2041_1_910 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_124 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_179 (ec99905_2041_1_910 e)

private theorem ec99905_2041_1_932 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18446744073709591462088) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18446744073709591462088) ec99905_2041_1_124 (ec99905_2041_1_910 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18446744073709591462088) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18446744073709591462088) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18446744073709591462088) ec99905_2041_1_124 (ec99905_2041_1_910 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_236 (ec99905_2041_1_910 e)

private theorem ec99905_2041_1_933 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec99905_2041_1_545 e) (ec99905_2041_1_589 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec99905_2041_1_589 e) (ec99905_2041_1_545 e) (ec99905_2041_1_566 e)

private theorem ec99905_2041_1_937 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_930 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_930 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_2041_1_930 e)

private theorem ec99905_2041_1_938 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_930 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_930 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_2041_1_930 e)

private theorem ec99905_2041_1_945 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 56) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 56) ec99905_2041_1_194 (ec99905_2041_1_919 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 56) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 56) ec99905_2041_1_194 (ec99905_2041_1_919 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_194 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 56) ec99905_2041_1_194 (ec99905_2041_1_919 e)

private theorem ec99905_2041_1_946 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 56) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 56) ec99905_2041_1_194 (ec99905_2041_1_919 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 56) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 56) ec99905_2041_1_194 (ec99905_2041_1_919 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_194 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 56) ec99905_2041_1_194 (ec99905_2041_1_919 e)

private theorem ec99905_2041_1_947 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 56) ec99905_2041_1_194 (ec99905_2041_1_919 e) ec99905_2041_1_194 (ec99905_2041_1_919 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 56) ec99905_2041_1_194 (ec99905_2041_1_919 e)

private theorem ec99905_2041_1_950 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 56) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 56) ec99905_2041_1_194 (ec99905_2041_1_919 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 56) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 56) ec99905_2041_1_194 (ec99905_2041_1_919 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 56) ec99905_2041_1_194 (ec99905_2041_1_919 e)

private theorem ec99905_2041_1_951 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_948 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_948 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_948 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_2041_1_948 e)

private theorem ec99905_2041_1_952 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 151257188) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 151257188) ec99905_2041_1_125 (ec99905_2041_1_926 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 151257188) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 151257188) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 151257188) ec99905_2041_1_125 (ec99905_2041_1_926 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_125 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 151257188) ec99905_2041_1_125 (ec99905_2041_1_926 e)

private theorem ec99905_2041_1_954 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 151257188) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 151257188) ec99905_2041_1_125 (ec99905_2041_1_926 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 151257188) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 151257188) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 151257188) ec99905_2041_1_125 (ec99905_2041_1_926 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_125 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 151257188) ec99905_2041_1_125 (ec99905_2041_1_926 e)

private theorem ec99905_2041_1_955 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26214662148) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26214662148) ec99905_2041_1_113 (ec99905_2041_1_925 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26214662148) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26214662148) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26214662148) ec99905_2041_1_113 (ec99905_2041_1_925 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 26214662148) ec99905_2041_1_113 (ec99905_2041_1_925 e)

private theorem ec99905_2041_1_956 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26214662148) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26214662148) ec99905_2041_1_113 (ec99905_2041_1_925 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26214662148) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26214662148) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26214662148) ec99905_2041_1_113 (ec99905_2041_1_925 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_113 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 26214662148) ec99905_2041_1_113 (ec99905_2041_1_925 e)

private theorem ec99905_2041_1_957 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26214662148) ec99905_2041_1_113 (ec99905_2041_1_925 e) ec99905_2041_1_113 (ec99905_2041_1_925 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 26214662148) ec99905_2041_1_113 (ec99905_2041_1_925 e)

private theorem ec99905_2041_1_958 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 151257188) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 151257188) ec99905_2041_1_125 (ec99905_2041_1_926 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 151257188) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 151257188) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 151257188) ec99905_2041_1_125 (ec99905_2041_1_926 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 151257188) ec99905_2041_1_125 (ec99905_2041_1_926 e)

private theorem ec99905_2041_1_959 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 151257188) ec99905_2041_1_125 (ec99905_2041_1_926 e) ec99905_2041_1_125 (ec99905_2041_1_926 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 151257188) ec99905_2041_1_125 (ec99905_2041_1_926 e)

private theorem ec99905_2041_1_960 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26214662148) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26214662148) ec99905_2041_1_113 (ec99905_2041_1_925 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26214662148) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26214662148) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26214662148) ec99905_2041_1_113 (ec99905_2041_1_925 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_113 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 26214662148) ec99905_2041_1_113 (ec99905_2041_1_925 e)

private theorem ec99905_2041_1_963 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_948 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_948 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_948 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec99905_2041_1_948 e)

private theorem ec99905_2041_1_964 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_962 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_962 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_2041_1_962 e)

private theorem ec99905_2041_1_965 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_962 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_962 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_962 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99905_2041_1_962 e)

private theorem ec99905_2041_1_966 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_962 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_962 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_2041_1_962 e)

private theorem ec99905_2041_1_968 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_961 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_961 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_2041_1_961 e)

private theorem ec99905_2041_1_970 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_962 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_962 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec99905_2041_1_962 e)

private theorem ec99905_2041_1_972 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22432) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22432) ec99905_2041_1_227 (ec99905_2041_1_923 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22432) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22432) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22432) ec99905_2041_1_227 (ec99905_2041_1_923 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 22432) ec99905_2041_1_227 (ec99905_2041_1_923 e)

private theorem ec99905_2041_1_974 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22432) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22432) ec99905_2041_1_227 (ec99905_2041_1_923 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22432) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22432) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22432) ec99905_2041_1_227 (ec99905_2041_1_923 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_227 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 22432) ec99905_2041_1_227 (ec99905_2041_1_923 e)

private theorem ec99905_2041_1_975 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22432) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22432) ec99905_2041_1_227 (ec99905_2041_1_923 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22432) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22432) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22432) ec99905_2041_1_227 (ec99905_2041_1_923 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_227 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 22432) ec99905_2041_1_227 (ec99905_2041_1_923 e)

private theorem ec99905_2041_1_976 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22432) ec99905_2041_1_227 (ec99905_2041_1_923 e) ec99905_2041_1_227 (ec99905_2041_1_923 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 22432) ec99905_2041_1_227 (ec99905_2041_1_923 e)

private theorem ec99905_2041_1_979 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_971 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_971 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_971 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99905_2041_1_971 e)

private theorem ec99905_2041_1_982 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_971 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_971 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_971 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_2041_1_971 e)

private theorem ec99905_2041_1_984 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_971 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_971 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_2041_1_971 e)

private theorem ec99905_2041_1_985 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_971 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_971 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec99905_2041_1_971 e)

private theorem ec99905_2041_1_986 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_971 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_971 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_2041_1_971 e)

private theorem ec99905_2041_1_987 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26210205700) ec99905_2041_1_67 (ec99905_2041_1_551 e) ec99905_2041_1_6 ec99905_2041_1_304 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 26210205700) ec99905_2041_1_67 (ec99905_2041_1_551 e) ec99905_2041_1_6 (ec99905_2041_1_138 e) ec99905_2041_1_304 (ec99905_2041_1_629 e)

private theorem ec99905_2041_1_1002 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2508) ec99905_2041_1_220 (ec99905_2041_1_942 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2508) ec99905_2041_1_220 (ec99905_2041_1_942 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_220 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 2508) ec99905_2041_1_220 (ec99905_2041_1_942 e)

private theorem ec99905_2041_1_1003 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2508) ec99905_2041_1_220 (ec99905_2041_1_942 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2508) ec99905_2041_1_220 (ec99905_2041_1_942 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 2508) ec99905_2041_1_220 (ec99905_2041_1_942 e)

private theorem ec99905_2041_1_1005 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2508) ec99905_2041_1_220 (ec99905_2041_1_942 e) ec99905_2041_1_220 (ec99905_2041_1_942 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 2508) ec99905_2041_1_220 (ec99905_2041_1_942 e)

private theorem ec99905_2041_1_1008 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2508) ec99905_2041_1_220 (ec99905_2041_1_942 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2508) ec99905_2041_1_220 (ec99905_2041_1_942 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_220 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 2508) ec99905_2041_1_220 (ec99905_2041_1_942 e)

private theorem ec99905_2041_1_1013 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1009 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1009 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1009 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_2041_1_1009 e)

private theorem ec99905_2041_1_1016 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1009 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1009 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_2041_1_1009 e)

private theorem ec99905_2041_1_1017 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1009 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1009 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec99905_2041_1_1009 e)

private theorem ec99905_2041_1_1019 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1009 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1009 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_2041_1_1009 e)

private theorem ec99905_2041_1_1021 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18889465931478601255774876) ec99905_2041_1_48 (ec99905_2041_1_981 e) ec99905_2041_1_48 (ec99905_2041_1_981 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 18889465931478601255774876) ec99905_2041_1_48 (ec99905_2041_1_981 e)

private theorem ec99905_2041_1_1024 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18889465931478601255774876) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18889465931478601255774876) ec99905_2041_1_48 (ec99905_2041_1_981 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18889465931478601255774876) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18889465931478601255774876) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18889465931478601255774876) ec99905_2041_1_48 (ec99905_2041_1_981 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_48 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 18889465931478601255774876) ec99905_2041_1_48 (ec99905_2041_1_981 e)

private theorem ec99905_2041_1_1025 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18889465931478601255774876) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18889465931478601255774876) ec99905_2041_1_48 (ec99905_2041_1_981 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18889465931478601255774876) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18889465931478601255774876) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18889465931478601255774876) ec99905_2041_1_48 (ec99905_2041_1_981 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_48 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 18889465931478601255774876) ec99905_2041_1_48 (ec99905_2041_1_981 e)

private theorem ec99905_2041_1_1028 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1026 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1026 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1026 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99905_2041_1_1026 e)

private theorem ec99905_2041_1_1040 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_961 e) ec99905_2041_1_88 ec99905_2041_1_237 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_961 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec99905_2041_1_88) (Nat.mul n ec99905_2041_1_237) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_2041_1_961 e) ec99905_2041_1_88 ec99905_2041_1_237

private theorem ec99905_2041_1_1041 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_962 e) ec99905_2041_1_88 ec99905_2041_1_235 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_962 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec99905_2041_1_88) (Nat.mul n ec99905_2041_1_235) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_964 e ec99905_2041_1_88 ec99905_2041_1_235

private theorem ec99905_2041_1_1042 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec99905_2041_1_223 (ec99905_2041_1_996 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4002640) ec99905_2041_1_223 (ec99905_2041_1_996 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_223 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4002640) ec99905_2041_1_223 (ec99905_2041_1_996 e)

private theorem ec99905_2041_1_1044 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec99905_2041_1_223 (ec99905_2041_1_996 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4002640) ec99905_2041_1_223 (ec99905_2041_1_996 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_223 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4002640) ec99905_2041_1_223 (ec99905_2041_1_996 e)

private theorem ec99905_2041_1_1045 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec99905_2041_1_223 (ec99905_2041_1_996 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec99905_2041_1_223 (ec99905_2041_1_996 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4002640) ec99905_2041_1_223 (ec99905_2041_1_996 e)

private theorem ec99905_2041_1_1050 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec99905_2041_1_223 (ec99905_2041_1_996 e) ec99905_2041_1_223 (ec99905_2041_1_996 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4002640) ec99905_2041_1_223 (ec99905_2041_1_996 e)

private theorem ec99905_2041_1_1051 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1043 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1043 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec99905_2041_1_1043 e)

private theorem ec99905_2041_1_1052 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1043 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1043 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1043 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_2041_1_1043 e)

private theorem ec99905_2041_1_1053 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1043 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1043 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_2041_1_1043 e)

private theorem ec99905_2041_1_1055 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1043 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1043 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1043 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec99905_2041_1_1043 e)

private theorem ec99905_2041_1_1056 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1043 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1043 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_2041_1_1043 e)

private theorem ec99905_2041_1_1058 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1043 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1043 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1043 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99905_2041_1_1043 e)

private theorem ec99905_2041_1_1068 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18446744073709591462088) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18446744073709591462088) ec99905_2041_1_124 (ec99905_2041_1_1038 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18446744073709591462088) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18446744073709591462088) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18446744073709591462088) ec99905_2041_1_124 (ec99905_2041_1_1038 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_124 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_179 (ec99905_2041_1_1038 e)

private theorem ec99905_2041_1_1071 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18446744073709591462088) ec99905_2041_1_124 (ec99905_2041_1_1038 e) ec99905_2041_1_124 (ec99905_2041_1_1038 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_184 (ec99905_2041_1_1038 e)

private theorem ec99905_2041_1_1072 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18446744073709591462088) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18446744073709591462088) ec99905_2041_1_124 (ec99905_2041_1_1038 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18446744073709591462088) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18446744073709591462088) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18446744073709591462088) ec99905_2041_1_124 (ec99905_2041_1_1038 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_124 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_204 (ec99905_2041_1_1038 e)

private theorem ec99905_2041_1_1073 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18446744073709591462088) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18446744073709591462088) ec99905_2041_1_124 (ec99905_2041_1_1038 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18446744073709591462088) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18446744073709591462088) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18446744073709591462088) ec99905_2041_1_124 (ec99905_2041_1_1038 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_236 (ec99905_2041_1_1038 e)

private theorem ec99905_2041_1_1074 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1069 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1069 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_2041_1_1069 e)

private theorem ec99905_2041_1_1075 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1069 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1069 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_2041_1_1069 e)

private theorem ec99905_2041_1_1078 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36893488147419143078188) ec99905_2041_1_183 (ec99905_2041_1_1046 e) ec99905_2041_1_183 (ec99905_2041_1_1046 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 36893488147419143078188) ec99905_2041_1_183 (ec99905_2041_1_1046 e)

private theorem ec99905_2041_1_1080 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36893488147419143078188) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36893488147419143078188) ec99905_2041_1_183 (ec99905_2041_1_1046 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36893488147419143078188) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36893488147419143078188) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36893488147419143078188) ec99905_2041_1_183 (ec99905_2041_1_1046 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_183 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 36893488147419143078188) ec99905_2041_1_183 (ec99905_2041_1_1046 e)

private theorem ec99905_2041_1_1081 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36893488147419143078188) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36893488147419143078188) ec99905_2041_1_183 (ec99905_2041_1_1046 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36893488147419143078188) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36893488147419143078188) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36893488147419143078188) ec99905_2041_1_183 (ec99905_2041_1_1046 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 36893488147419143078188) ec99905_2041_1_183 (ec99905_2041_1_1046 e)

private theorem ec99905_2041_1_1084 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36893488147419143078188) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36893488147419143078188) ec99905_2041_1_183 (ec99905_2041_1_1046 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36893488147419143078188) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36893488147419143078188) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36893488147419143078188) ec99905_2041_1_183 (ec99905_2041_1_1046 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_183 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 36893488147419143078188) ec99905_2041_1_183 (ec99905_2041_1_1046 e)

private theorem ec99905_2041_1_1086 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1083 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1083 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec99905_2041_1_1083 e)

private theorem ec99905_2041_1_1087 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1083 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1083 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_2041_1_1083 e)

private theorem ec99905_2041_1_1088 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1083 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1083 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1083 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_2041_1_1083 e)

private theorem ec99905_2041_1_1089 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1083 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1083 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1083 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99905_2041_1_1083 e)

private theorem ec99905_2041_1_1090 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1083 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1083 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_2041_1_1083 e)

private theorem ec99905_2041_1_1108 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_547 e) (ec99905_2041_1_13 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_2041_1_608 e).1 ((ec99905_2041_1_458 e).1 (ec99905_2041_1_883 e ec_h0)) (ec99905_2041_1_460 e ec_h0)

private theorem ec99905_2041_1_1109 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec99905_2041_1_73 ec99905_2041_1_703 ec99905_2041_1_38 ec99905_2041_1_271 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 680) ec99905_2041_1_73 ec99905_2041_1_703 ec99905_2041_1_38 ec99905_2041_1_530 ec99905_2041_1_271 ec99905_2041_1_763

private theorem ec99905_2041_1_1111 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18446744073709591462188) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18446744073709591462188) ec99905_2041_1_217 (ec99905_2041_1_1097 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18446744073709591462188) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18446744073709591462188) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18446744073709591462188) ec99905_2041_1_217 (ec99905_2041_1_1097 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_217 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 18446744073709591462188) ec99905_2041_1_217 (ec99905_2041_1_1097 e)

private theorem ec99905_2041_1_1112 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18446744073709591462188) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18446744073709591462188) ec99905_2041_1_217 (ec99905_2041_1_1097 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18446744073709591462188) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18446744073709591462188) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18446744073709591462188) ec99905_2041_1_217 (ec99905_2041_1_1097 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_217 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 18446744073709591462188) ec99905_2041_1_217 (ec99905_2041_1_1097 e)

private theorem ec99905_2041_1_1114 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26210205700) ec99905_2041_1_67 (ec99905_2041_1_551 e)) ec99905_2041_1_88 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_67 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_627 e (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 26210205700)) (ec99905_2041_1_987 e)

private theorem ec99905_2041_1_1115 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18446744073709591462188) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18446744073709591462188) ec99905_2041_1_217 (ec99905_2041_1_1097 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18446744073709591462188) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18446744073709591462188) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18446744073709591462188) ec99905_2041_1_217 (ec99905_2041_1_1097 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 18446744073709591462188) ec99905_2041_1_217 (ec99905_2041_1_1097 e)

private theorem ec99905_2041_1_1116 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18446744073709591462188) ec99905_2041_1_217 (ec99905_2041_1_1097 e) ec99905_2041_1_217 (ec99905_2041_1_1097 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 18446744073709591462188) ec99905_2041_1_217 (ec99905_2041_1_1097 e)

private theorem ec99905_2041_1_1117 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1113 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1113 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_2041_1_1113 e)

private theorem ec99905_2041_1_1118 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1113 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1113 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1113 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99905_2041_1_1113 e)

private theorem ec99905_2041_1_1119 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1113 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1113 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_2041_1_1113 e)

private theorem ec99905_2041_1_1120 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1113 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1113 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec99905_2041_1_1113 e)

private theorem ec99905_2041_1_1121 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1113 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1113 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1113 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_2041_1_1113 e)

private theorem ec99905_2041_1_1122 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_2041_1_106 (ec99905_2041_1_1103 e) ec99905_2041_1_106 (ec99905_2041_1_1103 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_246 (ec99905_2041_1_1103 e)

private theorem ec99905_2041_1_1123 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_2041_1_106 (ec99905_2041_1_1103 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_2041_1_106 (ec99905_2041_1_1103 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_106 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_216 (ec99905_2041_1_1103 e)

private theorem ec99905_2041_1_1125 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_2041_1_106 (ec99905_2041_1_1103 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_2041_1_106 (ec99905_2041_1_1103 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_219 (ec99905_2041_1_1103 e)

private theorem ec99905_2041_1_1126 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1083 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_2041_1_88) ec99905_2041_1_316 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1083 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec99905_2041_1_88)) (Nat.mul n ec99905_2041_1_316) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1090 e ec99905_2041_1_88 ec99905_2041_1_316

private theorem ec99905_2041_1_1127 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_2041_1_106 (ec99905_2041_1_1103 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_2041_1_106 (ec99905_2041_1_1103 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_106 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_231 (ec99905_2041_1_1103 e)

private theorem ec99905_2041_1_1128 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec99905_2041_1_507 (ec99905_2041_1_1077 e)) (ec99905_2041_1_1077 e) Bool.false (nat_lit 10) (nat_lit 1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec99905_2041_1_507 (ec99905_2041_1_1077 e) Bool.false (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

private theorem ec99905_2041_1_1132 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_2041_1_106 (ec99905_2041_1_738 e) ec99905_2041_1_50 ec99905_2041_1_561 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_790 e ec99905_2041_1_50 (ec99905_2041_1_154 e) ec99905_2041_1_561 (ec99905_2041_1_787 e)

private theorem ec99905_2041_1_1134 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_684 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_13 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec99905_2041_1_684 e) (ec99905_2041_1_13 e) (@OAI.NumberTheory.Transcendence.Mobile.Config.Valid.ell_ge (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e) (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.valid e)) ((ec99905_2041_1_588 e).1 (ec99905_2041_1_883 e ec_h0))

private theorem ec99905_2041_1_1143 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1113 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_2041_1_88) ec99905_2041_1_318 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1113 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec99905_2041_1_88)) (Nat.mul n ec99905_2041_1_318) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1117 e ec99905_2041_1_88 ec99905_2041_1_318

private theorem ec99905_2041_1_1155 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 109096) ec99905_2041_1_232 ec99905_2041_1_762 ec99905_2041_1_117 ec99905_2041_1_625 :=
  ec99905_2041_1_844 ec99905_2041_1_117 ec99905_2041_1_46 ec99905_2041_1_625 ec99905_2041_1_846

private theorem ec99905_2041_1_1156 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_547 e) (ec99905_2041_1_13 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_547 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_13 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_2041_1_621 e).2.2.2.2.2.2.1 (ec99905_2041_1_1108 e ec_h0)

private theorem ec99905_2041_1_1159 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec99905_2041_1_115 ec99905_2041_1_791 ec99905_2041_1_74 ec99905_2041_1_720 :=
  ec99905_2041_1_861 ec99905_2041_1_74 ec99905_2041_1_45 ec99905_2041_1_720 ec99905_2041_1_864

private theorem ec99905_2041_1_1160 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 50700) ec99905_2041_1_129 ec99905_2041_1_793 ec99905_2041_1_51 ec99905_2041_1_707 :=
  ec99905_2041_1_860 ec99905_2041_1_51 ec99905_2041_1_46 ec99905_2041_1_707 ec99905_2041_1_858

private theorem ec99905_2041_1_1161 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_2041_1_521 e) (ec99905_2041_1_138 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec99905_2041_1_521 e) (ec99905_2041_1_138 e) (ec99905_2041_1_521 e) (ec99905_2041_1_233 e ec99905_2041_1_88 (ec99905_2041_1_521 e) ec99905_2041_1_88 (ec99905_2041_1_521 e) (ec99905_2041_1_242 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' ec99905_2041_1_88) (ec99905_2041_1_531 e)) (ec99905_2041_1_242 e)

private theorem ec99905_2041_1_1166 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_2041_1_898 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_268 (ec99905_2041_1_898 e) ec99905_2041_1_662 (ec99905_2041_1_96 (ec99905_2041_1_881 e) (OAI.NumberTheory.Transcendence.Mobile.Layout.idle_pos e)).1

private theorem ec99905_2041_1_1167 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 737869762948382064684) ec99905_2041_1_130 (ec99905_2041_1_835 e) ec99905_2041_1_54 (ec99905_2041_1_557 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_897 e ec99905_2041_1_54 (ec99905_2041_1_548 e) (ec99905_2041_1_557 e) (ec99905_2041_1_894 e)

private theorem ec99905_2041_1_1176 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec99905_2041_1_105 (ec99905_2041_1_851 e) ec99905_2041_1_47 (ec99905_2041_1_747 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_909 e ec99905_2041_1_47 (ec99905_2041_1_165 e) (ec99905_2041_1_747 e) (ec99905_2041_1_913 e)

private theorem ec99905_2041_1_1178 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 737869762948382064684) ec99905_2041_1_130 (ec99905_2041_1_849 e) ec99905_2041_1_54 (ec99905_2041_1_557 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_904 e ec99905_2041_1_54 (ec99905_2041_1_576 e) (ec99905_2041_1_557 e) (ec99905_2041_1_902 e)

private theorem ec99905_2041_1_1182 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36893488147419143078088) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36893488147419143078088) ec99905_2041_1_128 (ec99905_2041_1_1180 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36893488147419143078088) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36893488147419143078088) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36893488147419143078088) ec99905_2041_1_128 (ec99905_2041_1_1180 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_128 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 36893488147419143078088) ec99905_2041_1_128 (ec99905_2041_1_1180 e)

private theorem ec99905_2041_1_1183 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36893488147419143078088) ec99905_2041_1_128 (ec99905_2041_1_1180 e) ec99905_2041_1_128 (ec99905_2041_1_1180 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 36893488147419143078088) ec99905_2041_1_128 (ec99905_2041_1_1180 e)

private theorem ec99905_2041_1_1184 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36893488147419143078088) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36893488147419143078088) ec99905_2041_1_128 (ec99905_2041_1_1180 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36893488147419143078088) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36893488147419143078088) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36893488147419143078088) ec99905_2041_1_128 (ec99905_2041_1_1180 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 36893488147419143078088) ec99905_2041_1_128 (ec99905_2041_1_1180 e)

private theorem ec99905_2041_1_1185 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36893488147419143078088) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36893488147419143078088) ec99905_2041_1_128 (ec99905_2041_1_1180 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36893488147419143078088) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36893488147419143078088) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36893488147419143078088) ec99905_2041_1_128 (ec99905_2041_1_1180 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_128 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 36893488147419143078088) ec99905_2041_1_128 (ec99905_2041_1_1180 e)

private theorem ec99905_2041_1_1186 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1181 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1181 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_2041_1_1181 e)

private theorem ec99905_2041_1_1187 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1181 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1181 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_2041_1_1181 e)

private theorem ec99905_2041_1_1188 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1181 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1181 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1181 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99905_2041_1_1181 e)

private theorem ec99905_2041_1_1189 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_2041_1_106 (ec99905_2041_1_738 e) ec99905_2041_1_18 ec99905_2041_1_321 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_790 e ec99905_2041_1_18 ec99905_2041_1_152 ec99905_2041_1_321 (ec99905_2041_1_1132 e)

private theorem ec99905_2041_1_1191 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18446744073709591462088) ec99905_2041_1_124 (ec99905_2041_1_910 e) ec99905_2041_1_59 (ec99905_2041_1_831 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_932 e ec99905_2041_1_59 (ec99905_2041_1_63 e) (ec99905_2041_1_831 e) (ec99905_2041_1_929 e)

private theorem ec99905_2041_1_1197 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 56) ec99905_2041_1_194 (ec99905_2041_1_919 e) ec99905_2041_1_120 (ec99905_2041_1_816 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_950 e ec99905_2041_1_120 (ec99905_2041_1_154 e) (ec99905_2041_1_816 e) (ec99905_2041_1_947 e)

private theorem ec99905_2041_1_1200 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 151257188) ec99905_2041_1_125 (ec99905_2041_1_926 e) ec99905_2041_1_61 (ec99905_2041_1_750 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_958 e ec99905_2041_1_61 (ec99905_2041_1_534 e) (ec99905_2041_1_750 e) (ec99905_2041_1_959 e)

private theorem ec99905_2041_1_1201 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26214662148) ec99905_2041_1_113 (ec99905_2041_1_925 e) ec99905_2041_1_55 (ec99905_2041_1_730 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_955 e ec99905_2041_1_55 (ec99905_2041_1_583 e) (ec99905_2041_1_730 e) (ec99905_2041_1_957 e)

private theorem ec99905_2041_1_1203 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22432) ec99905_2041_1_227 (ec99905_2041_1_923 e) ec99905_2041_1_122 (ec99905_2041_1_745 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_972 e ec99905_2041_1_122 ec99905_2041_1_530 (ec99905_2041_1_745 e) (ec99905_2041_1_976 e)

private theorem ec99905_2041_1_1207 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 109096) ec99905_2041_1_232 ec99905_2041_1_762 ec99905_2041_1_56 ec99905_2041_1_513 :=
  ec99905_2041_1_844 ec99905_2041_1_56 ec99905_2041_1_45 ec99905_2041_1_513 ec99905_2041_1_1155

private theorem ec99905_2041_1_1208 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 188894659314786012559131160) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 188894659314786012559131160) ec99905_2041_1_213 (ec99905_2041_1_1199 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 188894659314786012559131160) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 188894659314786012559131160) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 188894659314786012559131160) ec99905_2041_1_213 (ec99905_2041_1_1199 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 188894659314786012559131160) ec99905_2041_1_213 (ec99905_2041_1_1199 e)

private theorem ec99905_2041_1_1209 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 188894659314786012559131160) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 188894659314786012559131160) ec99905_2041_1_213 (ec99905_2041_1_1199 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 188894659314786012559131160) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 188894659314786012559131160) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 188894659314786012559131160) ec99905_2041_1_213 (ec99905_2041_1_1199 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_213 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 188894659314786012559131160) ec99905_2041_1_213 (ec99905_2041_1_1199 e)

private theorem ec99905_2041_1_1211 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 188894659314786012559131160) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 188894659314786012559131160) ec99905_2041_1_213 (ec99905_2041_1_1199 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 188894659314786012559131160) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 188894659314786012559131160) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 188894659314786012559131160) ec99905_2041_1_213 (ec99905_2041_1_1199 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_213 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 188894659314786012559131160) ec99905_2041_1_213 (ec99905_2041_1_1199 e)

private theorem ec99905_2041_1_1213 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 188894659314786012559131160) ec99905_2041_1_213 (ec99905_2041_1_1199 e) ec99905_2041_1_213 (ec99905_2041_1_1199 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 188894659314786012559131160) ec99905_2041_1_213 (ec99905_2041_1_1199 e)

private theorem ec99905_2041_1_1214 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1212 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1212 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1212 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_2041_1_1212 e)

private theorem ec99905_2041_1_1215 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1212 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1212 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1212 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99905_2041_1_1212 e)

private theorem ec99905_2041_1_1216 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1212 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1212 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_2041_1_1212 e)

private theorem ec99905_2041_1_1217 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1212 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1212 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec99905_2041_1_1212 e)

private theorem ec99905_2041_1_1218 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1212 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1212 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_2041_1_1212 e)

private theorem ec99905_2041_1_1221 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2508) ec99905_2041_1_220 (ec99905_2041_1_942 e) ec99905_2041_1_116 (ec99905_2041_1_873 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1003 e ec99905_2041_1_116 (ec99905_2041_1_248 e) (ec99905_2041_1_873 e) (ec99905_2041_1_1005 e)

private theorem ec99905_2041_1_1222 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 50700) ec99905_2041_1_129 ec99905_2041_1_793 ec99905_2041_1_24 ec99905_2041_1_281 :=
  ec99905_2041_1_860 ec99905_2041_1_24 ec99905_2041_1_530 ec99905_2041_1_281 ec99905_2041_1_1160

private theorem ec99905_2041_1_1223 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec99905_2041_1_115 ec99905_2041_1_791 ec99905_2041_1_33 ec99905_2041_1_286 :=
  ec99905_2041_1_861 ec99905_2041_1_33 ec99905_2041_1_530 ec99905_2041_1_286 ec99905_2041_1_1159

private theorem ec99905_2041_1_1225 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec99905_2041_1_53 (ec99905_2041_1_1219 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec99905_2041_1_53 (ec99905_2041_1_1219 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_53 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 44) ec99905_2041_1_53 (ec99905_2041_1_1219 e)

private theorem ec99905_2041_1_1226 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec99905_2041_1_53 (ec99905_2041_1_1219 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec99905_2041_1_53 (ec99905_2041_1_1219 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_53 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 44) ec99905_2041_1_53 (ec99905_2041_1_1219 e)

private theorem ec99905_2041_1_1227 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec99905_2041_1_53 (ec99905_2041_1_1219 e) ec99905_2041_1_53 (ec99905_2041_1_1219 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 44) ec99905_2041_1_53 (ec99905_2041_1_1219 e)

private theorem ec99905_2041_1_1230 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1212 e) ec99905_2041_1_88 ec99905_2041_1_344 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1212 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec99905_2041_1_88) (Nat.mul n ec99905_2041_1_344) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1218 e ec99905_2041_1_88 ec99905_2041_1_344

private theorem ec99905_2041_1_1232 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18889465931478601255774876) ec99905_2041_1_48 (ec99905_2041_1_981 e) ec99905_2041_1_12 ec99905_2041_1_325 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 18889465931478601255774876) ec99905_2041_1_48 (ec99905_2041_1_981 e) ec99905_2041_1_12 (ec99905_2041_1_917 e) ec99905_2041_1_325 (ec99905_2041_1_1021 e)

private theorem ec99905_2041_1_1233 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_2041_1_540 e) (ec99905_2041_1_138 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_198 e ec99905_2041_1_159 ec99905_2041_1_88 (ec99905_2041_1_540 e) (ec99905_2041_1_138 e) (ec99905_2041_1_564 e) (ec99905_2041_1_1161 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec99905_2041_1_159 ec99905_2041_1_88 Bool.false (nat_lit 1) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec99905_2041_1_77))

private theorem ec99905_2041_1_1234 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 737869762948382064684) ec99905_2041_1_130 (ec99905_2041_1_835 e) ec99905_2041_1_32 ec99905_2041_1_290 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_897 e ec99905_2041_1_32 (ec99905_2041_1_138 e) ec99905_2041_1_290 (ec99905_2041_1_1167 e)

private theorem ec99905_2041_1_1237 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 737869762948382064684) ec99905_2041_1_130 (ec99905_2041_1_849 e) ec99905_2041_1_32 ec99905_2041_1_290 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_904 e ec99905_2041_1_32 (ec99905_2041_1_138 e) ec99905_2041_1_290 (ec99905_2041_1_1178 e)

private theorem ec99905_2041_1_1240 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec99905_2041_1_223 (ec99905_2041_1_996 e) ec99905_2041_1_107 ec99905_2041_1_824 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1045 e ec99905_2041_1_107 (ec99905_2041_1_583 e) ec99905_2041_1_824 (ec99905_2041_1_1050 e)

private theorem ec99905_2041_1_1243 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec99905_2041_1_105 (ec99905_2041_1_851 e) ec99905_2041_1_26 ec99905_2041_1_317 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_909 e ec99905_2041_1_26 (ec99905_2041_1_583 e) ec99905_2041_1_317 (ec99905_2041_1_1176 e)

private theorem ec99905_2041_1_1244 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 94447329657393006280161280) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 94447329657393006280161280) ec99905_2041_1_225 (ec99905_2041_1_1239 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94447329657393006280161280) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94447329657393006280161280) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 94447329657393006280161280) ec99905_2041_1_225 (ec99905_2041_1_1239 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_225 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 94447329657393006280161280) ec99905_2041_1_225 (ec99905_2041_1_1239 e)

private theorem ec99905_2041_1_1245 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 94447329657393006280161280) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 94447329657393006280161280) ec99905_2041_1_225 (ec99905_2041_1_1239 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94447329657393006280161280) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94447329657393006280161280) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 94447329657393006280161280) ec99905_2041_1_225 (ec99905_2041_1_1239 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_225 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 94447329657393006280161280) ec99905_2041_1_225 (ec99905_2041_1_1239 e)

private theorem ec99905_2041_1_1246 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 94447329657393006280161280) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 94447329657393006280161280) ec99905_2041_1_225 (ec99905_2041_1_1239 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94447329657393006280161280) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94447329657393006280161280) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 94447329657393006280161280) ec99905_2041_1_225 (ec99905_2041_1_1239 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 94447329657393006280161280) ec99905_2041_1_225 (ec99905_2041_1_1239 e)

private theorem ec99905_2041_1_1248 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 94447329657393006280161280) ec99905_2041_1_225 (ec99905_2041_1_1239 e) ec99905_2041_1_225 (ec99905_2041_1_1239 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 94447329657393006280161280) ec99905_2041_1_225 (ec99905_2041_1_1239 e)

private theorem ec99905_2041_1_1249 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1247 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1247 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_2041_1_1247 e)

private theorem ec99905_2041_1_1250 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1247 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1247 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1247 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99905_2041_1_1247 e)

private theorem ec99905_2041_1_1251 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1247 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1247 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec99905_2041_1_1247 e)

private theorem ec99905_2041_1_1252 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1247 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1247 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_2041_1_1247 e)

private theorem ec99905_2041_1_1253 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1247 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1247 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1247 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_2041_1_1247 e)

private theorem ec99905_2041_1_1254 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_2041_1_548 e) (ec99905_2041_1_263 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_198 e ec99905_2041_1_155 ec99905_2041_1_166 (ec99905_2041_1_548 e) (ec99905_2041_1_263 e) (ec99905_2041_1_550 e) (ec99905_2041_1_182 e (nat_lit 10) ec99905_2041_1_88 (ec99905_2041_1_138 e) (ec99905_2041_1_1161 e)) ec99905_2041_1_554

private theorem ec99905_2041_1_1255 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_2041_1_138 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_2041_1_589 e) (ec99905_2041_1_138 e) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_2041_1_545 e) (ec99905_2041_1_589 e) (ec99905_2041_1_920 e ec_h0) (ec99905_2041_1_933 e)) (ec99905_2041_1_882 e ec_h0)

private theorem ec99905_2041_1_1256 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18446744073709591462088) ec99905_2041_1_124 (ec99905_2041_1_1038 e) ec99905_2041_1_59 (ec99905_2041_1_831 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1073 e ec99905_2041_1_59 (ec99905_2041_1_692 e) (ec99905_2041_1_831 e) (ec99905_2041_1_1071 e)

private theorem ec99905_2041_1_1259 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1247 e) ec99905_2041_1_88 ec99905_2041_1_274 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1247 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec99905_2041_1_88) (Nat.mul n ec99905_2041_1_274) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1252 e ec99905_2041_1_88 ec99905_2041_1_274

private theorem ec99905_2041_1_1260 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 109096) ec99905_2041_1_232 ec99905_2041_1_762 ec99905_2041_1_30 ec99905_2041_1_340 :=
  ec99905_2041_1_844 ec99905_2041_1_30 ec99905_2041_1_42 ec99905_2041_1_340 ec99905_2041_1_1207

private theorem ec99905_2041_1_1262 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36893488147419143078188) ec99905_2041_1_183 (ec99905_2041_1_1046 e) ec99905_2041_1_126 (ec99905_2041_1_980 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1081 e ec99905_2041_1_126 (ec99905_2041_1_63 e) (ec99905_2041_1_980 e) (ec99905_2041_1_1078 e)

private theorem ec99905_2041_1_1264 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18446744073709591462088) ec99905_2041_1_124 (ec99905_2041_1_910 e) ec99905_2041_1_16 ec99905_2041_1_293 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_932 e ec99905_2041_1_16 (ec99905_2041_1_705 e) ec99905_2041_1_293 (ec99905_2041_1_1191 e)

private theorem ec99905_2041_1_1265 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26214662148) ec99905_2041_1_113 (ec99905_2041_1_925 e) ec99905_2041_1_11 ec99905_2041_1_302 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_955 e ec99905_2041_1_11 (ec99905_2041_1_545 e) ec99905_2041_1_302 (ec99905_2041_1_1201 e)

private theorem ec99905_2041_1_1267 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 151257188) ec99905_2041_1_125 (ec99905_2041_1_926 e) ec99905_2041_1_8 ec99905_2041_1_294 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_958 e ec99905_2041_1_8 (ec99905_2041_1_569 e) ec99905_2041_1_294 (ec99905_2041_1_1200 e)

private theorem ec99905_2041_1_1268 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 56) ec99905_2041_1_194 (ec99905_2041_1_919 e) ec99905_2041_1_68 ec99905_2041_1_565 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_950 e ec99905_2041_1_68 (ec99905_2041_1_517 e) ec99905_2041_1_565 (ec99905_2041_1_1197 e)

private theorem ec99905_2041_1_1269 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22432) ec99905_2041_1_227 (ec99905_2041_1_923 e) ec99905_2041_1_78 ec99905_2041_1_558 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_972 e ec99905_2041_1_78 (ec99905_2041_1_248 e) ec99905_2041_1_558 (ec99905_2041_1_1203 e)

private theorem ec99905_2041_1_1270 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18446744073709591462188) ec99905_2041_1_217 (ec99905_2041_1_1097 e) ec99905_2041_1_127 (ec99905_2041_1_967 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1115 e ec99905_2041_1_127 (ec99905_2041_1_548 e) (ec99905_2041_1_967 e) (ec99905_2041_1_1116 e)

private theorem ec99905_2041_1_1271 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_2041_1_106 (ec99905_2041_1_1103 e) ec99905_2041_1_50 (ec99905_2041_1_1034 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1125 e ec99905_2041_1_50 (ec99905_2041_1_456 e) (ec99905_2041_1_1034 e) (ec99905_2041_1_1122 e)

private theorem ec99905_2041_1_1272 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec99905_2041_1_1129 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 10) (ec99905_2041_1_1077 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec99905_2041_1_1129 e) (ec99905_2041_1_1077 e) Bool.false (nat_lit 10) (nat_lit 0) (ec99905_2041_1_1128 e)

private theorem ec99905_2041_1_1273 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 109096) ec99905_2041_1_232 ec99905_2041_1_762) ec99905_2041_1_88 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_232 (nat_lit 1)) :=
  ec99905_2041_1_840 (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 109096)) ec99905_2041_1_1260

private theorem ec99905_2041_1_1274 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2508) ec99905_2041_1_220 (ec99905_2041_1_942 e) ec99905_2041_1_72 (ec99905_2041_1_746 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1003 e ec99905_2041_1_72 (ec99905_2041_1_258 e) (ec99905_2041_1_746 e) (ec99905_2041_1_1221 e)

private theorem ec99905_2041_1_1278 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec99905_2041_1_223 (ec99905_2041_1_996 e) ec99905_2041_1_60 ec99905_2041_1_555 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1045 e ec99905_2041_1_60 ec99905_2041_1_530 ec99905_2041_1_555 (ec99905_2041_1_1240 e)

private theorem ec99905_2041_1_1280 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26214662148) ec99905_2041_1_113 (ec99905_2041_1_925 e)) ec99905_2041_1_88 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_113 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_960 e (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 26214662148)) (ec99905_2041_1_1265 e)

private theorem ec99905_2041_1_1281 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 151257188) ec99905_2041_1_125 (ec99905_2041_1_926 e)) ec99905_2041_1_88 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_125 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_952 e (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 151257188)) (ec99905_2041_1_1267 e)

private theorem ec99905_2041_1_1283 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 56) ec99905_2041_1_194 (ec99905_2041_1_919 e) ec99905_2041_1_7 ec99905_2041_1_284 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_950 e ec99905_2041_1_7 ec99905_2041_1_155 ec99905_2041_1_284 (ec99905_2041_1_1268 e)

private theorem ec99905_2041_1_1284 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18446744073709591462088) ec99905_2041_1_124 (ec99905_2041_1_1038 e) ec99905_2041_1_16 ec99905_2041_1_293 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1073 e ec99905_2041_1_16 (ec99905_2041_1_705 e) ec99905_2041_1_293 (ec99905_2041_1_1256 e)

private theorem ec99905_2041_1_1285 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22432) ec99905_2041_1_227 (ec99905_2041_1_923 e) ec99905_2041_1_19 ec99905_2041_1_320 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_972 e ec99905_2041_1_19 ec99905_2041_1_139 ec99905_2041_1_320 (ec99905_2041_1_1269 e)

private theorem ec99905_2041_1_1292 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36893488147419143078188) ec99905_2041_1_183 (ec99905_2041_1_1046 e) ec99905_2041_1_71 (ec99905_2041_1_810 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1081 e ec99905_2041_1_71 (ec99905_2041_1_576 e) (ec99905_2041_1_810 e) (ec99905_2041_1_1262 e)

private theorem ec99905_2041_1_1296 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2508) ec99905_2041_1_220 (ec99905_2041_1_942 e) ec99905_2041_1_37 ec99905_2041_1_313 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1003 e ec99905_2041_1_37 (ec99905_2041_1_569 e) ec99905_2041_1_313 (ec99905_2041_1_1274 e)

private theorem ec99905_2041_1_1298 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 56) ec99905_2041_1_194 (ec99905_2041_1_919 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_2041_1_88) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_194 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_946 e (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 56)) (ec99905_2041_1_1283 e)

private theorem ec99905_2041_1_1299 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec99905_2041_1_223 (ec99905_2041_1_996 e) ec99905_2041_1_39 ec99905_2041_1_330 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1045 e ec99905_2041_1_39 ec99905_2041_1_139 ec99905_2041_1_330 (ec99905_2041_1_1278 e)

private theorem ec99905_2041_1_1300 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18446744073709591462188) ec99905_2041_1_217 (ec99905_2041_1_1097 e) ec99905_2041_1_69 (ec99905_2041_1_811 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1115 e ec99905_2041_1_69 (ec99905_2041_1_534 e) (ec99905_2041_1_811 e) (ec99905_2041_1_1270 e)

private theorem ec99905_2041_1_1304 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_2041_1_106 (ec99905_2041_1_1103 e) ec99905_2041_1_18 (ec99905_2041_1_922 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1125 e ec99905_2041_1_18 (ec99905_2041_1_506 e) (ec99905_2041_1_922 e) (ec99905_2041_1_1271 e)

private theorem ec99905_2041_1_1305 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36893488147419143078088) ec99905_2041_1_128 (ec99905_2041_1_1180 e) ec99905_2041_1_58 (ec99905_2041_1_1150 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1184 e ec99905_2041_1_58 (ec99905_2041_1_690 e) (ec99905_2041_1_1150 e) (ec99905_2041_1_1183 e)

private theorem ec99905_2041_1_1309 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_2041_1_433 e (ec99905_2041_1_517 e)) (ec99905_2041_1_692 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec99905_2041_1_433 e (ec99905_2041_1_517 e)) (ec99905_2041_1_692 e) (ec99905_2041_1_788 e) (ec99905_2041_1_233 e (ec99905_2041_1_517 e) (ec99905_2041_1_521 e) (ec99905_2041_1_655 e) (ec99905_2041_1_788 e) (ec99905_2041_1_242 e) (ec99905_2041_1_523 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec99905_2041_1_517 e) (ec99905_2041_1_521 e) ec99905_2041_1_88 (ec99905_2041_1_521 e) (ec99905_2041_1_531 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec99905_2041_1_517 e) (ec99905_2041_1_138 e) (ec99905_2041_1_655 e) (ec99905_2041_1_521 e) (ec99905_2041_1_788 e) (ec99905_2041_1_523 e) (ec99905_2041_1_242 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec99905_2041_1_517 e) ec99905_2041_1_88 (ec99905_2041_1_521 e) (ec99905_2041_1_521 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec99905_2041_1_521 e))))

private theorem ec99905_2041_1_1311 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4002640) ec99905_2041_1_223 (ec99905_2041_1_996 e)) ec99905_2041_1_88 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_223 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1044 e (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4002640)) (ec99905_2041_1_1299 e)

private theorem ec99905_2041_1_1313 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28039050992038518462160) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28039050992038518462160) ec99905_2041_1_626 (ec99905_2041_1_1308 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28039050992038518462160) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28039050992038518462160) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28039050992038518462160) ec99905_2041_1_626 (ec99905_2041_1_1308 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_626 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 28039050992038518462160) ec99905_2041_1_626 (ec99905_2041_1_1308 e)

private theorem ec99905_2041_1_1314 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28039050992038518462160) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28039050992038518462160) ec99905_2041_1_626 (ec99905_2041_1_1308 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28039050992038518462160) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28039050992038518462160) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28039050992038518462160) ec99905_2041_1_626 (ec99905_2041_1_1308 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_626 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 28039050992038518462160) ec99905_2041_1_626 (ec99905_2041_1_1308 e)

private theorem ec99905_2041_1_1315 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28039050992038518462160) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28039050992038518462160) ec99905_2041_1_626 (ec99905_2041_1_1308 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28039050992038518462160) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28039050992038518462160) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28039050992038518462160) ec99905_2041_1_626 (ec99905_2041_1_1308 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 28039050992038518462160) ec99905_2041_1_626 (ec99905_2041_1_1308 e)

private theorem ec99905_2041_1_1316 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28039050992038518462160) ec99905_2041_1_626 (ec99905_2041_1_1308 e) ec99905_2041_1_626 (ec99905_2041_1_1308 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 28039050992038518462160) ec99905_2041_1_626 (ec99905_2041_1_1308 e)

private theorem ec99905_2041_1_1317 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1312 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1312 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1312 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec99905_2041_1_1312 e)

private theorem ec99905_2041_1_1318 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_2041_1_1312 e)

private theorem ec99905_2041_1_1319 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1312 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1312 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99905_2041_1_1312 e)

private theorem ec99905_2041_1_1320 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1312 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1312 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec99905_2041_1_1312 e)

private theorem ec99905_2041_1_1321 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1312 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1312 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_2041_1_1312 e)

private theorem ec99905_2041_1_1322 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1312 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1312 e) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec99905_2041_1_1312 e)

private theorem ec99905_2041_1_1323 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1312 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1312 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_2041_1_1312 e)

private theorem ec99905_2041_1_1324 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec99905_2041_1_1312 e)

private theorem ec99905_2041_1_1325 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1312 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1312 e) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1312 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec99905_2041_1_1312 e)

private theorem ec99905_2041_1_1326 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1312 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1312 e) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec99905_2041_1_1312 e)

private theorem ec99905_2041_1_1327 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36893488147419143078188) ec99905_2041_1_183 (ec99905_2041_1_1046 e) ec99905_2041_1_27 ec99905_2041_1_297 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1081 e ec99905_2041_1_27 (ec99905_2041_1_690 e) ec99905_2041_1_297 (ec99905_2041_1_1292 e)

private theorem ec99905_2041_1_1328 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1312 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_2041_1_263 e)) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1312 e) y l → @Eq Real y (ec99905_2041_1_263 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1322 e (ec99905_2041_1_263 e)

private theorem ec99905_2041_1_1333 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 188894659314786012559131160) ec99905_2041_1_213 (ec99905_2041_1_1199 e) ec99905_2041_1_101 (ec99905_2041_1_1152 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1208 e ec99905_2041_1_101 (ec99905_2041_1_917 e) (ec99905_2041_1_1152 e) (ec99905_2041_1_1213 e)

private theorem ec99905_2041_1_1336 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18446744073709591462188) ec99905_2041_1_217 (ec99905_2041_1_1097 e) ec99905_2041_1_28 ec99905_2041_1_312 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1115 e ec99905_2041_1_28 (ec99905_2041_1_692 e) ec99905_2041_1_312 (ec99905_2041_1_1300 e)

private theorem ec99905_2041_1_1338 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec99905_2041_1_53 (ec99905_2041_1_1219 e) ec99905_2041_1_35 (ec99905_2041_1_1093 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 44) ec99905_2041_1_53 (ec99905_2041_1_1219 e) ec99905_2041_1_35 (ec99905_2041_1_1129 e) (ec99905_2041_1_1093 e) (ec99905_2041_1_1227 e)

private theorem ec99905_2041_1_1340 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36893488147419143078188) ec99905_2041_1_183 (ec99905_2041_1_1046 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_2041_1_88) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_183 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1080 e (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36893488147419143078188)) (ec99905_2041_1_1327 e)

private theorem ec99905_2041_1_1341 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17000519338330722773639600) ec99905_2041_1_636 (ec99905_2041_1_1337 e) ec99905_2041_1_636 (ec99905_2041_1_1337 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 17000519338330722773639600) ec99905_2041_1_636 (ec99905_2041_1_1337 e)

private theorem ec99905_2041_1_1343 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17000519338330722773639600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17000519338330722773639600) ec99905_2041_1_636 (ec99905_2041_1_1337 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17000519338330722773639600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17000519338330722773639600) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17000519338330722773639600) ec99905_2041_1_636 (ec99905_2041_1_1337 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_636 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 17000519338330722773639600) ec99905_2041_1_636 (ec99905_2041_1_1337 e)

private theorem ec99905_2041_1_1344 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17000519338330722773639600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17000519338330722773639600) ec99905_2041_1_636 (ec99905_2041_1_1337 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17000519338330722773639600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17000519338330722773639600) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17000519338330722773639600) ec99905_2041_1_636 (ec99905_2041_1_1337 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 17000519338330722773639600) ec99905_2041_1_636 (ec99905_2041_1_1337 e)

private theorem ec99905_2041_1_1345 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17000519338330722773639600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17000519338330722773639600) ec99905_2041_1_636 (ec99905_2041_1_1337 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17000519338330722773639600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17000519338330722773639600) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17000519338330722773639600) ec99905_2041_1_636 (ec99905_2041_1_1337 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_636 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 17000519338330722773639600) ec99905_2041_1_636 (ec99905_2041_1_1337 e)

private theorem ec99905_2041_1_1346 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1342 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1342 e) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec99905_2041_1_1342 e)

private theorem ec99905_2041_1_1347 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1342 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1342 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_2041_1_1342 e)

private theorem ec99905_2041_1_1348 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1342 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1342 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_2041_1_1342 e)

private theorem ec99905_2041_1_1349 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1342 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1342 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec99905_2041_1_1342 e)

private theorem ec99905_2041_1_1350 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1342 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1342 e) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1342 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec99905_2041_1_1342 e)

private theorem ec99905_2041_1_1351 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1342 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1342 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99905_2041_1_1342 e)

private theorem ec99905_2041_1_1352 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec99905_2041_1_1342 e)

private theorem ec99905_2041_1_1353 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1342 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1342 e) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec99905_2041_1_1342 e)

private theorem ec99905_2041_1_1354 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_2041_1_1342 e)

private theorem ec99905_2041_1_1357 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1342 e) ec99905_2041_1_530 ec99905_2041_1_706 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1342 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec99905_2041_1_530) (Nat.mul n ec99905_2041_1_706) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1347 e ec99905_2041_1_530 ec99905_2041_1_706

private theorem ec99905_2041_1_1358 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 94447329657393006280161280) ec99905_2041_1_225 (ec99905_2041_1_1239 e) ec99905_2041_1_123 (ec99905_2041_1_1235 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1246 e ec99905_2041_1_123 ec99905_2041_1_42 (ec99905_2041_1_1235 e) (ec99905_2041_1_1248 e)

private theorem ec99905_2041_1_1360 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18446744073709591462188) ec99905_2041_1_217 (ec99905_2041_1_1097 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_2041_1_88) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_217 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1111 e (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 18446744073709591462188)) (ec99905_2041_1_1336 e)

private theorem ec99905_2041_1_1361 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_2041_1_692 e) (ec99905_2041_1_784 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_198 e (ec99905_2041_1_517 e) (ec99905_2041_1_463 e) (ec99905_2041_1_692 e) (ec99905_2041_1_784 e) (ec99905_2041_1_1309 e) (ec99905_2041_1_490 e ec99905_2041_1_155 (ec99905_2041_1_534 e) (ec99905_2041_1_548 e) (ec99905_2041_1_563 e) (ec99905_2041_1_550 e)) (ec99905_2041_1_339 e)

private theorem ec99905_2041_1_1362 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 116056878683004400840999208) ec99905_2041_1_634 (ec99905_2041_1_1359 e) ec99905_2041_1_634 (ec99905_2041_1_1359 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 116056878683004400840999208) ec99905_2041_1_634 (ec99905_2041_1_1359 e)

private theorem ec99905_2041_1_1364 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 116056878683004400840999208) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 116056878683004400840999208) ec99905_2041_1_634 (ec99905_2041_1_1359 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116056878683004400840999208) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 116056878683004400840999208) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 116056878683004400840999208) ec99905_2041_1_634 (ec99905_2041_1_1359 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_634 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 116056878683004400840999208) ec99905_2041_1_634 (ec99905_2041_1_1359 e)

private theorem ec99905_2041_1_1365 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 116056878683004400840999208) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 116056878683004400840999208) ec99905_2041_1_634 (ec99905_2041_1_1359 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116056878683004400840999208) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 116056878683004400840999208) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 116056878683004400840999208) ec99905_2041_1_634 (ec99905_2041_1_1359 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_634 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 116056878683004400840999208) ec99905_2041_1_634 (ec99905_2041_1_1359 e)

private theorem ec99905_2041_1_1366 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 116056878683004400840999208) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 116056878683004400840999208) ec99905_2041_1_634 (ec99905_2041_1_1359 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116056878683004400840999208) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 116056878683004400840999208) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 116056878683004400840999208) ec99905_2041_1_634 (ec99905_2041_1_1359 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 116056878683004400840999208) ec99905_2041_1_634 (ec99905_2041_1_1359 e)

private theorem ec99905_2041_1_1367 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec99905_2041_1_1363 e)

private theorem ec99905_2041_1_1368 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1363 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1363 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_2041_1_1363 e)

private theorem ec99905_2041_1_1369 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1363 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1363 e) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec99905_2041_1_1363 e)

private theorem ec99905_2041_1_1370 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1363 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1363 e) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1363 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec99905_2041_1_1363 e)

private theorem ec99905_2041_1_1371 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1363 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1363 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99905_2041_1_1363 e)

private theorem ec99905_2041_1_1372 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1363 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1363 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_2041_1_1363 e)

private theorem ec99905_2041_1_1373 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1363 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1363 e) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec99905_2041_1_1363 e)

private theorem ec99905_2041_1_1374 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1363 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1363 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec99905_2041_1_1363 e)

private theorem ec99905_2041_1_1375 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_2041_1_1363 e)

private theorem ec99905_2041_1_1376 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_2041_1_691 e) (ec99905_2041_1_775 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_198 e (ec99905_2041_1_516 e) (ec99905_2041_1_211 e ec99905_2041_1_159) (ec99905_2041_1_691 e) (ec99905_2041_1_775 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec99905_2041_1_433 e (ec99905_2041_1_516 e)) (ec99905_2041_1_691 e) (ec99905_2041_1_789 e) (ec99905_2041_1_233 e (ec99905_2041_1_516 e) (ec99905_2041_1_521 e) (ec99905_2041_1_666 e) (ec99905_2041_1_789 e) (ec99905_2041_1_242 e) (ec99905_2041_1_526 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec99905_2041_1_138 e) ec99905_2041_1_88 (ec99905_2041_1_666 e) (ec99905_2041_1_666 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec99905_2041_1_666 e)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec99905_2041_1_516 e) (ec99905_2041_1_138 e) (ec99905_2041_1_666 e) (ec99905_2041_1_521 e) (ec99905_2041_1_789 e) (ec99905_2041_1_526 e) (ec99905_2041_1_242 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec99905_2041_1_138 e) (ec99905_2041_1_666 e) ec99905_2041_1_88 (ec99905_2041_1_666 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec99905_2041_1_666 e))))) (ec99905_2041_1_490 e ec99905_2041_1_159 (ec99905_2041_1_534 e) (ec99905_2041_1_540 e) (ec99905_2041_1_563 e) (ec99905_2041_1_564 e)) (ec99905_2041_1_85 e ec99905_2041_1_77)

private theorem ec99905_2041_1_1377 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1363 e) (ec99905_2041_1_676 e) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1363 e) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1363 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_2041_1_676 e) y) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1370 e (ec99905_2041_1_676 e)

private theorem ec99905_2041_1_1378 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36893488147419143078088) ec99905_2041_1_128 (ec99905_2041_1_1180 e) ec99905_2041_1_15 ec99905_2041_1_292 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1184 e ec99905_2041_1_15 (ec99905_2041_1_1133 e) ec99905_2041_1_292 (ec99905_2041_1_1305 e)

private theorem ec99905_2041_1_1380 :
    @LT.lt Real Real.instLT ec99905_2041_1_535 ec99905_2041_1_149 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 680) ec99905_2041_1_73 ec99905_2041_1_703 (Nat.add ec99905_2041_1_348 ec99905_2041_1_244) ec99905_2041_1_535 ec99905_2041_1_149 (Nat.mul (nat_lit 10) ec99905_2041_1_201) (Nat.mul (nat_lit 7) ec99905_2041_1_121) (ec99905_2041_1_771 ec99905_2041_1_530 ec99905_2041_1_201 (nat_lit 10) (ec99905_2041_1_761 ec99905_2041_1_38 ec99905_2041_1_530 ec99905_2041_1_271 ec99905_2041_1_763)) (ec99905_2041_1_768 ec99905_2041_1_88 ec99905_2041_1_121 (nat_lit 7) (ec99905_2041_1_764 (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec99905_2041_1_1109)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec99905_2041_1_765 ec99905_2041_1_538 ec99905_2041_1_170 ec99905_2041_1_348 ec99905_2041_1_244 (ec99905_2041_1_768 ec99905_2041_1_530 ec99905_2041_1_208 (nat_lit 100) (ec99905_2041_1_764 ec99905_2041_1_38 ec99905_2041_1_530 ec99905_2041_1_271 ec99905_2041_1_763)) (ec99905_2041_1_771 ec99905_2041_1_88 ec99905_2041_1_114 (nat_lit 70) (ec99905_2041_1_761 (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec99905_2041_1_1109)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2)

private theorem ec99905_2041_1_1381 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 188894659314786012559131160) ec99905_2041_1_213 (ec99905_2041_1_1199 e) ec99905_2041_1_52 ec99905_2041_1_704 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1208 e ec99905_2041_1_52 (ec99905_2041_1_1079 e) ec99905_2041_1_704 (ec99905_2041_1_1333 e)

private theorem ec99905_2041_1_1382 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 188894659314786012559131160) ec99905_2041_1_213 (ec99905_2041_1_1199 e) ec99905_2041_1_21 ec99905_2041_1_306 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1208 e ec99905_2041_1_21 ec99905_2041_1_530 ec99905_2041_1_306 (ec99905_2041_1_1381 e)

private theorem ec99905_2041_1_1383 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 94447329657393006280161280) ec99905_2041_1_225 (ec99905_2041_1_1239 e) ec99905_2041_1_75 (ec99905_2041_1_1151 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1246 e ec99905_2041_1_75 (ec99905_2041_1_1079 e) (ec99905_2041_1_1151 e) (ec99905_2041_1_1358 e)

private theorem ec99905_2041_1_1384 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 188894659314786012559131160) ec99905_2041_1_213 (ec99905_2041_1_1199 e)) ec99905_2041_1_88 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_213 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1209 e (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 188894659314786012559131160)) (ec99905_2041_1_1382 e)

private theorem ec99905_2041_1_1385 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 94447329657393006280161280) ec99905_2041_1_225 (ec99905_2041_1_1239 e) ec99905_2041_1_10 ec99905_2041_1_336 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1246 e ec99905_2041_1_10 (ec99905_2041_1_1133 e) ec99905_2041_1_336 (ec99905_2041_1_1383 e)

private theorem ec99905_2041_1_1386 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28039050992038518462160) ec99905_2041_1_626 (ec99905_2041_1_1308 e) ec99905_2041_1_616 (ec99905_2041_1_1303 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1315 e ec99905_2041_1_616 (ec99905_2041_1_63 e) (ec99905_2041_1_1303 e) (ec99905_2041_1_1316 e)

private theorem ec99905_2041_1_1387 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 94447329657393006280161280) ec99905_2041_1_225 (ec99905_2041_1_1239 e)) ec99905_2041_1_88 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_225 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1245 e (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 94447329657393006280161280)) (ec99905_2041_1_1385 e)

private theorem ec99905_2041_1_1388 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17000519338330722773639600) ec99905_2041_1_636 (ec99905_2041_1_1337 e) ec99905_2041_1_613 (ec99905_2041_1_1334 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1344 e ec99905_2041_1_613 ec99905_2041_1_46 (ec99905_2041_1_1334 e) (ec99905_2041_1_1341 e)

private theorem ec99905_2041_1_1389 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 116056878683004400840999208) ec99905_2041_1_634 (ec99905_2041_1_1359 e)) (ec99905_2041_1_1077 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_634 ec99905_2041_1_619) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1364 e ec99905_2041_1_619 (ec99905_2041_1_1077 e) (ec99905_2041_1_1335 e) (ec99905_2041_1_1362 e)

private theorem ec99905_2041_1_1390 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 116056878683004400840999208) ec99905_2041_1_634 (ec99905_2041_1_1359 e) ec99905_2041_1_619 (ec99905_2041_1_1335 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1366 e ec99905_2041_1_619 (ec99905_2041_1_1077 e) (ec99905_2041_1_1335 e) (ec99905_2041_1_1362 e)

private theorem ec99905_2041_1_1391 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE ec99905_2041_1_169 (ec99905_2041_1_583 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 404004) ec99905_2041_1_105 (ec99905_2041_1_851 e) (Nat.add ec99905_2041_1_604 ec99905_2041_1_596) ec99905_2041_1_169 (ec99905_2041_1_583 e) (Nat.mul (nat_lit 100000) ec99905_2041_1_207) (ec99905_2041_1_147 ec99905_2041_1_26) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_2041_1_905 e) ec99905_2041_1_88 ec99905_2041_1_207 (nat_lit 100000) (ec99905_2041_1_912 e (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404004)) (ec99905_2041_1_1243 e))) (ec99905_2041_1_908 e ec99905_2041_1_26 (ec99905_2041_1_583 e) ec99905_2041_1_317 (ec99905_2041_1_1176 e)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_2041_1_905 e) ec99905_2041_1_604 ec99905_2041_1_596 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec99905_2041_1_905 e) ec99905_2041_1_573 Bool.false (nat_lit 999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec99905_2041_1_905 e) ec99905_2041_1_167 (ec99905_2041_1_165 e) ec99905_2041_1_323 ec99905_2041_1_394 (ec99905_2041_1_915 e ec99905_2041_1_88 ec99905_2041_1_240 (nat_lit 100) (ec99905_2041_1_908 e (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404004)) (ec99905_2041_1_1243 e))) (ec99905_2041_1_912 e ec99905_2041_1_47 (ec99905_2041_1_165 e) (ec99905_2041_1_747 e) (ec99905_2041_1_913 e)) (ec99905_2041_1_228 ec99905_2041_1_532 (ec99905_2041_1_165 e) (ec99905_2041_1_228 ec99905_2041_1_504 ec99905_2041_1_532 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec99905_2041_1_504 ec99905_2041_1_167 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec99905_2041_1_504 ec99905_2041_1_88 Bool.false (nat_lit 100) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 100)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec99905_2041_1_532 ec99905_2041_1_504 ec99905_2041_1_518.2)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec99905_2041_1_514 (ec99905_2041_1_84 e) (ec99905_2041_1_41 e ec_h0) ec99905_2041_1_520)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec99905_2041_1_905 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec99905_2041_1_165 e)) (ec99905_2041_1_583 e) ec99905_2041_1_447 ec99905_2041_1_347 (ec99905_2041_1_915 e (ec99905_2041_1_165 e) ec99905_2041_1_378 (nat_lit 1000) (ec99905_2041_1_908 e ec99905_2041_1_47 (ec99905_2041_1_165 e) (ec99905_2041_1_747 e) (ec99905_2041_1_913 e))) (ec99905_2041_1_912 e ec99905_2041_1_26 (ec99905_2041_1_583 e) ec99905_2041_1_317 (ec99905_2041_1_1176 e)) (ec99905_2041_1_459 e).2.1))

private theorem ec99905_2041_1_1392 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28039050992038518462160) ec99905_2041_1_626 (ec99905_2041_1_1308 e) ec99905_2041_1_603 (ec99905_2041_1_1297 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1315 e ec99905_2041_1_603 (ec99905_2041_1_576 e) (ec99905_2041_1_1297 e) (ec99905_2041_1_1386 e)

private theorem ec99905_2041_1_1393 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17000519338330722773639600) ec99905_2041_1_636 (ec99905_2041_1_1337 e) ec99905_2041_1_602 (ec99905_2041_1_1331 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1344 e ec99905_2041_1_602 ec99905_2041_1_45 (ec99905_2041_1_1331 e) (ec99905_2041_1_1388 e)

private theorem ec99905_2041_1_1394 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 116056878683004400840999208) ec99905_2041_1_634 (ec99905_2041_1_1359 e) ec99905_2041_1_598 (ec99905_2041_1_1329 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1366 e ec99905_2041_1_598 (ec99905_2041_1_692 e) (ec99905_2041_1_1329 e) (ec99905_2041_1_1390 e)

private theorem ec99905_2041_1_1395 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28039050992038518462160) ec99905_2041_1_626 (ec99905_2041_1_1308 e) ec99905_2041_1_580 (ec99905_2041_1_1287 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1315 e ec99905_2041_1_580 (ec99905_2041_1_690 e) (ec99905_2041_1_1287 e) (ec99905_2041_1_1392 e)

private theorem ec99905_2041_1_1396 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17000519338330722773639600) ec99905_2041_1_636 (ec99905_2041_1_1337 e) ec99905_2041_1_575 (ec99905_2041_1_1310 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1344 e ec99905_2041_1_575 (ec99905_2041_1_63 e) (ec99905_2041_1_1310 e) (ec99905_2041_1_1393 e)

private theorem ec99905_2041_1_1397 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28039050992038518462160) ec99905_2041_1_626 (ec99905_2041_1_1308 e) ec99905_2041_1_542 (ec99905_2041_1_1276 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1315 e ec99905_2041_1_542 (ec99905_2041_1_692 e) (ec99905_2041_1_1276 e) (ec99905_2041_1_1395 e)

private theorem ec99905_2041_1_1398 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 116056878683004400840999208) ec99905_2041_1_634 (ec99905_2041_1_1359 e) ec99905_2041_1_570 (ec99905_2041_1_1307 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1366 e ec99905_2041_1_570 (ec99905_2041_1_545 e) (ec99905_2041_1_1307 e) (ec99905_2041_1_1394 e)

private theorem ec99905_2041_1_1399 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28039050992038518462160) ec99905_2041_1_626 (ec99905_2041_1_1308 e) ec99905_2041_1_525 (ec99905_2041_1_1266 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1315 e ec99905_2041_1_525 (ec99905_2041_1_705 e) (ec99905_2041_1_1266 e) (ec99905_2041_1_1397 e)

private theorem ec99905_2041_1_1400 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17000519338330722773639600) ec99905_2041_1_636 (ec99905_2041_1_1337 e) ec99905_2041_1_543 (ec99905_2041_1_1306 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1344 e ec99905_2041_1_543 ec99905_2041_1_42 (ec99905_2041_1_1306 e) (ec99905_2041_1_1396 e)

private theorem ec99905_2041_1_1401 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 116056878683004400840999208) ec99905_2041_1_634 (ec99905_2041_1_1359 e) ec99905_2041_1_549 (ec99905_2041_1_1301 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1366 e ec99905_2041_1_549 (ec99905_2041_1_589 e) (ec99905_2041_1_1301 e) (ec99905_2041_1_1398 e)

private theorem ec99905_2041_1_1402 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28039050992038518462160) ec99905_2041_1_626 (ec99905_2041_1_1308 e) ec99905_2041_1_499 (ec99905_2041_1_1258 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1315 e ec99905_2041_1_499 (ec99905_2041_1_545 e) (ec99905_2041_1_1258 e) (ec99905_2041_1_1399 e)

private theorem ec99905_2041_1_1403 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17000519338330722773639600) ec99905_2041_1_636 (ec99905_2041_1_1337 e) ec99905_2041_1_529 (ec99905_2041_1_1302 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1344 e ec99905_2041_1_529 (ec99905_2041_1_576 e) (ec99905_2041_1_1302 e) (ec99905_2041_1_1400 e)

private theorem ec99905_2041_1_1404 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28039050992038518462160) ec99905_2041_1_626 (ec99905_2041_1_1308 e) ec99905_2041_1_464 (ec99905_2041_1_1231 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1315 e ec99905_2041_1_464 (ec99905_2041_1_589 e) (ec99905_2041_1_1231 e) (ec99905_2041_1_1402 e)

private theorem ec99905_2041_1_1405 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 116056878683004400840999208) ec99905_2041_1_634 (ec99905_2041_1_1359 e) ec99905_2041_1_527 (ec99905_2041_1_1295 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1366 e ec99905_2041_1_527 (ec99905_2041_1_540 e) (ec99905_2041_1_1295 e) (ec99905_2041_1_1401 e)

private theorem ec99905_2041_1_1406 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28039050992038518462160) ec99905_2041_1_626 (ec99905_2041_1_1308 e) ec99905_2041_1_436 (ec99905_2041_1_1194 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1315 e ec99905_2041_1_436 (ec99905_2041_1_540 e) (ec99905_2041_1_1194 e) (ec99905_2041_1_1404 e)

private theorem ec99905_2041_1_1407 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17000519338330722773639600) ec99905_2041_1_636 (ec99905_2041_1_1337 e) ec99905_2041_1_511 (ec99905_2041_1_1294 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1344 e ec99905_2041_1_511 (ec99905_2041_1_690 e) (ec99905_2041_1_1294 e) (ec99905_2041_1_1403 e)

private theorem ec99905_2041_1_1408 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1312 e) (ec99905_2041_1_138 e) ec99905_2041_1_685 → @Eq Real (ec99905_2041_1_540 e) (ec99905_2041_1_138 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.add ec99905_2041_1_778 ec99905_2041_1_685) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1326 e (ec99905_2041_1_540 e) (ec99905_2041_1_138 e) ec99905_2041_1_778 ec99905_2041_1_685 (ec99905_2041_1_1313 e ec99905_2041_1_436 (ec99905_2041_1_540 e) (ec99905_2041_1_1194 e) (ec99905_2041_1_1404 e))

private theorem ec99905_2041_1_1409 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.mul (Nat.succ (nat_lit 19)) ec99905_2041_1_1099) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1324 e ec99905_2041_1_1099 Bool.false (nat_lit 19) (ec99905_2041_1_1320 e (ec99905_2041_1_705 e) (ec99905_2041_1_63 e) ec99905_2041_1_829 ec99905_2041_1_884 (ec99905_2041_1_1313 e ec99905_2041_1_525 (ec99905_2041_1_705 e) (ec99905_2041_1_1266 e) (ec99905_2041_1_1397 e)) (ec99905_2041_1_1314 e ec99905_2041_1_616 (ec99905_2041_1_63 e) (ec99905_2041_1_1303 e) (ec99905_2041_1_1316 e)) (ec99905_2041_1_1134 e ec_h0))

private theorem ec99905_2041_1_1410 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28039050992038518462160) ec99905_2041_1_626 (ec99905_2041_1_1308 e)) (ec99905_2041_1_548 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_626 ec99905_2041_1_363) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1314 e ec99905_2041_1_363 (ec99905_2041_1_548 e) (ec99905_2041_1_1170 e) (ec99905_2041_1_1406 e)

private theorem ec99905_2041_1_1411 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28039050992038518462160) ec99905_2041_1_626 (ec99905_2041_1_1308 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_2041_1_548 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_626 ec99905_2041_1_363) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1313 e ec99905_2041_1_363 (ec99905_2041_1_548 e) (ec99905_2041_1_1170 e) (ec99905_2041_1_1406 e)

private theorem ec99905_2041_1_1412 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28039050992038518462160) ec99905_2041_1_626 (ec99905_2041_1_1308 e) ec99905_2041_1_363 (ec99905_2041_1_1170 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1315 e ec99905_2041_1_363 (ec99905_2041_1_548 e) (ec99905_2041_1_1170 e) (ec99905_2041_1_1406 e)

private theorem ec99905_2041_1_1413 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 116056878683004400840999208) ec99905_2041_1_634 (ec99905_2041_1_1359 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_2041_1_548 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_634 ec99905_2041_1_509) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1365 e ec99905_2041_1_509 (ec99905_2041_1_548 e) (ec99905_2041_1_1289 e) (ec99905_2041_1_1405 e)

private theorem ec99905_2041_1_1414 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 116056878683004400840999208) ec99905_2041_1_634 (ec99905_2041_1_1359 e) ec99905_2041_1_509 (ec99905_2041_1_1289 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1366 e ec99905_2041_1_509 (ec99905_2041_1_548 e) (ec99905_2041_1_1289 e) (ec99905_2041_1_1405 e)

private theorem ec99905_2041_1_1415 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 116056878683004400840999208) ec99905_2041_1_634 (ec99905_2041_1_1359 e)) (ec99905_2041_1_548 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_634 ec99905_2041_1_509) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1364 e ec99905_2041_1_509 (ec99905_2041_1_548 e) (ec99905_2041_1_1289 e) (ec99905_2041_1_1405 e)

private theorem ec99905_2041_1_1416 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec99905_2041_1_836 (Nat.add ec99905_2041_1_671 ec99905_2041_1_1012) (Bool.or Bool.true Bool.true) :=
  ec99905_2041_1_847 ec99905_2041_1_671 ec99905_2041_1_1012 Bool.true Bool.true (ec99905_2041_1_852 ec99905_2041_1_632 Bool.true (nat_lit 511) (ec99905_2041_1_848 ec99905_2041_1_86 ec99905_2041_1_149 ec99905_2041_1_481 ec99905_2041_1_379 (ec99905_2041_1_850 ec99905_2041_1_45 ec99905_2041_1_437 (nat_lit 10) (ec99905_2041_1_842 ec99905_2041_1_56 ec99905_2041_1_45 ec99905_2041_1_513 ec99905_2041_1_1155)) (ec99905_2041_1_927 (nat_lit 7) ec99905_2041_1_1273) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 108) ec99905_2041_1_115 ec99905_2041_1_791 (Nat.add ec99905_2041_1_582 ec99905_2041_1_611) ec99905_2041_1_86 ec99905_2041_1_149 (Nat.mul (nat_lit 10) ec99905_2041_1_364) (Nat.mul (nat_lit 7) ec99905_2041_1_206) (ec99905_2041_1_874 ec99905_2041_1_45 ec99905_2041_1_364 (nat_lit 10) (ec99905_2041_1_856 ec99905_2041_1_74 ec99905_2041_1_45 ec99905_2041_1_720 ec99905_2041_1_864)) (ec99905_2041_1_872 ec99905_2041_1_88 ec99905_2041_1_206 (nat_lit 7) (ec99905_2041_1_863 (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 108)) ec99905_2041_1_1223)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec99905_2041_1_859 ec99905_2041_1_582 ec99905_2041_1_611 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec99905_2041_1_859 ec99905_2041_1_535 ec99905_2041_1_149 ec99905_2041_1_415 ec99905_2041_1_303 (ec99905_2041_1_872 ec99905_2041_1_530 ec99905_2041_1_276 (nat_lit 10) (ec99905_2041_1_863 ec99905_2041_1_33 ec99905_2041_1_530 ec99905_2041_1_286 ec99905_2041_1_1159)) (ec99905_2041_1_874 ec99905_2041_1_88 ec99905_2041_1_239 (nat_lit 7) (ec99905_2041_1_856 (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 108)) ec99905_2041_1_1223)) ec99905_2041_1_1380) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec99905_2041_1_859 ec99905_2041_1_579 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq ec99905_2041_1_859 ec99905_2041_1_45 ec99905_2041_1_530 ec99905_2041_1_409 ec99905_2041_1_343 (ec99905_2041_1_863 ec99905_2041_1_74 ec99905_2041_1_45 ec99905_2041_1_720 ec99905_2041_1_864) (ec99905_2041_1_856 ec99905_2041_1_33 ec99905_2041_1_530 ec99905_2041_1_286 ec99905_2041_1_1159) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false))))))) (ec99905_2041_1_847 ec99905_2041_1_698 ec99905_2041_1_821 Bool.true Bool.false (ec99905_2041_1_852 ec99905_2041_1_660 Bool.true (nat_lit 9) (ec99905_2041_1_848 ec99905_2041_1_82 ec99905_2041_1_135 ec99905_2041_1_503 ec99905_2041_1_396 (ec99905_2041_1_850 ec99905_2041_1_46 ec99905_2041_1_466 (nat_lit 512) (ec99905_2041_1_842 ec99905_2041_1_117 ec99905_2041_1_46 ec99905_2041_1_625 ec99905_2041_1_846)) (ec99905_2041_1_927 (nat_lit 833) ec99905_2041_1_1273) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 50700) ec99905_2041_1_129 ec99905_2041_1_793 (Nat.add ec99905_2041_1_610 ec99905_2041_1_641) ec99905_2041_1_82 ec99905_2041_1_135 (Nat.mul (nat_lit 512) ec99905_2041_1_376) (Nat.mul (nat_lit 833) ec99905_2041_1_212) (ec99905_2041_1_871 ec99905_2041_1_46 ec99905_2041_1_376 (nat_lit 512) (ec99905_2041_1_865 ec99905_2041_1_51 ec99905_2041_1_46 ec99905_2041_1_707 ec99905_2041_1_858)) (ec99905_2041_1_870 ec99905_2041_1_88 ec99905_2041_1_212 (nat_lit 833) (ec99905_2041_1_868 (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 50700)) ec99905_2041_1_1222)) (nat_lit 4) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec99905_2041_1_857 ec99905_2041_1_610 ec99905_2041_1_641 Bool.true Bool.false (ec99905_2041_1_869 ec99905_2041_1_568 Bool.true (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec99905_2041_1_857 ec99905_2041_1_535 ec99905_2041_1_149 ec99905_2041_1_366 ec99905_2041_1_272 (ec99905_2041_1_870 ec99905_2041_1_530 ec99905_2041_1_334 (nat_lit 10) (ec99905_2041_1_868 ec99905_2041_1_24 ec99905_2041_1_530 ec99905_2041_1_281 ec99905_2041_1_1160)) (ec99905_2041_1_871 ec99905_2041_1_88 ec99905_2041_1_218 (nat_lit 7) (ec99905_2041_1_865 (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 50700)) ec99905_2041_1_1222)) ec99905_2041_1_1380)) (ec99905_2041_1_869 ec99905_2041_1_618 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec99905_2041_1_857 ec99905_2041_1_92 ec99905_2041_1_546 ec99905_2041_1_429 ec99905_2041_1_413 (ec99905_2041_1_870 ec99905_2041_1_46 ec99905_2041_1_367 (nat_lit 256) (ec99905_2041_1_868 ec99905_2041_1_51 ec99905_2041_1_46 ec99905_2041_1_707 ec99905_2041_1_858)) (ec99905_2041_1_871 ec99905_2041_1_530 ec99905_2041_1_342 (nat_lit 595) (ec99905_2041_1_865 ec99905_2041_1_24 ec99905_2041_1_530 ec99905_2041_1_281 ec99905_2041_1_1160)) ec99905_2041_1_358)))))) (ec99905_2041_1_852 ec99905_2041_1_803 Bool.false (nat_lit 5119) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq ec99905_2041_1_836 ec99905_2041_1_42 ec99905_2041_1_287 ec99905_2041_1_380 ec99905_2041_1_678 (ec99905_2041_1_842 ec99905_2041_1_30 ec99905_2041_1_42 ec99905_2041_1_340 ec99905_2041_1_1207) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP ec99905_2041_1_836 ec99905_2041_1_95 ec99905_2041_1_46 ec99905_2041_1_476 ec99905_2041_1_473 (ec99905_2041_1_853 ec99905_2041_1_45 ec99905_2041_1_431 (nat_lit 1) (ec99905_2041_1_840 ec99905_2041_1_56 ec99905_2041_1_45 ec99905_2041_1_513 ec99905_2041_1_1155)) (ec99905_2041_1_840 ec99905_2041_1_117 ec99905_2041_1_46 ec99905_2041_1_625 ec99905_2041_1_846)) ec99905_2041_1_350)))

private theorem ec99905_2041_1_1417 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1342 e) (ec99905_2041_1_1133 e) ec99905_2041_1_770 → @LT.lt Real Real.instLT (ec99905_2041_1_690 e) (ec99905_2041_1_1133 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.add ec99905_2041_1_817 ec99905_2041_1_770) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1351 e (ec99905_2041_1_690 e) (ec99905_2041_1_1133 e) ec99905_2041_1_817 ec99905_2041_1_770 (ec99905_2041_1_1343 e ec99905_2041_1_511 (ec99905_2041_1_690 e) (ec99905_2041_1_1294 e) (ec99905_2041_1_1403 e))

private theorem ec99905_2041_1_1418 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17000519338330722773639600) ec99905_2041_1_636 (ec99905_2041_1_1337 e) ec99905_2041_1_461 (ec99905_2041_1_1279 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1344 e ec99905_2041_1_461 (ec99905_2041_1_917 e) (ec99905_2041_1_1279 e) (ec99905_2041_1_1407 e)

private theorem ec99905_2041_1_1419 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17000519338330722773639600) ec99905_2041_1_636 (ec99905_2041_1_1337 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_2041_1_917 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_636 ec99905_2041_1_461) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1343 e ec99905_2041_1_461 (ec99905_2041_1_917 e) (ec99905_2041_1_1279 e) (ec99905_2041_1_1407 e)

private theorem ec99905_2041_1_1420 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17000519338330722773639600) ec99905_2041_1_636 (ec99905_2041_1_1337 e)) (ec99905_2041_1_917 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_636 ec99905_2041_1_461) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1345 e ec99905_2041_1_461 (ec99905_2041_1_917 e) (ec99905_2041_1_1279 e) (ec99905_2041_1_1407 e)

private theorem ec99905_2041_1_1421 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_971 e) (Nat.add ec99905_2041_1_700 ec99905_2041_1_822) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_982 e ec99905_2041_1_700 ec99905_2041_1_822 Bool.true Bool.true (ec99905_2041_1_985 e ec99905_2041_1_661 Bool.true (nat_lit 31) (ec99905_2041_1_979 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec99905_2041_1_88) ec99905_2041_1_538 ec99905_2041_1_384 ec99905_2041_1_510 (ec99905_2041_1_984 e ec99905_2041_1_88 ec99905_2041_1_335 (nat_lit 69) (ec99905_2041_1_974 e (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 22432)) (ec99905_2041_1_1285 e))) (ec99905_2041_1_986 e ec99905_2041_1_530 ec99905_2041_1_478 (nat_lit 100) (ec99905_2041_1_975 e ec99905_2041_1_122 ec99905_2041_1_530 (ec99905_2041_1_745 e) (ec99905_2041_1_976 e))) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1)) (ec99905_2041_1_985 e ec99905_2041_1_804 Bool.true (nat_lit 99) (ec99905_2041_1_979 e (ec99905_2041_1_181 ec99905_2041_1_539) (ec99905_2041_1_248 e) ec99905_2041_1_667 ec99905_2041_1_430 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec99905_2041_1_971 e) ec99905_2041_1_139 ec99905_2041_1_539 ec99905_2041_1_395 ec99905_2041_1_501 (ec99905_2041_1_974 e ec99905_2041_1_19 ec99905_2041_1_139 ec99905_2041_1_320 (ec99905_2041_1_1269 e)) (ec99905_2041_1_984 e ec99905_2041_1_530 ec99905_2041_1_470 (nat_lit 32) (ec99905_2041_1_974 e ec99905_2041_1_122 ec99905_2041_1_530 (ec99905_2041_1_745 e) (ec99905_2041_1_976 e)))) (ec99905_2041_1_975 e ec99905_2041_1_78 (ec99905_2041_1_248 e) ec99905_2041_1_558 (ec99905_2041_1_1203 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLt Bool.false Bool.false Bool.false (nat_lit 32) (nat_lit 0) ec99905_2041_1_88 (ec99905_2041_1_138 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 26210205700) ec99905_2041_1_67 (ec99905_2041_1_551 e) (Nat.add ec99905_2041_1_508 ec99905_2041_1_356) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4294967296) ec99905_2041_1_88) (ec99905_2041_1_138 e) (Nat.mul (nat_lit 4294967296) ec99905_2041_1_103) (ec99905_2041_1_83 ec99905_2041_1_6) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_2041_1_635 e) ec99905_2041_1_88 ec99905_2041_1_103 (nat_lit 4294967296) (ec99905_2041_1_1114 e)) (ec99905_2041_1_631 e ec99905_2041_1_6 (ec99905_2041_1_138 e) ec99905_2041_1_304 (ec99905_2041_1_629 e)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_2041_1_635 e) ec99905_2041_1_508 ec99905_2041_1_356 Bool.true Bool.true (ec99905_2041_1_639 e ec99905_2041_1_163 (ec99905_2041_1_138 e) ec99905_2041_1_222 ec99905_2041_1_205 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_2041_1_635 e) ec99905_2041_1_88 ec99905_2041_1_104 (nat_lit 6552551424) (ec99905_2041_1_631 e (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 26210205700)) (ec99905_2041_1_987 e))) (ec99905_2041_1_627 e ec99905_2041_1_6 (ec99905_2041_1_138 e) ec99905_2041_1_304 (ec99905_2041_1_629 e)) (ec99905_2041_1_209 (ec99905_2041_1_589 e) (ec99905_2041_1_138 e) (ec99905_2041_1_209 (ec99905_2041_1_545 e) (ec99905_2041_1_589 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 26214662148) ec99905_2041_1_113 (ec99905_2041_1_925 e) (Nat.add ec99905_2041_1_612 ec99905_2041_1_729) ec99905_2041_1_163 (ec99905_2041_1_545 e) (Nat.mul (nat_lit 6552551424) ec99905_2041_1_237) (ec99905_2041_1_172 ec99905_2041_1_11) (ec99905_2041_1_1040 e (nat_lit 6552551424) (ec99905_2041_1_1280 e)) (ec99905_2041_1_956 e ec99905_2041_1_11 (ec99905_2041_1_545 e) ec99905_2041_1_302 (ec99905_2041_1_1201 e)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_2041_1_961 e) ec99905_2041_1_612 ec99905_2041_1_729 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec99905_2041_1_961 e) ec99905_2041_1_584 Bool.false (nat_lit 65535) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec99905_2041_1_961 e) ec99905_2041_1_169 (ec99905_2041_1_583 e) ec99905_2041_1_295 ec99905_2041_1_402 (ec99905_2041_1_968 e ec99905_2041_1_88 ec99905_2041_1_238 (nat_lit 100000) (ec99905_2041_1_956 e (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 26214662148)) (ec99905_2041_1_1265 e))) (ec99905_2041_1_960 e ec99905_2041_1_55 (ec99905_2041_1_583 e) (ec99905_2041_1_730 e) (ec99905_2041_1_957 e)) (ec99905_2041_1_1391 e ec_h0))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99905_2041_1_961 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec99905_2041_1_583 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_2041_1_545 e) ec99905_2041_1_161) ec99905_2041_1_454 ec99905_2041_1_536 (ec99905_2041_1_968 e (ec99905_2041_1_583 e) ec99905_2041_1_383 (nat_lit 65536) (ec99905_2041_1_956 e ec99905_2041_1_55 (ec99905_2041_1_583 e) (ec99905_2041_1_730 e) (ec99905_2041_1_957 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec99905_2041_1_961 e) (ec99905_2041_1_545 e) ec99905_2041_1_161 ec99905_2041_1_307 ec99905_2041_1_282 (ec99905_2041_1_960 e ec99905_2041_1_11 (ec99905_2041_1_545 e) ec99905_2041_1_302 (ec99905_2041_1_1201 e)) (ec99905_2041_1_1040 e (nat_lit 1048576) (ec99905_2041_1_1280 e))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec99905_2041_1_545 e)).2.1 (ec99905_2041_1_423 e))))) (ec99905_2041_1_933 e)) (ec99905_2041_1_882 e ec_h0))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec99905_2041_1_635 e) ec99905_2041_1_224 Bool.true (nat_lit 2257584127) (ec99905_2041_1_639 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_2041_1_88 (nat_lit 0) ec99905_2041_1_103 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec99905_2041_1_635 e)) (ec99905_2041_1_1114 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)))))))

private theorem ec99905_2041_1_1422 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28039050992038518462160) ec99905_2041_1_626 (ec99905_2041_1_1308 e)) (ec99905_2041_1_534 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_626 ec99905_2041_1_300) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1314 e ec99905_2041_1_300 (ec99905_2041_1_534 e) (ec99905_2041_1_1144 e) (ec99905_2041_1_1412 e)

private theorem ec99905_2041_1_1423 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28039050992038518462160) ec99905_2041_1_626 (ec99905_2041_1_1308 e) ec99905_2041_1_300 (ec99905_2041_1_1144 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1315 e ec99905_2041_1_300 (ec99905_2041_1_534 e) (ec99905_2041_1_1144 e) (ec99905_2041_1_1412 e)

private theorem ec99905_2041_1_1424 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28039050992038518462160) ec99905_2041_1_626 (ec99905_2041_1_1308 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_2041_1_534 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_626 ec99905_2041_1_300) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1313 e ec99905_2041_1_300 (ec99905_2041_1_534 e) (ec99905_2041_1_1144 e) (ec99905_2041_1_1412 e)

private theorem ec99905_2041_1_1425 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT ec99905_2041_1_643 (ec99905_2041_1_583 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4002640) ec99905_2041_1_223 (ec99905_2041_1_996 e) (Nat.add ec99905_2041_1_826 ec99905_2041_1_814) ec99905_2041_1_643 (ec99905_2041_1_583 e) (Nat.add ec99905_2041_1_417 ec99905_2041_1_492) (ec99905_2041_1_257 ec99905_2041_1_107) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec99905_2041_1_1043 e) ec99905_2041_1_139 ec99905_2041_1_544 ec99905_2041_1_417 ec99905_2041_1_492 (ec99905_2041_1_1044 e ec99905_2041_1_39 ec99905_2041_1_139 ec99905_2041_1_330 (ec99905_2041_1_1278 e)) (ec99905_2041_1_1053 e ec99905_2041_1_530 ec99905_2041_1_446 (nat_lit 64) (ec99905_2041_1_1044 e ec99905_2041_1_60 ec99905_2041_1_530 ec99905_2041_1_555 (ec99905_2041_1_1240 e)))) (ec99905_2041_1_1042 e ec99905_2041_1_107 (ec99905_2041_1_583 e) ec99905_2041_1_824 (ec99905_2041_1_1050 e)) (nat_lit 9) ((by decide +kernel)) (ec99905_2041_1_1052 e ec99905_2041_1_826 ec99905_2041_1_814 Bool.true Bool.true (ec99905_2041_1_1052 e ec99905_2041_1_497 ec99905_2041_1_672 Bool.false Bool.true (ec99905_2041_1_1051 e ec99905_2041_1_443 Bool.false (nat_lit 9) (ec99905_2041_1_1055 e ec99905_2041_1_139 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_2041_1_393 (nat_lit 0) (ec99905_2041_1_1042 e ec99905_2041_1_39 ec99905_2041_1_139 ec99905_2041_1_330 (ec99905_2041_1_1278 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec99905_2041_1_1043 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec99905_2041_1_139 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)))) (ec99905_2041_1_1051 e ec99905_2041_1_633 Bool.true (nat_lit 63) (ec99905_2041_1_1058 e ec99905_2041_1_535 ec99905_2041_1_149 ec99905_2041_1_477 ec99905_2041_1_414 (ec99905_2041_1_1056 e ec99905_2041_1_530 ec99905_2041_1_426 (nat_lit 10) (ec99905_2041_1_1042 e ec99905_2041_1_60 ec99905_2041_1_530 ec99905_2041_1_555 (ec99905_2041_1_1240 e))) (ec99905_2041_1_1053 e ec99905_2041_1_88 ec99905_2041_1_289 (nat_lit 7) (ec99905_2041_1_1311 e)) ec99905_2041_1_1380))) (ec99905_2041_1_1052 e ec99905_2041_1_673 ec99905_2041_1_455 Bool.false Bool.true (ec99905_2041_1_1051 e ec99905_2041_1_630 Bool.false (nat_lit 9) (ec99905_2041_1_1055 e ec99905_2041_1_169 (ec99905_2041_1_583 e) ec99905_2041_1_386 ec99905_2041_1_480 (ec99905_2041_1_1056 e ec99905_2041_1_88 ec99905_2041_1_301 (nat_lit 100000) (ec99905_2041_1_1042 e (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4002640)) (ec99905_2041_1_1299 e))) (ec99905_2041_1_1044 e ec99905_2041_1_107 (ec99905_2041_1_583 e) ec99905_2041_1_824 (ec99905_2041_1_1050 e)) (ec99905_2041_1_1391 e ec_h0))) (ec99905_2041_1_1051 e ec99905_2041_1_422 Bool.true (nat_lit 999551) (ec99905_2041_1_1058 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_2041_1_88 (nat_lit 0) ec99905_2041_1_289 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec99905_2041_1_1043 e)) (ec99905_2041_1_1311 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))))

private theorem ec99905_2041_1_1426 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_2041_1_690 e) (ec99905_2041_1_623 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.add ec99905_2041_1_1106 ec99905_2041_1_862) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1322 e (ec99905_2041_1_623 e) (ec99905_2041_1_690 e) ec99905_2041_1_1106 ec99905_2041_1_862 (ec99905_2041_1_1317 e (ec99905_2041_1_576 e) (ec99905_2041_1_63 e) ec99905_2041_1_878 ec99905_2041_1_890 (ec99905_2041_1_1313 e ec99905_2041_1_603 (ec99905_2041_1_576 e) (ec99905_2041_1_1297 e) (ec99905_2041_1_1386 e)) (ec99905_2041_1_1313 e ec99905_2041_1_616 (ec99905_2041_1_63 e) (ec99905_2041_1_1303 e) (ec99905_2041_1_1316 e))) (ec99905_2041_1_1314 e ec99905_2041_1_580 (ec99905_2041_1_690 e) (ec99905_2041_1_1287 e) (ec99905_2041_1_1392 e))

private theorem ec99905_2041_1_1427 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.add ec99905_2041_1_1106 ec99905_2041_1_862) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1426 e (ec99905_2041_1_1156 e ec_h0)

private theorem ec99905_2041_1_1428 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1363 e) (ec99905_2041_1_263 e) ec99905_2041_1_688 → @Eq Real (ec99905_2041_1_548 e) (ec99905_2041_1_263 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.add ec99905_2041_1_819 ec99905_2041_1_688) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1369 e (ec99905_2041_1_548 e) (ec99905_2041_1_263 e) ec99905_2041_1_819 ec99905_2041_1_688 (ec99905_2041_1_1413 e)

private theorem ec99905_2041_1_1429 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec99905_2041_1_545 e) ec99905_2041_1_156 → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec99905_2041_1_545 e) ec99905_2041_1_156) (ec99905_2041_1_583 e) ec99905_2041_1_643 (ec99905_2041_1_76 (nat_lit 64) (ec99905_2041_1_545 e) ec99905_2041_1_88 (ec99905_2041_1_920 e ec_h0)) (ec99905_2041_1_1425 e ec_h0)

private theorem ec99905_2041_1_1430 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT ec99905_2041_1_156 (ec99905_2041_1_545 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec99905_2041_1_545 e) ec99905_2041_1_156 (ec99905_2041_1_1429 e ec_h0)

private theorem ec99905_2041_1_1431 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (ec99905_2041_1_545 e) (ec99905_2041_1_589 e) → @LT.lt Real Real.instLT ec99905_2041_1_156 (ec99905_2041_1_589 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_200 (ec99905_2041_1_545 e) (ec99905_2041_1_589 e) (ec99905_2041_1_1430 e ec_h0)

private theorem ec99905_2041_1_1432 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT ec99905_2041_1_156 (ec99905_2041_1_589 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1431 e ec_h0 (ec99905_2041_1_933 e)

private theorem ec99905_2041_1_1433 :
    @LT.lt Real Real.instLT ec99905_2041_1_91 ec99905_2041_1_150 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 109096) ec99905_2041_1_232 ec99905_2041_1_762 (Nat.add ec99905_2041_1_671 ec99905_2041_1_1012) ec99905_2041_1_91 ec99905_2041_1_150 (Nat.mul (nat_lit 2560) ec99905_2041_1_397) (Nat.mul (nat_lit 5957) ec99905_2041_1_279) (ec99905_2041_1_853 ec99905_2041_1_42 ec99905_2041_1_397 (nat_lit 2560) (ec99905_2041_1_840 ec99905_2041_1_30 ec99905_2041_1_42 ec99905_2041_1_340 ec99905_2041_1_1207)) (ec99905_2041_1_850 ec99905_2041_1_88 ec99905_2041_1_279 (nat_lit 5957) (ec99905_2041_1_842 (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 109096)) ec99905_2041_1_1260)) (nat_lit 1) ((by decide +kernel)) ec99905_2041_1_1416

private theorem ec99905_2041_1_1434 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (ec99905_2041_1_589 e) (ec99905_2041_1_138 e) → @LT.lt Real Real.instLT ec99905_2041_1_156 (ec99905_2041_1_138 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_200 (ec99905_2041_1_589 e) (ec99905_2041_1_138 e) (ec99905_2041_1_1432 e ec_h0)

private theorem ec99905_2041_1_1435 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT ec99905_2041_1_156 (ec99905_2041_1_138 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1434 e ec_h0 (ec99905_2041_1_882 e ec_h0)

private theorem ec99905_2041_1_1436 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 116056878683004400840999208) ec99905_2041_1_634 (ec99905_2041_1_1359 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_2041_1_1129 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_634 ec99905_2041_1_465) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1365 e ec99905_2041_1_465 (ec99905_2041_1_1129 e) (ec99905_2041_1_1263 e) (ec99905_2041_1_1414 e)

private theorem ec99905_2041_1_1437 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 116056878683004400840999208) ec99905_2041_1_634 (ec99905_2041_1_1359 e)) (ec99905_2041_1_1129 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_634 ec99905_2041_1_465) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1364 e ec99905_2041_1_465 (ec99905_2041_1_1129 e) (ec99905_2041_1_1263 e) (ec99905_2041_1_1414 e)

private theorem ec99905_2041_1_1438 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 116056878683004400840999208) ec99905_2041_1_634 (ec99905_2041_1_1359 e) ec99905_2041_1_465 (ec99905_2041_1_1263 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1366 e ec99905_2041_1_465 (ec99905_2041_1_1129 e) (ec99905_2041_1_1263 e) (ec99905_2041_1_1414 e)

private theorem ec99905_2041_1_1439 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1342 e) (ec99905_2041_1_494 e) ec99905_2041_1_736 → @LE.le Real Real.instLE (ec99905_2041_1_917 e) (ec99905_2041_1_494 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.add ec99905_2041_1_797 ec99905_2041_1_736) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1349 e (ec99905_2041_1_917 e) (ec99905_2041_1_494 e) ec99905_2041_1_797 ec99905_2041_1_736 (ec99905_2041_1_1419 e)

private theorem ec99905_2041_1_1440 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1342 e) ec99905_2041_1_537 ec99905_2041_1_734 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1342 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_2041_1_917 e) ec99905_2041_1_537) (Nat.add ec99905_2041_1_801 ec99905_2041_1_734) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1350 e (ec99905_2041_1_917 e) ec99905_2041_1_537 ec99905_2041_1_801 ec99905_2041_1_734 (ec99905_2041_1_1420 e)

private theorem ec99905_2041_1_1441 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1312 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_2041_1_548 e)) ec99905_2041_1_769 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1312 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_2041_1_534 e) (ec99905_2041_1_548 e))) (Nat.add ec99905_2041_1_755 ec99905_2041_1_769) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1317 e (ec99905_2041_1_534 e) (ec99905_2041_1_548 e) ec99905_2041_1_755 ec99905_2041_1_769 (ec99905_2041_1_1424 e)

private theorem ec99905_2041_1_1442 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1312 e) (ec99905_2041_1_540 e) ec99905_2041_1_774 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1312 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_2041_1_534 e) (ec99905_2041_1_540 e)) (Nat.add ec99905_2041_1_756 ec99905_2041_1_774) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1325 e (ec99905_2041_1_534 e) (ec99905_2041_1_540 e) ec99905_2041_1_756 ec99905_2041_1_774 (ec99905_2041_1_1422 e)

private theorem ec99905_2041_1_1443 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28039050992038518462160) ec99905_2041_1_626 (ec99905_2041_1_1308 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_2041_1_691 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_626 ec99905_2041_1_187) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1313 e ec99905_2041_1_187 (ec99905_2041_1_691 e) (ec99905_2041_1_1054 e) (ec99905_2041_1_1423 e)

private theorem ec99905_2041_1_1444 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28039050992038518462160) ec99905_2041_1_626 (ec99905_2041_1_1308 e) ec99905_2041_1_187 (ec99905_2041_1_1054 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1315 e ec99905_2041_1_187 (ec99905_2041_1_691 e) (ec99905_2041_1_1054 e) (ec99905_2041_1_1423 e)

private theorem ec99905_2041_1_1445 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28039050992038518462160) ec99905_2041_1_626 (ec99905_2041_1_1308 e)) (ec99905_2041_1_691 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_626 ec99905_2041_1_187) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1314 e ec99905_2041_1_187 (ec99905_2041_1_691 e) (ec99905_2041_1_1054 e) (ec99905_2041_1_1423 e)

private theorem ec99905_2041_1_1446 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17000519338330722773639600) ec99905_2041_1_636 (ec99905_2041_1_1337 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_2041_1_1079 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_636 ec99905_2041_1_427) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1343 e ec99905_2041_1_427 (ec99905_2041_1_1079 e) (ec99905_2041_1_1257 e) (ec99905_2041_1_1418 e)

private theorem ec99905_2041_1_1447 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17000519338330722773639600) ec99905_2041_1_636 (ec99905_2041_1_1337 e) ec99905_2041_1_427 (ec99905_2041_1_1257 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1344 e ec99905_2041_1_427 (ec99905_2041_1_1079 e) (ec99905_2041_1_1257 e) (ec99905_2041_1_1418 e)

private theorem ec99905_2041_1_1448 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17000519338330722773639600) ec99905_2041_1_636 (ec99905_2041_1_1337 e)) (ec99905_2041_1_1079 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_636 ec99905_2041_1_427) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1345 e ec99905_2041_1_427 (ec99905_2041_1_1079 e) (ec99905_2041_1_1257 e) (ec99905_2041_1_1418 e)

private theorem ec99905_2041_1_1449 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_971 e) (Nat.add ec99905_2041_1_496 ec99905_2041_1_1010) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_982 e ec99905_2041_1_496 ec99905_2041_1_1010 Bool.false Bool.true (ec99905_2041_1_985 e ec99905_2041_1_442 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec99905_2041_1_971 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_2041_1_139 (nat_lit 0) ec99905_2041_1_387 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec99905_2041_1_971 e)) (ec99905_2041_1_975 e ec99905_2041_1_19 ec99905_2041_1_139 ec99905_2041_1_320 (ec99905_2041_1_1269 e)) ec99905_2041_1_352)) (ec99905_2041_1_1421 e ec_h0)

private theorem ec99905_2041_1_1450 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.mul (Nat.succ (nat_lit 19)) ec99905_2041_1_1169) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1324 e ec99905_2041_1_1169 Bool.false (nat_lit 19) (ec99905_2041_1_1427 e ec_h0)

private theorem ec99905_2041_1_1451 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_896 e) (Nat.add ec99905_2041_1_285 ec99905_2041_1_324) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99905_2041_1_896 e) ec99905_2041_1_156 (ec99905_2041_1_138 e) ec99905_2041_1_285 ec99905_2041_1_324 (ec99905_2041_1_901 e ec99905_2041_1_88 ec99905_2041_1_185 (nat_lit 18446744073709551616) (ec99905_2041_1_899 e (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 737869762948382064684)) (ec99905_2041_1_1234 e))) (ec99905_2041_1_893 e ec99905_2041_1_32 (ec99905_2041_1_138 e) ec99905_2041_1_290 (ec99905_2041_1_1167 e)) (ec99905_2041_1_1435 e ec_h0)

private theorem ec99905_2041_1_1452 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_906 e) (Nat.add ec99905_2041_1_285 ec99905_2041_1_324) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99905_2041_1_906 e) ec99905_2041_1_156 (ec99905_2041_1_138 e) ec99905_2041_1_285 ec99905_2041_1_324 (ec99905_2041_1_914 e ec99905_2041_1_88 ec99905_2041_1_185 (nat_lit 18446744073709551616) (ec99905_2041_1_911 e (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 737869762948382064684)) (ec99905_2041_1_1237 e))) (ec99905_2041_1_903 e ec99905_2041_1_32 (ec99905_2041_1_138 e) ec99905_2041_1_290 (ec99905_2041_1_1178 e)) (ec99905_2041_1_1435 e ec_h0)

private theorem ec99905_2041_1_1453 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_896 e) (Nat.mul (Nat.succ (nat_lit 9)) ec99905_2041_1_533) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec99905_2041_1_896 e) ec99905_2041_1_533 Bool.true (nat_lit 9) (ec99905_2041_1_1451 e ec_h0)

private theorem ec99905_2041_1_1454 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_906 e) (Nat.mul (Nat.succ (nat_lit 9)) ec99905_2041_1_533) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec99905_2041_1_906 e) ec99905_2041_1_533 Bool.true (nat_lit 9) (ec99905_2041_1_1452 e ec_h0)

private theorem ec99905_2041_1_1455 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_896 e) ec99905_2041_1_593 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_896 e) (Nat.add ec99905_2041_1_590 ec99905_2041_1_593) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_2041_1_896 e) ec99905_2041_1_590 ec99905_2041_1_593 Bool.true Bool.false (ec99905_2041_1_1453 e ec_h0)

private theorem ec99905_2041_1_1456 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_906 e) ec99905_2041_1_593 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_906 e) (Nat.add ec99905_2041_1_590 ec99905_2041_1_593) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_2041_1_906 e) ec99905_2041_1_590 ec99905_2041_1_593 Bool.true Bool.false (ec99905_2041_1_1454 e ec_h0)

private theorem ec99905_2041_1_1457 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28039050992038518462160) ec99905_2041_1_626 (ec99905_2041_1_1308 e)) (ec99905_2041_1_712 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_626 ec99905_2041_1_131) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1314 e ec99905_2041_1_131 (ec99905_2041_1_712 e) (ec99905_2041_1_825 e) (ec99905_2041_1_1444 e)

private theorem ec99905_2041_1_1458 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28039050992038518462160) ec99905_2041_1_626 (ec99905_2041_1_1308 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_2041_1_712 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_626 ec99905_2041_1_131) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1313 e ec99905_2041_1_131 (ec99905_2041_1_712 e) (ec99905_2041_1_825 e) (ec99905_2041_1_1444 e)

private theorem ec99905_2041_1_1459 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28039050992038518462160) ec99905_2041_1_626 (ec99905_2041_1_1308 e) ec99905_2041_1_131 (ec99905_2041_1_825 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1315 e ec99905_2041_1_131 (ec99905_2041_1_712 e) (ec99905_2041_1_825 e) (ec99905_2041_1_1444 e)

private theorem ec99905_2041_1_1460 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1312 e) (ec99905_2041_1_775 e) ec99905_2041_1_1030 → @Eq Real (ec99905_2041_1_691 e) (ec99905_2041_1_775 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.add ec99905_2041_1_751 ec99905_2041_1_1030) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1326 e (ec99905_2041_1_691 e) (ec99905_2041_1_775 e) ec99905_2041_1_751 ec99905_2041_1_1030 (ec99905_2041_1_1443 e)

private theorem ec99905_2041_1_1461 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_2041_1_705 e) (ec99905_2041_1_692 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.add ec99905_2041_1_841 ec99905_2041_1_833) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1322 e (ec99905_2041_1_692 e) (ec99905_2041_1_705 e) ec99905_2041_1_841 ec99905_2041_1_833 (ec99905_2041_1_1313 e ec99905_2041_1_542 (ec99905_2041_1_692 e) (ec99905_2041_1_1276 e) (ec99905_2041_1_1395 e)) (ec99905_2041_1_1314 e ec99905_2041_1_525 (ec99905_2041_1_705 e) (ec99905_2041_1_1266 e) (ec99905_2041_1_1397 e))

private theorem ec99905_2041_1_1462 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.add ec99905_2041_1_841 ec99905_2041_1_833) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1461 e (ec99905_2041_1_591 e)

private theorem ec99905_2041_1_1463 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 116056878683004400840999208) ec99905_2041_1_634 (ec99905_2041_1_1359 e) ec99905_2041_1_439 (ec99905_2041_1_1242 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1366 e ec99905_2041_1_439 (ec99905_2041_1_534 e) (ec99905_2041_1_1242 e) (ec99905_2041_1_1438 e)

private theorem ec99905_2041_1_1464 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 116056878683004400840999208) ec99905_2041_1_634 (ec99905_2041_1_1359 e)) (ec99905_2041_1_534 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_634 ec99905_2041_1_439) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1364 e ec99905_2041_1_439 (ec99905_2041_1_534 e) (ec99905_2041_1_1242 e) (ec99905_2041_1_1438 e)

private theorem ec99905_2041_1_1465 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 116056878683004400840999208) ec99905_2041_1_634 (ec99905_2041_1_1359 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_2041_1_534 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_634 ec99905_2041_1_439) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1365 e ec99905_2041_1_439 (ec99905_2041_1_534 e) (ec99905_2041_1_1242 e) (ec99905_2041_1_1438 e)

private theorem ec99905_2041_1_1466 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1363 e) (ec99905_2041_1_1082 e) ec99905_2041_1_895 → @Eq Real (ec99905_2041_1_1129 e) (ec99905_2041_1_1082 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.add ec99905_2041_1_805 ec99905_2041_1_895) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1369 e (ec99905_2041_1_1129 e) (ec99905_2041_1_1082 e) ec99905_2041_1_805 ec99905_2041_1_895 (ec99905_2041_1_1436 e)

private theorem ec99905_2041_1_1467 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1342 e) ec99905_2041_1_42 ec99905_2041_1_845 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1342 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_2041_1_1079 e) ec99905_2041_1_42) (Nat.add ec99905_2041_1_786 ec99905_2041_1_845) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1350 e (ec99905_2041_1_1079 e) ec99905_2041_1_42 ec99905_2041_1_786 ec99905_2041_1_845 (ec99905_2041_1_1448 e)

private theorem ec99905_2041_1_1468 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17000519338330722773639600) ec99905_2041_1_636 (ec99905_2041_1_1337 e) ec99905_2041_1_362 (ec99905_2041_1_1153 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1344 e ec99905_2041_1_362 (ec99905_2041_1_1133 e) (ec99905_2041_1_1153 e) (ec99905_2041_1_1447 e)

private theorem ec99905_2041_1_1469 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17000519338330722773639600) ec99905_2041_1_636 (ec99905_2041_1_1337 e)) (ec99905_2041_1_1133 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_636 ec99905_2041_1_362) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1345 e ec99905_2041_1_362 (ec99905_2041_1_1133 e) (ec99905_2041_1_1153 e) (ec99905_2041_1_1447 e)

private theorem ec99905_2041_1_1470 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17000519338330722773639600) ec99905_2041_1_636 (ec99905_2041_1_1337 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_2041_1_1133 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_636 ec99905_2041_1_362) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1343 e ec99905_2041_1_362 (ec99905_2041_1_1133 e) (ec99905_2041_1_1153 e) (ec99905_2041_1_1447 e)

private theorem ec99905_2041_1_1471 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1342 e) (ec99905_2041_1_1029 e) ec99905_2041_1_1015 → @LE.le Real Real.instLE (ec99905_2041_1_1079 e) (ec99905_2041_1_1029 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.add ec99905_2041_1_779 ec99905_2041_1_1015) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1349 e (ec99905_2041_1_1079 e) (ec99905_2041_1_1029 e) ec99905_2041_1_779 ec99905_2041_1_1015 (ec99905_2041_1_1446 e)

private theorem ec99905_2041_1_1472 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) ec99905_2041_1_1020 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.add ec99905_2041_1_1173 ec99905_2041_1_1020) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1318 e ec99905_2041_1_1173 ec99905_2041_1_1020 Bool.false Bool.true (ec99905_2041_1_1450 e ec_h0)

private theorem ec99905_2041_1_1473 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_906 e) (Nat.add ec99905_2041_1_590 ec99905_2041_1_593) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1456 e ec_h0 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec99905_2041_1_906 e) (ec99905_2041_1_263 e) (ec99905_2041_1_576 e) ec99905_2041_1_368 ec99905_2041_1_359 (ec99905_2041_1_914 e (ec99905_2041_1_138 e) ec99905_2041_1_283 (nat_lit 10) (ec99905_2041_1_911 e ec99905_2041_1_32 (ec99905_2041_1_138 e) ec99905_2041_1_290 (ec99905_2041_1_1178 e))) (ec99905_2041_1_903 e ec99905_2041_1_54 (ec99905_2041_1_576 e) (ec99905_2041_1_557 e) (ec99905_2041_1_902 e)) (ec99905_2041_1_493 e))

private theorem ec99905_2041_1_1474 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT ec99905_2041_1_160 (ec99905_2041_1_351 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 22432) ec99905_2041_1_227 (ec99905_2041_1_923 e) (Nat.add ec99905_2041_1_496 ec99905_2041_1_1010) ec99905_2041_1_160 (ec99905_2041_1_351 e) (Nat.mul (nat_lit 552) ec99905_2041_1_331) (Nat.mul (nat_lit 25) ec99905_2041_1_444) (ec99905_2041_1_986 e ec99905_2041_1_88 ec99905_2041_1_331 (nat_lit 552) (ec99905_2041_1_975 e (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 22432)) (ec99905_2041_1_1285 e))) (ec99905_2041_1_984 e (ec99905_2041_1_248 e) ec99905_2041_1_444 (nat_lit 25) (ec99905_2041_1_974 e ec99905_2041_1_78 (ec99905_2041_1_248 e) ec99905_2041_1_558 (ec99905_2041_1_1203 e))) (nat_lit 3) ((by decide +kernel)) (ec99905_2041_1_1449 e ec_h0)

private theorem ec99905_2041_1_1475 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28039050992038518462160) ec99905_2041_1_626 (ec99905_2041_1_1308 e)) ec99905_2041_1_530 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_626 ec99905_2041_1_65) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1314 e ec99905_2041_1_65 ec99905_2041_1_530 (ec99905_2041_1_559 e) (ec99905_2041_1_1459 e)

private theorem ec99905_2041_1_1476 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28039050992038518462160) ec99905_2041_1_626 (ec99905_2041_1_1308 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_2041_1_530) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_626 ec99905_2041_1_65) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1313 e ec99905_2041_1_65 ec99905_2041_1_530 (ec99905_2041_1_559 e) (ec99905_2041_1_1459 e)

private theorem ec99905_2041_1_1477 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28039050992038518462160) ec99905_2041_1_626 (ec99905_2041_1_1308 e) ec99905_2041_1_65 (ec99905_2041_1_559 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1315 e ec99905_2041_1_65 ec99905_2041_1_530 (ec99905_2041_1_559 e) (ec99905_2041_1_1459 e)

private theorem ec99905_2041_1_1478 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1312 e) ec99905_2041_1_541 ec99905_2041_1_739 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1312 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_2041_1_712 e) ec99905_2041_1_541) (Nat.add ec99905_2041_1_725 ec99905_2041_1_739) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1325 e (ec99905_2041_1_712 e) ec99905_2041_1_541 ec99905_2041_1_725 ec99905_2041_1_739 (ec99905_2041_1_1457 e)

private theorem ec99905_2041_1_1479 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1312 e) (ec99905_2041_1_691 e) ec99905_2041_1_748 → @Eq Real (ec99905_2041_1_712 e) (ec99905_2041_1_691 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.add ec99905_2041_1_726 ec99905_2041_1_748) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1326 e (ec99905_2041_1_712 e) (ec99905_2041_1_691 e) ec99905_2041_1_726 ec99905_2041_1_748 (ec99905_2041_1_1458 e)

private theorem ec99905_2041_1_1480 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_896 e) (Nat.add ec99905_2041_1_590 ec99905_2041_1_593) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1455 e ec_h0 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec99905_2041_1_896 e) (ec99905_2041_1_263 e) (ec99905_2041_1_548 e) ec99905_2041_1_368 ec99905_2041_1_359 (ec99905_2041_1_901 e (ec99905_2041_1_138 e) ec99905_2041_1_283 (nat_lit 10) (ec99905_2041_1_899 e ec99905_2041_1_32 (ec99905_2041_1_138 e) ec99905_2041_1_290 (ec99905_2041_1_1167 e))) (ec99905_2041_1_893 e ec99905_2041_1_54 (ec99905_2041_1_548 e) (ec99905_2041_1_557 e) (ec99905_2041_1_894 e)) (ec99905_2041_1_1254 e))

private theorem ec99905_2041_1_1481 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.mul (Nat.succ (nat_lit 19)) ec99905_2041_1_1085) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1324 e ec99905_2041_1_1085 Bool.false (nat_lit 19) (ec99905_2041_1_1462 e)

private theorem ec99905_2041_1_1482 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17000519338330722773639600) ec99905_2041_1_636 (ec99905_2041_1_1337 e) ec99905_2041_1_278 (ec99905_2041_1_1100 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1344 e ec99905_2041_1_278 (ec99905_2041_1_545 e) (ec99905_2041_1_1100 e) (ec99905_2041_1_1468 e)

private theorem ec99905_2041_1_1483 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17000519338330722773639600) ec99905_2041_1_636 (ec99905_2041_1_1337 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_2041_1_545 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_636 ec99905_2041_1_278) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1343 e ec99905_2041_1_278 (ec99905_2041_1_545 e) (ec99905_2041_1_1100 e) (ec99905_2041_1_1468 e)

private theorem ec99905_2041_1_1484 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17000519338330722773639600) ec99905_2041_1_636 (ec99905_2041_1_1337 e)) (ec99905_2041_1_545 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_636 ec99905_2041_1_278) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1345 e ec99905_2041_1_278 (ec99905_2041_1_545 e) (ec99905_2041_1_1100 e) (ec99905_2041_1_1468 e)

private theorem ec99905_2041_1_1485 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1363 e) (ec99905_2041_1_548 e) ec99905_2041_1_812 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1363 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_2041_1_534 e) (ec99905_2041_1_548 e)) (Nat.add ec99905_2041_1_785 ec99905_2041_1_812) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1370 e (ec99905_2041_1_534 e) (ec99905_2041_1_548 e) ec99905_2041_1_785 ec99905_2041_1_812 (ec99905_2041_1_1464 e)

private theorem ec99905_2041_1_1486 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1363 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_2041_1_540 e)) ec99905_2041_1_828 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1363 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_2041_1_534 e) (ec99905_2041_1_540 e))) (Nat.add ec99905_2041_1_782 ec99905_2041_1_828) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec99905_2041_1_1363 e) (ec99905_2041_1_534 e) (ec99905_2041_1_540 e) ec99905_2041_1_782 ec99905_2041_1_828 (ec99905_2041_1_1465 e)

private theorem ec99905_2041_1_1487 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28039050992038518462160) ec99905_2041_1_626 (ec99905_2041_1_1308 e)) (ec99905_2041_1_138 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_626 ec99905_2041_1_29) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1314 e ec99905_2041_1_29 (ec99905_2041_1_138 e) ec99905_2041_1_308 (ec99905_2041_1_1477 e)

private theorem ec99905_2041_1_1488 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28039050992038518462160) ec99905_2041_1_626 (ec99905_2041_1_1308 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_2041_1_138 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_626 ec99905_2041_1_29) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1313 e ec99905_2041_1_29 (ec99905_2041_1_138 e) ec99905_2041_1_308 (ec99905_2041_1_1477 e)

private theorem ec99905_2041_1_1489 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28039050992038518462160) ec99905_2041_1_626 (ec99905_2041_1_1308 e) ec99905_2041_1_29 ec99905_2041_1_308 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1315 e ec99905_2041_1_29 (ec99905_2041_1_138 e) ec99905_2041_1_308 (ec99905_2041_1_1477 e)

private theorem ec99905_2041_1_1490 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1312 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_2041_1_530)) (Nat.mul (nat_lit 100) ec99905_2041_1_701) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1323 e ec99905_2041_1_530 ec99905_2041_1_701 (nat_lit 100) (ec99905_2041_1_1476 e)

private theorem ec99905_2041_1_1491 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1312 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) ec99905_2041_1_530) (Nat.mul (nat_lit 5) ec99905_2041_1_702) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1321 e ec99905_2041_1_530 ec99905_2041_1_702 (nat_lit 5) (ec99905_2041_1_1475 e)

private theorem ec99905_2041_1_1492 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 116056878683004400840999208) ec99905_2041_1_634 (ec99905_2041_1_1359 e) ec99905_2041_1_389 (ec99905_2041_1_1206 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1366 e ec99905_2041_1_389 (ec99905_2041_1_654 e) (ec99905_2041_1_1206 e) (ec99905_2041_1_1463 e)

private theorem ec99905_2041_1_1493 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 116056878683004400840999208) ec99905_2041_1_634 (ec99905_2041_1_1359 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_2041_1_654 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_634 ec99905_2041_1_389) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1365 e ec99905_2041_1_389 (ec99905_2041_1_654 e) (ec99905_2041_1_1206 e) (ec99905_2041_1_1463 e)

private theorem ec99905_2041_1_1494 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 116056878683004400840999208) ec99905_2041_1_634 (ec99905_2041_1_1359 e)) (ec99905_2041_1_654 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_634 ec99905_2041_1_389) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1364 e ec99905_2041_1_389 (ec99905_2041_1_654 e) (ec99905_2041_1_1206 e) (ec99905_2041_1_1463 e)

private theorem ec99905_2041_1_1495 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT ec99905_2041_1_134 (ec99905_2041_1_576 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_197 (ec99905_2041_1_849 e) ec99905_2041_1_834 ec99905_2041_1_134 (ec99905_2041_1_576 e) ec99905_2041_1_327 ec99905_2041_1_375 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_2041_1_906 e) ec99905_2041_1_88 ec99905_2041_1_178 (nat_lit 184467440737095516160) (ec99905_2041_1_903 e (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 737869762948382064684)) (ec99905_2041_1_1237 e))) (ec99905_2041_1_911 e ec99905_2041_1_54 (ec99905_2041_1_576 e) (ec99905_2041_1_557 e) (ec99905_2041_1_902 e)) (nat_lit 0) ((by decide +kernel)) (ec99905_2041_1_1473 e ec_h0)

private theorem ec99905_2041_1_1496 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1342 e) (ec99905_2041_1_1096 e) ec99905_2041_1_1067 → @Eq Real (ec99905_2041_1_1133 e) (ec99905_2041_1_1096 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.add ec99905_2041_1_767 ec99905_2041_1_1067) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1353 e (ec99905_2041_1_1133 e) (ec99905_2041_1_1096 e) ec99905_2041_1_767 ec99905_2041_1_1067 (ec99905_2041_1_1470 e)

private theorem ec99905_2041_1_1497 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1342 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_2041_1_576 e) (ec99905_2041_1_63 e))) (Nat.add ec99905_2041_1_832 ec99905_2041_1_866) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec99905_2041_1_1342 e) (ec99905_2041_1_576 e) (ec99905_2041_1_63 e) ec99905_2041_1_832 ec99905_2041_1_866 (ec99905_2041_1_1343 e ec99905_2041_1_529 (ec99905_2041_1_576 e) (ec99905_2041_1_1302 e) (ec99905_2041_1_1400 e)) (ec99905_2041_1_1343 e ec99905_2041_1_575 (ec99905_2041_1_63 e) (ec99905_2041_1_1310 e) (ec99905_2041_1_1393 e))

private theorem ec99905_2041_1_1498 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT ec99905_2041_1_134 (ec99905_2041_1_548 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_197 (ec99905_2041_1_835 e) ec99905_2041_1_834 ec99905_2041_1_134 (ec99905_2041_1_548 e) ec99905_2041_1_327 ec99905_2041_1_375 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_2041_1_896 e) ec99905_2041_1_88 ec99905_2041_1_178 (nat_lit 184467440737095516160) (ec99905_2041_1_893 e (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 737869762948382064684)) (ec99905_2041_1_1234 e))) (ec99905_2041_1_899 e ec99905_2041_1_54 (ec99905_2041_1_548 e) (ec99905_2041_1_557 e) (ec99905_2041_1_894 e)) (nat_lit 0) ((by decide +kernel)) (ec99905_2041_1_1480 e ec_h0)

private theorem ec99905_2041_1_1499 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_2041_1_589 e) (ec99905_2041_1_545 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.add ec99905_2041_1_867 ec99905_2041_1_843) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1373 e (ec99905_2041_1_545 e) (ec99905_2041_1_589 e) ec99905_2041_1_867 ec99905_2041_1_843 (ec99905_2041_1_1365 e ec99905_2041_1_570 (ec99905_2041_1_545 e) (ec99905_2041_1_1307 e) (ec99905_2041_1_1394 e)) (ec99905_2041_1_1364 e ec99905_2041_1_549 (ec99905_2041_1_589 e) (ec99905_2041_1_1301 e) (ec99905_2041_1_1398 e))

private theorem ec99905_2041_1_1500 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.add ec99905_2041_1_867 ec99905_2041_1_843) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1499 e (ec99905_2041_1_566 e)

private theorem ec99905_2041_1_1501 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) ec99905_2041_1_1062 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.add ec99905_2041_1_1094 ec99905_2041_1_1062) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1318 e ec99905_2041_1_1094 ec99905_2041_1_1062 Bool.false Bool.false (ec99905_2041_1_1481 e)

private theorem ec99905_2041_1_1502 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1009 e) (Nat.add ec99905_2041_1_401 ec99905_2041_1_500) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99905_2041_1_1009 e) ec99905_2041_1_160 (ec99905_2041_1_351 e) ec99905_2041_1_401 ec99905_2041_1_500 (ec99905_2041_1_1016 e ec99905_2041_1_88 ec99905_2041_1_315 (nat_lit 552) (ec99905_2041_1_1008 e (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2508)) (ec99905_2041_1_1296 e))) (ec99905_2041_1_1019 e (ec99905_2041_1_248 e) ec99905_2041_1_482 (nat_lit 25) (ec99905_2041_1_1002 e ec99905_2041_1_116 (ec99905_2041_1_248 e) (ec99905_2041_1_873 e) (ec99905_2041_1_1005 e))) (ec99905_2041_1_1474 e ec_h0)

private theorem ec99905_2041_1_1503 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28039050992038518462160) ec99905_2041_1_626 (ec99905_2041_1_1308 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_2041_1_88) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_626 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1313 e (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 28039050992038518462160)) (ec99905_2041_1_1489 e)

private theorem ec99905_2041_1_1504 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28039050992038518462160) ec99905_2041_1_626 (ec99905_2041_1_1308 e)) ec99905_2041_1_88 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_626 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1314 e (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 28039050992038518462160)) (ec99905_2041_1_1489 e)

private theorem ec99905_2041_1_1505 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1312 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec99905_2041_1_138 e))) (Nat.mul (nat_lit 10) ec99905_2041_1_683) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1323 e (ec99905_2041_1_138 e) ec99905_2041_1_683 (nat_lit 10) (ec99905_2041_1_1488 e)

private theorem ec99905_2041_1_1506 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1009 e) ec99905_2041_1_924 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1009 e) (Nat.add ec99905_2041_1_653 ec99905_2041_1_924) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1013 e ec99905_2041_1_653 ec99905_2041_1_924 Bool.true Bool.false (ec99905_2041_1_1502 e ec_h0)

private theorem ec99905_2041_1_1507 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1312 e) ec99905_2041_1_170 ec99905_2041_1_693 → @LT.lt Real Real.instLT ec99905_2041_1_538 ec99905_2041_1_170 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.add ec99905_2041_1_735 ec99905_2041_1_693) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1319 e ec99905_2041_1_538 ec99905_2041_1_170 ec99905_2041_1_735 ec99905_2041_1_693 (ec99905_2041_1_1490 e)

private theorem ec99905_2041_1_1508 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17000519338330722773639600) ec99905_2041_1_636 (ec99905_2041_1_1337 e)) (ec99905_2041_1_589 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_636 ec99905_2041_1_245) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1345 e ec99905_2041_1_245 (ec99905_2041_1_589 e) (ec99905_2041_1_949 e) (ec99905_2041_1_1482 e)

private theorem ec99905_2041_1_1509 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17000519338330722773639600) ec99905_2041_1_636 (ec99905_2041_1_1337 e) ec99905_2041_1_245 (ec99905_2041_1_949 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1344 e ec99905_2041_1_245 (ec99905_2041_1_589 e) (ec99905_2041_1_949 e) (ec99905_2041_1_1482 e)

private theorem ec99905_2041_1_1510 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17000519338330722773639600) ec99905_2041_1_636 (ec99905_2041_1_1337 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_2041_1_589 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_636 ec99905_2041_1_245) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1343 e ec99905_2041_1_245 (ec99905_2041_1_589 e) (ec99905_2041_1_949 e) (ec99905_2041_1_1482 e)

private theorem ec99905_2041_1_1511 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1342 e) (ec99905_2041_1_589 e) ec99905_2041_1_752 → @Eq Real (ec99905_2041_1_589 e) (ec99905_2041_1_545 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.add ec99905_2041_1_757 ec99905_2041_1_752) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1346 e (ec99905_2041_1_545 e) (ec99905_2041_1_589 e) ec99905_2041_1_757 ec99905_2041_1_752 (ec99905_2041_1_1483 e)

private theorem ec99905_2041_1_1512 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 116056878683004400840999208) ec99905_2041_1_634 (ec99905_2041_1_1359 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_2041_1_691 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_634 ec99905_2041_1_314) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1365 e ec99905_2041_1_314 (ec99905_2041_1_691 e) (ec99905_2041_1_1179 e) (ec99905_2041_1_1492 e)

private theorem ec99905_2041_1_1513 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 116056878683004400840999208) ec99905_2041_1_634 (ec99905_2041_1_1359 e) ec99905_2041_1_314 (ec99905_2041_1_1179 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1366 e ec99905_2041_1_314 (ec99905_2041_1_691 e) (ec99905_2041_1_1179 e) (ec99905_2041_1_1492 e)

private theorem ec99905_2041_1_1514 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 116056878683004400840999208) ec99905_2041_1_634 (ec99905_2041_1_1359 e)) (ec99905_2041_1_691 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_634 ec99905_2041_1_314) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1364 e ec99905_2041_1_314 (ec99905_2041_1_691 e) (ec99905_2041_1_1179 e) (ec99905_2041_1_1492 e)

private theorem ec99905_2041_1_1515 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1363 e) (ec99905_2041_1_1129 e) ec99905_2041_1_796 → @LT.lt Real Real.instLT (ec99905_2041_1_654 e) (ec99905_2041_1_1129 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.add ec99905_2041_1_772 ec99905_2041_1_796) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1371 e (ec99905_2041_1_654 e) (ec99905_2041_1_1129 e) ec99905_2041_1_772 ec99905_2041_1_796 (ec99905_2041_1_1493 e)

private theorem ec99905_2041_1_1516 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1342 e) (ec99905_2041_1_690 e) ec99905_2041_1_813 → @Eq Real (ec99905_2041_1_690 e) (ec99905_2041_1_623 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.add ec99905_2041_1_1092 ec99905_2041_1_813) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1346 e (ec99905_2041_1_623 e) (ec99905_2041_1_690 e) ec99905_2041_1_1092 ec99905_2041_1_813 (ec99905_2041_1_1497 e)

private theorem ec99905_2041_1_1517 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.mul (Nat.succ (nat_lit 1572863)) ec99905_2041_1_1098) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1367 e ec99905_2041_1_1098 Bool.false (nat_lit 1572863) (ec99905_2041_1_1500 e)

private theorem ec99905_2041_1_1518 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1312 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec99905_2041_1_88)) (Nat.mul (nat_lit 18446744073709551616) ec99905_2041_1_656) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1323 e ec99905_2041_1_88 ec99905_2041_1_656 (nat_lit 18446744073709551616) (ec99905_2041_1_1503 e)

private theorem ec99905_2041_1_1519 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1312 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec99905_2041_1_88) (Nat.mul (nat_lit 70) ec99905_2041_1_651) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1321 e ec99905_2041_1_88 ec99905_2041_1_651 (nat_lit 70) (ec99905_2041_1_1504 e)

private theorem ec99905_2041_1_1520 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1247 e) (Nat.add ec99905_2041_1_505 ec99905_2041_1_388) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1250 e ec99905_2041_1_91 ec99905_2041_1_150 ec99905_2041_1_505 ec99905_2041_1_388 (ec99905_2041_1_1249 e ec99905_2041_1_42 ec99905_2041_1_483 (nat_lit 2560) (ec99905_2041_1_1244 e ec99905_2041_1_123 ec99905_2041_1_42 (ec99905_2041_1_1235 e) (ec99905_2041_1_1248 e))) (ec99905_2041_1_1259 e (nat_lit 5957) (ec99905_2041_1_1387 e)) ec99905_2041_1_1433

private theorem ec99905_2041_1_1521 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1312 e) (ec99905_2041_1_548 e) ec99905_2041_1_766 → @Eq Real (ec99905_2041_1_548 e) (ec99905_2041_1_263 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.add ec99905_2041_1_718 ec99905_2041_1_766) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1328 e (ec99905_2041_1_548 e) ec99905_2041_1_718 ec99905_2041_1_766 (ec99905_2041_1_1505 e)

private theorem ec99905_2041_1_1522 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1312 e) (ec99905_2041_1_576 e) ec99905_2041_1_876 → @Eq Real (ec99905_2041_1_576 e) (ec99905_2041_1_263 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.add ec99905_2041_1_718 ec99905_2041_1_876) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1328 e (ec99905_2041_1_576 e) ec99905_2041_1_718 ec99905_2041_1_876 (ec99905_2041_1_1505 e)

private theorem ec99905_2041_1_1523 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec99905_2041_1_42 ec99905_2041_1_287 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.add ec99905_2041_1_839 ec99905_2041_1_1110) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1353 e ec99905_2041_1_42 ec99905_2041_1_287 ec99905_2041_1_839 ec99905_2041_1_1110 (ec99905_2041_1_1343 e ec99905_2041_1_543 ec99905_2041_1_42 (ec99905_2041_1_1306 e) (ec99905_2041_1_1396 e)) (ec99905_2041_1_1350 e ec99905_2041_1_95 ec99905_2041_1_46 ec99905_2041_1_885 ec99905_2041_1_887 (ec99905_2041_1_1347 e ec99905_2041_1_45 ec99905_2041_1_875 (nat_lit 1) (ec99905_2041_1_1345 e ec99905_2041_1_602 ec99905_2041_1_45 (ec99905_2041_1_1331 e) (ec99905_2041_1_1388 e))) (ec99905_2041_1_1345 e ec99905_2041_1_613 ec99905_2041_1_46 (ec99905_2041_1_1334 e) (ec99905_2041_1_1341 e)))

private theorem ec99905_2041_1_1524 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.add ec99905_2041_1_839 ec99905_2041_1_1110) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1523 e ec99905_2041_1_350

private theorem ec99905_2041_1_1525 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1083 e) (Nat.add ec99905_2041_1_374 ec99905_2041_1_434) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1089 e ec99905_2041_1_134 (ec99905_2041_1_576 e) ec99905_2041_1_374 ec99905_2041_1_434 (ec99905_2041_1_1126 e (nat_lit 184467440737095516160) (ec99905_2041_1_1340 e)) (ec99905_2041_1_1084 e ec99905_2041_1_71 (ec99905_2041_1_576 e) (ec99905_2041_1_810 e) (ec99905_2041_1_1262 e)) (ec99905_2041_1_1495 e ec_h0)

private theorem ec99905_2041_1_1526 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17000519338330722773639600) ec99905_2041_1_636 (ec99905_2041_1_1337 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_2041_1_494 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_636 ec99905_2041_1_118) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1343 e ec99905_2041_1_118 (ec99905_2041_1_494 e) (ec99905_2041_1_820 e) (ec99905_2041_1_1509 e)

private theorem ec99905_2041_1_1527 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17000519338330722773639600) ec99905_2041_1_636 (ec99905_2041_1_1337 e)) (ec99905_2041_1_494 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_636 ec99905_2041_1_118) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1345 e ec99905_2041_1_118 (ec99905_2041_1_494 e) (ec99905_2041_1_820 e) (ec99905_2041_1_1509 e)

private theorem ec99905_2041_1_1528 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17000519338330722773639600) ec99905_2041_1_636 (ec99905_2041_1_1337 e) ec99905_2041_1_118 (ec99905_2041_1_820 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1344 e ec99905_2041_1_118 (ec99905_2041_1_494 e) (ec99905_2041_1_820 e) (ec99905_2041_1_1509 e)

private theorem ec99905_2041_1_1529 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1342 e) (ec99905_2041_1_138 e) ec99905_2041_1_696 → @LE.le Real Real.instLE (ec99905_2041_1_589 e) (ec99905_2041_1_138 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.add ec99905_2041_1_743 ec99905_2041_1_696) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1349 e (ec99905_2041_1_589 e) (ec99905_2041_1_138 e) ec99905_2041_1_743 ec99905_2041_1_696 (ec99905_2041_1_1510 e)

private theorem ec99905_2041_1_1530 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1247 e) (Nat.mul (Nat.succ (nat_lit 24)) ec99905_2041_1_670) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1251 e ec99905_2041_1_670 Bool.true (nat_lit 24) (ec99905_2041_1_1520 e)

private theorem ec99905_2041_1_1531 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1083 e) (Nat.mul (Nat.succ (nat_lit 24)) ec99905_2041_1_617) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1086 e ec99905_2041_1_617 Bool.true (nat_lit 24) (ec99905_2041_1_1525 e ec_h0)

private theorem ec99905_2041_1_1532 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1113 e) (Nat.add ec99905_2041_1_360 ec99905_2041_1_485) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1118 e ec99905_2041_1_134 (ec99905_2041_1_548 e) ec99905_2041_1_360 ec99905_2041_1_485 (ec99905_2041_1_1143 e (nat_lit 184467440737095516160) (ec99905_2041_1_1360 e)) (ec99905_2041_1_1112 e ec99905_2041_1_127 (ec99905_2041_1_548 e) (ec99905_2041_1_967 e) (ec99905_2041_1_1116 e)) (ec99905_2041_1_1498 e ec_h0)

private theorem ec99905_2041_1_1533 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1113 e) (Nat.mul (Nat.succ (nat_lit 24)) ec99905_2041_1_628) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1120 e ec99905_2041_1_628 Bool.true (nat_lit 24) (ec99905_2041_1_1532 e ec_h0)

private theorem ec99905_2041_1_1534 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1083 e) ec99905_2041_1_988 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1083 e) (Nat.add ec99905_2041_1_646 ec99905_2041_1_988) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1088 e ec99905_2041_1_646 ec99905_2041_1_988 Bool.true Bool.true (ec99905_2041_1_1531 e ec_h0)

private theorem ec99905_2041_1_1535 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_2041_1_88 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.add (nat_lit 0) ec99905_2041_1_651) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1319 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_2041_1_88 (nat_lit 0) ec99905_2041_1_651 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec99905_2041_1_1312 e)) (ec99905_2041_1_1504 e)

private theorem ec99905_2041_1_1536 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.add (nat_lit 0) ec99905_2041_1_651) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1535 e OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

private theorem ec99905_2041_1_1537 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1312 e) (ec99905_2041_1_545 e) ec99905_2041_1_815 → @LT.lt Real Real.instLT ec99905_2041_1_156 (ec99905_2041_1_545 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.add ec99905_2041_1_681 ec99905_2041_1_815) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1319 e ec99905_2041_1_156 (ec99905_2041_1_545 e) ec99905_2041_1_681 ec99905_2041_1_815 (ec99905_2041_1_1518 e)

private theorem ec99905_2041_1_1538 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1247 e) ec99905_2041_1_983 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1247 e) (Nat.add ec99905_2041_1_699 ec99905_2041_1_983) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1253 e ec99905_2041_1_699 ec99905_2041_1_983 Bool.true Bool.true (ec99905_2041_1_1530 e)

private theorem ec99905_2041_1_1539 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1113 e) ec99905_2041_1_806 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1113 e) (Nat.add ec99905_2041_1_674 ec99905_2041_1_806) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1121 e ec99905_2041_1_674 ec99905_2041_1_806 Bool.true Bool.false (ec99905_2041_1_1533 e ec_h0)

private theorem ec99905_2041_1_1540 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1363 e) (ec99905_2041_1_712 e) ec99905_2041_1_749 → @Eq Real (ec99905_2041_1_712 e) (ec99905_2041_1_691 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.add ec99905_2041_1_760 ec99905_2041_1_749) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1373 e (ec99905_2041_1_691 e) (ec99905_2041_1_712 e) ec99905_2041_1_760 ec99905_2041_1_749 (ec99905_2041_1_1512 e)

private theorem ec99905_2041_1_1541 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 116056878683004400840999208) ec99905_2041_1_634 (ec99905_2041_1_1359 e)) (ec99905_2041_1_712 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_634 ec99905_2041_1_210) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1364 e ec99905_2041_1_210 (ec99905_2041_1_712 e) (ec99905_2041_1_1141 e) (ec99905_2041_1_1513 e)

private theorem ec99905_2041_1_1542 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 116056878683004400840999208) ec99905_2041_1_634 (ec99905_2041_1_1359 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_2041_1_712 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_634 ec99905_2041_1_210) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1365 e ec99905_2041_1_210 (ec99905_2041_1_712 e) (ec99905_2041_1_1141 e) (ec99905_2041_1_1513 e)

private theorem ec99905_2041_1_1543 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 116056878683004400840999208) ec99905_2041_1_634 (ec99905_2041_1_1359 e) ec99905_2041_1_210 (ec99905_2041_1_1141 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1366 e ec99905_2041_1_210 (ec99905_2041_1_712 e) (ec99905_2041_1_1141 e) (ec99905_2041_1_1513 e)

private theorem ec99905_2041_1_1544 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.mul (Nat.succ (nat_lit 25599)) ec99905_2041_1_1168) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1352 e ec99905_2041_1_1168 Bool.false (nat_lit 25599) (ec99905_2041_1_1524 e)

private theorem ec99905_2041_1_1545 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17000519338330722773639600) ec99905_2041_1_636 (ec99905_2041_1_1337 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_2041_1_530) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_636 ec99905_2041_1_79) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1343 e ec99905_2041_1_79 ec99905_2041_1_530 (ec99905_2041_1_553 e) (ec99905_2041_1_1528 e)

private theorem ec99905_2041_1_1546 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17000519338330722773639600) ec99905_2041_1_636 (ec99905_2041_1_1337 e)) ec99905_2041_1_530 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_636 ec99905_2041_1_79) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1345 e ec99905_2041_1_79 ec99905_2041_1_530 (ec99905_2041_1_553 e) (ec99905_2041_1_1528 e)

private theorem ec99905_2041_1_1547 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17000519338330722773639600) ec99905_2041_1_636 (ec99905_2041_1_1337 e) ec99905_2041_1_79 (ec99905_2041_1_553 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1344 e ec99905_2041_1_79 ec99905_2041_1_530 (ec99905_2041_1_553 e) (ec99905_2041_1_1528 e)

private theorem ec99905_2041_1_1548 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1342 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_2041_1_138 e) (ec99905_2041_1_63 e)) ec99905_2041_1_1033 → @Eq Real (ec99905_2041_1_494 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_2041_1_138 e) (ec99905_2041_1_63 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.add ec99905_2041_1_727 ec99905_2041_1_1033) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1353 e (ec99905_2041_1_494 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_2041_1_138 e) (ec99905_2041_1_63 e)) ec99905_2041_1_727 ec99905_2041_1_1033 (ec99905_2041_1_1526 e)

private theorem ec99905_2041_1_1549 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_2041_1_1129 e) (ec99905_2041_1_1082 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.add ec99905_2041_1_805 ec99905_2041_1_895) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1466 e (ec99905_2041_1_1372 e (ec99905_2041_1_1077 e) ec99905_2041_1_889 (nat_lit 10) (ec99905_2041_1_1389 e))

private theorem ec99905_2041_1_1550 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.mul (Nat.succ (nat_lit 7009762748009629614009)) ec99905_2041_1_677) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1324 e ec99905_2041_1_677 Bool.true (nat_lit 7009762748009629614009) (ec99905_2041_1_1536 e)

private theorem ec99905_2041_1_1551 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_2041_1_589 e) (ec99905_2041_1_545 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.add ec99905_2041_1_818 ec99905_2041_1_800) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1322 e (ec99905_2041_1_545 e) (ec99905_2041_1_589 e) ec99905_2041_1_818 ec99905_2041_1_800 (ec99905_2041_1_1313 e ec99905_2041_1_499 (ec99905_2041_1_545 e) (ec99905_2041_1_1258 e) (ec99905_2041_1_1399 e)) (ec99905_2041_1_1314 e ec99905_2041_1_464 (ec99905_2041_1_589 e) (ec99905_2041_1_1231 e) (ec99905_2041_1_1402 e))

private theorem ec99905_2041_1_1552 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.add ec99905_2041_1_818 ec99905_2041_1_800) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1551 e (ec99905_2041_1_566 e)

private theorem ec99905_2041_1_1553 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.add ec99905_2041_1_805 ec99905_2041_1_895) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1549 e (ec99905_2041_1_1272 e)

private theorem ec99905_2041_1_1554 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1363 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec99905_2041_1_712 e))) (Nat.mul (nat_lit 65536) ec99905_2041_1_744) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1368 e (ec99905_2041_1_712 e) ec99905_2041_1_744 (nat_lit 65536) (ec99905_2041_1_1542 e)

private theorem ec99905_2041_1_1555 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17000519338330722773639600) ec99905_2041_1_636 (ec99905_2041_1_1337 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_2041_1_138 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_636 ec99905_2041_1_4) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1343 e ec99905_2041_1_4 (ec99905_2041_1_138 e) ec99905_2041_1_311 (ec99905_2041_1_1547 e)

private theorem ec99905_2041_1_1556 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17000519338330722773639600) ec99905_2041_1_636 (ec99905_2041_1_1337 e) ec99905_2041_1_4 ec99905_2041_1_311 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1344 e ec99905_2041_1_4 (ec99905_2041_1_138 e) ec99905_2041_1_311 (ec99905_2041_1_1547 e)

private theorem ec99905_2041_1_1557 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17000519338330722773639600) ec99905_2041_1_636 (ec99905_2041_1_1337 e)) (ec99905_2041_1_138 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_636 ec99905_2041_1_4) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1345 e ec99905_2041_1_4 (ec99905_2041_1_138 e) ec99905_2041_1_311 (ec99905_2041_1_1547 e)

private theorem ec99905_2041_1_1558 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 116056878683004400840999208) ec99905_2041_1_634 (ec99905_2041_1_1359 e) ec99905_2041_1_108 (ec99905_2041_1_916 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1366 e ec99905_2041_1_108 (ec99905_2041_1_907 e) (ec99905_2041_1_916 e) (ec99905_2041_1_1543 e)

private theorem ec99905_2041_1_1559 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 116056878683004400840999208) ec99905_2041_1_634 (ec99905_2041_1_1359 e)) (ec99905_2041_1_907 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_634 ec99905_2041_1_108) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1364 e ec99905_2041_1_108 (ec99905_2041_1_907 e) (ec99905_2041_1_916 e) (ec99905_2041_1_1543 e)

private theorem ec99905_2041_1_1560 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 116056878683004400840999208) ec99905_2041_1_634 (ec99905_2041_1_1359 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_2041_1_907 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_634 ec99905_2041_1_108) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1365 e ec99905_2041_1_108 (ec99905_2041_1_907 e) (ec99905_2041_1_916 e) (ec99905_2041_1_1543 e)

private theorem ec99905_2041_1_1561 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1342 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) ec99905_2041_1_530) (Nat.mul (nat_lit 595) ec99905_2041_1_706) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1357 e (nat_lit 595) (ec99905_2041_1_1546 e)

private theorem ec99905_2041_1_1562 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1342 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_2041_1_530)) (Nat.mul (nat_lit 100) ec99905_2041_1_714) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1348 e ec99905_2041_1_530 ec99905_2041_1_714 (nat_lit 100) (ec99905_2041_1_1545 e)

private theorem ec99905_2041_1_1563 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1342 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec99905_2041_1_530) (Nat.mul (nat_lit 1) ec99905_2041_1_706) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1357 e (nat_lit 1) (ec99905_2041_1_1546 e)

private theorem ec99905_2041_1_1564 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) ec99905_2041_1_1061 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.add ec99905_2041_1_1172 ec99905_2041_1_1061) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1354 e ec99905_2041_1_1172 ec99905_2041_1_1061 Bool.false Bool.false (ec99905_2041_1_1544 e)

private theorem ec99905_2041_1_1565 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.mul (Nat.succ (nat_lit 379)) ec99905_2041_1_1064) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1324 e ec99905_2041_1_1064 Bool.false (nat_lit 379) (ec99905_2041_1_1552 e)

private theorem ec99905_2041_1_1566 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) ec99905_2041_1_1171 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.add ec99905_2041_1_724 ec99905_2041_1_1171) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1318 e ec99905_2041_1_724 ec99905_2041_1_1171 Bool.true Bool.true (ec99905_2041_1_1550 e)

private theorem ec99905_2041_1_1567 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1009 e) (Nat.add ec99905_2041_1_653 ec99905_2041_1_924) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1506 e ec_h0 (ec99905_2041_1_1013 e ec99905_2041_1_519 ec99905_2041_1_808 Bool.false Bool.false (ec99905_2041_1_1017 e ec99905_2041_1_472 Bool.false (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec99905_2041_1_1009 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_2041_1_258 e) (nat_lit 0) ec99905_2041_1_428 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec99905_2041_1_1009 e)) (ec99905_2041_1_1002 e ec99905_2041_1_72 (ec99905_2041_1_258 e) (ec99905_2041_1_746 e) (ec99905_2041_1_1221 e)) (ec99905_2041_1_261 (ec99905_2041_1_258 e) ec99905_2041_1_352 (ec99905_2041_1_158 (ec99905_2041_1_154 e) ((ec99905_2041_1_90 e).2 (ec99905_2041_1_918 e ec_h0)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)))) (ec99905_2041_1_1017 e ec99905_2041_1_781 Bool.false (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec99905_2041_1_1009 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_2041_1_248 e) (ec99905_2041_1_258 e)) (ec99905_2041_1_569 e) ec99905_2041_1_658 ec99905_2041_1_372 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec99905_2041_1_1009 e) (ec99905_2041_1_248 e) (ec99905_2041_1_258 e) ec99905_2041_1_484 ec99905_2041_1_432 (ec99905_2041_1_1008 e ec99905_2041_1_116 (ec99905_2041_1_248 e) (ec99905_2041_1_873 e) (ec99905_2041_1_1005 e)) (ec99905_2041_1_1008 e ec99905_2041_1_72 (ec99905_2041_1_258 e) (ec99905_2041_1_746 e) (ec99905_2041_1_1221 e))) (ec99905_2041_1_1002 e ec99905_2041_1_37 (ec99905_2041_1_569 e) ec99905_2041_1_313 (ec99905_2041_1_1274 e)) ((ec99905_2041_1_515 e).2.2.2.2.2.2.1 ((ec99905_2041_1_498 e).1 (ec99905_2041_1_1255 e ec_h0) (ec99905_2041_1_918 e ec_h0))))))

private theorem ec99905_2041_1_1568 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17000519338330722773639600) ec99905_2041_1_636 (ec99905_2041_1_1337 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_2041_1_88) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_636 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1343 e (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17000519338330722773639600)) (ec99905_2041_1_1556 e)

private theorem ec99905_2041_1_1569 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17000519338330722773639600) ec99905_2041_1_636 (ec99905_2041_1_1337 e)) ec99905_2041_1_88 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_636 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1345 e (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17000519338330722773639600)) (ec99905_2041_1_1556 e)

private theorem ec99905_2041_1_1570 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1342 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec99905_2041_1_138 e))) (Nat.mul (nat_lit 10) ec99905_2041_1_689) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1348 e (ec99905_2041_1_138 e) ec99905_2041_1_689 (nat_lit 10) (ec99905_2041_1_1555 e)

private theorem ec99905_2041_1_1571 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) ec99905_2041_1_1142 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.add ec99905_2041_1_1095 ec99905_2041_1_1142) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1375 e ec99905_2041_1_1095 ec99905_2041_1_1142 Bool.false Bool.false (ec99905_2041_1_1553 e)

private theorem ec99905_2041_1_1572 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1342 e) (ec99905_2041_1_63 e) ec99905_2041_1_854 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1342 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_2041_1_138 e) (ec99905_2041_1_63 e)) (Nat.add ec99905_2041_1_696 ec99905_2041_1_854) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1350 e (ec99905_2041_1_138 e) (ec99905_2041_1_63 e) ec99905_2041_1_696 ec99905_2041_1_854 (ec99905_2041_1_1557 e)

private theorem ec99905_2041_1_1573 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1342 e) ec99905_2041_1_170 ec99905_2041_1_679 → @LT.lt Real Real.instLT ec99905_2041_1_538 ec99905_2041_1_170 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.add ec99905_2041_1_741 ec99905_2041_1_679) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1351 e ec99905_2041_1_538 ec99905_2041_1_170 ec99905_2041_1_741 ec99905_2041_1_679 (ec99905_2041_1_1562 e)

private theorem ec99905_2041_1_1574 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 116056878683004400840999208) ec99905_2041_1_634 (ec99905_2041_1_1359 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_2041_1_676 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_634 ec99905_2041_1_66) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1365 e ec99905_2041_1_66 (ec99905_2041_1_676 e) (ec99905_2041_1_556 e) (ec99905_2041_1_1558 e)

private theorem ec99905_2041_1_1575 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 116056878683004400840999208) ec99905_2041_1_634 (ec99905_2041_1_1359 e)) (ec99905_2041_1_676 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_634 ec99905_2041_1_66) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1364 e ec99905_2041_1_66 (ec99905_2041_1_676 e) (ec99905_2041_1_556 e) (ec99905_2041_1_1558 e)

private theorem ec99905_2041_1_1576 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 116056878683004400840999208) ec99905_2041_1_634 (ec99905_2041_1_1359 e) ec99905_2041_1_66 (ec99905_2041_1_556 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1366 e ec99905_2041_1_66 (ec99905_2041_1_676 e) (ec99905_2041_1_556 e) (ec99905_2041_1_1558 e)

private theorem ec99905_2041_1_1577 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1363 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec99905_2041_1_907 e))) (Nat.mul (nat_lit 2) ec99905_2041_1_728) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1368 e (ec99905_2041_1_907 e) ec99905_2041_1_728 (nat_lit 2) (ec99905_2041_1_1560 e)

private theorem ec99905_2041_1_1578 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1363 e) (ec99905_2041_1_697 e ec99905_2041_1_161) ec99905_2041_1_934 → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec99905_2041_1_712 e)) (ec99905_2041_1_697 e ec99905_2041_1_161) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.add ec99905_2041_1_754 ec99905_2041_1_934) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1371 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec99905_2041_1_712 e)) (ec99905_2041_1_697 e ec99905_2041_1_161) ec99905_2041_1_754 ec99905_2041_1_934 (ec99905_2041_1_1554 e)

private theorem ec99905_2041_1_1579 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_2041_1_576 e) (ec99905_2041_1_263 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.add ec99905_2041_1_718 ec99905_2041_1_876) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1522 e (ec99905_2041_1_1314 e ec99905_2041_1_603 (ec99905_2041_1_576 e) (ec99905_2041_1_1297 e) (ec99905_2041_1_1386 e))

private theorem ec99905_2041_1_1580 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.add ec99905_2041_1_718 ec99905_2041_1_876) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1579 e (ec99905_2041_1_493 e)

private theorem ec99905_2041_1_1581 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1342 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec99905_2041_1_88) (Nat.mul (nat_lit 70) ec99905_2041_1_657) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1347 e ec99905_2041_1_88 ec99905_2041_1_657 (nat_lit 70) (ec99905_2041_1_1569 e)

private theorem ec99905_2041_1_1582 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1342 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec99905_2041_1_88)) (Nat.mul (nat_lit 18446744073709551616) ec99905_2041_1_650) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1348 e ec99905_2041_1_88 ec99905_2041_1_650 (nat_lit 18446744073709551616) (ec99905_2041_1_1568 e)

private theorem ec99905_2041_1_1583 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1342 e) (ec99905_2041_1_576 e) ec99905_2041_1_830 → @Eq Real (ec99905_2041_1_576 e) (ec99905_2041_1_263 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.add ec99905_2041_1_708 ec99905_2041_1_830) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1346 e (ec99905_2041_1_263 e) (ec99905_2041_1_576 e) ec99905_2041_1_708 ec99905_2041_1_830 (ec99905_2041_1_1570 e)

private theorem ec99905_2041_1_1584 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 116056878683004400840999208) ec99905_2041_1_634 (ec99905_2041_1_1359 e) ec99905_2041_1_20 (ec99905_2041_1_399 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1366 e ec99905_2041_1_20 ec99905_2041_1_88 (ec99905_2041_1_399 e) (ec99905_2041_1_1576 e)

private theorem ec99905_2041_1_1585 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 116056878683004400840999208) ec99905_2041_1_634 (ec99905_2041_1_1359 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_2041_1_88) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_634 ec99905_2041_1_20) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1365 e ec99905_2041_1_20 ec99905_2041_1_88 (ec99905_2041_1_399 e) (ec99905_2041_1_1576 e)

private theorem ec99905_2041_1_1586 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 116056878683004400840999208) ec99905_2041_1_634 (ec99905_2041_1_1359 e)) ec99905_2041_1_88 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_634 ec99905_2041_1_20) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1364 e ec99905_2041_1_20 ec99905_2041_1_88 (ec99905_2041_1_399 e) (ec99905_2041_1_1576 e)

private theorem ec99905_2041_1_1587 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1363 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 32) (ec99905_2041_1_676 e))) (Nat.mul (nat_lit 32) ec99905_2041_1_713) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1368 e (ec99905_2041_1_676 e) ec99905_2041_1_713 (nat_lit 32) (ec99905_2041_1_1574 e)

private theorem ec99905_2041_1_1588 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1363 e) ec99905_2041_1_161 ec99905_2041_1_711 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1363 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_2041_1_676 e) ec99905_2041_1_161) (Nat.add ec99905_2041_1_709 ec99905_2041_1_711) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1377 e ec99905_2041_1_161 ec99905_2041_1_709 ec99905_2041_1_711 (ec99905_2041_1_1575 e)

private theorem ec99905_2041_1_1589 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1363 e) (ec99905_2041_1_907 e) ec99905_2041_1_737 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1363 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_2041_1_676 e) (ec99905_2041_1_907 e)) (Nat.add ec99905_2041_1_709 ec99905_2041_1_737) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1377 e (ec99905_2041_1_907 e) ec99905_2041_1_709 ec99905_2041_1_737 (ec99905_2041_1_1575 e)

private theorem ec99905_2041_1_1590 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1113 e) (Nat.add ec99905_2041_1_674 ec99905_2041_1_806) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1539 e ec_h0 (ec99905_2041_1_1120 e ec99905_2041_1_777 Bool.false (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec99905_2041_1_1113 e) (ec99905_2041_1_784 e) (ec99905_2041_1_692 e) ec99905_2041_1_669 ec99905_2041_1_419 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec99905_2041_1_1113 e) (ec99905_2041_1_534 e) (ec99905_2041_1_548 e) ec99905_2041_1_453 ec99905_2041_1_487 (ec99905_2041_1_1111 e ec99905_2041_1_69 (ec99905_2041_1_534 e) (ec99905_2041_1_811 e) (ec99905_2041_1_1270 e)) (ec99905_2041_1_1111 e ec99905_2041_1_127 (ec99905_2041_1_548 e) (ec99905_2041_1_967 e) (ec99905_2041_1_1116 e))) (ec99905_2041_1_1112 e ec99905_2041_1_28 (ec99905_2041_1_692 e) ec99905_2041_1_312 (ec99905_2041_1_1300 e)) (ec99905_2041_1_1361 e)))

private theorem ec99905_2041_1_1591 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT ec99905_2041_1_160 (ec99905_2041_1_599 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 2508) ec99905_2041_1_220 (ec99905_2041_1_942 e) (Nat.add ec99905_2041_1_653 ec99905_2041_1_924) ec99905_2041_1_160 (ec99905_2041_1_599 e) (Nat.mul (nat_lit 552) ec99905_2041_1_277) (Nat.mul (nat_lit 25) ec99905_2041_1_421) (ec99905_2041_1_1019 e ec99905_2041_1_88 ec99905_2041_1_277 (nat_lit 552) (ec99905_2041_1_1002 e (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2508)) (ec99905_2041_1_1296 e))) (ec99905_2041_1_1016 e (ec99905_2041_1_569 e) ec99905_2041_1_421 (nat_lit 25) (ec99905_2041_1_1008 e ec99905_2041_1_37 (ec99905_2041_1_569 e) ec99905_2041_1_313 (ec99905_2041_1_1274 e))) (nat_lit 0) ((by decide +kernel)) (ec99905_2041_1_1567 e ec_h0)

private theorem ec99905_2041_1_1592 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.mul (Nat.succ (nat_lit 19)) ec99905_2041_1_1049) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1324 e ec99905_2041_1_1049 Bool.false (nat_lit 19) (ec99905_2041_1_1580 e)

private theorem ec99905_2041_1_1593 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1342 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_2041_1_1079 e) ec99905_2041_1_42) (Nat.add ec99905_2041_1_786 ec99905_2041_1_845) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1467 e (ec99905_2041_1_1345 e ec99905_2041_1_543 ec99905_2041_1_42 (ec99905_2041_1_1306 e) (ec99905_2041_1_1396 e))

private theorem ec99905_2041_1_1594 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_2041_1_88 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.add (nat_lit 0) ec99905_2041_1_657) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1351 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_2041_1_88 (nat_lit 0) ec99905_2041_1_657 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec99905_2041_1_1342 e)) (ec99905_2041_1_1569 e)

private theorem ec99905_2041_1_1595 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.add (nat_lit 0) ec99905_2041_1_657) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1594 e OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

private theorem ec99905_2041_1_1596 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1342 e) (ec99905_2041_1_545 e) ec99905_2041_1_759 → @LT.lt Real Real.instLT ec99905_2041_1_156 (ec99905_2041_1_545 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.add ec99905_2041_1_687 ec99905_2041_1_759) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1351 e ec99905_2041_1_156 (ec99905_2041_1_545 e) ec99905_2041_1_687 ec99905_2041_1_759 (ec99905_2041_1_1582 e)

private theorem ec99905_2041_1_1597 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 116056878683004400840999208) ec99905_2041_1_634 (ec99905_2041_1_1359 e)) (ec99905_2041_1_138 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_634 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1364 e (nat_lit 1) (ec99905_2041_1_138 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 116056878683004400840999208)) (ec99905_2041_1_1584 e)

private theorem ec99905_2041_1_1598 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 116056878683004400840999208) ec99905_2041_1_634 (ec99905_2041_1_1359 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_2041_1_138 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_634 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1365 e (nat_lit 1) (ec99905_2041_1_138 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 116056878683004400840999208)) (ec99905_2041_1_1584 e)

private theorem ec99905_2041_1_1599 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1363 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec99905_2041_1_88) (Nat.mul (nat_lit 1048576) ec99905_2041_1_682) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1372 e ec99905_2041_1_88 ec99905_2041_1_682 (nat_lit 1048576) (ec99905_2041_1_1586 e)

private theorem ec99905_2041_1_1600 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1363 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec99905_2041_1_88)) (Nat.mul (nat_lit 18446744073709551616) ec99905_2041_1_686) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1368 e ec99905_2041_1_88 ec99905_2041_1_686 (nat_lit 18446744073709551616) (ec99905_2041_1_1585 e)

private theorem ec99905_2041_1_1601 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1363 e) (ec99905_2041_1_654 e) ec99905_2041_1_773 → @LT.lt Real Real.instLT (ec99905_2041_1_715 e) (ec99905_2041_1_654 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.add ec99905_2041_1_731 ec99905_2041_1_773) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1371 e (ec99905_2041_1_715 e) (ec99905_2041_1_654 e) ec99905_2041_1_731 ec99905_2041_1_773 (ec99905_2041_1_1587 e)

private theorem ec99905_2041_1_1602 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.mul (Nat.succ (nat_lit 4250129834582680692248909)) ec99905_2041_1_680) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1352 e ec99905_2041_1_680 Bool.true (nat_lit 4250129834582680692248909) (ec99905_2041_1_1595 e)

private theorem ec99905_2041_1_1603 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_962 e) (Nat.add ec99905_2041_1_288 ec99905_2041_1_371) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_965 e ec99905_2041_1_160 (ec99905_2041_1_599 e) ec99905_2041_1_288 ec99905_2041_1_371 (ec99905_2041_1_966 e ec99905_2041_1_88 ec99905_2041_1_199 (nat_lit 552) (ec99905_2041_1_954 e (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 151257188)) (ec99905_2041_1_1267 e))) (ec99905_2041_1_964 e (ec99905_2041_1_569 e) ec99905_2041_1_329 (nat_lit 25) (ec99905_2041_1_952 e ec99905_2041_1_8 (ec99905_2041_1_569 e) ec99905_2041_1_294 (ec99905_2041_1_1200 e))) (ec99905_2041_1_1591 e ec_h0)

private theorem ec99905_2041_1_1604 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_962 e) (Nat.mul (Nat.succ (nat_lit 65535)) ec99905_2041_1_578) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_970 e ec99905_2041_1_578 Bool.true (nat_lit 65535) (ec99905_2041_1_1603 e ec_h0)

private theorem ec99905_2041_1_1605 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_962 e) ec99905_2041_1_753 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_962 e) (Nat.add ec99905_2041_1_609 ec99905_2041_1_753) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_2041_1_962 e) ec99905_2041_1_609 ec99905_2041_1_753 Bool.true Bool.true (ec99905_2041_1_1604 e ec_h0)

private theorem ec99905_2041_1_1606 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_2041_1_88 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.add (nat_lit 0) ec99905_2041_1_682) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1371 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_2041_1_88 (nat_lit 0) ec99905_2041_1_682 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec99905_2041_1_1363 e)) (ec99905_2041_1_1586 e)

private theorem ec99905_2041_1_1607 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.add (nat_lit 0) ec99905_2041_1_682) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1606 e OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

private theorem ec99905_2041_1_1608 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1363 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 11) (ec99905_2041_1_138 e))) (Nat.mul (nat_lit 11) ec99905_2041_1_652) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1368 e (ec99905_2041_1_138 e) ec99905_2041_1_652 (nat_lit 11) (ec99905_2041_1_1598 e)

private theorem ec99905_2041_1_1609 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1363 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec99905_2041_1_138 e)) (Nat.mul (nat_lit 10) ec99905_2041_1_664) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1372 e (ec99905_2041_1_138 e) ec99905_2041_1_664 (nat_lit 10) (ec99905_2041_1_1597 e)

private theorem ec99905_2041_1_1610 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1363 e) (ec99905_2041_1_540 e) ec99905_2041_1_827 → @Eq Real (ec99905_2041_1_540 e) (ec99905_2041_1_138 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.add ec99905_2041_1_652 ec99905_2041_1_827) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1373 e (ec99905_2041_1_138 e) (ec99905_2041_1_540 e) ec99905_2041_1_652 ec99905_2041_1_827 (ec99905_2041_1_1598 e)

private theorem ec99905_2041_1_1611 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1363 e) (ec99905_2041_1_545 e) ec99905_2041_1_855 → @LT.lt Real Real.instLT ec99905_2041_1_156 (ec99905_2041_1_545 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.add ec99905_2041_1_710 ec99905_2041_1_855) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1371 e ec99905_2041_1_156 (ec99905_2041_1_545 e) ec99905_2041_1_710 ec99905_2041_1_855 (ec99905_2041_1_1600 e)

private theorem ec99905_2041_1_1612 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec99905_2041_1_45 ec99905_2041_1_530 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.add ec99905_2041_1_879 ec99905_2041_1_706) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1353 e ec99905_2041_1_45 ec99905_2041_1_530 ec99905_2041_1_879 ec99905_2041_1_706 (ec99905_2041_1_1343 e ec99905_2041_1_602 ec99905_2041_1_45 (ec99905_2041_1_1331 e) (ec99905_2041_1_1388 e)) (ec99905_2041_1_1546 e)

private theorem ec99905_2041_1_1613 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.add ec99905_2041_1_879 ec99905_2041_1_706) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1612 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)

private theorem ec99905_2041_1_1614 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1312 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_2041_1_534 e) (ec99905_2041_1_540 e)) (Nat.add ec99905_2041_1_756 ec99905_2041_1_774) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1442 e (ec99905_2041_1_1314 e ec99905_2041_1_436 (ec99905_2041_1_540 e) (ec99905_2041_1_1194 e) (ec99905_2041_1_1404 e))

private theorem ec99905_2041_1_1615 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE ec99905_2041_1_92 ec99905_2041_1_546 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.add ec99905_2041_1_892 ec99905_2041_1_732) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1349 e ec99905_2041_1_92 ec99905_2041_1_546 ec99905_2041_1_892 ec99905_2041_1_732 (ec99905_2041_1_1348 e ec99905_2041_1_46 ec99905_2041_1_888 (nat_lit 256) (ec99905_2041_1_1343 e ec99905_2041_1_613 ec99905_2041_1_46 (ec99905_2041_1_1334 e) (ec99905_2041_1_1341 e))) (ec99905_2041_1_1561 e)

private theorem ec99905_2041_1_1616 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) ec99905_2041_1_943 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.add ec99905_2041_1_721 ec99905_2041_1_943) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1354 e ec99905_2041_1_721 ec99905_2041_1_943 Bool.true Bool.true (ec99905_2041_1_1602 e)

private theorem ec99905_2041_1_1617 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.add ec99905_2041_1_892 ec99905_2041_1_732) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1615 e ec99905_2041_1_358

private theorem ec99905_2041_1_1618 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.mul (Nat.succ (nat_lit 29014219670751100180365311)) ec99905_2041_1_716) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1367 e ec99905_2041_1_716 Bool.true (nat_lit 29014219670751100180365311) (ec99905_2041_1_1607 e)

private theorem ec99905_2041_1_1619 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.mul (Nat.succ (nat_lit 25599)) ec99905_2041_1_1048) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1352 e ec99905_2041_1_1048 Bool.false (nat_lit 25599) (ec99905_2041_1_1613 e)

private theorem ec99905_2041_1_1620 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1363 e) (ec99905_2041_1_692 e) ec99905_2041_1_877 → @LE.le Real Real.instLE (ec99905_2041_1_262 e) (ec99905_2041_1_692 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.add ec99905_2041_1_695 ec99905_2041_1_877) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1374 e (ec99905_2041_1_262 e) (ec99905_2041_1_692 e) ec99905_2041_1_695 ec99905_2041_1_877 (ec99905_2041_1_1608 e)

private theorem ec99905_2041_1_1621 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1312 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_2041_1_534 e) (ec99905_2041_1_548 e))) (Nat.add ec99905_2041_1_755 ec99905_2041_1_769) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1441 e (ec99905_2041_1_1411 e)

private theorem ec99905_2041_1_1622 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.mul (Nat.succ (nat_lit 99)) ec99905_2041_1_1066) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1352 e ec99905_2041_1_1066 Bool.false (nat_lit 99) (ec99905_2041_1_1617 e)

private theorem ec99905_2041_1_1623 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_962 e) (Nat.add ec99905_2041_1_609 ec99905_2041_1_753) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1605 e ec_h0 (ec99905_2041_1_970 e ec99905_2041_1_733 Bool.true (nat_lit 24) (ec99905_2041_1_965 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec99905_2041_1_569 e)) (ec99905_2041_1_560 e ec99905_2041_1_161) ec99905_2041_1_385 ec99905_2041_1_585 (ec99905_2041_1_966 e (ec99905_2041_1_569 e) ec99905_2041_1_310 (nat_lit 65536) (ec99905_2041_1_954 e ec99905_2041_1_8 (ec99905_2041_1_569 e) ec99905_2041_1_294 (ec99905_2041_1_1200 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec99905_2041_1_962 e) (ec99905_2041_1_534 e) ec99905_2041_1_161 ec99905_2041_1_412 ec99905_2041_1_299 (ec99905_2041_1_952 e ec99905_2041_1_61 (ec99905_2041_1_534 e) (ec99905_2041_1_750 e) (ec99905_2041_1_959 e)) (ec99905_2041_1_1041 e (nat_lit 1048576) (ec99905_2041_1_1281 e))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec99905_2041_1_534 e)).2.1 ((ec99905_2041_1_515 e).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_2041_1_589 e) (ec99905_2041_1_138 e) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_2041_1_545 e) (ec99905_2041_1_589 e) (ec99905_2041_1_423 e) (ec99905_2041_1_933 e)) (ec99905_2041_1_882 e ec_h0)) (ec99905_2041_1_90 e).1))))

private theorem ec99905_2041_1_1624 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1363 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_2041_1_534 e) (ec99905_2041_1_540 e))) (Nat.add ec99905_2041_1_782 ec99905_2041_1_828) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1486 e (ec99905_2041_1_1365 e ec99905_2041_1_527 (ec99905_2041_1_540 e) (ec99905_2041_1_1295 e) (ec99905_2041_1_1401 e))

private theorem ec99905_2041_1_1625 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1312 e) (ec99905_2041_1_692 e) ec99905_2041_1_837 → @Eq Real (ec99905_2041_1_692 e) (ec99905_2041_1_784 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.add ec99905_2041_1_1014 ec99905_2041_1_837) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1322 e (ec99905_2041_1_784 e) (ec99905_2041_1_692 e) ec99905_2041_1_1014 ec99905_2041_1_837 (ec99905_2041_1_1621 e)

private theorem ec99905_2041_1_1626 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) ec99905_2041_1_1101 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.add ec99905_2041_1_742 ec99905_2041_1_1101) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1375 e ec99905_2041_1_742 ec99905_2041_1_1101 Bool.true Bool.false (ec99905_2041_1_1618 e)

private theorem ec99905_2041_1_1627 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec99905_2041_1_589 e) (ec99905_2041_1_138 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.add ec99905_2041_1_799 ec99905_2041_1_685) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1320 e (ec99905_2041_1_589 e) (ec99905_2041_1_138 e) ec99905_2041_1_799 ec99905_2041_1_685 (ec99905_2041_1_1313 e ec99905_2041_1_464 (ec99905_2041_1_589 e) (ec99905_2041_1_1231 e) (ec99905_2041_1_1402 e)) (ec99905_2041_1_1487 e)

private theorem ec99905_2041_1_1628 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) ec99905_2041_1_1102 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.add ec99905_2041_1_1076 ec99905_2041_1_1102) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1354 e ec99905_2041_1_1076 ec99905_2041_1_1102 Bool.false Bool.true (ec99905_2041_1_1622 e)

private theorem ec99905_2041_1_1629 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.add ec99905_2041_1_799 ec99905_2041_1_685) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1627 e (ec99905_2041_1_882 e ec_h0)

private theorem ec99905_2041_1_1630 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1342 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_2041_1_138 e) (ec99905_2041_1_63 e)) (Nat.add ec99905_2041_1_696 ec99905_2041_1_854) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1572 e (ec99905_2041_1_1345 e ec99905_2041_1_575 (ec99905_2041_1_63 e) (ec99905_2041_1_1310 e) (ec99905_2041_1_1393 e))

private theorem ec99905_2041_1_1631 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (ec99905_2041_1_690 e) (ec99905_2041_1_1133 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.add ec99905_2041_1_817 ec99905_2041_1_770) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1417 e (ec99905_2041_1_1469 e)

private theorem ec99905_2041_1_1632 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT ec99905_2041_1_156 (ec99905_2041_1_545 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.add ec99905_2041_1_681 ec99905_2041_1_815) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1537 e (ec99905_2041_1_1314 e ec99905_2041_1_499 (ec99905_2041_1_545 e) (ec99905_2041_1_1258 e) (ec99905_2041_1_1399 e))

private theorem ec99905_2041_1_1633 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 116056878683004400840999208) ec99905_2041_1_634 (Nat.add (Nat.add ec99905_2041_1_1339 ec99905_2041_1_1356) (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 2) ec99905_2041_1_728) ec99905_2041_1_889)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 116056878683004400840999208) ec99905_2041_1_634 (ec99905_2041_1_1359 e)) (Nat.add ec99905_2041_1_1339 ec99905_2041_1_1356) s → @LE.le Real Real.instLE (ec99905_2041_1_1077 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec99905_2041_1_907 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 116056878683004400840999208) ec99905_2041_1_634 (ec99905_2041_1_1359 e) (Nat.add ec99905_2041_1_1339 ec99905_2041_1_1356) (ec99905_2041_1_1077 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec99905_2041_1_907 e)) ec99905_2041_1_889 (Nat.mul (nat_lit 2) ec99905_2041_1_728) (ec99905_2041_1_1389 e) (ec99905_2041_1_1577 e)

private theorem ec99905_2041_1_1634 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 116056878683004400840999208) ec99905_2041_1_634 (Nat.add (Nat.add ec99905_2041_1_1339 ec99905_2041_1_1356) (Nat.mul (Nat.succ (nat_lit 9)) (Nat.add (Nat.mul (nat_lit 2) ec99905_2041_1_728) ec99905_2041_1_889)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 116056878683004400840999208) ec99905_2041_1_634 (ec99905_2041_1_1359 e)) (Nat.add ec99905_2041_1_1339 ec99905_2041_1_1356) s → @LE.le Real Real.instLE (ec99905_2041_1_1077 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec99905_2041_1_907 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1633 e (nat_lit 9)

private theorem ec99905_2041_1_1635 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 116056878683004400840999208) ec99905_2041_1_634 (ec99905_2041_1_1359 e)) (Nat.add ec99905_2041_1_1339 ec99905_2041_1_1356) s → @LE.le Real Real.instLE (ec99905_2041_1_1077 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec99905_2041_1_907 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1634 e ((by decide +kernel))

private theorem ec99905_2041_1_1636 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 116056878683004400840999208) ec99905_2041_1_634 (ec99905_2041_1_1359 e)) (Nat.add ec99905_2041_1_1339 ec99905_2041_1_1356) Bool.true → @LE.le Real Real.instLE (ec99905_2041_1_1077 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec99905_2041_1_907 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1635 e Bool.true

private theorem ec99905_2041_1_1637 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT ec99905_2041_1_146 (ec99905_2041_1_577 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 151257188) ec99905_2041_1_125 (ec99905_2041_1_926 e) (Nat.add ec99905_2041_1_609 ec99905_2041_1_753) ec99905_2041_1_146 (ec99905_2041_1_577 e) (Nat.mul (nat_lit 9961472) ec99905_2041_1_235) (Nat.mul (nat_lit 25) ec99905_2041_1_400) (ec99905_2041_1_1041 e (nat_lit 9961472) (ec99905_2041_1_1281 e)) (ec99905_2041_1_966 e (ec99905_2041_1_534 e) ec99905_2041_1_400 (nat_lit 25) (ec99905_2041_1_954 e ec99905_2041_1_61 (ec99905_2041_1_534 e) (ec99905_2041_1_750 e) (ec99905_2041_1_959 e))) (nat_lit 0) ((by decide +kernel)) (ec99905_2041_1_1623 e ec_h0)

private theorem ec99905_2041_1_1638 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1363 e) (ec99905_2041_1_691 e) ec99905_2041_1_758 → @Eq Real (ec99905_2041_1_691 e) (ec99905_2041_1_775 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.add ec99905_2041_1_1065 ec99905_2041_1_758) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1373 e (ec99905_2041_1_775 e) (ec99905_2041_1_691 e) ec99905_2041_1_1065 ec99905_2041_1_758 (ec99905_2041_1_1624 e)

private theorem ec99905_2041_1_1639 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.mul (Nat.succ (nat_lit 379)) ec99905_2041_1_993) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1324 e ec99905_2041_1_993 Bool.false (nat_lit 379) (ec99905_2041_1_1629 e ec_h0)

private theorem ec99905_2041_1_1640 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_2041_1_540 e) (ec99905_2041_1_138 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.add ec99905_2041_1_778 ec99905_2041_1_685) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1408 e (ec99905_2041_1_1487 e)

private theorem ec99905_2041_1_1641 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1363 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_2041_1_534 e) (ec99905_2041_1_548 e)) (Nat.add ec99905_2041_1_785 ec99905_2041_1_812) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1485 e (ec99905_2041_1_1415 e)

private theorem ec99905_2041_1_1642 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.add ec99905_2041_1_778 ec99905_2041_1_685) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1640 e (ec99905_2041_1_1233 e)

private theorem ec99905_2041_1_1643 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_2041_1_690 e) (ec99905_2041_1_623 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.add ec99905_2041_1_1092 ec99905_2041_1_813) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1516 e (ec99905_2041_1_1345 e ec99905_2041_1_511 (ec99905_2041_1_690 e) (ec99905_2041_1_1294 e) (ec99905_2041_1_1403 e))

private theorem ec99905_2041_1_1644 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.add ec99905_2041_1_1092 ec99905_2041_1_813) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1643 e (ec99905_2041_1_1156 e ec_h0)

private theorem ec99905_2041_1_1645 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) ec99905_2041_1_1104 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.add ec99905_2041_1_1006 ec99905_2041_1_1104) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1318 e ec99905_2041_1_1006 ec99905_2041_1_1104 Bool.false Bool.false (ec99905_2041_1_1639 e ec_h0)

private theorem ec99905_2041_1_1646 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.mul (Nat.succ (nat_lit 19)) ec99905_2041_1_977) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1324 e ec99905_2041_1_977 Bool.false (nat_lit 19) (ec99905_2041_1_1642 e)

private theorem ec99905_2041_1_1647 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_2041_1_712 e) (ec99905_2041_1_691 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.add ec99905_2041_1_726 ec99905_2041_1_748) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1479 e (ec99905_2041_1_1445 e)

private theorem ec99905_2041_1_1648 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.add ec99905_2041_1_726 ec99905_2041_1_748) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1647 e (ec99905_2041_1_592 e)

private theorem ec99905_2041_1_1649 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_2041_1_548 e) (ec99905_2041_1_263 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.add ec99905_2041_1_718 ec99905_2041_1_766) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1521 e (ec99905_2041_1_1410 e)

private theorem ec99905_2041_1_1650 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.mul (Nat.succ (nat_lit 25599)) ec99905_2041_1_1163) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1352 e ec99905_2041_1_1163 Bool.false (nat_lit 25599) (ec99905_2041_1_1644 e ec_h0)

private theorem ec99905_2041_1_1651 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1113 e) (Nat.add ec99905_2041_1_365 ec99905_2041_1_462) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1118 e ec99905_2041_1_146 (ec99905_2041_1_577 e) ec99905_2041_1_365 ec99905_2041_1_462 (ec99905_2041_1_1143 e (nat_lit 9961472) (ec99905_2041_1_1360 e)) (ec99905_2041_1_1119 e (ec99905_2041_1_534 e) ec99905_2041_1_435 (nat_lit 25) (ec99905_2041_1_1112 e ec99905_2041_1_69 (ec99905_2041_1_534 e) (ec99905_2041_1_811 e) (ec99905_2041_1_1270 e))) (ec99905_2041_1_1637 e ec_h0)

private theorem ec99905_2041_1_1652 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.add ec99905_2041_1_718 ec99905_2041_1_766) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1649 e (ec99905_2041_1_1254 e)

private theorem ec99905_2041_1_1653 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1113 e) ec99905_2041_1_991 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1113 e) (Nat.add ec99905_2041_1_622 ec99905_2041_1_991) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1121 e ec99905_2041_1_622 ec99905_2041_1_991 Bool.true Bool.true (ec99905_2041_1_1651 e ec_h0)

private theorem ec99905_2041_1_1654 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.mul (Nat.succ (nat_lit 19)) ec99905_2041_1_969) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1324 e ec99905_2041_1_969 Bool.false (nat_lit 19) (ec99905_2041_1_1648 e)

private theorem ec99905_2041_1_1655 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec99905_2041_1_262 e) (ec99905_2041_1_692 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.add ec99905_2041_1_695 ec99905_2041_1_877) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1620 e (ec99905_2041_1_1364 e ec99905_2041_1_598 (ec99905_2041_1_692 e) (ec99905_2041_1_1329 e) (ec99905_2041_1_1390 e))

private theorem ec99905_2041_1_1656 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.mul (Nat.succ (nat_lit 19)) ec99905_2041_1_978) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1324 e ec99905_2041_1_978 Bool.false (nat_lit 19) (ec99905_2041_1_1652 e)

private theorem ec99905_2041_1_1657 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) ec99905_2041_1_1063 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.add ec99905_2041_1_1164 ec99905_2041_1_1063) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1354 e ec99905_2041_1_1164 ec99905_2041_1_1063 Bool.false Bool.true (ec99905_2041_1_1650 e ec_h0)

private theorem ec99905_2041_1_1658 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (ec99905_2041_1_654 e) (ec99905_2041_1_1129 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.add ec99905_2041_1_772 ec99905_2041_1_796) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1515 e (ec99905_2041_1_1437 e)

private theorem ec99905_2041_1_1659 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) ec99905_2041_1_1147 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.add ec99905_2041_1_989 ec99905_2041_1_1147) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1318 e ec99905_2041_1_989 ec99905_2041_1_1147 Bool.false Bool.false (ec99905_2041_1_1654 e)

private theorem ec99905_2041_1_1660 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT ec99905_2041_1_156 (ec99905_2041_1_545 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.add ec99905_2041_1_710 ec99905_2041_1_855) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1611 e (ec99905_2041_1_1364 e ec99905_2041_1_570 (ec99905_2041_1_545 e) (ec99905_2041_1_1307 e) (ec99905_2041_1_1394 e))

private theorem ec99905_2041_1_1661 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_2041_1_576 e) (ec99905_2041_1_263 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.add ec99905_2041_1_708 ec99905_2041_1_830) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1583 e (ec99905_2041_1_1345 e ec99905_2041_1_529 (ec99905_2041_1_576 e) (ec99905_2041_1_1302 e) (ec99905_2041_1_1400 e))

private theorem ec99905_2041_1_1662 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.add ec99905_2041_1_708 ec99905_2041_1_830) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1661 e (ec99905_2041_1_493 e)

private theorem ec99905_2041_1_1663 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec99905_2041_1_917 e) (ec99905_2041_1_494 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.add ec99905_2041_1_797 ec99905_2041_1_736) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1439 e (ec99905_2041_1_1527 e)

private theorem ec99905_2041_1_1664 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1312 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_2041_1_712 e) ec99905_2041_1_541) (Nat.add ec99905_2041_1_725 ec99905_2041_1_739) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1478 e (ec99905_2041_1_1491 e)

private theorem ec99905_2041_1_1665 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) ec99905_2041_1_997 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.add ec99905_2041_1_995 ec99905_2041_1_997) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1318 e ec99905_2041_1_995 ec99905_2041_1_997 Bool.false Bool.false (ec99905_2041_1_1656 e)

private theorem ec99905_2041_1_1666 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.mul (Nat.succ (nat_lit 25599)) ec99905_2041_1_1027) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1352 e ec99905_2041_1_1027 Bool.false (nat_lit 25599) (ec99905_2041_1_1662 e)

private theorem ec99905_2041_1_1667 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_2041_1_692 e) (ec99905_2041_1_784 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.add ec99905_2041_1_1014 ec99905_2041_1_837) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1625 e (ec99905_2041_1_1314 e ec99905_2041_1_542 (ec99905_2041_1_692 e) (ec99905_2041_1_1276 e) (ec99905_2041_1_1395 e))

private theorem ec99905_2041_1_1668 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec99905_2041_1_589 e) (ec99905_2041_1_138 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.add ec99905_2041_1_838 ec99905_2041_1_664) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1374 e (ec99905_2041_1_589 e) (ec99905_2041_1_138 e) ec99905_2041_1_838 ec99905_2041_1_664 (ec99905_2041_1_1365 e ec99905_2041_1_549 (ec99905_2041_1_589 e) (ec99905_2041_1_1301 e) (ec99905_2041_1_1398 e)) (ec99905_2041_1_1597 e)

private theorem ec99905_2041_1_1669 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.add ec99905_2041_1_838 ec99905_2041_1_664) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1668 e (ec99905_2041_1_882 e ec_h0)

private theorem ec99905_2041_1_1670 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1342 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_2041_1_917 e) ec99905_2041_1_537) (Nat.add ec99905_2041_1_801 ec99905_2041_1_734) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1440 e (ec99905_2041_1_1563 e)

private theorem ec99905_2041_1_1671 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.add ec99905_2041_1_1014 ec99905_2041_1_837) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1667 e (ec99905_2041_1_1361 e)

private theorem ec99905_2041_1_1672 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.mul (Nat.succ (nat_lit 1572863)) ec99905_2041_1_1018) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1367 e ec99905_2041_1_1018 Bool.false (nat_lit 1572863) (ec99905_2041_1_1669 e ec_h0)

private theorem ec99905_2041_1_1673 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_2041_1_692 e) (ec99905_2041_1_784 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.add ec99905_2041_1_880 ec99905_2041_1_1060) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1369 e (ec99905_2041_1_692 e) (ec99905_2041_1_784 e) ec99905_2041_1_880 ec99905_2041_1_1060 (ec99905_2041_1_1365 e ec99905_2041_1_598 (ec99905_2041_1_692 e) (ec99905_2041_1_1329 e) (ec99905_2041_1_1390 e)) (ec99905_2041_1_1641 e)

private theorem ec99905_2041_1_1674 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_2041_1_589 e) (ec99905_2041_1_545 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.add ec99905_2041_1_757 ec99905_2041_1_752) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1511 e (ec99905_2041_1_1508 e)

private theorem ec99905_2041_1_1675 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.add ec99905_2041_1_757 ec99905_2041_1_752) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1674 e (ec99905_2041_1_566 e)

private theorem ec99905_2041_1_1676 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28039050992038518462160) ec99905_2041_1_626 (ec99905_2041_1_1308 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_2041_1_690 e)) (ec99905_2041_1_638 ec99905_2041_1_580) → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 28039050992038518462160) ec99905_2041_1_626 (Nat.add (Nat.add ec99905_2041_1_1330 ec99905_2041_1_1355) (Nat.mul (Nat.succ n) (Nat.add (ec99905_2041_1_638 ec99905_2041_1_580) (Nat.add ec99905_2041_1_725 ec99905_2041_1_739))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28039050992038518462160) ec99905_2041_1_626 (ec99905_2041_1_1308 e)) (Nat.add ec99905_2041_1_1330 ec99905_2041_1_1355) Bool.true → @LT.lt Real Real.instLT (ec99905_2041_1_891 e) (ec99905_2041_1_690 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 28039050992038518462160) ec99905_2041_1_626 (ec99905_2041_1_1308 e) (Nat.add ec99905_2041_1_1330 ec99905_2041_1_1355) (ec99905_2041_1_891 e) (ec99905_2041_1_690 e) (Nat.add ec99905_2041_1_725 ec99905_2041_1_739) (ec99905_2041_1_638 ec99905_2041_1_580) (ec99905_2041_1_1664 e)

private theorem ec99905_2041_1_1677 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_2041_1_540 e) (ec99905_2041_1_138 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.add ec99905_2041_1_652 ec99905_2041_1_827) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1610 e (ec99905_2041_1_1364 e ec99905_2041_1_527 (ec99905_2041_1_540 e) (ec99905_2041_1_1295 e) (ec99905_2041_1_1401 e))

private theorem ec99905_2041_1_1678 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.mul (Nat.succ (nat_lit 19)) ec99905_2041_1_1146) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1324 e ec99905_2041_1_1146 Bool.false (nat_lit 19) (ec99905_2041_1_1671 e)

private theorem ec99905_2041_1_1679 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT ec99905_2041_1_538 ec99905_2041_1_170 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.add ec99905_2041_1_735 ec99905_2041_1_693) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1507 e (ec99905_2041_1_1519 e)

private theorem ec99905_2041_1_1680 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.add ec99905_2041_1_735 ec99905_2041_1_693) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1679 e OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2

private theorem ec99905_2041_1_1681 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.add ec99905_2041_1_652 ec99905_2041_1_827) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1677 e (ec99905_2041_1_1233 e)

private theorem ec99905_2041_1_1682 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.add ec99905_2041_1_880 ec99905_2041_1_1060) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1673 e (ec99905_2041_1_1361 e)

private theorem ec99905_2041_1_1683 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.mul (Nat.succ (nat_lit 230399)) ec99905_2041_1_994) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1352 e ec99905_2041_1_994 Bool.false (nat_lit 230399) (ec99905_2041_1_1675 e)

private theorem ec99905_2041_1_1684 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) ec99905_2041_1_1070 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.add ec99905_2041_1_936 ec99905_2041_1_1070) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1318 e ec99905_2041_1_936 ec99905_2041_1_1070 Bool.true Bool.false (ec99905_2041_1_1680 e)

private theorem ec99905_2041_1_1685 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.mul (Nat.succ (nat_lit 786431)) ec99905_2041_1_1001) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1367 e ec99905_2041_1_1001 Bool.false (nat_lit 786431) (ec99905_2041_1_1681 e)

private theorem ec99905_2041_1_1686 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) ec99905_2041_1_1035 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.add ec99905_2041_1_1007 ec99905_2041_1_1035) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1354 e ec99905_2041_1_1007 ec99905_2041_1_1035 Bool.false Bool.false (ec99905_2041_1_1683 e)

private theorem ec99905_2041_1_1687 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.mul (Nat.succ (nat_lit 786431)) ec99905_2041_1_1158) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1367 e ec99905_2041_1_1158 Bool.false (nat_lit 786431) (ec99905_2041_1_1682 e)

private theorem ec99905_2041_1_1688 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) ec99905_2041_1_1032 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.add ec99905_2041_1_1022 ec99905_2041_1_1032) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1375 e ec99905_2041_1_1022 ec99905_2041_1_1032 Bool.false Bool.false (ec99905_2041_1_1685 e)

private theorem ec99905_2041_1_1689 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_2041_1_548 e) (ec99905_2041_1_263 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.add ec99905_2041_1_819 ec99905_2041_1_688) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1428 e (ec99905_2041_1_1609 e)

private theorem ec99905_2041_1_1690 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_2041_1_712 e) (ec99905_2041_1_691 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.add ec99905_2041_1_760 ec99905_2041_1_749) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1540 e (ec99905_2041_1_1541 e)

private theorem ec99905_2041_1_1691 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.add ec99905_2041_1_760 ec99905_2041_1_749) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1690 e (ec99905_2041_1_592 e)

private theorem ec99905_2041_1_1692 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.add ec99905_2041_1_819 ec99905_2041_1_688) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1689 e (ec99905_2041_1_1254 e)

private theorem ec99905_2041_1_1693 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec99905_2041_1_589 e) (ec99905_2041_1_138 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.add ec99905_2041_1_743 ec99905_2041_1_696) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1529 e (ec99905_2041_1_1557 e)

private theorem ec99905_2041_1_1694 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.add ec99905_2041_1_743 ec99905_2041_1_696) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1693 e (ec99905_2041_1_882 e ec_h0)

private theorem ec99905_2041_1_1695 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.mul (Nat.succ (nat_lit 786431)) ec99905_2041_1_990) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1367 e ec99905_2041_1_990 Bool.false (nat_lit 786431) (ec99905_2041_1_1691 e)

private theorem ec99905_2041_1_1696 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.mul (Nat.succ (nat_lit 786431)) ec99905_2041_1_1000) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1367 e ec99905_2041_1_1000 Bool.false (nat_lit 786431) (ec99905_2041_1_1692 e)

private theorem ec99905_2041_1_1697 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT ec99905_2041_1_156 (ec99905_2041_1_545 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.add ec99905_2041_1_687 ec99905_2041_1_759) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1596 e (ec99905_2041_1_1484 e)

private theorem ec99905_2041_1_1698 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_2041_1_1133 e) (ec99905_2041_1_1096 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.add ec99905_2041_1_767 ec99905_2041_1_1067) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1496 e (ec99905_2041_1_1593 e)

private theorem ec99905_2041_1_1699 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.add ec99905_2041_1_1094 ec99905_2041_1_1062) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1501 e (ec99905_2041_1_1592 e)

private theorem ec99905_2041_1_1700 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.mul (Nat.succ (nat_lit 230399)) ec99905_2041_1_941) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1352 e ec99905_2041_1_941 Bool.false (nat_lit 230399) (ec99905_2041_1_1694 e ec_h0)

private theorem ec99905_2041_1_1701 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_2041_1_691 e) (ec99905_2041_1_775 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.add ec99905_2041_1_751 ec99905_2041_1_1030) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1460 e (ec99905_2041_1_1614 e)

private theorem ec99905_2041_1_1702 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 28039050992038518462160) ec99905_2041_1_626 (Nat.add (Nat.add ec99905_2041_1_1330 ec99905_2041_1_1355) (Nat.mul (Nat.succ n) (Nat.add (ec99905_2041_1_638 ec99905_2041_1_580) (Nat.add ec99905_2041_1_725 ec99905_2041_1_739))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28039050992038518462160) ec99905_2041_1_626 (ec99905_2041_1_1308 e)) (Nat.add ec99905_2041_1_1330 ec99905_2041_1_1355) Bool.true → @LT.lt Real Real.instLT (ec99905_2041_1_891 e) (ec99905_2041_1_690 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1676 e (ec99905_2041_1_1313 e ec99905_2041_1_580 (ec99905_2041_1_690 e) (ec99905_2041_1_1287 e) (ec99905_2041_1_1392 e))

private theorem ec99905_2041_1_1703 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 28039050992038518462160) ec99905_2041_1_626 (Nat.add (Nat.add ec99905_2041_1_1330 ec99905_2041_1_1355) (Nat.mul (Nat.succ (nat_lit 19)) (Nat.add (ec99905_2041_1_638 ec99905_2041_1_580) (Nat.add ec99905_2041_1_725 ec99905_2041_1_739))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28039050992038518462160) ec99905_2041_1_626 (ec99905_2041_1_1308 e)) (Nat.add ec99905_2041_1_1330 ec99905_2041_1_1355) Bool.true → @LT.lt Real Real.instLT (ec99905_2041_1_891 e) (ec99905_2041_1_690 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1702 e (nat_lit 19)

private theorem ec99905_2041_1_1704 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28039050992038518462160) ec99905_2041_1_626 (ec99905_2041_1_1308 e)) (Nat.add ec99905_2041_1_1330 ec99905_2041_1_1355) Bool.true → @LT.lt Real Real.instLT (ec99905_2041_1_891 e) (ec99905_2041_1_690 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1703 e ((by decide +kernel))

private theorem ec99905_2041_1_1705 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (ec99905_2041_1_715 e) (ec99905_2041_1_654 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.add ec99905_2041_1_731 ec99905_2041_1_773) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1601 e (ec99905_2041_1_1494 e)

private theorem ec99905_2041_1_1706 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.add ec99905_2041_1_695 ec99905_2041_1_877) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1655 e (OAI.NumberTheory.Transcendence.Arith.Scl.Project.posLe (ec99905_2041_1_138 e) ec99905_2041_1_148 (ec99905_2041_1_517 e) (ec99905_2041_1_262 e) (ec99905_2041_1_692 e) (ec99905_2041_1_182 e (nat_lit 11) ec99905_2041_1_88 (ec99905_2041_1_138 e) (ec99905_2041_1_1161 e)) (ec99905_2041_1_1309 e) (ec99905_2041_1_1255 e ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 56) ec99905_2041_1_194 (ec99905_2041_1_919 e) (Nat.add ec99905_2041_1_620 ec99905_2041_1_939) ec99905_2041_1_148 (ec99905_2041_1_517 e) (Nat.mul (nat_lit 11) ec99905_2041_1_280) (ec99905_2041_1_260 ec99905_2041_1_68) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_2041_1_948 e) ec99905_2041_1_88 ec99905_2041_1_280 (nat_lit 11) (ec99905_2041_1_945 e (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 56)) (ec99905_2041_1_1283 e))) (ec99905_2041_1_946 e ec99905_2041_1_68 (ec99905_2041_1_517 e) ec99905_2041_1_565 (ec99905_2041_1_1197 e)) (nat_lit 0) ((by decide +kernel)) Bool.false (ec99905_2041_1_951 e ec99905_2041_1_620 ec99905_2041_1_939 Bool.false Bool.false (ec99905_2041_1_963 e ec99905_2041_1_88 (ec99905_2041_1_154 e) ec99905_2041_1_338 ec99905_2041_1_474 (ec99905_2041_1_1298 e) (ec99905_2041_1_945 e ec99905_2041_1_120 (ec99905_2041_1_154 e) (ec99905_2041_1_816 e) (ec99905_2041_1_947 e)) (ec99905_2041_1_191 (ec99905_2041_1_738 e) (Nat.add ec99905_2041_1_418 ec99905_2041_1_694) ec99905_2041_1_88 (ec99905_2041_1_154 e) ec99905_2041_1_243 ec99905_2041_1_377 (ec99905_2041_1_792 e (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec99905_2041_1_1189 e)) (ec99905_2041_1_795 e ec99905_2041_1_50 (ec99905_2041_1_154 e) ec99905_2041_1_561 (ec99905_2041_1_787 e)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_2041_1_794 e) ec99905_2041_1_418 ec99905_2041_1_694 Bool.false Bool.false (ec99905_2041_1_802 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_2041_1_152 (nat_lit 0) ec99905_2041_1_305 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec99905_2041_1_794 e)) (ec99905_2041_1_792 e ec99905_2041_1_18 ec99905_2041_1_152 ec99905_2041_1_321 (ec99905_2041_1_1132 e)) ec99905_2041_1_662) (ec99905_2041_1_802 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99905_2041_1_152 ec99905_2041_1_88) (ec99905_2041_1_154 e) ec99905_2041_1_522 ec99905_2041_1_391 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec99905_2041_1_794 e) ec99905_2041_1_152 ec99905_2041_1_88 ec99905_2041_1_341 ec99905_2041_1_234 (ec99905_2041_1_795 e ec99905_2041_1_18 ec99905_2041_1_152 ec99905_2041_1_321 (ec99905_2041_1_1132 e)) (ec99905_2041_1_795 e (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec99905_2041_1_1189 e))) (ec99905_2041_1_792 e ec99905_2041_1_50 (ec99905_2041_1_154 e) ec99905_2041_1_561 (ec99905_2041_1_787 e)) (ec99905_2041_1_457 e ec_h0).2)))) (ec99905_2041_1_951 e ec99905_2041_1_597 ec99905_2041_1_780 Bool.false Bool.false (ec99905_2041_1_963 e ec99905_2041_1_166 ec99905_2041_1_155 ec99905_2041_1_408 ec99905_2041_1_416 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_2041_1_948 e) ec99905_2041_1_88 ec99905_2041_1_338 (nat_lit 10) (ec99905_2041_1_1298 e)) (ec99905_2041_1_945 e ec99905_2041_1_7 ec99905_2041_1_155 ec99905_2041_1_284 (ec99905_2041_1_1268 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec99905_2041_1_155 ec99905_2041_1_166 ec99905_2041_1_554)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec99905_2041_1_948 e) (ec99905_2041_1_463 e) (ec99905_2041_1_517 e) ec99905_2041_1_624 ec99905_2041_1_448 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec99905_2041_1_948 e) (ec99905_2041_1_154 e) ec99905_2041_1_155 ec99905_2041_1_486 ec99905_2041_1_420 (ec99905_2041_1_946 e ec99905_2041_1_120 (ec99905_2041_1_154 e) (ec99905_2041_1_816 e) (ec99905_2041_1_947 e)) (ec99905_2041_1_946 e ec99905_2041_1_7 ec99905_2041_1_155 ec99905_2041_1_284 (ec99905_2041_1_1268 e))) (ec99905_2041_1_945 e ec99905_2041_1_68 (ec99905_2041_1_517 e) ec99905_2041_1_565 (ec99905_2041_1_1197 e)) (ec99905_2041_1_339 e))))))

private theorem ec99905_2041_1_1707 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) ec99905_2041_1_1162 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.add ec99905_2041_1_1004 ec99905_2041_1_1162) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1375 e ec99905_2041_1_1004 ec99905_2041_1_1162 Bool.false Bool.false (ec99905_2041_1_1695 e)

private theorem ec99905_2041_1_1708 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) ec99905_2041_1_1137 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.add ec99905_2041_1_953 ec99905_2041_1_1137) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1354 e ec99905_2041_1_953 ec99905_2041_1_1137 Bool.false Bool.false (ec99905_2041_1_1700 e ec_h0)

private theorem ec99905_2041_1_1709 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.add ec99905_2041_1_751 ec99905_2041_1_1030) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1701 e (ec99905_2041_1_1376 e)

private theorem ec99905_2041_1_1710 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.add ec99905_2041_1_681 ec99905_2041_1_815) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1632 e (ec99905_2041_1_1430 e ec_h0)

private theorem ec99905_2041_1_1711 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) ec99905_2041_1_1202 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.add ec99905_2041_1_1192 ec99905_2041_1_1202) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1318 e ec99905_2041_1_1192 ec99905_2041_1_1202 Bool.false Bool.false (ec99905_2041_1_1699 e)

private theorem ec99905_2041_1_1712 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.add ec99905_2041_1_1006 ec99905_2041_1_1104) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1645 e ec_h0 (ec99905_2041_1_1409 e ec_h0)

private theorem ec99905_2041_1_1713 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.mul (Nat.succ (nat_lit 786431)) ec99905_2041_1_1037) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1367 e ec99905_2041_1_1037 Bool.false (nat_lit 786431) (ec99905_2041_1_1706 e ec_h0)

private theorem ec99905_2041_1_1714 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.mul (Nat.succ (nat_lit 19)) ec99905_2041_1_1131) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1324 e ec99905_2041_1_1131 Bool.false (nat_lit 19) (ec99905_2041_1_1709 e)

private theorem ec99905_2041_1_1715 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.mul (Nat.succ (nat_lit 379)) ec99905_2041_1_999) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1324 e ec99905_2041_1_999 Bool.true (nat_lit 379) (ec99905_2041_1_1710 e ec_h0)

private theorem ec99905_2041_1_1716 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) ec99905_2041_1_1238 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.add ec99905_2041_1_1190 ec99905_2041_1_1238) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1318 e ec99905_2041_1_1190 ec99905_2041_1_1238 Bool.false Bool.true (ec99905_2041_1_1712 e ec_h0)

private theorem ec99905_2041_1_1717 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) ec99905_2041_1_992 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.add ec99905_2041_1_1057 ec99905_2041_1_992) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1375 e ec99905_2041_1_1057 ec99905_2041_1_992 Bool.false Bool.true (ec99905_2041_1_1713 e ec_h0)

private theorem ec99905_2041_1_1718 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1363 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_2041_1_676 e) (ec99905_2041_1_907 e)) (Nat.add ec99905_2041_1_709 ec99905_2041_1_737) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1589 e (ec99905_2041_1_1559 e)

private theorem ec99905_2041_1_1719 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) ec99905_2041_1_1165 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.add ec99905_2041_1_1136 ec99905_2041_1_1165) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1318 e ec99905_2041_1_1136 ec99905_2041_1_1165 Bool.false Bool.false (ec99905_2041_1_1714 e)

private theorem ec99905_2041_1_1720 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT ec99905_2041_1_538 ec99905_2041_1_170 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.add ec99905_2041_1_741 ec99905_2041_1_679) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1573 e (ec99905_2041_1_1581 e)

private theorem ec99905_2041_1_1721 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.add ec99905_2041_1_741 ec99905_2041_1_679) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1720 e OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2

private theorem ec99905_2041_1_1722 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.mul (Nat.succ (nat_lit 1106)) ec99905_2041_1_935) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1352 e ec99905_2041_1_935 Bool.true (nat_lit 1106) (ec99905_2041_1_1721 e)

private theorem ec99905_2041_1_1723 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.add ec99905_2041_1_710 ec99905_2041_1_855) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1660 e (ec99905_2041_1_1430 e ec_h0)

private theorem ec99905_2041_1_1724 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.add ec99905_2041_1_742 ec99905_2041_1_1101) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1626 e (ec99905_2041_1_1517 e)

private theorem ec99905_2041_1_1725 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_2041_1_691 e) (ec99905_2041_1_775 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.add ec99905_2041_1_1065 ec99905_2041_1_758) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1638 e (ec99905_2041_1_1514 e)

private theorem ec99905_2041_1_1726 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.mul (Nat.succ (nat_lit 1572863)) ec99905_2041_1_1036) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1367 e ec99905_2041_1_1036 Bool.true (nat_lit 1572863) (ec99905_2041_1_1723 e ec_h0)

private theorem ec99905_2041_1_1727 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1363 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_2041_1_676 e) ec99905_2041_1_161) (Nat.add ec99905_2041_1_709 ec99905_2041_1_711) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1588 e (ec99905_2041_1_1599 e)

private theorem ec99905_2041_1_1728 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.add ec99905_2041_1_1172 ec99905_2041_1_1061) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1564 e (ec99905_2041_1_1619 e)

private theorem ec99905_2041_1_1729 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.add ec99905_2041_1_1065 ec99905_2041_1_758) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1725 e (ec99905_2041_1_1376 e)

private theorem ec99905_2041_1_1730 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_2041_1_494 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_2041_1_138 e) (ec99905_2041_1_63 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.add ec99905_2041_1_727 ec99905_2041_1_1033) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1548 e (ec99905_2041_1_1630 e)

private theorem ec99905_2041_1_1731 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.add ec99905_2041_1_727 ec99905_2041_1_1033) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1730 e ((ec99905_2041_1_273 e).2.2.2.2.2.2.2.2.2.2.1 ((ec99905_2041_1_273 e).1 (ec99905_2041_1_883 e ec_h0) (ec99905_2041_1_460 e ec_h0)))

private theorem ec99905_2041_1_1732 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_2041_1_1077 e) (ec99905_2041_1_697 e (ec99905_2041_1_907 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.add ec99905_2041_1_886 ec99905_2041_1_940) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1369 e (ec99905_2041_1_1077 e) (ec99905_2041_1_697 e (ec99905_2041_1_907 e)) ec99905_2041_1_886 ec99905_2041_1_940 (ec99905_2041_1_1365 e ec99905_2041_1_619 (ec99905_2041_1_1077 e) (ec99905_2041_1_1335 e) (ec99905_2041_1_1362 e)) (ec99905_2041_1_1718 e)

private theorem ec99905_2041_1_1733 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.add ec99905_2041_1_886 ec99905_2041_1_940) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1732 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec99905_2041_1_676 e) (ec99905_2041_1_900 e))

private theorem ec99905_2041_1_1734 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.mul (Nat.succ (nat_lit 25599)) ec99905_2041_1_1130) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1352 e ec99905_2041_1_1130 Bool.false (nat_lit 25599) (ec99905_2041_1_1731 e ec_h0)

private theorem ec99905_2041_1_1735 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.mul (Nat.succ (nat_lit 786431)) ec99905_2041_1_1145) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1367 e ec99905_2041_1_1145 Bool.false (nat_lit 786431) (ec99905_2041_1_1729 e)

private theorem ec99905_2041_1_1736 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.mul (Nat.succ (nat_lit 19)) ec99905_2041_1_1139) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1367 e ec99905_2041_1_1139 Bool.false (nat_lit 19) (ec99905_2041_1_1733 e)

private theorem ec99905_2041_1_1737 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec99905_2041_1_1079 e) (ec99905_2041_1_1029 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.add ec99905_2041_1_779 ec99905_2041_1_1015) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1471 e (ec99905_2041_1_1670 e)

private theorem ec99905_2041_1_1738 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) ec99905_2041_1_1023 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.add ec99905_2041_1_1148 ec99905_2041_1_1023) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1375 e ec99905_2041_1_1148 ec99905_2041_1_1023 Bool.false Bool.false (ec99905_2041_1_1735 e)

private theorem ec99905_2041_1_1739 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.add ec99905_2041_1_687 ec99905_2041_1_759) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1697 e (ec99905_2041_1_1430 e ec_h0)

private theorem ec99905_2041_1_1740 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1113 e) (Nat.add ec99905_2041_1_622 ec99905_2041_1_991) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1653 e ec_h0 (ec99905_2041_1_1590 e ec_h0)

private theorem ec99905_2041_1_1741 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.mul (Nat.succ (nat_lit 230399)) ec99905_2041_1_944) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1352 e ec99905_2041_1_944 Bool.true (nat_lit 230399) (ec99905_2041_1_1739 e ec_h0)

private theorem ec99905_2041_1_1742 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT ec99905_2041_1_133 (ec99905_2041_1_717 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 18446744073709591462188) ec99905_2041_1_217 (ec99905_2041_1_1097 e) (Nat.add ec99905_2041_1_622 ec99905_2041_1_991) ec99905_2041_1_133 (ec99905_2041_1_717 e) (Nat.mul (nat_lit 4611686018427397865472) ec99905_2041_1_309) (Nat.mul (nat_lit 25) ec99905_2041_1_382) (ec99905_2041_1_1119 e ec99905_2041_1_88 ec99905_2041_1_309 (nat_lit 4611686018427397865472) (ec99905_2041_1_1112 e (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 18446744073709591462188)) (ec99905_2041_1_1336 e))) (ec99905_2041_1_1117 e (ec99905_2041_1_692 e) ec99905_2041_1_382 (nat_lit 25) (ec99905_2041_1_1111 e ec99905_2041_1_28 (ec99905_2041_1_692 e) ec99905_2041_1_312 (ec99905_2041_1_1300 e))) (nat_lit 0) ((by decide +kernel)) (ec99905_2041_1_1740 e ec_h0)

private theorem ec99905_2041_1_1743 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.add ec99905_2041_1_936 ec99905_2041_1_1070) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1684 e (ec99905_2041_1_1565 e)

private theorem ec99905_2041_1_1744 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.add ec99905_2041_1_1173 ec99905_2041_1_1020) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1472 e ec_h0 (ec99905_2041_1_1715 e ec_h0)

private theorem ec99905_2041_1_1745 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1069 e) (Nat.add ec99905_2041_1_333 ec99905_2041_1_452) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99905_2041_1_1069 e) ec99905_2041_1_133 (ec99905_2041_1_717 e) ec99905_2041_1_333 ec99905_2041_1_452 (ec99905_2041_1_1075 e ec99905_2041_1_88 ec99905_2041_1_190 (nat_lit 4611686018427397865472) (ec99905_2041_1_1068 e (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 18446744073709591462088)) (ec99905_2041_1_1284 e))) (ec99905_2041_1_1074 e (ec99905_2041_1_692 e) ec99905_2041_1_404 (nat_lit 25) (ec99905_2041_1_1072 e ec99905_2041_1_59 (ec99905_2041_1_692 e) (ec99905_2041_1_831 e) (ec99905_2041_1_1071 e))) (ec99905_2041_1_1742 e ec_h0)

private theorem ec99905_2041_1_1746 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1069 e) ec99905_2041_1_606 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1069 e) (Nat.add ec99905_2041_1_594 ec99905_2041_1_606) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_2041_1_1069 e) ec99905_2041_1_594 ec99905_2041_1_606 Bool.true Bool.false (ec99905_2041_1_1745 e ec_h0)

private theorem ec99905_2041_1_1747 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1069 e) (Nat.add ec99905_2041_1_594 ec99905_2041_1_606) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1746 e ec_h0 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec99905_2041_1_1069 e) ec99905_2041_1_581 Bool.false (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec99905_2041_1_1069 e) (ec99905_2041_1_692 e) (ec99905_2041_1_705 e) ec99905_2041_1_392 ec99905_2041_1_291 (ec99905_2041_1_1068 e ec99905_2041_1_59 (ec99905_2041_1_692 e) (ec99905_2041_1_831 e) (ec99905_2041_1_1071 e)) (ec99905_2041_1_1072 e ec99905_2041_1_16 (ec99905_2041_1_705 e) ec99905_2041_1_293 (ec99905_2041_1_1256 e)) (ec99905_2041_1_591 e)))

private theorem ec99905_2041_1_1748 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT ec99905_2041_1_133 (ec99905_2041_1_740 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_192 (ec99905_2041_1_1038 e) (Nat.add ec99905_2041_1_594 ec99905_2041_1_606) ec99905_2041_1_133 (ec99905_2041_1_740 e) ec99905_2041_1_319 (Nat.mul (nat_lit 25) ec99905_2041_1_328) (ec99905_2041_1_1074 e ec99905_2041_1_88 ec99905_2041_1_215 (nat_lit 4611686018427397865472) (ec99905_2041_1_1072 e (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 18446744073709591462088)) (ec99905_2041_1_1284 e))) (ec99905_2041_1_1075 e (ec99905_2041_1_705 e) ec99905_2041_1_328 (nat_lit 25) (ec99905_2041_1_1068 e ec99905_2041_1_16 (ec99905_2041_1_705 e) ec99905_2041_1_293 (ec99905_2041_1_1256 e))) (nat_lit 0) ((by decide +kernel)) (ec99905_2041_1_1747 e ec_h0)

private theorem ec99905_2041_1_1749 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.add ec99905_2041_1_995 ec99905_2041_1_997) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1665 e (ec99905_2041_1_1646 e)

private theorem ec99905_2041_1_1750 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_930 e) (Nat.add ec99905_2041_1_333 ec99905_2041_1_403) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99905_2041_1_930 e) ec99905_2041_1_133 (ec99905_2041_1_740 e) ec99905_2041_1_333 ec99905_2041_1_403 (ec99905_2041_1_938 e ec99905_2041_1_88 ec99905_2041_1_190 (nat_lit 4611686018427397865472) (ec99905_2041_1_931 e (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 18446744073709591462088)) (ec99905_2041_1_1264 e))) (ec99905_2041_1_937 e (ec99905_2041_1_705 e) ec99905_2041_1_291 (nat_lit 25) (ec99905_2041_1_928 e ec99905_2041_1_16 (ec99905_2041_1_705 e) ec99905_2041_1_293 (ec99905_2041_1_1191 e))) (ec99905_2041_1_1748 e ec_h0)

private theorem ec99905_2041_1_1751 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_930 e) ec99905_2041_1_607 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_930 e) (Nat.add ec99905_2041_1_574 ec99905_2041_1_607) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_2041_1_930 e) ec99905_2041_1_574 ec99905_2041_1_607 Bool.true Bool.false (ec99905_2041_1_1750 e ec_h0)

private theorem ec99905_2041_1_1752 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_930 e) (Nat.add ec99905_2041_1_574 ec99905_2041_1_607) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1751 e ec_h0 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec99905_2041_1_930 e) ec99905_2041_1_587 Bool.false (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec99905_2041_1_930 e) (ec99905_2041_1_705 e) (ec99905_2041_1_63 e) ec99905_2041_1_328 ec99905_2041_1_404 (ec99905_2041_1_931 e ec99905_2041_1_16 (ec99905_2041_1_705 e) ec99905_2041_1_293 (ec99905_2041_1_1191 e)) (ec99905_2041_1_928 e ec99905_2041_1_59 (ec99905_2041_1_63 e) (ec99905_2041_1_831 e) (ec99905_2041_1_929 e)) (ec99905_2041_1_1134 e ec_h0)))

private theorem ec99905_2041_1_1753 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT ec99905_2041_1_133 (ec99905_2041_1_109 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_192 (ec99905_2041_1_910 e) (Nat.add ec99905_2041_1_574 ec99905_2041_1_607) ec99905_2041_1_133 (ec99905_2041_1_109 e) ec99905_2041_1_319 (Nat.mul (nat_lit 25) ec99905_2041_1_392) (ec99905_2041_1_937 e ec99905_2041_1_88 ec99905_2041_1_215 (nat_lit 4611686018427397865472) (ec99905_2041_1_928 e (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 18446744073709591462088)) (ec99905_2041_1_1264 e))) (ec99905_2041_1_938 e (ec99905_2041_1_63 e) ec99905_2041_1_392 (nat_lit 25) (ec99905_2041_1_931 e ec99905_2041_1_59 (ec99905_2041_1_63 e) (ec99905_2041_1_831 e) (ec99905_2041_1_929 e))) (nat_lit 0) ((by decide +kernel)) (ec99905_2041_1_1752 e ec_h0)

private theorem ec99905_2041_1_1754 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1083 e) (Nat.add ec99905_2041_1_361 ec99905_2041_1_512) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1089 e ec99905_2041_1_133 (ec99905_2041_1_109 e) ec99905_2041_1_361 ec99905_2041_1_512 (ec99905_2041_1_1126 e (nat_lit 4611686018427397865472) (ec99905_2041_1_1340 e)) (ec99905_2041_1_1087 e (ec99905_2041_1_63 e) ec99905_2041_1_468 (nat_lit 25) (ec99905_2041_1_1084 e ec99905_2041_1_126 (ec99905_2041_1_63 e) (ec99905_2041_1_980 e) (ec99905_2041_1_1078 e))) (ec99905_2041_1_1753 e ec_h0)

private theorem ec99905_2041_1_1755 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1083 e) ec99905_2041_1_807 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1083 e) (Nat.add ec99905_2041_1_665 ec99905_2041_1_807) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1088 e ec99905_2041_1_665 ec99905_2041_1_807 Bool.true Bool.false (ec99905_2041_1_1754 e ec_h0)

private theorem ec99905_2041_1_1756 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.add ec99905_2041_1_989 ec99905_2041_1_1147) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1659 e (ec99905_2041_1_1678 e)

private theorem ec99905_2041_1_1757 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec99905_2041_1_712 e)) (ec99905_2041_1_697 e ec99905_2041_1_161) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.add ec99905_2041_1_754 ec99905_2041_1_934) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1578 e (ec99905_2041_1_1727 e)

private theorem ec99905_2041_1_1758 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.add ec99905_2041_1_754 ec99905_2041_1_934) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1757 e ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec99905_2041_1_676 e)).2.1 ((ec99905_2041_1_586 e).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec99905_2041_1_22 e)).1))

private theorem ec99905_2041_1_1759 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1083 e) (Nat.add ec99905_2041_1_665 ec99905_2041_1_807) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1755 e ec_h0 (ec99905_2041_1_1086 e ec99905_2041_1_776 Bool.false (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec99905_2041_1_1083 e) (ec99905_2041_1_623 e) (ec99905_2041_1_690 e) ec99905_2041_1_659 ec99905_2041_1_406 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec99905_2041_1_1083 e) (ec99905_2041_1_576 e) (ec99905_2041_1_63 e) ec99905_2041_1_450 ec99905_2041_1_475 (ec99905_2041_1_1080 e ec99905_2041_1_71 (ec99905_2041_1_576 e) (ec99905_2041_1_810 e) (ec99905_2041_1_1262 e)) (ec99905_2041_1_1080 e ec99905_2041_1_126 (ec99905_2041_1_63 e) (ec99905_2041_1_980 e) (ec99905_2041_1_1078 e))) (ec99905_2041_1_1084 e ec99905_2041_1_27 (ec99905_2041_1_690 e) ec99905_2041_1_297 (ec99905_2041_1_1292 e)) (ec99905_2041_1_1156 e ec_h0)))

private theorem ec99905_2041_1_1760 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.mul (Nat.succ (nat_lit 11)) ec99905_2041_1_1105) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1367 e ec99905_2041_1_1105 Bool.true (nat_lit 11) (ec99905_2041_1_1758 e)

private theorem ec99905_2041_1_1761 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.add ec99905_2041_1_721 ec99905_2041_1_943) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1616 e (ec99905_2041_1_1722 e)

private theorem ec99905_2041_1_1762 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.add ec99905_2041_1_1007 ec99905_2041_1_1035) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1686 e (ec99905_2041_1_1666 e)

private theorem ec99905_2041_1_1763 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.add ec99905_2041_1_1095 ec99905_2041_1_1142) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1571 e (ec99905_2041_1_1736 e)

private theorem ec99905_2041_1_1764 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) ec99905_2041_1_1059 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.add ec99905_2041_1_1107 ec99905_2041_1_1059) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1375 e ec99905_2041_1_1107 ec99905_2041_1_1059 Bool.true Bool.true (ec99905_2041_1_1760 e)

private theorem ec99905_2041_1_1765 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) ec99905_2041_1_1241 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.add ec99905_2041_1_1175 ec99905_2041_1_1241) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1354 e ec99905_2041_1_1175 ec99905_2041_1_1241 Bool.false Bool.false (ec99905_2041_1_1762 e)

private theorem ec99905_2041_1_1766 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) ec99905_2041_1_1220 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.add ec99905_2041_1_1229 ec99905_2041_1_1220) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1375 e ec99905_2041_1_1229 ec99905_2041_1_1220 Bool.false Bool.false (ec99905_2041_1_1763 e)

private theorem ec99905_2041_1_1767 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.add ec99905_2041_1_1022 ec99905_2041_1_1032) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1688 e (ec99905_2041_1_1672 e ec_h0)

private theorem ec99905_2041_1_1768 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.add ec99905_2041_1_724 ec99905_2041_1_1171) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1566 e (ec99905_2041_1_1743 e)

private theorem ec99905_2041_1_1769 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.add ec99905_2041_1_1004 ec99905_2041_1_1162) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1707 e (ec99905_2041_1_1687 e)

private theorem ec99905_2041_1_1770 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) ec99905_2041_1_1282 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.add ec99905_2041_1_1195 ec99905_2041_1_1282) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1318 e ec99905_2041_1_1195 ec99905_2041_1_1282 Bool.true Bool.false (ec99905_2041_1_1768 e)

private theorem ec99905_2041_1_1771 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1083 e) (Nat.add ec99905_2041_1_646 ec99905_2041_1_988) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1534 e ec_h0 (ec99905_2041_1_1759 e ec_h0)

private theorem ec99905_2041_1_1772 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.add ec99905_2041_1_1148 ec99905_2041_1_1023) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1738 e (ec99905_2041_1_1696 e)

private theorem ec99905_2041_1_1773 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.add ec99905_2041_1_953 ec99905_2041_1_1137) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1708 e ec_h0 (ec99905_2041_1_1734 e ec_h0)

private theorem ec99905_2041_1_1774 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT ec99905_2041_1_145 (ec99905_2041_1_719 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 36893488147419143078188) ec99905_2041_1_183 (ec99905_2041_1_1046 e) (Nat.add ec99905_2041_1_646 ec99905_2041_1_988) ec99905_2041_1_145 (ec99905_2041_1_719 e) (Nat.mul (nat_lit 9223372036854785769472) ec99905_2041_1_296) (Nat.mul (nat_lit 25) ec99905_2041_1_381) (ec99905_2041_1_1087 e ec99905_2041_1_88 ec99905_2041_1_296 (nat_lit 9223372036854785769472) (ec99905_2041_1_1084 e (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36893488147419143078188)) (ec99905_2041_1_1327 e))) (ec99905_2041_1_1090 e (ec99905_2041_1_690 e) ec99905_2041_1_381 (nat_lit 25) (ec99905_2041_1_1080 e ec99905_2041_1_27 (ec99905_2041_1_690 e) ec99905_2041_1_297 (ec99905_2041_1_1292 e))) (nat_lit 0) ((by decide +kernel)) (ec99905_2041_1_1771 e ec_h0)

private theorem ec99905_2041_1_1775 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) ec99905_2041_1_1174 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.add ec99905_2041_1_1210 ec99905_2041_1_1174) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1375 e ec99905_2041_1_1210 ec99905_2041_1_1174 Bool.false Bool.false (ec99905_2041_1_1772 e)

private theorem ec99905_2041_1_1776 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) ec99905_2041_1_1236 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.add ec99905_2041_1_1193 ec99905_2041_1_1236) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1354 e ec99905_2041_1_1193 ec99905_2041_1_1236 Bool.false Bool.true (ec99905_2041_1_1773 e ec_h0)

private theorem ec99905_2041_1_1777 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1181 e) (Nat.add ec99905_2041_1_332 ec99905_2041_1_451) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1188 e ec99905_2041_1_145 (ec99905_2041_1_719 e) ec99905_2041_1_332 ec99905_2041_1_451 (ec99905_2041_1_1186 e ec99905_2041_1_88 ec99905_2041_1_189 (nat_lit 9223372036854785769472) (ec99905_2041_1_1182 e (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36893488147419143078088)) (ec99905_2041_1_1378 e))) (ec99905_2041_1_1187 e (ec99905_2041_1_690 e) ec99905_2041_1_398 (nat_lit 25) (ec99905_2041_1_1185 e ec99905_2041_1_58 (ec99905_2041_1_690 e) (ec99905_2041_1_1150 e) (ec99905_2041_1_1183 e))) (ec99905_2041_1_1774 e ec_h0)

private theorem ec99905_2041_1_1778 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1181 e) ec99905_2041_1_605 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1181 e) (Nat.add ec99905_2041_1_601 ec99905_2041_1_605) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_2041_1_1181 e) ec99905_2041_1_601 ec99905_2041_1_605 Bool.true Bool.true (ec99905_2041_1_1777 e ec_h0)

private theorem ec99905_2041_1_1779 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.add ec99905_2041_1_1076 ec99905_2041_1_1102) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1628 e (ec99905_2041_1_1761 e)

private theorem ec99905_2041_1_1780 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) ec99905_2041_1_1286 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.add ec99905_2041_1_1198 ec99905_2041_1_1286) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1354 e ec99905_2041_1_1198 ec99905_2041_1_1286 Bool.true Bool.false (ec99905_2041_1_1779 e)

private theorem ec99905_2041_1_1781 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.add ec99905_2041_1_1190 ec99905_2041_1_1238) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1716 e ec_h0 (ec99905_2041_1_1744 e ec_h0)

private theorem ec99905_2041_1_1782 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.add ec99905_2041_1_1136 ec99905_2041_1_1165) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1719 e (ec99905_2041_1_1749 e)

private theorem ec99905_2041_1_1783 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) ec99905_2041_1_1290 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.add ec99905_2041_1_1261 ec99905_2041_1_1290) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1318 e ec99905_2041_1_1261 ec99905_2041_1_1290 Bool.false Bool.true (ec99905_2041_1_1782 e)

private theorem ec99905_2041_1_1784 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.add ec99905_2041_1_1192 ec99905_2041_1_1202) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1711 e (ec99905_2041_1_1756 e)

private theorem ec99905_2041_1_1785 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.add ec99905_2041_1_1107 ec99905_2041_1_1059) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1764 e (ec99905_2041_1_1726 e ec_h0)

private theorem ec99905_2041_1_1786 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.add ec99905_2041_1_1175 ec99905_2041_1_1241) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1765 e (ec99905_2041_1_1728 e)

private theorem ec99905_2041_1_1787 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) ec99905_2041_1_1177 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.add ec99905_2041_1_1196 ec99905_2041_1_1177) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1375 e ec99905_2041_1_1196 ec99905_2041_1_1177 Bool.true Bool.true (ec99905_2041_1_1785 e ec_h0)

private theorem ec99905_2041_1_1788 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.add ec99905_2041_1_1229 ec99905_2041_1_1220) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1766 e (ec99905_2041_1_1769 e)

private theorem ec99905_2041_1_1789 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.add ec99905_2041_1_1210 ec99905_2041_1_1174) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1775 e (ec99905_2041_1_1767 e ec_h0)

private theorem ec99905_2041_1_1790 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) ec99905_2041_1_1275 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.add ec99905_2041_1_1277 ec99905_2041_1_1275) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1375 e ec99905_2041_1_1277 ec99905_2041_1_1275 Bool.false Bool.true (ec99905_2041_1_1789 e ec_h0)

private theorem ec99905_2041_1_1791 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.add ec99905_2041_1_1195 ec99905_2041_1_1282) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1770 e (ec99905_2041_1_1784 e)

private theorem ec99905_2041_1_1792 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) ec99905_2041_1_1355 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.add ec99905_2041_1_1330 ec99905_2041_1_1355) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1318 e ec99905_2041_1_1330 ec99905_2041_1_1355 Bool.true Bool.true (ec99905_2041_1_1791 e)

private theorem ec99905_2041_1_1793 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.add ec99905_2041_1_1261 ec99905_2041_1_1290) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1783 e (ec99905_2041_1_1781 e ec_h0)

private theorem ec99905_2041_1_1794 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.add ec99905_2041_1_1198 ec99905_2041_1_1286) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1780 e (ec99905_2041_1_1786 e)

private theorem ec99905_2041_1_1795 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) ec99905_2041_1_1379 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.add ec99905_2041_1_1332 ec99905_2041_1_1379) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1354 e ec99905_2041_1_1332 ec99905_2041_1_1379 Bool.true Bool.true (ec99905_2041_1_1794 e)

private theorem ec99905_2041_1_1796 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.add ec99905_2041_1_1330 ec99905_2041_1_1355) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1792 e (ec99905_2041_1_1793 e ec_h0)

private theorem ec99905_2041_1_1797 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (ec99905_2041_1_891 e) (ec99905_2041_1_690 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1704 e (ec99905_2041_1_1796 e ec_h0)

private theorem ec99905_2041_1_1798 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec99905_2041_1_654 e) (ec99905_2041_1_715 e) → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec99905_2041_1_654 e) (ec99905_2041_1_715 e)) (ec99905_2041_1_690 e) (ec99905_2041_1_891 e) (ec99905_2041_1_76 (nat_lit 5) (ec99905_2041_1_654 e) (ec99905_2041_1_676 e) (ec99905_2041_1_1108 e ec_h0)) (ec99905_2041_1_1797 e ec_h0)

private theorem ec99905_2041_1_1799 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (ec99905_2041_1_715 e) (ec99905_2041_1_654 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec99905_2041_1_654 e) (ec99905_2041_1_715 e) (ec99905_2041_1_1798 e ec_h0)

private theorem ec99905_2041_1_1800 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.add ec99905_2041_1_731 ec99905_2041_1_773) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1705 e (ec99905_2041_1_1799 e ec_h0)

private theorem ec99905_2041_1_1801 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.add ec99905_2041_1_1057 ec99905_2041_1_992) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1717 e ec_h0 (ec99905_2041_1_1800 e ec_h0)

private theorem ec99905_2041_1_1802 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.add ec99905_2041_1_1196 ec99905_2041_1_1177) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1787 e ec_h0 (ec99905_2041_1_1801 e ec_h0)

private theorem ec99905_2041_1_1803 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.add ec99905_2041_1_1277 ec99905_2041_1_1275) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1790 e ec_h0 (ec99905_2041_1_1802 e ec_h0)

private theorem ec99905_2041_1_1804 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), Not (@LE.le Real Real.instLE (ec99905_2041_1_1129 e) (ec99905_2041_1_654 e)) → @LT.lt Real Real.instLT (ec99905_2041_1_654 e) (ec99905_2041_1_1129 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (h : Not (@LE.le Real Real.instLE (ec99905_2041_1_1129 e) (ec99905_2041_1_654 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec99905_2041_1_1129 e) (ec99905_2041_1_654 e) h

private theorem ec99905_2041_1_1805 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → Not (@LE.le Real Real.instLE (ec99905_2041_1_1129 e) (ec99905_2041_1_654 e)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_654 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_1129 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (h : Not (@LE.le Real Real.instLE (ec99905_2041_1_1129 e) (ec99905_2041_1_654 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec99905_2041_1_654 e) (ec99905_2041_1_1129 e) (ec99905_2041_1_1804 e h) (ec99905_2041_1_1108 e ec_h0)

private theorem ec99905_2041_1_1806 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → Not (@LE.le Real Real.instLE (ec99905_2041_1_1129 e) (ec99905_2041_1_654 e)) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_2041_1_1077 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (h : Not (@LE.le Real Real.instLE (ec99905_2041_1_1129 e) (ec99905_2041_1_654 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 44) ec99905_2041_1_53 (ec99905_2041_1_1219 e) (Nat.add ec99905_2041_1_275 ec99905_2041_1_502) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_2041_1_1077 e) (nat_lit 0) (ec99905_2041_1_99 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec99905_2041_1_1228 e)) (ec99905_2041_1_1225 e (nat_lit 1) (ec99905_2041_1_1077 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) (ec99905_2041_1_1338 e)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_2041_1_1228 e) ec99905_2041_1_275 ec99905_2041_1_502 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99905_2041_1_1228 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_2041_1_1129 e) (nat_lit 0) ec99905_2041_1_195 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec99905_2041_1_1228 e)) (ec99905_2041_1_1226 e ec99905_2041_1_35 (ec99905_2041_1_1129 e) (ec99905_2041_1_1093 e) (ec99905_2041_1_1227 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_2041_1_654 e) (ec99905_2041_1_1129 e) ((ec99905_2041_1_621 e).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec99905_2041_1_93 e) ec99905_2041_1_62 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 5))).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_2041_1_13 e) (ec99905_2041_1_460 e ec_h0))) (ec99905_2041_1_1804 e h))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec99905_2041_1_1228 e) (ec99905_2041_1_1129 e) (ec99905_2041_1_1082 e) ec99905_2041_1_229 ec99905_2041_1_202 (ec99905_2041_1_1225 e ec99905_2041_1_35 (ec99905_2041_1_1129 e) (ec99905_2041_1_1093 e) (ec99905_2041_1_1227 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_2041_1_1228 e) (ec99905_2041_1_1077 e) ec99905_2041_1_100 (nat_lit 10) (ec99905_2041_1_1226 e (nat_lit 1) (ec99905_2041_1_1077 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) (ec99905_2041_1_1338 e))) (ec99905_2041_1_1272 e)))

private theorem ec99905_2041_1_1807 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → Not (@LE.le Real Real.instLE (ec99905_2041_1_1129 e) (ec99905_2041_1_654 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_1129 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_1077 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10) (nat_lit 1))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (h : Not (@LE.le Real Real.instLE (ec99905_2041_1_1129 e) (ec99905_2041_1_654 e))) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec99905_2041_1_1129 e) (ec99905_2041_1_1077 e) Bool.false (nat_lit 10) (nat_lit 1) (ec99905_2041_1_1128 e) ((by decide +kernel))).1 (ec99905_2041_1_1806 e ec_h0 h)

private theorem ec99905_2041_1_1808 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → Not (@LE.le Real Real.instLE (ec99905_2041_1_1129 e) (ec99905_2041_1_654 e)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec99905_2041_1_1077 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) (ec99905_2041_1_907 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (h : Not (@LE.le Real Real.instLE (ec99905_2041_1_1129 e) (ec99905_2041_1_654 e))) ↦ ec99905_2041_1_76 (nat_lit 1) (ec99905_2041_1_1077 e) (ec99905_2041_1_907 e) (ec99905_2041_1_1806 e ec_h0 h) (ec99905_2041_1_1636 e (ec99905_2041_1_1375 e ec99905_2041_1_1339 ec99905_2041_1_1356 Bool.true Bool.true (ec99905_2041_1_1375 e ec99905_2041_1_1224 ec99905_2041_1_1293 Bool.true Bool.false (ec99905_2041_1_1375 e ec99905_2041_1_1039 ec99905_2041_1_1157 Bool.true Bool.true (ec99905_2041_1_1658 e (ec99905_2041_1_1804 e h)) (ec99905_2041_1_1724 e)) (ec99905_2041_1_1788 e)) (ec99905_2041_1_1803 e ec_h0)))

private theorem ec99905_2041_1_1809 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → Not (@LE.le Real Real.instLE (ec99905_2041_1_1129 e) (ec99905_2041_1_654 e)) → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (h : Not (@LE.le Real Real.instLE (ec99905_2041_1_1129 e) (ec99905_2041_1_654 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 17000519338330722773639600) ec99905_2041_1_636 (ec99905_2041_1_1337 e) (Nat.add ec99905_2041_1_1332 ec99905_2041_1_1379) (ec99905_2041_1_1795 e (ec99905_2041_1_1354 e ec99905_2041_1_1291 ec99905_2041_1_1288 Bool.true Bool.true (ec99905_2041_1_1776 e ec_h0 (ec99905_2041_1_1657 e ec_h0 (ec99905_2041_1_1352 e ec99905_2041_1_1047 Bool.true (nat_lit 25599) (ec99905_2041_1_1631 e (ec99905_2041_1_1805 e ec_h0 h))))) (ec99905_2041_1_1354 e ec99905_2041_1_1205 ec99905_2041_1_1204 Bool.true Bool.false (ec99905_2041_1_1354 e ec99905_2041_1_1154 ec99905_2041_1_973 Bool.false Bool.true (ec99905_2041_1_1352 e ec99905_2041_1_1149 Bool.false (nat_lit 25599) (ec99905_2041_1_1698 e (ec99905_2041_1_1807 e ec_h0 h))) (ec99905_2041_1_1741 e ec_h0)) (ec99905_2041_1_1354 e ec99905_2041_1_1140 ec99905_2041_1_1031 Bool.false Bool.false (ec99905_2041_1_1352 e ec99905_2041_1_1138 Bool.false (nat_lit 25599) (ec99905_2041_1_1737 e (ec99905_2041_1_1808 e ec_h0 h))) (ec99905_2041_1_1352 e ec99905_2041_1_1011 Bool.false (nat_lit 25599) (ec99905_2041_1_1663 e (ec99905_2041_1_76 (nat_lit 0) (ec99905_2041_1_907 e) (ec99905_2041_1_456 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec99905_2041_1_907 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revEq (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec99905_2041_1_907 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec99905_2041_1_917 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.skipGuard (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec99905_2041_1_907 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_2041_1_907 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eq (ec99905_2041_1_917 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec99905_2041_1_907 e)).1 (ec99905_2041_1_261 (ec99905_2041_1_907 e) ec99905_2041_1_352 (ec99905_2041_1_158 (ec99905_2041_1_898 e) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec99905_2041_1_881 e)).2 (ec99905_2041_1_1166 e)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 18889465931478601255774876) ec99905_2041_1_48 (ec99905_2041_1_981 e) (Nat.add ec99905_2041_1_528 ec99905_2041_1_353) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_2041_1_917 e) (nat_lit 0) (ec99905_2041_1_94 ec99905_2041_1_12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec99905_2041_1_1026 e)) (ec99905_2041_1_1025 e ec99905_2041_1_12 (ec99905_2041_1_917 e) ec99905_2041_1_325 (ec99905_2041_1_1021 e)) (nat_lit 12799) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_2041_1_1026 e) ec99905_2041_1_528 ec99905_2041_1_353 Bool.true Bool.true (ec99905_2041_1_1028 e ec99905_2041_1_171 (ec99905_2041_1_921 e) ec99905_2041_1_196 ec99905_2041_1_326 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_2041_1_1026 e) ec99905_2041_1_88 ec99905_2041_1_111 (nat_lit 4722366482869650313930919) (ec99905_2041_1_1025 e (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 18889465931478601255774876)) (ec99905_2041_1_1232 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_2041_1_1026 e) (ec99905_2041_1_917 e) ec99905_2041_1_180 (nat_lit 12800) (ec99905_2041_1_1024 e ec99905_2041_1_12 (ec99905_2041_1_917 e) ec99905_2041_1_325 (ec99905_2041_1_1021 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 188894659314786012559131160) ec99905_2041_1_213 (ec99905_2041_1_1199 e) (Nat.add ec99905_2041_1_640 ec99905_2041_1_998) ec99905_2041_1_171 (ec99905_2041_1_921 e) (Nat.mul (nat_lit 4722366482869650313930919) ec99905_2041_1_344) (Nat.mul (nat_lit 12800) ec99905_2041_1_488) (ec99905_2041_1_1230 e (nat_lit 4722366482869650313930919) (ec99905_2041_1_1384 e)) (ec99905_2041_1_1216 e (ec99905_2041_1_917 e) ec99905_2041_1_488 (nat_lit 12800) (ec99905_2041_1_1211 e ec99905_2041_1_101 (ec99905_2041_1_917 e) (ec99905_2041_1_1152 e) (ec99905_2041_1_1213 e))) (nat_lit 9) ((by decide +kernel)) (ec99905_2041_1_1214 e ec99905_2041_1_640 ec99905_2041_1_998 Bool.true Bool.true (ec99905_2041_1_1217 e ec99905_2041_1_615 Bool.true (nat_lit 12799) (ec99905_2041_1_1215 e ec99905_2041_1_535 ec99905_2041_1_149 ec99905_2041_1_440 ec99905_2041_1_370 (ec99905_2041_1_1216 e ec99905_2041_1_530 ec99905_2041_1_369 (nat_lit 10) (ec99905_2041_1_1211 e ec99905_2041_1_21 ec99905_2041_1_530 ec99905_2041_1_306 (ec99905_2041_1_1381 e))) (ec99905_2041_1_1230 e (nat_lit 7) (ec99905_2041_1_1384 e)) ec99905_2041_1_1380)) (ec99905_2041_1_1214 e ec99905_2041_1_675 ec99905_2041_1_823 Bool.true Bool.false (ec99905_2041_1_1217 e ec99905_2041_1_637 Bool.true (nat_lit 9) (ec99905_2041_1_1215 e ec99905_2041_1_142 (ec99905_2041_1_1091 e) ec99905_2041_1_410 ec99905_2041_1_489 (ec99905_2041_1_1216 e ec99905_2041_1_88 ec99905_2041_1_298 (nat_lit 4722366482869650313939879) (ec99905_2041_1_1211 e (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 188894659314786012559131160)) (ec99905_2041_1_1382 e))) (ec99905_2041_1_1218 e (ec99905_2041_1_1079 e) ec99905_2041_1_425 (nat_lit 12800) (ec99905_2041_1_1209 e ec99905_2041_1_52 (ec99905_2041_1_1079 e) ec99905_2041_1_704 (ec99905_2041_1_1333 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 94447329657393006280161280) ec99905_2041_1_225 (ec99905_2041_1_1239 e) (Nat.add ec99905_2041_1_699 ec99905_2041_1_983) ec99905_2041_1_142 (ec99905_2041_1_1091 e) (Nat.mul (nat_lit 4722366482869650313939879) ec99905_2041_1_274) (Nat.mul (nat_lit 12800) ec99905_2041_1_438) (ec99905_2041_1_1259 e (nat_lit 4722366482869650313939879) (ec99905_2041_1_1387 e)) (ec99905_2041_1_1249 e (ec99905_2041_1_1079 e) ec99905_2041_1_438 (nat_lit 12800) (ec99905_2041_1_1244 e ec99905_2041_1_75 (ec99905_2041_1_1079 e) (ec99905_2041_1_1151 e) (ec99905_2041_1_1358 e))) (nat_lit 4) ((by decide +kernel)) (ec99905_2041_1_1538 e (ec99905_2041_1_1253 e ec99905_2041_1_644 ec99905_2041_1_809 Bool.true Bool.false (ec99905_2041_1_1251 e ec99905_2041_1_614 Bool.true (nat_lit 2559) (ec99905_2041_1_1250 e ec99905_2041_1_145 (ec99905_2041_1_1135 e) ec99905_2041_1_373 ec99905_2041_1_449 (ec99905_2041_1_1249 e ec99905_2041_1_88 ec99905_2041_1_346 (nat_lit 9223372036854785769472) (ec99905_2041_1_1244 e (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 94447329657393006280161280)) (ec99905_2041_1_1385 e))) (ec99905_2041_1_1252 e (ec99905_2041_1_1133 e) ec99905_2041_1_405 (nat_lit 25) (ec99905_2041_1_1245 e ec99905_2041_1_10 (ec99905_2041_1_1133 e) ec99905_2041_1_336 (ec99905_2041_1_1383 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 36893488147419143078088) ec99905_2041_1_128 (ec99905_2041_1_1180 e) (Nat.add ec99905_2041_1_601 ec99905_2041_1_605) ec99905_2041_1_145 (ec99905_2041_1_1135 e) (Nat.mul (nat_lit 9223372036854785769472) ec99905_2041_1_214) (Nat.mul (nat_lit 25) ec99905_2041_1_337) (ec99905_2041_1_1187 e ec99905_2041_1_88 ec99905_2041_1_214 (nat_lit 9223372036854785769472) (ec99905_2041_1_1185 e (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36893488147419143078088)) (ec99905_2041_1_1378 e))) (ec99905_2041_1_1186 e (ec99905_2041_1_1133 e) ec99905_2041_1_337 (nat_lit 25) (ec99905_2041_1_1182 e ec99905_2041_1_15 (ec99905_2041_1_1133 e) ec99905_2041_1_292 (ec99905_2041_1_1305 e))) (nat_lit 0) ((by decide +kernel)) (ec99905_2041_1_1778 e ec_h0 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec99905_2041_1_1181 e) ec99905_2041_1_571 Bool.true (nat_lit 24) (ec99905_2041_1_1188 e (ec99905_2041_1_690 e) (ec99905_2041_1_1133 e) ec99905_2041_1_390 ec99905_2041_1_322 (ec99905_2041_1_1182 e ec99905_2041_1_58 (ec99905_2041_1_690 e) (ec99905_2041_1_1150 e) (ec99905_2041_1_1183 e)) (ec99905_2041_1_1185 e ec99905_2041_1_15 (ec99905_2041_1_1133 e) ec99905_2041_1_292 (ec99905_2041_1_1305 e)) (ec99905_2041_1_1805 e ec_h0 h))))))) (ec99905_2041_1_1251 e ec99905_2041_1_783 Bool.false (nat_lit 63999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec99905_2041_1_1247 e) (ec99905_2041_1_1133 e) (ec99905_2041_1_1096 e) ec99905_2041_1_407 ec99905_2041_1_668 (ec99905_2041_1_1244 e ec99905_2041_1_10 (ec99905_2041_1_1133 e) ec99905_2041_1_336 (ec99905_2041_1_1383 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec99905_2041_1_1247 e) (ec99905_2041_1_1079 e) ec99905_2041_1_42 ec99905_2041_1_424 ec99905_2041_1_491 (ec99905_2041_1_1245 e ec99905_2041_1_75 (ec99905_2041_1_1079 e) (ec99905_2041_1_1151 e) (ec99905_2041_1_1358 e)) (ec99905_2041_1_1245 e ec99905_2041_1_123 ec99905_2041_1_42 (ec99905_2041_1_1235 e) (ec99905_2041_1_1248 e))) (ec99905_2041_1_1807 e ec_h0 h)))))))) (ec99905_2041_1_1217 e ec99905_2041_1_798 Bool.false (nat_lit 127999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec99905_2041_1_1212 e) (ec99905_2041_1_1079 e) (ec99905_2041_1_1029 e) ec99905_2041_1_441 ec99905_2041_1_663 (ec99905_2041_1_1211 e ec99905_2041_1_52 (ec99905_2041_1_1079 e) ec99905_2041_1_704 (ec99905_2041_1_1333 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec99905_2041_1_1212 e) (ec99905_2041_1_917 e) ec99905_2041_1_537 ec99905_2041_1_479 ec99905_2041_1_445 (ec99905_2041_1_1209 e ec99905_2041_1_101 (ec99905_2041_1_917 e) (ec99905_2041_1_1152 e) (ec99905_2041_1_1213 e)) (ec99905_2041_1_1218 e ec99905_2041_1_530 ec99905_2041_1_411 (nat_lit 1) (ec99905_2041_1_1209 e ec99905_2041_1_21 ec99905_2041_1_530 ec99905_2041_1_306 (ec99905_2041_1_1381 e)))) (ec99905_2041_1_1808 e ec_h0 h))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec99905_2041_1_1026 e) ec99905_2041_1_193 Bool.true (nat_lit 4722366482869650313930918) (ec99905_2041_1_1028 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_2041_1_88 (nat_lit 0) ec99905_2041_1_110 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec99905_2041_1_1026 e)) (ec99905_2041_1_1024 e (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 18889465931478601255774876)) (ec99905_2041_1_1232 e)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)))))) (ec99905_2041_1_191 (ec99905_2041_1_1103 e) (Nat.add ec99905_2041_1_572 ec99905_2041_1_524) (ec99905_2041_1_907 e) (ec99905_2041_1_456 e) ec99905_2041_1_243 ec99905_2041_1_377 (ec99905_2041_1_1127 e (nat_lit 1) (ec99905_2041_1_907 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec99905_2041_1_1304 e)) (ec99905_2041_1_1123 e ec99905_2041_1_50 (ec99905_2041_1_456 e) (ec99905_2041_1_1034 e) (ec99905_2041_1_1122 e)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_2041_1_1124 e) ec99905_2041_1_572 ec99905_2041_1_524 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec99905_2041_1_1124 e) (ec99905_2041_1_506 e) (ec99905_2041_1_456 e) ec99905_2041_1_341 ec99905_2041_1_391 (ec99905_2041_1_1123 e ec99905_2041_1_18 (ec99905_2041_1_506 e) (ec99905_2041_1_922 e) (ec99905_2041_1_1271 e)) (ec99905_2041_1_1127 e ec99905_2041_1_50 (ec99905_2041_1_456 e) (ec99905_2041_1_1034 e) (ec99905_2041_1_1122 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec99905_2041_1_456 e)).2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec99905_2041_1_1124 e) (ec99905_2041_1_907 e) (ec99905_2041_1_506 e) ec99905_2041_1_234 ec99905_2041_1_305 (ec99905_2041_1_1123 e (nat_lit 1) (ec99905_2041_1_907 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec99905_2041_1_1304 e)) (ec99905_2041_1_1127 e ec99905_2041_1_18 (ec99905_2041_1_506 e) (ec99905_2041_1_922 e) (ec99905_2041_1_1271 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec99905_2041_1_898 e) (ec99905_2041_1_469 e) (@OAI.NumberTheory.Transcendence.Mobile.Layout.idle_size e ec_h0) (ec99905_2041_1_1166 e)))))))))))) ((by decide +kernel))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma setup_valid_oai : e.setup.Valid where
  pos := e.valid.b_pos
  idle := inferInstanceAs (Nonempty e.Idle)
  slack := by
    change 100 + (Fintype.card e.B : ℝ) + Fintype.card e.B ≤ (e.s:ℝ)^3
    exact (by rename_i ec_h0; exact (@Classical.byContradiction (@LE.le Real Real.instLE (ec99905_1801_1_192 e) (ec99905_1801_1_136 e)) (ec99905_1801_1_304 e ec_h0)))
  size := by
    change ((e.s:ℝ)^3)^100 ≤ log e.k
    exact (by rename_i ec_h0; exact (@Classical.byContradiction (@LE.le Real Real.instLE (ec99905_1892_1_76 e) (ec99905_1892_1_16 e)) (ec99905_1892_1_141 e ec_h0)))
  length := by
    change 10 * ((e.k:ℝ)^(Fintype.card e.B + 1) + log (Fintype.card e.Idle)) ≤
      (e.k:ℝ)^10 * e.ℓ
    exact (by rename_i ec_h0; exact (@Classical.byContradiction (@LE.le Real Real.instLE (ec99905_2041_1_1129 e) (ec99905_2041_1_654 e)) (ec99905_2041_1_1809 e ec_h0)))

/-! ## Rank losses -/

/-! ## Precision costs at the sample scale -/

/-! ## Terminal compilation -/

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

theorem solution : type_of% @OAI.NumberTheory.Transcendence.Mobile.Layout.setup_valid_oai := @OAI.NumberTheory.Transcendence.Mobile.Layout.setup_valid_oai
