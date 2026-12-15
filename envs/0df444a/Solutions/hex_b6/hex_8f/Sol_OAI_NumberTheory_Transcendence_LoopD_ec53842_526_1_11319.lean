-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.LoopD.ec53842_526_1_11319
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-15T14:44:58.458709+00:00
-- url     : https://prove2.me/submissions/6857045f-9081-4f97-b344-4e3f9a4834f8

import Lean
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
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
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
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
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Action
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Matrix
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
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.IrreducibleDef
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.ZMod
import Definitions.hex_9b.hex_0b.Def_OAIQ840LP009
import Definitions.hex_7d.hex_43.Def_OAIQ840LP014
import Theorems.hex_a4.hex_42.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_costSpecs
import Theorems.hex_43.hex_7b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_envelopeLeft
import Theorems.hex_e1.hex_3a.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_envelopeRight
import Theorems.hex_60.hex_8b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_natLe
import Theorems.hex_37.hex_67.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_realNLe
import Theorems.hex_d3.hex_0a.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_wideHead
import Theorems.hex_b1.hex_f8.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_wideTail
import Theorems.hex_70.hex_8e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_dist
import Theorems.hex_95.hex_f0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_join
import Theorems.hex_bc.hex_78.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_left
import Theorems.hex_92.hex_31.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_merge
import Theorems.hex_67.hex_d9.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_right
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
import Theorems.hex_4c.hex_a2.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_eqGe
import Theorems.hex_76.hex_22.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_eqLe
import Theorems.hex_05.hex_5e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_notLe
import Theorems.hex_0c.hex_9b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_reflex
import Theorems.hex_39.hex_b6.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_weaken
import Theorems.hex_aa.hex_6f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_K2
import Theorems.hex_94.hex_cc.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_Kpower
import Theorems.hex_98.hex_1e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_Kproduct
import Theorems.hex_fc.hex_88.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_enclose
import Theorems.hex_dd.hex_3e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_left
import Theorems.hex_72.hex_64.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_lift
import Theorems.hex_57.hex_98.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_linear
import Theorems.hex_ef.hex_57.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_nat
import Theorems.hex_c8.hex_89.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_compareEq
import Theorems.hex_1b.hex_29.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_compareLe
import Theorems.hex_2e.hex_f1.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_compareLt
import Theorems.hex_9d.hex_3b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_exp_false
import Theorems.hex_10.hex_80.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_one_rule
import Theorems.hex_21.hex_b4.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_rules
import Theorems.hex_73.hex_f9.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_two_false
import Theorems.hex_a9.hex_3b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_mul_rules
import Theorems.hex_b6.hex_21.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_nat_add
import Theorems.hex_36.hex_17.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_nat_mul
import Theorems.hex_c9.hex_a2.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_nat_pow
import Theorems.hex_29.hex_e7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_nat_rules
import Theorems.hex_f9.hex_06.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_npowLit
import Theorems.hex_7f.hex_cf.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_one_rule
import Theorems.hex_43.hex_75.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEven
import Theorems.hex_83.hex_be.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEvenRules
import Theorems.hex_8e.hex_45.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_pow_rules
import Theorems.hex_85.hex_8f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainSW
import Theorems.hex_28.hex_e7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainWS
import Theorems.hex_7c.hex_c5.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLe
import Theorems.hex_6f.hex_c7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLt
import Theorems.hex_e4.hex_c8.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_revLe
import Theorems.hex_b7.hex_cb.Thm_OAI_NumberTheory_Transcendence_Shared_GenericPoint_Internal_here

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
-- module Solutions.OAIQ840LP.Transcendence_MixedTate_LoopD_Scales
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.k_pos
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Scalar bookkeeping for LoopD

Uses the shared `scl` tactic to verify the rather generous scale choices.
-/

namespace OAI.NumberTheory.Transcendence.LoopD

open Mobile PolyAction MixedTate.Kalman Filter

private theorem ec53842_526_1_10 :
    ∀ {a₁ a₂ : Real} (f : Real → Prop), @Eq Real a₁ a₂ → @Eq Prop (f a₁) (f a₂) :=
  @congrArg Real Prop

private theorem ec53842_526_1_29 :
    ∀ {f g : Real → Real}, @Eq (Real → Real) f g → ∀ (a : Real), @Eq Real (f a) (g a) :=
  @congrFun' Real Real

private theorem ec53842_526_1_42 :
    ∀ {f g : Nat → Real}, @Eq (Nat → Real) f g → ∀ (a : Nat), @Eq Real (f a) (g a) :=
  @congrFun' Nat Real

private theorem ec53842_526_1_71 :
    ∀ {a₁ a₂ : Nat} (f : Nat → Nat), @Eq Nat a₁ a₂ → @Eq Nat (f a₁) (f a₂) :=
  @congrArg Nat Nat

private theorem ec53842_526_1_80 :
    ∀ {a₁ a₂ : Nat} (f : Nat → Real), @Eq Nat a₁ a₂ → @Eq Real (f a₁) (f a₂) :=
  @congrArg Nat Real

private theorem ec53842_526_1_91 :
    ∀ {a₁ a₂ : Real} (f : Real → Real), @Eq Real a₁ a₂ → @Eq Real (f a₁) (f a₂) :=
  @congrArg Real Real

private theorem ec53842_526_1_104 :
    ∀ {f₁ f₂ : Real → Real} {a₁ a₂ : Real}, @Eq (Real → Real) f₁ f₂ → @Eq Real a₁ a₂ → @Eq Real (f₁ a₁) (f₂ a₂) :=
  @congr Real Real

private theorem ec53842_526_1_117 :
    ∀ {f₁ f₂ : Real → Prop} {a₁ a₂ : Real}, @Eq (Real → Prop) f₁ f₂ → @Eq Real a₁ a₂ → @Eq Prop (f₁ a₁) (f₂ a₂) :=
  @congr Real Prop

private theorem ec53842_526_1_170 :
    ∀ {a₁ a₂ : Real} (f : Real → Real → Real), @Eq Real a₁ a₂ → @Eq (Real → Real) (f a₁) (f a₂) :=
  @congrArg Real (Real → Real)

private theorem ec53842_526_1_172 :
    ∀ (m n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false m x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLt Bool.false Bool.false Bool.false

private theorem ec53842_526_1_176 :
    ∀ (m n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false m x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false

private theorem ec53842_526_1_178 :
    ∀ {a₁ a₂ : Real} (f : Real → Real → Prop), @Eq Real a₁ a₂ → @Eq (Real → Prop) (f a₁) (f a₂) :=
  @congrArg Real (Real → Prop)

private theorem ec53842_526_1_184 :
    ∀ {a₁ a₂ : Real} (f : Real → Nat → Real), @Eq Real a₁ a₂ → @Eq (Nat → Real) (f a₁) (f a₂) :=
  @congrArg Real (Nat → Real)

private theorem ec53842_526_1_202 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  ec53842_526_1_176 (nat_lit 0)

private theorem ec53842_526_1_231 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  ec53842_526_1_172 (nat_lit 0)

private theorem ec53842_526_1_262 :
    ∀ {p : Nat → Prop}, @Filter.Eventually Nat p ec53842_526_1_64 → ∀ (i : Nat), p i → p i :=
  @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.here Nat ec53842_526_1_64

private theorem ec53842_526_1_273 :
    ∀ (x : @Subtype Nat ec53842_526_1_4), ec53842_526_1_4 (@Subtype.val Nat ec53842_526_1_4 x) :=
  @Subtype.prop Nat ec53842_526_1_4

private theorem ec53842_526_1_312 :
    ∀ (n : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) ec53842_526_1_234 n)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast ec53842_526_1_234) n) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow ec53842_526_1_234

private theorem ec53842_526_1_316 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) y) :=
  ec53842_526_1_202 (nat_lit 1)

private theorem ec53842_526_1_318 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) y) :=
  ec53842_526_1_231 (nat_lit 1)

private theorem ec53842_526_1_320 :
    ∀ (b : Nat), @LE.le Nat instLENat ec53842_526_1_234 b → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast ec53842_526_1_234) (@Nat.cast Real Real.instNatCast b) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe ec53842_526_1_234

private theorem ec53842_526_1_322 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 64) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 64) y) :=
  ec53842_526_1_202 (nat_lit 64)

private theorem ec53842_526_1_355 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) y) :=
  ec53842_526_1_202 (nat_lit 0)

private theorem ec53842_526_1_367 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec53842_526_1_222) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_526_1_222 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_526_1_222 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 4194308) ec53842_526_1_222 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_526_1_222 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4194308) ec53842_526_1_222

private theorem ec53842_526_1_370 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec53842_526_1_222) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_526_1_222 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_526_1_222 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_222 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4194308) ec53842_526_1_222

private theorem ec53842_526_1_375 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_526_1_186) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_186 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_186 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_186 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec53842_526_1_186

private theorem ec53842_526_1_381 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec53842_526_1_222) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_526_1_222 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_526_1_222 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_222 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4194308) ec53842_526_1_222

private theorem ec53842_526_1_412 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec53842_526_1_222), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_526_1_222 s ec53842_526_1_222 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4194308) ec53842_526_1_222

private theorem ec53842_526_1_420 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_526_1_186) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_186 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_186 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec53842_526_1_186 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_186 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec53842_526_1_186

private theorem ec53842_526_1_440 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_526_1_186), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_186 s ec53842_526_1_186 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec53842_526_1_186

private theorem ec53842_526_1_454 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_526_1_186) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_186 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_186 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_186 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec53842_526_1_186

private theorem ec53842_526_1_462 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_526_1_186) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_186 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_186 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec53842_526_1_186

private theorem ec53842_526_1_477 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec53842_526_1_222) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_526_1_222 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_526_1_222 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4194308) ec53842_526_1_222

private theorem ec53842_526_1_518 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 25) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 25) (nat_lit 2) (nat_lit 5) (@Eq.refl Bool Bool.true)

private theorem ec53842_526_1_533 :
    ∀ (c : Real), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 → @LE.le Real Real.instLE ec53842_526_1_335 c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335

private theorem ec53842_526_1_595 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) ec53842_526_1_369) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_526_1_369 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_526_1_369 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12582916) ec53842_526_1_369

private theorem ec53842_526_1_602 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) ec53842_526_1_369) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_526_1_369 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec53842_526_1_369 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_369 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12582916) ec53842_526_1_369

private theorem ec53842_526_1_624 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) ec53842_526_1_369) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_526_1_369 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec53842_526_1_369 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_369 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12582916) ec53842_526_1_369

private theorem ec53842_526_1_626 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) ec53842_526_1_433), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec53842_526_1_433 s ec53842_526_1_433 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1076) ec53842_526_1_433

private theorem ec53842_526_1_631 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_526_1_464), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_464 s ec53842_526_1_464 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec53842_526_1_464

private theorem ec53842_526_1_637 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) ec53842_526_1_369) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec53842_526_1_369 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec53842_526_1_369 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12582916) ec53842_526_1_369 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec53842_526_1_369 slots) k s → @LE.le Real Real.instLE x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 12582916) ec53842_526_1_369

private theorem ec53842_526_1_638 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) ec53842_526_1_433) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec53842_526_1_433 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec53842_526_1_433 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1076) ec53842_526_1_433

private theorem ec53842_526_1_656 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_526_1_464) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_464 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_464 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec53842_526_1_464 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_464 slots) k s → @LE.le Real Real.instLE x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 12) ec53842_526_1_464

private theorem ec53842_526_1_664 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) ec53842_526_1_433) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec53842_526_1_433 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec53842_526_1_433 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_433 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1076) ec53842_526_1_433

private theorem ec53842_526_1_676 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) ec53842_526_1_433) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec53842_526_1_433 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec53842_526_1_433 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 1076) ec53842_526_1_433 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec53842_526_1_433 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1076) ec53842_526_1_433

private theorem ec53842_526_1_685 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_526_1_464) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_464 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_464 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_464 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec53842_526_1_464

private theorem ec53842_526_1_713 :
    ∀ (b c : Real), @LE.le Real Real.instLE ec53842_526_1_537 b → @LT.lt Real Real.instLT b c → @LT.lt Real Real.instLT ec53842_526_1_537 c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWS ec53842_526_1_537

private theorem ec53842_526_1_750 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) ec53842_526_1_433) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec53842_526_1_433 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec53842_526_1_433 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_433 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1076) ec53842_526_1_433

private theorem ec53842_526_1_751 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) ec53842_526_1_369), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_526_1_369 s ec53842_526_1_369 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12582916) ec53842_526_1_369

private theorem ec53842_526_1_753 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_526_1_464) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_464 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_464 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec53842_526_1_464 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_464 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec53842_526_1_464

private theorem ec53842_526_1_754 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_526_1_464) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_464 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_464 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_464 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec53842_526_1_464

private theorem ec53842_526_1_755 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_526_1_464) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_464 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_464 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec53842_526_1_464

private theorem ec53842_526_1_765 :
    ∀ (n : Nat), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_520 → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_520 n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_520 → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_520 n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_520 n)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast n) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_520))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_520 n) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_520 → @LE.le Real Real.instLE ec53842_526_1_520 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast n) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_520 n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.pow_rules Bool.false ec53842_526_1_520

private theorem ec53842_526_1_792 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) ec53842_526_1_652), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec53842_526_1_652 s ec53842_526_1_652 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 83888720) ec53842_526_1_652

private theorem ec53842_526_1_886 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) ec53842_526_1_652) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec53842_526_1_652 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec53842_526_1_652 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 83888720) ec53842_526_1_652

private theorem ec53842_526_1_915 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) ec53842_526_1_652) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec53842_526_1_652 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec53842_526_1_652 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_652 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 83888720) ec53842_526_1_652

private theorem ec53842_526_1_935 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) ec53842_526_1_652) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec53842_526_1_652 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec53842_526_1_652 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 83888720) ec53842_526_1_652 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec53842_526_1_652 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 83888720) ec53842_526_1_652

private theorem ec53842_526_1_989 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) ec53842_526_1_652) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec53842_526_1_652 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec53842_526_1_652 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_652 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 83888720) ec53842_526_1_652

private theorem ec53842_526_1_1035 :
    And (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true)

private theorem ec53842_526_1_1048 :
    @LE.le Real Real.instLE ec53842_526_1_513 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec53842_526_1_513 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)

private theorem ec53842_526_1_1053 :
    @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  ec53842_526_1_1035.1

private theorem ec53842_526_1_1365 :
    @LE.le Real Real.instLE ec53842_526_1_1246 ec53842_526_1_1246 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.reflex ec53842_526_1_1246

private theorem ec53842_526_1_1430 :
    ∀ (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_1246 n x → @LT.lt Real Real.instLT ec53842_526_1_1246 x :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideHead Bool.false ec53842_526_1_1246

private theorem ec53842_526_1_1446 :
    ∀ (x : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) x) ec53842_526_1_1246 → And (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) x) ec53842_526_1_1246) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) ec53842_526_1_1246) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costSpecs ec53842_526_1_1246 (nat_lit 1048576)

private theorem ec53842_526_1_1468 :
    ∀ (c : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_1246 → @LT.lt Real Real.instLT ec53842_526_1_1246 c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_1246

private theorem ec53842_526_1_1490 :
    ∀ (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_1246 (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) x → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_1246 n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false x) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideTail Bool.false ec53842_526_1_1246

private theorem ec53842_526_1_1678 :
    ∀ (y : Real), @LE.le Real Real.instLE ec53842_526_1_1576 y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_1576 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_1576) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec53842_526_1_1576

private theorem ec53842_526_1_1679 :
    ∀ (c : Real), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_1576 → @LE.le Real Real.instLE ec53842_526_1_1576 c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_1576

private theorem ec53842_526_1_1706 :
    ∀ (x y a b : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 x) a → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 y) b → @Eq Real x y → @Eq Real a b :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist ec53842_526_1_1638

private theorem ec53842_526_1_1711 :
    @Eq Real ec53842_526_1_1638 (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single ec53842_526_1_1638

private theorem ec53842_526_1_1715 :
    ∀ (a b c : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 b)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 c) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR ec53842_526_1_1638

private theorem ec53842_526_1_1719 :
    ∀ (y a b c : Real), @Eq Real ec53842_526_1_1638 a → @Eq Real y b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 y) c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge ec53842_526_1_1638

private theorem ec53842_526_1_1763 :
    ∀ (c : Real), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_1638 → @LE.le Real Real.instLE ec53842_526_1_1638 c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_1638

private theorem ec53842_526_1_1781 :
    ∀ (y : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_1638 → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 y)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_1638 → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT ec53842_526_1_1638 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT ec53842_526_1_1638 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_1638 → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_1638 → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE ec53842_526_1_1638 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE ec53842_526_1_1638 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_1638 → @LE.le Real Real.instLE ec53842_526_1_1638 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 y) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_1638) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_1638) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))))))))))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false ec53842_526_1_1638

private theorem ec53842_526_1_1820 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec53842_526_1_563) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) ec53842_526_1_335)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec53842_526_1_563 ec53842_526_1_335 Bool.false (nat_lit 1) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec53842_526_1_259)

private theorem ec53842_526_1_2134 :
    ∀ (b c : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_335 b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 ec53842_526_1_335) b) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 c) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL ec53842_526_1_1638 ec53842_526_1_335

private theorem ec53842_526_1_2294 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec53842_526_1_270 ec53842_526_1_1825 ec53842_526_1_270 ec53842_526_1_1825 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 8) ec53842_526_1_270 ec53842_526_1_1825

private theorem ec53842_526_1_2350 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec53842_526_1_270 ec53842_526_1_1825 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec53842_526_1_270 ec53842_526_1_1825) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_270 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 8) ec53842_526_1_270 ec53842_526_1_1825

private theorem ec53842_526_1_2353 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec53842_526_1_270 ec53842_526_1_1825 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec53842_526_1_270 ec53842_526_1_1825) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_270 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 8) ec53842_526_1_270 ec53842_526_1_1825

private theorem ec53842_526_1_2354 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec53842_526_1_1576) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 2) ec53842_526_1_335)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec53842_526_1_1576 ec53842_526_1_335 Bool.false (nat_lit 2) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2))

private theorem ec53842_526_1_2396 :
    @LE.le Real Real.instLE ec53842_526_1_2272 ec53842_526_1_2272 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.reflex ec53842_526_1_2272

private theorem ec53842_526_1_2422 :
    ∀ (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec53842_526_1_2272 n x → @LT.lt Real Real.instLT ec53842_526_1_2272 x :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideHead Bool.true ec53842_526_1_2272

private theorem ec53842_526_1_2426 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_2306 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec53842_526_1_2306

private theorem ec53842_526_1_2430 :
    ∀ (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec53842_526_1_2272 (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) x → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec53842_526_1_2272 n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true x) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideTail Bool.true ec53842_526_1_2272

private theorem ec53842_526_1_2436 :
    ∀ (x : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) x) ec53842_526_1_2272 → And (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) x) ec53842_526_1_2272) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) ec53842_526_1_2272) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costSpecs ec53842_526_1_2272 (nat_lit 1048576)

private theorem ec53842_526_1_2441 :
    ∀ (c : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_2272 → @LT.lt Real Real.instLT ec53842_526_1_2272 c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_2272

private theorem ec53842_526_1_2799 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_526_1_222 ec53842_526_1_2319 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_526_1_222 ec53842_526_1_2319) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_222 d) :=
  ec53842_526_1_370 ec53842_526_1_2319

private theorem ec53842_526_1_2800 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_526_1_222 ec53842_526_1_2319 ec53842_526_1_222 ec53842_526_1_2319 :=
  ec53842_526_1_412 ec53842_526_1_2319

private theorem ec53842_526_1_2814 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_526_1_222 ec53842_526_1_2319 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_526_1_222 ec53842_526_1_2319) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_222 d) :=
  ec53842_526_1_381 ec53842_526_1_2319

private theorem ec53842_526_1_2912 :
    @LE.le Real Real.instLE ec53842_526_1_335 ec53842_526_1_563 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec53842_526_1_563 ec53842_526_1_335 ec53842_526_1_1820

private theorem ec53842_526_1_2918 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 317544) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 317544) ec53842_526_1_491 ec53842_526_1_2356 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 317544) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 317544) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 317544) ec53842_526_1_491 ec53842_526_1_2356) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_491 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 317544) ec53842_526_1_491 ec53842_526_1_2356

private theorem ec53842_526_1_2925 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 317544) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 317544) ec53842_526_1_491 ec53842_526_1_2356 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 317544) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 317544) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 317544) ec53842_526_1_491 ec53842_526_1_2356 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 317544) ec53842_526_1_491 ec53842_526_1_2356

private theorem ec53842_526_1_2926 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 317544) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 317544) ec53842_526_1_491 ec53842_526_1_2356 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 317544) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 317544) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 317544) ec53842_526_1_491 ec53842_526_1_2356) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_491 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 317544) ec53842_526_1_491 ec53842_526_1_2356

private theorem ec53842_526_1_2928 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 317544) ec53842_526_1_491 ec53842_526_1_2356 ec53842_526_1_491 ec53842_526_1_2356 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 317544) ec53842_526_1_491 ec53842_526_1_2356

private theorem ec53842_526_1_2997 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_2920 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_2920 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53842_526_1_2920

private theorem ec53842_526_1_3011 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_2920 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_2920 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec53842_526_1_2920

private theorem ec53842_526_1_3013 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_2920 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_2920 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec53842_526_1_2920

private theorem ec53842_526_1_3045 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_186 ec53842_526_1_2687 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_186 ec53842_526_1_2687) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_186 d) :=
  ec53842_526_1_375 ec53842_526_1_2687

private theorem ec53842_526_1_3055 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_186 ec53842_526_1_2687 ec53842_526_1_186 ec53842_526_1_2687 :=
  ec53842_526_1_440 ec53842_526_1_2687

private theorem ec53842_526_1_3056 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_186 ec53842_526_1_2687 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_186 ec53842_526_1_2687) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_186 d) :=
  ec53842_526_1_454 ec53842_526_1_2687

private theorem ec53842_526_1_3142 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec53842_526_1_306 ec53842_526_1_2741 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec53842_526_1_306 ec53842_526_1_2741) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_306 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 680) ec53842_526_1_306 ec53842_526_1_2741

private theorem ec53842_526_1_3145 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1352) ec53842_526_1_218 ec53842_526_1_2745 ec53842_526_1_218 ec53842_526_1_2745 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1352) ec53842_526_1_218 ec53842_526_1_2745

private theorem ec53842_526_1_3148 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec53842_526_1_214 ec53842_526_1_2717 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676) ec53842_526_1_214 ec53842_526_1_2717) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_214 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 676) ec53842_526_1_214 ec53842_526_1_2717

private theorem ec53842_526_1_3153 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1352) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1352) ec53842_526_1_218 ec53842_526_1_2745 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1352) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1352) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1352) ec53842_526_1_218 ec53842_526_1_2745) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_218 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1352) ec53842_526_1_218 ec53842_526_1_2745

private theorem ec53842_526_1_3154 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec53842_526_1_306 ec53842_526_1_2741 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec53842_526_1_306 ec53842_526_1_2741) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_306 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 680) ec53842_526_1_306 ec53842_526_1_2741

private theorem ec53842_526_1_3155 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec53842_526_1_306 ec53842_526_1_2741 ec53842_526_1_306 ec53842_526_1_2741 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 680) ec53842_526_1_306 ec53842_526_1_2741

private theorem ec53842_526_1_3156 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1352) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1352) ec53842_526_1_218 ec53842_526_1_2745 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1352) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1352) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1352) ec53842_526_1_218 ec53842_526_1_2745) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_218 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1352) ec53842_526_1_218 ec53842_526_1_2745

private theorem ec53842_526_1_3162 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec53842_526_1_214 ec53842_526_1_2717 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676) ec53842_526_1_214 ec53842_526_1_2717) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_214 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 676) ec53842_526_1_214 ec53842_526_1_2717

private theorem ec53842_526_1_3165 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec53842_526_1_214 ec53842_526_1_2717 ec53842_526_1_214 ec53842_526_1_2717 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 676) ec53842_526_1_214 ec53842_526_1_2717

private theorem ec53842_526_1_3190 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3141 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3141 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53842_526_1_3141

private theorem ec53842_526_1_3196 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_3141 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_3141 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec53842_526_1_3141

private theorem ec53842_526_1_3209 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3152 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3152 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec53842_526_1_3152

private theorem ec53842_526_1_3244 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3141 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3141 y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_3141 (Nat.add k l) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53842_526_1_3141

private theorem ec53842_526_1_3254 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3152 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3152 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53842_526_1_3152

private theorem ec53842_526_1_3456 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5993661440) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5993661440) ec53842_526_1_458 ec53842_526_1_3038 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5993661440) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5993661440) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5993661440) ec53842_526_1_458 ec53842_526_1_3038 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 5993661440) ec53842_526_1_458 ec53842_526_1_3038

private theorem ec53842_526_1_3467 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5993661440) ec53842_526_1_458 ec53842_526_1_3038 ec53842_526_1_458 ec53842_526_1_3038 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 5993661440) ec53842_526_1_458 ec53842_526_1_3038

private theorem ec53842_526_1_3487 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5993661440) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5993661440) ec53842_526_1_458 ec53842_526_1_3038 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5993661440) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5993661440) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5993661440) ec53842_526_1_458 ec53842_526_1_3038) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_458 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 5993661440) ec53842_526_1_458 ec53842_526_1_3038

private theorem ec53842_526_1_3488 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5993661440) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5993661440) ec53842_526_1_458 ec53842_526_1_3038 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5993661440) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5993661440) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5993661440) ec53842_526_1_458 ec53842_526_1_3038) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_458 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 5993661440) ec53842_526_1_458 ec53842_526_1_3038

private theorem ec53842_526_1_3503 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_3468 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_3468 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec53842_526_1_3468

private theorem ec53842_526_1_3507 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3468 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3468 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53842_526_1_3468

private theorem ec53842_526_1_3515 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3468 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3468 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec53842_526_1_3468

private theorem ec53842_526_1_3538 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_526_1_222 ec53842_526_1_3269 ec53842_526_1_222 ec53842_526_1_3269 :=
  ec53842_526_1_412 ec53842_526_1_3269

private theorem ec53842_526_1_3562 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_526_1_222 ec53842_526_1_3269 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_526_1_222 ec53842_526_1_3269) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_222 d) :=
  ec53842_526_1_370 ec53842_526_1_3269

private theorem ec53842_526_1_3564 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_526_1_222 ec53842_526_1_3269 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_526_1_222 ec53842_526_1_3269) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_222 d) :=
  ec53842_526_1_381 ec53842_526_1_3269

private theorem ec53842_526_1_3603 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21970000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21970000) ec53842_526_1_739 ec53842_526_1_3159 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21970000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21970000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21970000) ec53842_526_1_739 ec53842_526_1_3159 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 21970000) ec53842_526_1_739 ec53842_526_1_3159

private theorem ec53842_526_1_3616 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21970000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21970000) ec53842_526_1_739 ec53842_526_1_3159 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21970000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21970000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21970000) ec53842_526_1_739 ec53842_526_1_3159) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_739 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 21970000) ec53842_526_1_739 ec53842_526_1_3159

private theorem ec53842_526_1_3626 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21970000) ec53842_526_1_739 ec53842_526_1_3159 ec53842_526_1_739 ec53842_526_1_3159 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 21970000) ec53842_526_1_739 ec53842_526_1_3159

private theorem ec53842_526_1_3660 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21970000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21970000) ec53842_526_1_739 ec53842_526_1_3159 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21970000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21970000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21970000) ec53842_526_1_739 ec53842_526_1_3159) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_739 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 21970000) ec53842_526_1_739 ec53842_526_1_3159

private theorem ec53842_526_1_3670 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3602 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3602 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec53842_526_1_3602

private theorem ec53842_526_1_3672 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_563 :=
  ec53842_526_1_533 ec53842_526_1_563 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule ec53842_526_1_2912

private theorem ec53842_526_1_3677 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_3602 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_3602 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec53842_526_1_3602

private theorem ec53842_526_1_3679 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_3602 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_3602 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_3602 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec53842_526_1_3602

private theorem ec53842_526_1_3689 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3602 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3602 y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_3602 (Nat.add k l) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53842_526_1_3602

private theorem ec53842_526_1_3697 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3602 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3602 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53842_526_1_3602

private theorem ec53842_526_1_3703 :
    @LE.le Real Real.instLE ec53842_526_1_3673 ec53842_526_1_3673 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.reflex ec53842_526_1_3673

private theorem ec53842_526_1_3706 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec53842_526_1_444 ec53842_526_1_3360 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec53842_526_1_444 ec53842_526_1_3360) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_444 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 503944) ec53842_526_1_444 ec53842_526_1_3360

private theorem ec53842_526_1_3709 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec53842_526_1_433 ec53842_526_1_3364 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec53842_526_1_433 ec53842_526_1_3364) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_433 d) :=
  ec53842_526_1_750 ec53842_526_1_3364

private theorem ec53842_526_1_3726 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec53842_526_1_444 ec53842_526_1_3360 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec53842_526_1_444 ec53842_526_1_3360) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_444 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 503944) ec53842_526_1_444 ec53842_526_1_3360

private theorem ec53842_526_1_3728 :
    ∀ (x y : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope x y) ec53842_526_1_3673 → @LE.le Real Real.instLE x ec53842_526_1_3673 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeLeft ec53842_526_1_3673

private theorem ec53842_526_1_3746 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec53842_526_1_444 ec53842_526_1_3360 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec53842_526_1_444 ec53842_526_1_3360 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 503944) ec53842_526_1_444 ec53842_526_1_3360

private theorem ec53842_526_1_3750 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec53842_526_1_433 ec53842_526_1_3364 ec53842_526_1_433 ec53842_526_1_3364 :=
  ec53842_526_1_626 ec53842_526_1_3364

private theorem ec53842_526_1_3755 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec53842_526_1_444 ec53842_526_1_3360 ec53842_526_1_444 ec53842_526_1_3360 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 503944) ec53842_526_1_444 ec53842_526_1_3360

private theorem ec53842_526_1_3763 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec53842_526_1_433 ec53842_526_1_3364 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec53842_526_1_433 ec53842_526_1_3364 d t :=
  ec53842_526_1_638 ec53842_526_1_3364

private theorem ec53842_526_1_3769 :
    ∀ (x y : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope x y) ec53842_526_1_3673 → @LE.le Real Real.instLE y ec53842_526_1_3673 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeRight ec53842_526_1_3673

private theorem ec53842_526_1_3778 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec53842_526_1_433 ec53842_526_1_3364 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec53842_526_1_433 ec53842_526_1_3364) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_433 d) :=
  ec53842_526_1_664 ec53842_526_1_3364

private theorem ec53842_526_1_3780 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_3722 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_3722 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec53842_526_1_3722

private theorem ec53842_526_1_3784 :
    ∀ (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3673 (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) x → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3673 n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false x) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideTail Bool.false ec53842_526_1_3673

private theorem ec53842_526_1_3787 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3775 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3775 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec53842_526_1_3775

private theorem ec53842_526_1_3789 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3722 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3722 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec53842_526_1_3722

private theorem ec53842_526_1_3793 :
    ∀ (c : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_3673 → @LT.lt Real Real.instLT ec53842_526_1_3673 c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_3673

private theorem ec53842_526_1_3794 :
    ∀ (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3673 n x → @LT.lt Real Real.instLT ec53842_526_1_3673 x :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideHead Bool.false ec53842_526_1_3673

private theorem ec53842_526_1_3796 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3722 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3722 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53842_526_1_3722

private theorem ec53842_526_1_3799 :
    ∀ (x : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) x) ec53842_526_1_3673 → And (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) x) ec53842_526_1_3673) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) ec53842_526_1_3673) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costSpecs ec53842_526_1_3673 (nat_lit 1048576)

private theorem ec53842_526_1_3807 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3775 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3775 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53842_526_1_3775

private theorem ec53842_526_1_3812 :
    ∀ (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3673 (nat_lit 1) x → @LT.lt Real Real.instLT ec53842_526_1_3673 x :=
  ec53842_526_1_3794 (nat_lit 1)

private theorem ec53842_526_1_3828 :
    ∀ (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3673 (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 1) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) x → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3673 (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false x) :=
  ec53842_526_1_3784 (nat_lit 1)

private theorem ec53842_526_1_3831 :
    ∀ (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3673 (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) x → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3673 (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false x) :=
  ec53842_526_1_3784 (nat_lit 2)

private theorem ec53842_526_1_3834 :
    ∀ (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3673 (nat_lit 0) x → @LT.lt Real Real.instLT ec53842_526_1_3673 x :=
  ec53842_526_1_3794 (nat_lit 0)

private theorem ec53842_526_1_3835 :
    ∀ (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3673 (nat_lit 3) x → @LT.lt Real Real.instLT ec53842_526_1_3673 x :=
  ec53842_526_1_3794 (nat_lit 3)

private theorem ec53842_526_1_3843 :
    ∀ (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3673 (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) x → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3673 (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false x) :=
  ec53842_526_1_3784 (nat_lit 0)

private theorem ec53842_526_1_3844 :
    @LE.le Real Real.instLE ec53842_526_1_515 ec53842_526_1_1576 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec53842_526_1_1576 ec53842_526_1_515 ec53842_526_1_2354

private theorem ec53842_526_1_3864 :
    ∀ (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3673 (nat_lit 2) x → @LT.lt Real Real.instLT ec53842_526_1_3673 x :=
  ec53842_526_1_3794 (nat_lit 2)

private theorem ec53842_526_1_4020 :
    ∀ (c : Real), @LE.le Real Real.instLE ec53842_526_1_537 ec53842_526_1_3673 → @LT.lt Real Real.instLT ec53842_526_1_3673 c → @LT.lt Real Real.instLT ec53842_526_1_537 c :=
  ec53842_526_1_713 ec53842_526_1_3673

private theorem ec53842_526_1_4291 :
    ∀ (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3602 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53842_526_1_335) ec53842_526_1_803 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3602 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53842_526_1_335)) (Nat.mul n ec53842_526_1_803) :=
  ec53842_526_1_3697 ec53842_526_1_335 ec53842_526_1_803

private theorem ec53842_526_1_4432 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_526_1_222 ec53842_526_1_4236 ec53842_526_1_222 ec53842_526_1_4236 :=
  ec53842_526_1_412 ec53842_526_1_4236

private theorem ec53842_526_1_4438 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_526_1_222 ec53842_526_1_4236 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_526_1_222 ec53842_526_1_4236) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_222 d) :=
  ec53842_526_1_381 ec53842_526_1_4236

private theorem ec53842_526_1_4462 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_526_1_222 ec53842_526_1_4236 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_526_1_222 ec53842_526_1_4236) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_222 d) :=
  ec53842_526_1_370 ec53842_526_1_4236

private theorem ec53842_526_1_4586 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec53842_526_1_270 ec53842_526_1_1825 ec53842_526_1_58 ec53842_526_1_899 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 8) ec53842_526_1_270 ec53842_526_1_1825 ec53842_526_1_58 ec53842_526_1_563 ec53842_526_1_899 ec53842_526_1_2294

private theorem ec53842_526_1_4935 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_526_1_222 ec53842_526_1_2319 ec53842_526_1_130 ec53842_526_1_1009 :=
  ec53842_526_1_477 ec53842_526_1_2319 ec53842_526_1_130 ec53842_526_1_1246 ec53842_526_1_1009 ec53842_526_1_2800

private theorem ec53842_526_1_4947 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_526_1_369 ec53842_526_1_4829 ec53842_526_1_369 ec53842_526_1_4829 :=
  ec53842_526_1_751 ec53842_526_1_4829

private theorem ec53842_526_1_4958 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_526_1_369 ec53842_526_1_4829 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_526_1_369 ec53842_526_1_4829 d t :=
  ec53842_526_1_595 ec53842_526_1_4829

private theorem ec53842_526_1_4967 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_526_1_369 ec53842_526_1_4829 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec53842_526_1_369 ec53842_526_1_4829) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_369 d) :=
  ec53842_526_1_624 ec53842_526_1_4829

private theorem ec53842_526_1_4972 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_526_1_369 ec53842_526_1_4829 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec53842_526_1_369 ec53842_526_1_4829) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_369 d) :=
  ec53842_526_1_602 ec53842_526_1_4829

private theorem ec53842_526_1_4980 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_4952 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_4952 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53842_526_1_4952

private theorem ec53842_526_1_4985 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_4952 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_4952 y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_4952 (Nat.add k l) Bool.false :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec53842_526_1_4952

private theorem ec53842_526_1_5011 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 317544) ec53842_526_1_491 ec53842_526_1_2356 ec53842_526_1_223 ec53842_526_1_1597 :=
  ec53842_526_1_2925 ec53842_526_1_223 ec53842_526_1_179 ec53842_526_1_1597 ec53842_526_1_2928

private theorem ec53842_526_1_5108 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_186 ec53842_526_1_2687 ec53842_526_1_94 ec53842_526_1_926 :=
  ec53842_526_1_462 ec53842_526_1_2687 ec53842_526_1_94 ec53842_526_1_1576 ec53842_526_1_926 ec53842_526_1_3055

private theorem ec53842_526_1_5185 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec53842_526_1_306 ec53842_526_1_2741 ec53842_526_1_1 ec53842_526_1_908 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 680) ec53842_526_1_306 ec53842_526_1_2741 ec53842_526_1_1 ec53842_526_1_1638 ec53842_526_1_908 ec53842_526_1_3155

private theorem ec53842_526_1_5191 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1352) ec53842_526_1_218 ec53842_526_1_2745 ec53842_526_1_15 ec53842_526_1_969 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1352) ec53842_526_1_218 ec53842_526_1_2745 ec53842_526_1_15 ec53842_526_1_1638 ec53842_526_1_969 ec53842_526_1_3145

private theorem ec53842_526_1_5193 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec53842_526_1_214 ec53842_526_1_2717 ec53842_526_1_149 ec53842_526_1_898 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 676) ec53842_526_1_214 ec53842_526_1_2717 ec53842_526_1_149 ec53842_526_1_1638 ec53842_526_1_898 ec53842_526_1_3165

private theorem ec53842_526_1_5354 :
    ∀ (i : Nat), ec53842_526_1_4005 i → ec53842_526_1_4005 i :=
  @ec53842_526_1_262 ec53842_526_1_4005 ec53842_526_1_4189

private theorem ec53842_526_1_5374 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5993661440) ec53842_526_1_458 ec53842_526_1_3038 ec53842_526_1_289 ec53842_526_1_1599 :=
  ec53842_526_1_3456 ec53842_526_1_289 ec53842_526_1_1246 ec53842_526_1_1599 ec53842_526_1_3467

private theorem ec53842_526_1_5375 :
    @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec53842_526_1_1576) ec53842_526_1_2272 :=
  (ec53842_526_1_2436 ec53842_526_1_1576 (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeRight ec53842_526_1_2272 ec53842_526_1_539 ec53842_526_1_1675 ec53842_526_1_2396)).1

private theorem ec53842_526_1_5432 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_526_1_222 ec53842_526_1_3269 ec53842_526_1_130 ec53842_526_1_1009 :=
  ec53842_526_1_477 ec53842_526_1_3269 ec53842_526_1_130 ec53842_526_1_2272 ec53842_526_1_1009 ec53842_526_1_3538

private theorem ec53842_526_1_5454 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21970000) ec53842_526_1_739 ec53842_526_1_3159 ec53842_526_1_472 ec53842_526_1_2419 :=
  ec53842_526_1_3603 ec53842_526_1_472 ec53842_526_1_173 ec53842_526_1_2419 ec53842_526_1_3626

private theorem ec53842_526_1_5520 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec53842_526_1_444 ec53842_526_1_3360 ec53842_526_1_221 ec53842_526_1_2757 :=
  ec53842_526_1_3746 ec53842_526_1_221 ec53842_526_1_179 ec53842_526_1_2757 ec53842_526_1_3755

private theorem ec53842_526_1_5524 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec53842_526_1_433 ec53842_526_1_3364 ec53842_526_1_216 ec53842_526_1_1602 :=
  ec53842_526_1_3763 ec53842_526_1_216 ec53842_526_1_1638 ec53842_526_1_1602 ec53842_526_1_3750

private theorem ec53842_526_1_5583 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 317544) ec53842_526_1_491 ec53842_526_1_2356 ec53842_526_1_11 ec53842_526_1_812 :=
  ec53842_526_1_2925 ec53842_526_1_11 ec53842_526_1_173 ec53842_526_1_812 ec53842_526_1_5011

private theorem ec53842_526_1_5588 :
    @LE.le Real Real.instLE ec53842_526_1_3282 ec53842_526_1_3673 :=
  ec53842_526_1_3769 ec53842_526_1_539 ec53842_526_1_3282 ec53842_526_1_3703

private theorem ec53842_526_1_5631 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1352) ec53842_526_1_218 ec53842_526_1_2745) ec53842_526_1_335 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_218 (nat_lit 1)) :=
  ec53842_526_1_3156 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1352)) ec53842_526_1_5191

private theorem ec53842_526_1_5786 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5993661440) ec53842_526_1_458 ec53842_526_1_3038 ec53842_526_1_166 ec53842_526_1_902 :=
  ec53842_526_1_3456 ec53842_526_1_166 ec53842_526_1_171 ec53842_526_1_902 ec53842_526_1_5374

private theorem ec53842_526_1_5854 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_526_1_222 ec53842_526_1_4236 ec53842_526_1_130 ec53842_526_1_1009 :=
  ec53842_526_1_477 ec53842_526_1_4236 ec53842_526_1_130 ec53842_526_1_3673 ec53842_526_1_1009 ec53842_526_1_4432

private theorem ec53842_526_1_5881 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec53842_526_1_433 ec53842_526_1_3364 ec53842_526_1_109 ec53842_526_1_928 :=
  ec53842_526_1_3763 ec53842_526_1_109 ec53842_526_1_180 ec53842_526_1_928 ec53842_526_1_5524

private theorem ec53842_526_1_5885 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21970000) ec53842_526_1_739 ec53842_526_1_3159 ec53842_526_1_266 ec53842_526_1_1610 :=
  ec53842_526_1_3603 ec53842_526_1_266 ec53842_526_1_180 ec53842_526_1_1610 ec53842_526_1_5454

private theorem ec53842_526_1_5929 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec53842_526_1_444 ec53842_526_1_3360 ec53842_526_1_141 ec53842_526_1_887 :=
  ec53842_526_1_3746 ec53842_526_1_141 ec53842_526_1_1638 ec53842_526_1_887 ec53842_526_1_5520

private theorem ec53842_526_1_6048 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21970000) ec53842_526_1_739 ec53842_526_1_3159 ec53842_526_1_168 ec53842_526_1_903 :=
  ec53842_526_1_3603 ec53842_526_1_168 ec53842_526_1_171 ec53842_526_1_903 ec53842_526_1_5885

private theorem ec53842_526_1_6052 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_526_1_369 ec53842_526_1_4829 ec53842_526_1_213 ec53842_526_1_2678 :=
  ec53842_526_1_4958 ec53842_526_1_213 ec53842_526_1_3673 ec53842_526_1_2678 ec53842_526_1_4947

private theorem ec53842_526_1_6101 :
    @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec53842_526_1_1576) ec53842_526_1_3673 :=
  (ec53842_526_1_3799 ec53842_526_1_1576 (ec53842_526_1_3728 ec53842_526_1_1675 ec53842_526_1_1989 ec53842_526_1_5588)).1

private theorem ec53842_526_1_6110 :
    @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec53842_526_1_1804) ec53842_526_1_3673 :=
  (ec53842_526_1_3799 ec53842_526_1_1804 (ec53842_526_1_3769 ec53842_526_1_1675 ec53842_526_1_1989 ec53842_526_1_5588)).1

private theorem ec53842_526_1_6130 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21970000) ec53842_526_1_739 ec53842_526_1_3159) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53842_526_1_335) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_739 (nat_lit 1)) :=
  ec53842_526_1_3660 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 21970000)) ec53842_526_1_6048

private theorem ec53842_526_1_6187 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_526_1_369 ec53842_526_1_4829 ec53842_526_1_52 ec53842_526_1_844 :=
  ec53842_526_1_4958 ec53842_526_1_52 ec53842_526_1_1576 ec53842_526_1_844 ec53842_526_1_6052

private theorem ec53842_526_1_6295 :
    @LE.le Real Real.instLE ec53842_526_1_669 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 8) ec53842_526_1_270 ec53842_526_1_1825 (Nat.add ec53842_526_1_1463 ec53842_526_1_682) ec53842_526_1_669 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_357 ec53842_526_1_58) (nat_lit 0) (ec53842_526_1_2350 ec53842_526_1_58 ec53842_526_1_563 ec53842_526_1_899 ec53842_526_1_2294) ec53842_526_1_2426 (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec53842_526_1_2306 ec53842_526_1_1463 ec53842_526_1_682 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec53842_526_1_2306 ec53842_526_1_335 ec53842_526_1_563 ec53842_526_1_408 ec53842_526_1_649 (ec53842_526_1_2350 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)) ec53842_526_1_4586) (ec53842_526_1_2353 ec53842_526_1_58 ec53842_526_1_563 ec53842_526_1_899 ec53842_526_1_2294) ec53842_526_1_2912) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53842_526_1_2306 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 (nat_lit 0) ec53842_526_1_490 ec53842_526_1_2426 (ec53842_526_1_2353 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)) ec53842_526_1_4586) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

private theorem ec53842_526_1_6331 :
    @LT.lt Real Real.instLT ec53842_526_1_1786 ec53842_526_1_505 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 680) ec53842_526_1_306 ec53842_526_1_2741 (Nat.add ec53842_526_1_925 ec53842_526_1_728) ec53842_526_1_1786 ec53842_526_1_505 (Nat.mul (nat_lit 10) ec53842_526_1_670) (Nat.mul (nat_lit 7) ec53842_526_1_482) (ec53842_526_1_3209 ec53842_526_1_1638 ec53842_526_1_670 (nat_lit 10) (ec53842_526_1_3142 ec53842_526_1_1 ec53842_526_1_1638 ec53842_526_1_908 ec53842_526_1_3155)) (ec53842_526_1_3254 ec53842_526_1_335 ec53842_526_1_482 (nat_lit 7) (ec53842_526_1_3154 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec53842_526_1_5185)) (nat_lit 9) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53842_526_1_3152 ec53842_526_1_1818 ec53842_526_1_569 ec53842_526_1_925 ec53842_526_1_728 (ec53842_526_1_3254 ec53842_526_1_1638 ec53842_526_1_651 (nat_lit 100) (ec53842_526_1_3154 ec53842_526_1_1 ec53842_526_1_1638 ec53842_526_1_908 ec53842_526_1_3155)) (ec53842_526_1_3209 ec53842_526_1_335 ec53842_526_1_385 (nat_lit 70) (ec53842_526_1_3142 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec53842_526_1_5185)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2)

private theorem ec53842_526_1_6333 :
    @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_1246 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_1246 (ec53842_526_1_367 ec53842_526_1_2319 ec53842_526_1_2437 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_1246 (nat_lit 0) ec53842_526_1_604 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec53842_526_1_2818) (ec53842_526_1_2814 ec53842_526_1_130 ec53842_526_1_1246 ec53842_526_1_1009 ec53842_526_1_2800) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec53842_526_1_2818 ec53842_526_1_1032 ec53842_526_1_1550 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec53842_526_1_2818 ec53842_526_1_589 Bool.true (nat_lit 1048575) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53842_526_1_2818 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 (nat_lit 0) ec53842_526_1_438 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec53842_526_1_2818) (ec53842_526_1_2799 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) ec53842_526_1_4935) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec53842_526_1_2818 ec53842_526_1_512 ec53842_526_1_1246 ec53842_526_1_598 ec53842_526_1_592 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53842_526_1_2818 ec53842_526_1_335 ec53842_526_1_492 (nat_lit 1048576) (ec53842_526_1_2814 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) ec53842_526_1_4935)) (ec53842_526_1_2799 ec53842_526_1_130 ec53842_526_1_1246 ec53842_526_1_1009 ec53842_526_1_2800) (ec53842_526_1_1446 ec53842_526_1_335 (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeLeft ec53842_526_1_1246 ec53842_526_1_539 ec53842_526_1_321 ec53842_526_1_1365)).1)))

private theorem ec53842_526_1_6338 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_1576 :=
  ec53842_526_1_420 ec53842_526_1_2687 (Nat.add ec53842_526_1_1044 ec53842_526_1_1525) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_1576 (nat_lit 0) ec53842_526_1_730 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec53842_526_1_3044) (ec53842_526_1_3045 ec53842_526_1_94 ec53842_526_1_1576 ec53842_526_1_926 ec53842_526_1_3055) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec53842_526_1_3044 ec53842_526_1_1044 ec53842_526_1_1525 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec53842_526_1_3044 ec53842_526_1_653 Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53842_526_1_3044 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 (nat_lit 0) ec53842_526_1_457 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec53842_526_1_3044) (ec53842_526_1_3056 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) ec53842_526_1_5108) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec53842_526_1_3044 ec53842_526_1_515 ec53842_526_1_1576 ec53842_526_1_661 ec53842_526_1_752 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53842_526_1_3044 ec53842_526_1_335 ec53842_526_1_418 (nat_lit 2) (ec53842_526_1_3045 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) ec53842_526_1_5108)) (ec53842_526_1_3056 ec53842_526_1_94 ec53842_526_1_1576 ec53842_526_1_926 ec53842_526_1_3055) ec53842_526_1_2354))

private theorem ec53842_526_1_6342 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_1638 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 676) ec53842_526_1_214 ec53842_526_1_2717 (Nat.add ec53842_526_1_1028 ec53842_526_1_1618) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_1638 (nat_lit 0) (ec53842_526_1_362 ec53842_526_1_149) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec53842_526_1_3150) (ec53842_526_1_3148 ec53842_526_1_149 ec53842_526_1_1638 ec53842_526_1_898 ec53842_526_1_3165) (nat_lit 99) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec53842_526_1_3150 ec53842_526_1_1028 ec53842_526_1_1618 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec53842_526_1_3150 ec53842_526_1_693 Bool.false (nat_lit 68) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec53842_526_1_3150 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 (nat_lit 0) ec53842_526_1_368 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec53842_526_1_3150) (ec53842_526_1_3162 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676)) ec53842_526_1_5193) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53842_526_1_3150 ec53842_526_1_561 ec53842_526_1_1818 ec53842_526_1_743 ec53842_526_1_843 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53842_526_1_3150 ec53842_526_1_335 ec53842_526_1_417 (nat_lit 69) (ec53842_526_1_3148 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676)) ec53842_526_1_5193)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec53842_526_1_3150 ec53842_526_1_1638 ec53842_526_1_748 (nat_lit 100) (ec53842_526_1_3162 ec53842_526_1_149 ec53842_526_1_1638 ec53842_526_1_898 ec53842_526_1_3165)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1))

private theorem ec53842_526_1_6344 :
    @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_1638 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_1638 ec53842_526_1_6342

private theorem ec53842_526_1_6359 :
    @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_2272 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_2272 (ec53842_526_1_367 ec53842_526_1_3269 ec53842_526_1_2437 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_2272 (nat_lit 0) ec53842_526_1_604 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec53842_526_1_3583) (ec53842_526_1_3564 ec53842_526_1_130 ec53842_526_1_2272 ec53842_526_1_1009 ec53842_526_1_3538) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec53842_526_1_3583 ec53842_526_1_1032 ec53842_526_1_1550 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec53842_526_1_3583 ec53842_526_1_589 Bool.true (nat_lit 1048575) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53842_526_1_3583 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 (nat_lit 0) ec53842_526_1_438 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec53842_526_1_3583) (ec53842_526_1_3562 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) ec53842_526_1_5432) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec53842_526_1_3583 ec53842_526_1_512 ec53842_526_1_2272 ec53842_526_1_598 ec53842_526_1_592 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53842_526_1_3583 ec53842_526_1_335 ec53842_526_1_492 (nat_lit 1048576) (ec53842_526_1_3564 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) ec53842_526_1_5432)) (ec53842_526_1_3562 ec53842_526_1_130 ec53842_526_1_2272 ec53842_526_1_1009 ec53842_526_1_3538) (ec53842_526_1_2436 ec53842_526_1_335 (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeLeft ec53842_526_1_2272 ec53842_526_1_539 ec53842_526_1_1675 ec53842_526_1_2396)).1)))

private theorem ec53842_526_1_6360 :
    @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) ec53842_526_1_335) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) ec53842_526_1_1638) :=
  ec53842_526_1_318 ec53842_526_1_335 ec53842_526_1_1638 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1352) ec53842_526_1_218 ec53842_526_1_2745 (Nat.add ec53842_526_1_1861 ec53842_526_1_1039) ec53842_526_1_335 ec53842_526_1_1778 ec53842_526_1_466 (Nat.mul (nat_lit 2) ec53842_526_1_708) ec53842_526_1_5631 (ec53842_526_1_3190 ec53842_526_1_1638 ec53842_526_1_708 (nat_lit 2) (ec53842_526_1_3153 ec53842_526_1_15 ec53842_526_1_1638 ec53842_526_1_969 ec53842_526_1_3145)) (nat_lit 99) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec53842_526_1_3141 ec53842_526_1_1861 ec53842_526_1_1039 Bool.true Bool.true (ec53842_526_1_3196 ec53842_526_1_1648 Bool.true (nat_lit 1) (ec53842_526_1_3244 ec53842_526_1_561 ec53842_526_1_1818 ec53842_526_1_629 ec53842_526_1_1003 (ec53842_526_1_3190 ec53842_526_1_335 ec53842_526_1_437 (nat_lit 69) (ec53842_526_1_3153 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1352)) ec53842_526_1_5191)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec53842_526_1_3141 ec53842_526_1_1638 ec53842_526_1_600 (nat_lit 100) (ec53842_526_1_3156 ec53842_526_1_15 ec53842_526_1_1638 ec53842_526_1_969 ec53842_526_1_3145)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1)) (ec53842_526_1_3196 ec53842_526_1_674 Bool.true (nat_lit 37) (ec53842_526_1_3244 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 (nat_lit 0) ec53842_526_1_466 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec53842_526_1_3141) ec53842_526_1_5631 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))))

private theorem ec53842_526_1_6377 :
    @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_3673 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_3673 (ec53842_526_1_367 ec53842_526_1_4236 ec53842_526_1_2437 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_3673 (nat_lit 0) ec53842_526_1_604 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec53842_526_1_4428) (ec53842_526_1_4438 ec53842_526_1_130 ec53842_526_1_3673 ec53842_526_1_1009 ec53842_526_1_4432) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec53842_526_1_4428 ec53842_526_1_1032 ec53842_526_1_1550 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec53842_526_1_4428 ec53842_526_1_589 Bool.true (nat_lit 1048575) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53842_526_1_4428 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 (nat_lit 0) ec53842_526_1_438 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec53842_526_1_4428) (ec53842_526_1_4462 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) ec53842_526_1_5854) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec53842_526_1_4428 ec53842_526_1_512 ec53842_526_1_3673 ec53842_526_1_598 ec53842_526_1_592 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53842_526_1_4428 ec53842_526_1_335 ec53842_526_1_492 (nat_lit 1048576) (ec53842_526_1_4438 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) ec53842_526_1_5854)) (ec53842_526_1_4462 ec53842_526_1_130 ec53842_526_1_3673 ec53842_526_1_1009 ec53842_526_1_4432) (ec53842_526_1_3799 ec53842_526_1_335 (ec53842_526_1_3728 ec53842_526_1_539 ec53842_526_1_3282 ec53842_526_1_3703)).1)))

private theorem ec53842_526_1_6378 :
    @LT.lt Real Real.instLT ec53842_526_1_561 ec53842_526_1_361 :=
  ec53842_526_1_676 ec53842_526_1_3364 (Nat.add ec53842_526_1_2096 ec53842_526_1_2149) ec53842_526_1_561 ec53842_526_1_361 ec53842_526_1_942 (Nat.mul (nat_lit 100) ec53842_526_1_821) (ec53842_526_1_3787 ec53842_526_1_335 ec53842_526_1_616 (nat_lit 69) (ec53842_526_1_3709 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec53842_526_1_5881)) (ec53842_526_1_3807 ec53842_526_1_180 ec53842_526_1_821 (nat_lit 100) (ec53842_526_1_3778 ec53842_526_1_109 ec53842_526_1_180 ec53842_526_1_928 ec53842_526_1_5524)) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec53842_526_1_3775 ec53842_526_1_2096 ec53842_526_1_2149 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53842_526_1_3775 ec53842_526_1_561 ec53842_526_1_1818 ec53842_526_1_959 ec53842_526_1_1247 (ec53842_526_1_3807 ec53842_526_1_335 ec53842_526_1_734 (nat_lit 69) (ec53842_526_1_3778 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec53842_526_1_5881)) (ec53842_526_1_3787 ec53842_526_1_1638 ec53842_526_1_1058 (nat_lit 100) (ec53842_526_1_3709 ec53842_526_1_216 ec53842_526_1_1638 ec53842_526_1_1602 ec53842_526_1_3750)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec53842_526_1_3775 ec53842_526_1_1883 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec53842_526_1_3775 ec53842_526_1_1638 ec53842_526_1_180 ec53842_526_1_1162 ec53842_526_1_991 (ec53842_526_1_3778 ec53842_526_1_216 ec53842_526_1_1638 ec53842_526_1_1602 ec53842_526_1_3750) (ec53842_526_1_3709 ec53842_526_1_109 ec53842_526_1_180 ec53842_526_1_928 ec53842_526_1_5524) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false))))

private theorem ec53842_526_1_6381 :
    @LT.lt Real Real.instLT ec53842_526_1_542 ec53842_526_1_344 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 503944) ec53842_526_1_444 ec53842_526_1_3360 (Nat.add ec53842_526_1_2140 ec53842_526_1_2429) ec53842_526_1_542 ec53842_526_1_344 (Nat.mul (nat_lit 20493) ec53842_526_1_719) (Nat.mul (nat_lit 12800) ec53842_526_1_1212) (ec53842_526_1_3789 ec53842_526_1_335 ec53842_526_1_719 (nat_lit 20493) (ec53842_526_1_3726 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec53842_526_1_5929)) (ec53842_526_1_3796 ec53842_526_1_179 ec53842_526_1_1212 (nat_lit 12800) (ec53842_526_1_3706 ec53842_526_1_221 ec53842_526_1_179 ec53842_526_1_2757 ec53842_526_1_3755)) (nat_lit 1) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec53842_526_1_3722 ec53842_526_1_2140 ec53842_526_1_2429 Bool.true Bool.false (ec53842_526_1_3780 ec53842_526_1_1891 Bool.true (nat_lit 593) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53842_526_1_3722 ec53842_526_1_561 ec53842_526_1_1818 ec53842_526_1_929 ec53842_526_1_1123 (ec53842_526_1_3796 ec53842_526_1_335 ec53842_526_1_582 (nat_lit 69) (ec53842_526_1_3706 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec53842_526_1_5929)) (ec53842_526_1_3789 ec53842_526_1_1638 ec53842_526_1_828 (nat_lit 100) (ec53842_526_1_3726 ec53842_526_1_141 ec53842_526_1_1638 ec53842_526_1_887 ec53842_526_1_5520)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1)) (ec53842_526_1_3780 ec53842_526_1_2254 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec53842_526_1_3722 ec53842_526_1_1808 ec53842_526_1_333 ec53842_526_1_1100 ec53842_526_1_1271 (ec53842_526_1_3796 ec53842_526_1_1638 ec53842_526_1_943 (nat_lit 594) (ec53842_526_1_3706 ec53842_526_1_141 ec53842_526_1_1638 ec53842_526_1_887 ec53842_526_1_5520)) (ec53842_526_1_3789 ec53842_526_1_179 ec53842_526_1_1064 (nat_lit 256) (ec53842_526_1_3726 ec53842_526_1_221 ec53842_526_1_179 ec53842_526_1_2757 ec53842_526_1_3755)) ec53842_526_1_1053)))

private theorem ec53842_526_1_6388 :
    @LE.le Real Real.instLE ec53842_526_1_537 ec53842_526_1_3673 :=
  ec53842_526_1_637 ec53842_526_1_4829 ec53842_526_1_3594 ec53842_526_1_537 ec53842_526_1_3673 ec53842_526_1_864 ec53842_526_1_1120 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec53842_526_1_4952 ec53842_526_1_335 ec53842_526_1_709 (nat_lit 2097152) (ec53842_526_1_4972 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12582916)) ec53842_526_1_6187)) (ec53842_526_1_4967 ec53842_526_1_213 ec53842_526_1_3673 ec53842_526_1_2678 ec53842_526_1_4947) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec53842_526_1_4952 ec53842_526_1_1997 ec53842_526_1_2115 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec53842_526_1_4952 ec53842_526_1_1757 Bool.false (nat_lit 1048575) (ec53842_526_1_4985 ec53842_526_1_515 ec53842_526_1_1576 ec53842_526_1_936 ec53842_526_1_1025 (ec53842_526_1_4980 ec53842_526_1_335 ec53842_526_1_603 (nat_lit 2) (ec53842_526_1_4967 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12582916)) ec53842_526_1_6187)) (ec53842_526_1_4972 ec53842_526_1_52 ec53842_526_1_1576 ec53842_526_1_844 ec53842_526_1_6052) ec53842_526_1_3844)) (ec53842_526_1_4985 ec53842_526_1_1644 ec53842_526_1_3673 ec53842_526_1_1149 ec53842_526_1_1093 (ec53842_526_1_4980 ec53842_526_1_1576 ec53842_526_1_818 (nat_lit 1048576) (ec53842_526_1_4967 ec53842_526_1_52 ec53842_526_1_1576 ec53842_526_1_844 ec53842_526_1_6052)) (ec53842_526_1_4972 ec53842_526_1_213 ec53842_526_1_3673 ec53842_526_1_2678 ec53842_526_1_4947) ec53842_526_1_6101))

private theorem ec53842_526_1_6389 :
    @LT.lt Real Real.instLT ec53842_526_1_542 ec53842_526_1_360 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 317544) ec53842_526_1_491 ec53842_526_1_2356 (Nat.add ec53842_526_1_2275 ec53842_526_1_2273) ec53842_526_1_542 ec53842_526_1_360 (Nat.mul (nat_lit 20493) ec53842_526_1_731) (Nat.mul (nat_lit 6400) ec53842_526_1_875) (ec53842_526_1_3013 ec53842_526_1_335 ec53842_526_1_731 (nat_lit 20493) (ec53842_526_1_2926 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 317544)) ec53842_526_1_5583)) (ec53842_526_1_2997 ec53842_526_1_173 ec53842_526_1_875 (nat_lit 6400) (ec53842_526_1_2918 ec53842_526_1_11 ec53842_526_1_173 ec53842_526_1_812 ec53842_526_1_5011)) (nat_lit 1) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec53842_526_1_2920 ec53842_526_1_2275 ec53842_526_1_2273 Bool.true Bool.false (ec53842_526_1_3011 ec53842_526_1_2052 Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53842_526_1_2920 ec53842_526_1_542 ec53842_526_1_344 ec53842_526_1_980 ec53842_526_1_1254 (ec53842_526_1_2997 ec53842_526_1_335 ec53842_526_1_749 (nat_lit 20493) (ec53842_526_1_2918 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 317544)) ec53842_526_1_5583)) (ec53842_526_1_3013 ec53842_526_1_179 ec53842_526_1_1135 (nat_lit 12800) (ec53842_526_1_2926 ec53842_526_1_223 ec53842_526_1_179 ec53842_526_1_1597 ec53842_526_1_2928)) ec53842_526_1_6381)) (ec53842_526_1_3011 ec53842_526_1_2074 Bool.false (nat_lit 12799) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec53842_526_1_2920 ec53842_526_1_345 ec53842_526_1_173 ec53842_526_1_1263 ec53842_526_1_860 (ec53842_526_1_2997 ec53842_526_1_179 ec53842_526_1_1168 (nat_lit 2) (ec53842_526_1_2918 ec53842_526_1_223 ec53842_526_1_179 ec53842_526_1_1597 ec53842_526_1_2928)) (ec53842_526_1_2926 ec53842_526_1_11 ec53842_526_1_173 ec53842_526_1_812 ec53842_526_1_5011) ec53842_526_1_518)))

private theorem ec53842_526_1_6392 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_3602 (Nat.add ec53842_526_1_2561 ec53842_526_1_4710) (Bool.or Bool.true Bool.true) :=
  ec53842_526_1_3679 ec53842_526_1_2561 ec53842_526_1_4710 Bool.true Bool.true (ec53842_526_1_3677 ec53842_526_1_2412 Bool.true (nat_lit 12799) (ec53842_526_1_3689 ec53842_526_1_561 ec53842_526_1_361 ec53842_526_1_1213 ec53842_526_1_1395 (ec53842_526_1_4291 (nat_lit 69) ec53842_526_1_6130) (ec53842_526_1_3670 ec53842_526_1_180 ec53842_526_1_1275 (nat_lit 100) (ec53842_526_1_3616 ec53842_526_1_266 ec53842_526_1_180 ec53842_526_1_1610 ec53842_526_1_5454)) ec53842_526_1_6378)) (ec53842_526_1_3679 ec53842_526_1_2694 ec53842_526_1_3530 Bool.true Bool.false (ec53842_526_1_3677 ec53842_526_1_2456 Bool.true (nat_lit 99) (ec53842_526_1_3689 ec53842_526_1_542 ec53842_526_1_360 ec53842_526_1_1153 ec53842_526_1_1533 (ec53842_526_1_4291 (nat_lit 20493) ec53842_526_1_6130) (ec53842_526_1_3670 ec53842_526_1_173 ec53842_526_1_1482 (nat_lit 6400) (ec53842_526_1_3616 ec53842_526_1_472 ec53842_526_1_173 ec53842_526_1_2419 ec53842_526_1_3626)) ec53842_526_1_6389)) (ec53842_526_1_3677 ec53842_526_1_3391 Bool.false (nat_lit 639999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec53842_526_1_3602 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec53842_526_1_366 ec53842_526_1_173) ec53842_526_1_171 ec53842_526_1_2647 ec53842_526_1_1083 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM ec53842_526_1_3602 ec53842_526_1_366 ec53842_526_1_173 ec53842_526_1_1456 ec53842_526_1_1426 (ec53842_526_1_3697 ec53842_526_1_180 ec53842_526_1_1334 (nat_lit 2) (ec53842_526_1_3660 ec53842_526_1_266 ec53842_526_1_180 ec53842_526_1_1610 ec53842_526_1_5454)) (ec53842_526_1_3660 ec53842_526_1_472 ec53842_526_1_173 ec53842_526_1_2419 ec53842_526_1_3626)) (ec53842_526_1_3616 ec53842_526_1_168 ec53842_526_1_171 ec53842_526_1_903 ec53842_526_1_5885) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 100) (nat_lit 2) (nat_lit 2) (nat_lit 25) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true)))))

private theorem ec53842_526_1_6398 :
    @LT.lt Real Real.instLT ec53842_526_1_564 ec53842_526_1_336 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 21970000) ec53842_526_1_739 ec53842_526_1_3159 (Nat.add ec53842_526_1_2561 ec53842_526_1_4710) ec53842_526_1_564 ec53842_526_1_336 (Nat.mul (nat_lit 1173) ec53842_526_1_906) (Nat.mul (nat_lit 256) ec53842_526_1_1068) (ec53842_526_1_3670 ec53842_526_1_335 ec53842_526_1_906 (nat_lit 1173) (ec53842_526_1_3616 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 21970000)) ec53842_526_1_6048)) (ec53842_526_1_3697 ec53842_526_1_171 ec53842_526_1_1068 (nat_lit 256) (ec53842_526_1_3660 ec53842_526_1_168 ec53842_526_1_171 ec53842_526_1_903 ec53842_526_1_5885)) (nat_lit 2499) (@Eq.refl Bool Bool.true) ec53842_526_1_6392

private theorem ec53842_526_1_6404 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_3468 (Nat.add ec53842_526_1_811 ec53842_526_1_1070) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53842_526_1_3468 ec53842_526_1_564 ec53842_526_1_336 ec53842_526_1_811 ec53842_526_1_1070 (ec53842_526_1_3507 ec53842_526_1_335 ec53842_526_1_644 (nat_lit 1173) (ec53842_526_1_3488 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5993661440)) ec53842_526_1_5786)) (ec53842_526_1_3515 ec53842_526_1_171 ec53842_526_1_866 (nat_lit 256) (ec53842_526_1_3487 ec53842_526_1_166 ec53842_526_1_171 ec53842_526_1_902 ec53842_526_1_5374)) ec53842_526_1_6398

private theorem ec53842_526_1_6405 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_3468 (Nat.mul (Nat.succ (nat_lit 1048575)) ec53842_526_1_1963) Bool.true :=
  ec53842_526_1_3503 ec53842_526_1_1963 Bool.true (nat_lit 1048575) ec53842_526_1_6404

private theorem ec53842_526_1_6408 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_3468 ec53842_526_1_2269 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_3468 (Nat.add ec53842_526_1_2137 ec53842_526_1_2269) (Bool.or Bool.true Bool.false) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec53842_526_1_3468 ec53842_526_1_2137 ec53842_526_1_2269 Bool.true Bool.false ec53842_526_1_6405

private theorem ec53842_526_1_6412 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_3468 (Nat.add ec53842_526_1_2137 ec53842_526_1_2269) (Bool.or Bool.true Bool.false) :=
  ec53842_526_1_6408 (ec53842_526_1_3503 ec53842_526_1_2048 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec53842_526_1_3468 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec53842_526_1_171) ec53842_526_1_1246 ec53842_526_1_1141 ec53842_526_1_1097 (ec53842_526_1_3507 ec53842_526_1_171 ec53842_526_1_972 (nat_lit 1048576) (ec53842_526_1_3488 ec53842_526_1_166 ec53842_526_1_171 ec53842_526_1_902 ec53842_526_1_5374)) (ec53842_526_1_3487 ec53842_526_1_289 ec53842_526_1_1246 ec53842_526_1_1599 ec53842_526_1_3467) (ec53842_526_1_1446 ec53842_526_1_171 (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeRight ec53842_526_1_1246 ec53842_526_1_539 ec53842_526_1_321 ec53842_526_1_1365)).1))

private theorem ec53842_526_1_6416 :
    @LT.lt Real Real.instLT ec53842_526_1_548 ec53842_526_1_1246 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 5993661440) ec53842_526_1_458 ec53842_526_1_3038 (Nat.add ec53842_526_1_2137 ec53842_526_1_2269) ec53842_526_1_548 ec53842_526_1_1246 (Nat.mul (nat_lit 4804608) ec53842_526_1_593) (ec53842_526_1_500 ec53842_526_1_289) (ec53842_526_1_3515 ec53842_526_1_335 ec53842_526_1_593 (nat_lit 4804608) (ec53842_526_1_3487 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5993661440)) ec53842_526_1_5786)) (ec53842_526_1_3488 ec53842_526_1_289 ec53842_526_1_1246 ec53842_526_1_1599 ec53842_526_1_3467) (nat_lit 255) (@Eq.refl Bool Bool.true) ec53842_526_1_6412

private theorem ec53842_526_1_6424 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec53842_526_1_64 (ec53842_526_1_233 (ec53842_526_1_233 (ec53842_526_1_4751 ec53842_526_1_4661) (ec53842_526_1_5384 (ec53842_526_1_271 ec53842_526_1_3558 ec53842_526_1_3838))) (ec53842_526_1_233 (ec53842_526_1_4754 (ec53842_526_1_271 ec53842_526_1_1756 ec53842_526_1_2163)) ec53842_526_1_6006)) s :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ genericMarker.1.2.1.1

private theorem ec53842_526_1_6426 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3673 (nat_lit 3) (ec53842_526_1_140 s) → @LT.lt Real Real.instLT ec53842_526_1_3673 (ec53842_526_1_140 s) :=
  fun (s : Nat) ↦ ec53842_526_1_3835 (ec53842_526_1_140 s)

private theorem ec53842_526_1_6435 :
    ∀ (s n : Nat), @Even Nat instAddNat n → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) n)) (@LT.lt Real Real.instLT (ec53842_526_1_140 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) n)) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec53842_526_1_140 s)

private theorem ec53842_526_1_6437 :
    ∀ (s : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) s ec53842_526_1_228)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast s) ec53842_526_1_228) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow s ec53842_526_1_228

private theorem ec53842_526_1_6438 :
    ∀ (s : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) s ec53842_526_1_272)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast s) ec53842_526_1_272) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow s ec53842_526_1_272

private theorem ec53842_526_1_6441 :
    ∀ (s : Nat) (B : Real), @Eq Real (OAI.NumberTheory.Transcendence.LoopD.overhead s B) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast s) (@OfNat.ofNat Nat (nat_lit 25000) (instOfNatNat (nat_lit 25000))))) B) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.LoopD.overhead_def s B

private theorem ec53842_526_1_6450 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3673 (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec53842_526_1_140 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3673 (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_140 s)) :=
  fun (s : Nat) ↦ ec53842_526_1_3831 (ec53842_526_1_140 s)

private theorem ec53842_526_1_6454 :
    ∀ (s : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) s ec53842_526_1_260)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast s) ec53842_526_1_260) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow s ec53842_526_1_260

private theorem ec53842_526_1_6464 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec53842_526_1_64 (ec53842_526_1_233 (ec53842_526_1_4754 (ec53842_526_1_271 ec53842_526_1_1756 ec53842_526_1_2163)) ec53842_526_1_6006) s :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ (ec53842_526_1_6424 s genericMarker).2

private theorem ec53842_526_1_6468 :
    ∀ (s n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_140 s)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LE.le Real Real.instLE (ec53842_526_1_140 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (ec53842_526_1_140 s)

private theorem ec53842_526_1_6476 :
    ∀ (s : Nat), @LT.lt Real Real.instLT ec53842_526_1_3673 (ec53842_526_1_140 s) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_140 s) :=
  fun (s : Nat) ↦ ec53842_526_1_3793 (ec53842_526_1_140 s) ec53842_526_1_6377

private theorem ec53842_526_1_6481 :
    ∀ (s : Nat), ec53842_526_1_2804 s → ec53842_526_1_2804 s :=
  fun (s : Nat) ↦ @ec53842_526_1_262 ec53842_526_1_2804 ec53842_526_1_3147 s

private theorem ec53842_526_1_6484 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec53842_526_1_2272 (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec53842_526_1_140 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec53842_526_1_2272 (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_140 s)) :=
  fun (s : Nat) ↦ ec53842_526_1_2430 (nat_lit 2) (ec53842_526_1_140 s)

private theorem ec53842_526_1_6492 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec53842_526_1_64 (ec53842_526_1_4754 (ec53842_526_1_271 ec53842_526_1_1756 ec53842_526_1_2163)) s :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ (ec53842_526_1_6464 s genericMarker).1

private theorem ec53842_526_1_6506 :
    ∀ (s : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) ec53842_526_1_234 (ec53842_526_1_6436 s))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast ec53842_526_1_234) (ec53842_526_1_6436 s)) :=
  fun (s : Nat) ↦ ec53842_526_1_312 (ec53842_526_1_6436 s)

private theorem ec53842_526_1_6512 :
    ∀ (s : Nat), @LT.lt Real Real.instLT ec53842_526_1_2272 (ec53842_526_1_140 s) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_140 s) :=
  fun (s : Nat) ↦ ec53842_526_1_2441 (ec53842_526_1_140 s) ec53842_526_1_6359

private theorem ec53842_526_1_6520 :
    ∀ (s : Nat), ec53842_526_1_3857 (ec53842_526_1_140 s) → ec53842_526_1_3857 (ec53842_526_1_140 s) :=
  fun (s : Nat) ↦ @id (ec53842_526_1_3857 (ec53842_526_1_140 s))

private theorem ec53842_526_1_6527 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec53842_526_1_2272 (nat_lit 3) (ec53842_526_1_140 s) → @LT.lt Real Real.instLT ec53842_526_1_2272 (ec53842_526_1_140 s) :=
  fun (s : Nat) ↦ ec53842_526_1_2422 (nat_lit 3) (ec53842_526_1_140 s)

private theorem ec53842_526_1_6532 :
    ∀ (s : Nat), ec53842_526_1_2545 (ec53842_526_1_140 s) → ec53842_526_1_2545 (ec53842_526_1_140 s) :=
  fun (s : Nat) ↦ @id (ec53842_526_1_2545 (ec53842_526_1_140 s))

private theorem ec53842_526_1_6533 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec53842_526_1_64 ec53842_526_1_6006 s :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ (ec53842_526_1_6464 s genericMarker).2

private theorem ec53842_526_1_6539 :
    ∀ (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero B :=
  fun (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ ec53842_526_1_533 B OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule hB

private theorem ec53842_526_1_6541 :
    ∀ (s : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) ec53842_526_1_234 (ec53842_526_1_6456 s))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast ec53842_526_1_234) (ec53842_526_1_6456 s)) :=
  fun (s : Nat) ↦ ec53842_526_1_312 (ec53842_526_1_6456 s)

private theorem ec53842_526_1_6543 :
    ∀ (s n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_140 s)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LE.le Real Real.instLE (ec53842_526_1_140 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec53842_526_1_140 s)

private theorem ec53842_526_1_6546 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_520 → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_520 (ec53842_526_1_6456 s))) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_520 (ec53842_526_1_6456 s))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec53842_526_1_6456 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_520))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (ec53842_526_1_6456 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_520 (ec53842_526_1_6456 s)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_520 → @LE.le Real Real.instLE ec53842_526_1_520 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec53842_526_1_6456 s)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_520 (ec53842_526_1_6456 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (s : Nat) ↦ (ec53842_526_1_765 (ec53842_526_1_6456 s)).2

private theorem ec53842_526_1_6547 :
    ∀ (s : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec53842_526_1_6456 s)) :=
  fun (s : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec53842_526_1_6456 s)).1

private theorem ec53842_526_1_6548 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_520 → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_520 (ec53842_526_1_6436 s))) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_520 (ec53842_526_1_6436 s))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec53842_526_1_6436 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_520))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (ec53842_526_1_6436 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_520 (ec53842_526_1_6436 s)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_520 → @LE.le Real Real.instLE ec53842_526_1_520 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec53842_526_1_6436 s)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_520 (ec53842_526_1_6436 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (s : Nat) ↦ (ec53842_526_1_765 (ec53842_526_1_6436 s)).2

private theorem ec53842_526_1_6556 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec53842_526_1_6537 s))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec53842_526_1_6537 s))) (ec53842_526_1_6537 s)) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec53842_526_1_6537 s)

private theorem ec53842_526_1_6559 :
    ∀ (s : Nat) (y a b c : Real), @Eq Real (ec53842_526_1_6528 s) a → @Eq Real y b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6528 s) y) c :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec53842_526_1_6528 s)

private theorem ec53842_526_1_6560 :
    ∀ (s : Nat), @Eq Real (ec53842_526_1_6473 s) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6473 s) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec53842_526_1_6473 s)

private theorem ec53842_526_1_6562 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_1638 → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6480 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6480 s))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_1638 → @LT.lt Real Real.instLT (ec53842_526_1_6480 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6480 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT ec53842_526_1_1638 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6480 s) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6480 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT ec53842_526_1_1638 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec53842_526_1_6480 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6480 s))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_1638 → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6480 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6480 s))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_1638 → @LE.le Real Real.instLE (ec53842_526_1_6480 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6480 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE ec53842_526_1_1638 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6480 s) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6480 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE ec53842_526_1_1638 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec53842_526_1_6480 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6480 s))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_1638 → @LE.le Real Real.instLE ec53842_526_1_1638 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6480 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6480 s) → @LE.le Real Real.instLE (ec53842_526_1_6480 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6480 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6480 s)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6480 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_1638) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6480 s)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6480 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6480 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_1638) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6480 s)))))))))))))) :=
  fun (s : Nat) ↦ ec53842_526_1_1781 (ec53842_526_1_6480 s)

private theorem ec53842_526_1_6565 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3673 (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 1) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec53842_526_1_6523 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3673 (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6523 s)) :=
  fun (s : Nat) ↦ ec53842_526_1_3828 (ec53842_526_1_6523 s)

private theorem ec53842_526_1_6570 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_1638 → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6472 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6472 s))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_1638 → @LT.lt Real Real.instLT (ec53842_526_1_6472 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6472 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT ec53842_526_1_1638 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6472 s) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6472 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT ec53842_526_1_1638 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec53842_526_1_6472 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6472 s))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_1638 → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6472 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6472 s))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_1638 → @LE.le Real Real.instLE (ec53842_526_1_6472 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6472 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE ec53842_526_1_1638 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6472 s) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6472 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE ec53842_526_1_1638 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec53842_526_1_6472 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6472 s))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_1638 → @LE.le Real Real.instLE ec53842_526_1_1638 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6472 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6472 s) → @LE.le Real Real.instLE (ec53842_526_1_6472 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6472 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6472 s)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6472 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_1638) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6472 s)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6472 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6472 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_1638) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6472 s)))))))))))))) :=
  fun (s : Nat) ↦ ec53842_526_1_1781 (ec53842_526_1_6472 s)

private theorem ec53842_526_1_6581 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3673 (nat_lit 2) (ec53842_526_1_6523 s) → @LT.lt Real Real.instLT ec53842_526_1_3673 (ec53842_526_1_6523 s) :=
  fun (s : Nat) ↦ ec53842_526_1_3864 (ec53842_526_1_6523 s)

private theorem ec53842_526_1_6587 :
    ∀ (s : Nat), @Eq Real (ec53842_526_1_6528 s) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6528 s) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec53842_526_1_6528 s)

private theorem ec53842_526_1_6592 :
    ∀ (s : Nat) (b : Real), (@LE.le Real Real.instLE (ec53842_526_1_6502 s) b → False) → @LT.lt Real Real.instLT b (ec53842_526_1_6502 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec53842_526_1_6502 s)

private theorem ec53842_526_1_6595 :
    ∀ (s : Nat), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec53842_526_1_6535 s))) (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec53842_526_1_6535 s)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@Nat.cast Real Real.instNatCast (ec53842_526_1_6535 s))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec53842_526_1_6535 s)

private theorem ec53842_526_1_6603 :
    ∀ (s : Nat), @Eq Real (ec53842_526_1_6469 s) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6469 s) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec53842_526_1_6469 s)

private theorem ec53842_526_1_6604 :
    ∀ (s : Nat) (y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_526_1_6502 s)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_526_1_6502 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec53842_526_1_6502 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) y) :=
  fun (s : Nat) ↦ ec53842_526_1_316 (ec53842_526_1_6502 s)

private theorem ec53842_526_1_6605 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec53842_526_1_6502 s))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec53842_526_1_6502 s))) (ec53842_526_1_6502 s)) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec53842_526_1_6502 s)

private theorem ec53842_526_1_6612 :
    ∀ (s : Nat) (a b c : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6528 s) b)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6528 s) c) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec53842_526_1_6528 s)

private theorem ec53842_526_1_6617 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_520 (ec53842_526_1_6456 s))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec53842_526_1_6456 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_520)) :=
  fun (s : Nat) ↦ (ec53842_526_1_6546 s).2.1

private theorem ec53842_526_1_6618 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec53842_526_1_6502 s))) (ec53842_526_1_6502 s) :=
  fun (s : Nat) ↦ (ec53842_526_1_6605 s).2

private theorem ec53842_526_1_6623 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec53842_526_1_6537 s))) (ec53842_526_1_6537 s) :=
  fun (s : Nat) ↦ (ec53842_526_1_6556 s).2

private theorem ec53842_526_1_6625 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_520 (ec53842_526_1_6436 s))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec53842_526_1_6436 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_520)) :=
  fun (s : Nat) ↦ (ec53842_526_1_6548 s).2.1

private theorem ec53842_526_1_6626 :
    ∀ (s : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec53842_526_1_6535 s)) :=
  fun (s : Nat) ↦ (ec53842_526_1_6595 s).1

private theorem ec53842_526_1_6640 :
    ∀ (s : Nat) (b c : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_335 b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6528 s) ec53842_526_1_335) b) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6528 s) c) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec53842_526_1_6528 s) ec53842_526_1_335

private theorem ec53842_526_1_6642 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec53842_526_1_2272 (nat_lit 2) (ec53842_526_1_6522 s) → @LT.lt Real Real.instLT ec53842_526_1_2272 (ec53842_526_1_6522 s) :=
  fun (s : Nat) ↦ ec53842_526_1_2422 (nat_lit 2) (ec53842_526_1_6522 s)

private theorem ec53842_526_1_6645 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (ec53842_526_1_251 p) (ec53842_526_1_6449 s))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (ec53842_526_1_251 p)) (ec53842_526_1_6449 s)) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow (ec53842_526_1_251 p) (ec53842_526_1_6449 s)

private theorem ec53842_526_1_6651 :
    ∀ (s : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6523 s) → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6523 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6523 s)

private theorem ec53842_526_1_6652 :
    ∀ (p : Nat.Primes), @Eq Real (ec53842_526_1_6554 p) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6554 p) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec53842_526_1_6554 p)

private theorem ec53842_526_1_6684 :
    ∀ (s : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (ec53842_526_1_6535 s) ec53842_526_1_259)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast Real Real.instNatCast (ec53842_526_1_6535 s)) (@Nat.cast Real Real.instNatCast ec53842_526_1_259)) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_add (ec53842_526_1_6535 s) ec53842_526_1_259

private theorem ec53842_526_1_6689 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec53842_526_1_2272 (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 1) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec53842_526_1_6522 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec53842_526_1_2272 (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_6522 s)) :=
  fun (s : Nat) ↦ ec53842_526_1_2430 (nat_lit 1) (ec53842_526_1_6522 s)

private theorem ec53842_526_1_6693 :
    ∀ (s : Nat), @LT.lt Real Real.instLT ec53842_526_1_2272 (ec53842_526_1_6522 s) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6522 s) :=
  fun (s : Nat) ↦ ec53842_526_1_2441 (ec53842_526_1_6522 s) ec53842_526_1_6359

private theorem ec53842_526_1_6709 :
    ∀ (s : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6522 s) → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6522 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6522 s)

private theorem ec53842_526_1_6740 :
    ∀ (s : Nat), @LT.lt Real Real.instLT ec53842_526_1_3673 (ec53842_526_1_6523 s) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6523 s) :=
  fun (s : Nat) ↦ ec53842_526_1_3793 (ec53842_526_1_6523 s) ec53842_526_1_6377

private theorem ec53842_526_1_6743 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6480 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6480 s)) :=
  fun (s : Nat) ↦ (ec53842_526_1_6562 s).1 ec53842_526_1_6342

private theorem ec53842_526_1_6745 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6472 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6472 s)) :=
  fun (s : Nat) ↦ (ec53842_526_1_6570 s).1 ec53842_526_1_6342

private theorem ec53842_526_1_6758 :
    ∀ (s : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6522 s) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_6522 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6522 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (s : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.true (ec53842_526_1_6522 s)).2.1

private theorem ec53842_526_1_6765 :
    ∀ (s : Nat) (f : Real → Real), @Eq Real (OAI.NumberTheory.Transcendence.LoopD.ampFrame s) (ec53842_526_1_6536 s) → @Eq Real (f (OAI.NumberTheory.Transcendence.LoopD.ampFrame s)) (f (ec53842_526_1_6536 s)) :=
  fun (s : Nat) ↦ @ec53842_526_1_91 (OAI.NumberTheory.Transcendence.LoopD.ampFrame s) (ec53842_526_1_6536 s)

private theorem ec53842_526_1_6767 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3673 (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec53842_526_1_6726 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3673 (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6726 s)) :=
  fun (s : Nat) ↦ ec53842_526_1_3843 (ec53842_526_1_6726 s)

private theorem ec53842_526_1_6782 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3673 (nat_lit 1) (ec53842_526_1_6726 s) → @LT.lt Real Real.instLT ec53842_526_1_3673 (ec53842_526_1_6726 s) :=
  fun (s : Nat) ↦ ec53842_526_1_3812 (ec53842_526_1_6726 s)

private theorem ec53842_526_1_6785 :
    ∀ (s : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6523 s) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6523 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6523 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (s : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec53842_526_1_6523 s)).2.1

private theorem ec53842_526_1_6811 :
    ∀ (s : Nat) (B : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6589 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6589 s) B)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6589 s) → @LT.lt Real Real.instLT B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6589 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_526_1_6589 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6589 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_526_1_6589 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6589 s) B)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6589 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6589 s) B)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6589 s) → @LE.le Real Real.instLE B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6589 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_526_1_6589 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6589 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_526_1_6589 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6589 s) B)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6589 s) → @LE.le Real Real.instLE (ec53842_526_1_6589 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6589 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LE.le Real Real.instLE B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6589 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6589 s) B) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6589 s) B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6589 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6589 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6589 s) B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6589 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B))))))))))))) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec53842_526_1_6589 s) B

private theorem ec53842_526_1_6818 :
    ∀ (s : Nat) (p : Nat.Primes) (a b c : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) b)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) c) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec53842_526_1_6764 s p)

private theorem ec53842_526_1_6831 :
    ∀ (s : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6647 s) → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6647 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6647 s)

private theorem ec53842_526_1_6838 :
    ∀ (s : Nat), @LT.lt Real Real.instLT ec53842_526_1_2272 (ec53842_526_1_6647 s) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6647 s) :=
  fun (s : Nat) ↦ ec53842_526_1_2441 (ec53842_526_1_6647 s) ec53842_526_1_6359

private theorem ec53842_526_1_6839 :
    ∀ (s : Nat) (p : Nat.Primes) (y a b c : Real), @Eq Real (ec53842_526_1_6764 s p) a → @Eq Real y b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) y) c :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec53842_526_1_6764 s p)

private theorem ec53842_526_1_6846 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (ec53842_526_1_6764 s p) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec53842_526_1_6764 s p)

private theorem ec53842_526_1_6850 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_526_1_6726 s)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_526_1_6726 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 64) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false ec53842_526_1_335)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec53842_526_1_6726 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 64) ec53842_526_1_335) :=
  fun (s : Nat) ↦ ec53842_526_1_322 (ec53842_526_1_6726 s) ec53842_526_1_335

private theorem ec53842_526_1_6858 :
    ∀ (s : Nat), @Eq Real (ec53842_526_1_6747 s) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6747 s) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec53842_526_1_6747 s)

private theorem ec53842_526_1_6859 :
    ∀ (s : Nat), (@LE.le Real Real.instLE (ec53842_526_1_6726 s) ec53842_526_1_543 → False) → @LT.lt Real Real.instLT ec53842_526_1_543 (ec53842_526_1_6726 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec53842_526_1_6726 s) ec53842_526_1_543

private theorem ec53842_526_1_6861 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec53842_526_1_2272 (nat_lit 1) (ec53842_526_1_6647 s) → @LT.lt Real Real.instLT ec53842_526_1_2272 (ec53842_526_1_6647 s) :=
  fun (s : Nat) ↦ ec53842_526_1_2422 (nat_lit 1) (ec53842_526_1_6647 s)

private theorem ec53842_526_1_6867 :
    ∀ (s : Nat) (B : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6563 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6563 s) B)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6563 s) → @LT.lt Real Real.instLT B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6563 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_526_1_6563 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6563 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_526_1_6563 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6563 s) B)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6563 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6563 s) B)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6563 s) → @LE.le Real Real.instLE B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6563 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_526_1_6563 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6563 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_526_1_6563 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6563 s) B)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6563 s) → @LE.le Real Real.instLE (ec53842_526_1_6563 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6563 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LE.le Real Real.instLE B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6563 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6563 s) B) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6563 s) B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6563 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6563 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6563 s) B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6563 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B))))))))))))) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec53842_526_1_6563 s) B

private theorem ec53842_526_1_6872 :
    ∀ (p : Nat.Primes), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast ec53842_526_1_234) (@Nat.cast Real Real.instNatCast (ec53842_526_1_251 p)) :=
  fun (p : Nat.Primes) ↦ ec53842_526_1_320 (ec53842_526_1_251 p) (@Nat.Prime.two_le (ec53842_526_1_251 p) (ec53842_526_1_273 p))

private theorem ec53842_526_1_6884 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec53842_526_1_2272 (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec53842_526_1_6647 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec53842_526_1_2272 (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_6647 s)) :=
  fun (s : Nat) ↦ ec53842_526_1_2430 (nat_lit 0) (ec53842_526_1_6647 s)

private theorem ec53842_526_1_6889 :
    ∀ (s : Nat), @LT.lt Real Real.instLT ec53842_526_1_3673 (ec53842_526_1_6726 s) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6726 s) :=
  fun (s : Nat) ↦ ec53842_526_1_3793 (ec53842_526_1_6726 s) ec53842_526_1_6377

private theorem ec53842_526_1_6901 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_272)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_272)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53842_526_1_272 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_140 s)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LE.le Real Real.instLE (ec53842_526_1_140 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_272) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (s : Nat) ↦ (ec53842_526_1_6543 s ec53842_526_1_272 (@Eq.refl Bool Bool.true)).2

private theorem ec53842_526_1_6902 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_228)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_228)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53842_526_1_228 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_140 s)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LE.le Real Real.instLE (ec53842_526_1_140 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_228) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (s : Nat) ↦ (ec53842_526_1_6543 s ec53842_526_1_228 (@Eq.refl Bool Bool.true)).2

private theorem ec53842_526_1_6903 :
    ∀ (s : Nat) (p : Nat.Primes), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6444 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_6444 p) (ec53842_526_1_6449 s))) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_6444 p) (ec53842_526_1_6449 s))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec53842_526_1_6449 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6444 p)))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (ec53842_526_1_6449 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_6444 p) (ec53842_526_1_6449 s)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6444 p) → @LE.le Real Real.instLE (ec53842_526_1_6444 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec53842_526_1_6449 s)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_6444 p) (ec53842_526_1_6449 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (s : Nat) (p : Nat.Primes) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.pow_rules Bool.false (ec53842_526_1_6444 p) (ec53842_526_1_6449 s)).2

private theorem ec53842_526_1_6904 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_295)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_295)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53842_526_1_295 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_140 s)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LE.le Real Real.instLE (ec53842_526_1_140 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_295) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (s : Nat) ↦ (ec53842_526_1_6543 s ec53842_526_1_295 (@Eq.refl Bool Bool.true)).2

private theorem ec53842_526_1_6905 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_253)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_253)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53842_526_1_253 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_140 s)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LE.le Real Real.instLE (ec53842_526_1_140 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_253) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (s : Nat) ↦ (ec53842_526_1_6543 s ec53842_526_1_253 (@Eq.refl Bool Bool.true)).2

private theorem ec53842_526_1_6906 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_298)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_298)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53842_526_1_298 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_140 s)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LE.le Real Real.instLE (ec53842_526_1_140 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_298) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (s : Nat) ↦ (ec53842_526_1_6468 s ec53842_526_1_298 (@Eq.refl Bool Bool.true)).2

private theorem ec53842_526_1_6909 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_260)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_260)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53842_526_1_260 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_140 s)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LE.le Real Real.instLE (ec53842_526_1_140 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_260) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (s : Nat) ↦ (ec53842_526_1_6543 s ec53842_526_1_260 (@Eq.refl Bool Bool.true)).2

private theorem ec53842_526_1_6910 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3673 (nat_lit 0) (ec53842_526_1_6814 s) → @LT.lt Real Real.instLT ec53842_526_1_3673 (ec53842_526_1_6814 s) :=
  fun (s : Nat) ↦ ec53842_526_1_3834 (ec53842_526_1_6814 s)

private theorem ec53842_526_1_6926 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_260) :=
  fun (s : Nat) ↦ (ec53842_526_1_6909 s).1

private theorem ec53842_526_1_6934 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_272) :=
  fun (s : Nat) ↦ (ec53842_526_1_6901 s).1

private theorem ec53842_526_1_6941 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_295) :=
  fun (s : Nat) ↦ (ec53842_526_1_6904 s).1

private theorem ec53842_526_1_6942 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_228) :=
  fun (s : Nat) ↦ (ec53842_526_1_6902 s).1

private theorem ec53842_526_1_6954 :
    ∀ (s : Nat) (p : Nat.Primes) (b c : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_335 b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) ec53842_526_1_335) b) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) c) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec53842_526_1_6764 s p) ec53842_526_1_335

private theorem ec53842_526_1_6957 :
    ∀ (s : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6647 s) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_6647 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6647 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (s : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.true (ec53842_526_1_6647 s)).2.1

private theorem ec53842_526_1_6958 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_228)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53842_526_1_228 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_140 s))) :=
  fun (s : Nat) ↦ (ec53842_526_1_6902 s).2.1

private theorem ec53842_526_1_6959 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_295)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53842_526_1_295 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_140 s))) :=
  fun (s : Nat) ↦ (ec53842_526_1_6904 s).2.1

private theorem ec53842_526_1_6960 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_298)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53842_526_1_298 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_140 s))) :=
  fun (s : Nat) ↦ (ec53842_526_1_6543 s ec53842_526_1_298 (@Eq.refl Bool Bool.true)).2.2.1

private theorem ec53842_526_1_6961 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_272)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53842_526_1_272 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_140 s))) :=
  fun (s : Nat) ↦ (ec53842_526_1_6901 s).2.1

private theorem ec53842_526_1_6962 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_260)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53842_526_1_260 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_140 s))) :=
  fun (s : Nat) ↦ (ec53842_526_1_6909 s).2.1

private theorem ec53842_526_1_6967 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_6444 p) (ec53842_526_1_6449 s))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec53842_526_1_6449 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6444 p))) :=
  fun (s : Nat) (p : Nat.Primes) ↦ (ec53842_526_1_6903 s p).2.1

private theorem ec53842_526_1_6968 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_253)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53842_526_1_253 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_140 s))) :=
  fun (s : Nat) ↦ (ec53842_526_1_6905 s).2.1

private theorem ec53842_526_1_6994 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec53842_526_1_2272 (nat_lit 0) (ec53842_526_1_6866 s) → @LT.lt Real Real.instLT ec53842_526_1_2272 (ec53842_526_1_6866 s) :=
  fun (s : Nat) ↦ ec53842_526_1_2422 (nat_lit 0) (ec53842_526_1_6866 s)

private theorem ec53842_526_1_7008 :
    ∀ (s : Nat), @LT.lt Real Real.instLT ec53842_526_1_3673 (ec53842_526_1_6814 s) → @LT.lt Real Real.instLT ec53842_526_1_537 (ec53842_526_1_6814 s) :=
  fun (s : Nat) ↦ ec53842_526_1_4020 (ec53842_526_1_6814 s) ec53842_526_1_6388

private theorem ec53842_526_1_7030 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ec53842_526_1_3857 (ec53842_526_1_140 s) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_6520 s (ec53842_526_1_5354 s (ec53842_526_1_6533 s genericMarker).1)

private theorem ec53842_526_1_7035 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6472 s)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6472 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_1638) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6472 s))) :=
  fun (s : Nat) ↦ (ec53842_526_1_6570 s).2.2.2.2.2.2.2.2.2.2.1

private theorem ec53842_526_1_7036 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6480 s)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6480 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_1638) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6480 s))) :=
  fun (s : Nat) ↦ (ec53842_526_1_6562 s).2.2.2.2.2.2.2.2.2.2.1

private theorem ec53842_526_1_7040 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Nat (ec53842_526_1_6447 p (OAI.NumberTheory.Transcendence.MixedTate.Kalman.digits s)) (ec53842_526_1_6447 p (ec53842_526_1_6449 s)) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @ec53842_526_1_71 (OAI.NumberTheory.Transcendence.MixedTate.Kalman.digits s) (ec53842_526_1_6449 s) (ec53842_526_1_6447 p) (OAI.NumberTheory.Transcendence.MixedTate.Kalman.digits_def s)

private theorem ec53842_526_1_7064 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec53842_526_1_652 (ec53842_526_1_6990 s) ec53842_526_1_652 (ec53842_526_1_6990 s) :=
  fun (s : Nat) ↦ ec53842_526_1_792 (ec53842_526_1_6990 s)

private theorem ec53842_526_1_7067 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec53842_526_1_652 (ec53842_526_1_6990 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec53842_526_1_652 (ec53842_526_1_6990 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_652 d) :=
  fun (s : Nat) ↦ ec53842_526_1_915 (ec53842_526_1_6990 s)

private theorem ec53842_526_1_7072 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec53842_526_1_652 (ec53842_526_1_6990 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec53842_526_1_652 (ec53842_526_1_6990 s)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_652 d) :=
  fun (s : Nat) ↦ ec53842_526_1_989 (ec53842_526_1_6990 s)

private theorem ec53842_526_1_7073 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec53842_526_1_652 (ec53842_526_1_6990 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec53842_526_1_652 (ec53842_526_1_6990 s) d t :=
  fun (s : Nat) ↦ ec53842_526_1_886 (ec53842_526_1_6990 s)

private theorem ec53842_526_1_7076 :
    ∀ (s : Nat) (p : Nat.Primes), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6554 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6516 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6554 p) (ec53842_526_1_6516 s))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6554 p) → @LT.lt Real Real.instLT (ec53842_526_1_6516 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6554 p) (ec53842_526_1_6516 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_526_1_6554 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6516 s) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6554 p) (ec53842_526_1_6516 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_526_1_6554 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec53842_526_1_6516 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6554 p) (ec53842_526_1_6516 s))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6554 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6516 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6554 p) (ec53842_526_1_6516 s))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6554 p) → @LE.le Real Real.instLE (ec53842_526_1_6516 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6554 p) (ec53842_526_1_6516 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_526_1_6554 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6516 s) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6554 p) (ec53842_526_1_6516 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_526_1_6554 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec53842_526_1_6516 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6554 p) (ec53842_526_1_6516 s))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6554 p) → @LE.le Real Real.instLE (ec53842_526_1_6554 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6554 p) (ec53842_526_1_6516 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6516 s) → @LE.le Real Real.instLE (ec53842_526_1_6516 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6554 p) (ec53842_526_1_6516 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6554 p) (ec53842_526_1_6516 s)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6554 p) (ec53842_526_1_6516 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6554 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6516 s)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6554 p) (ec53842_526_1_6516 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6554 p) (ec53842_526_1_6516 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6554 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6516 s)))))))))))))) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec53842_526_1_6554 p) (ec53842_526_1_6516 s)

private theorem ec53842_526_1_7081 :
    ∀ (s : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7052 s) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7052 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53842_526_1_7052 s)

private theorem ec53842_526_1_7085 :
    ∀ (s : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7052 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7052 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53842_526_1_7052 s)

private theorem ec53842_526_1_7098 :
    ∀ (s k : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7052 s) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7052 s) (Nat.mul (Nat.succ n) k) s_1 :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53842_526_1_7052 s)

private theorem ec53842_526_1_7110 :
    ∀ (s k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7052 s) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7052 s) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7052 s) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53842_526_1_7052 s)

private theorem ec53842_526_1_7133 :
    ∀ (s : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7052 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7052 s) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7052 s) (Nat.add k l) Bool.true :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53842_526_1_7052 s)

private theorem ec53842_526_1_7136 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ec53842_526_1_1511 (ec53842_526_1_140 s) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ @id (ec53842_526_1_1511 (ec53842_526_1_140 s)) (@ec53842_526_1_262 ec53842_526_1_1756 ec53842_526_1_2163 s (ec53842_526_1_6492 s genericMarker).2)

private theorem ec53842_526_1_7142 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ec53842_526_1_2545 (ec53842_526_1_140 s) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_6532 s (ec53842_526_1_6481 s (ec53842_526_1_6492 s genericMarker).1)

private theorem ec53842_526_1_7147 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_6602 s) ec53842_526_1_302)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53842_526_1_302 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6602 s))) :=
  fun (s : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec53842_526_1_6602 s) ec53842_526_1_302 (@Eq.refl Bool Bool.true)).2.2.1

private theorem ec53842_526_1_7150 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (ec53842_526_1_6719 s p) (ec53842_526_1_6725 s))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec53842_526_1_6719 s p)) (@Nat.cast Real Real.instNatCast (ec53842_526_1_6725 s))) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul (ec53842_526_1_6719 s p) (ec53842_526_1_6725 s)

private theorem ec53842_526_1_7160 :
    ∀ (p : Nat.Primes), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6444 p) :=
  fun (p : Nat.Primes) ↦ ec53842_526_1_1679 (ec53842_526_1_6444 p) ec53842_526_1_6338 (ec53842_526_1_6872 p)

private theorem ec53842_526_1_7167 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @Eq Real (ec53842_526_1_140 (ec53842_526_1_6557 s p B)) (ec53842_526_1_140 (ec53842_526_1_6514 s)) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ @ec53842_526_1_80 (ec53842_526_1_6557 s p B) (ec53842_526_1_6514 s) ec53842_526_1_140 (OAI.NumberTheory.Transcendence.MixedTate.Kalman.alphabet_def s)

private theorem ec53842_526_1_7171 :
    ∀ (p : Nat.Primes), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_1576) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6444 p)) :=
  fun (p : Nat.Primes) ↦ ec53842_526_1_1678 (ec53842_526_1_6444 p) (ec53842_526_1_6872 p) ec53842_526_1_6338

private theorem ec53842_526_1_7176 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6536 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6536 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (s : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec53842_526_1_6536 s)).2.1 (ec53842_526_1_6435 s ec53842_526_1_298 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 6000))).1

private theorem ec53842_526_1_7180 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3673 (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_140 s)) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_6450 s (ec53842_526_1_7030 s genericMarker)

private theorem ec53842_526_1_7191 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_570 (ec53842_526_1_6750 s B)) (ec53842_526_1_6750 s B) Bool.false (nat_lit 2) (nat_lit 1) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec53842_526_1_570 (ec53842_526_1_6750 s B) Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2))

private theorem ec53842_526_1_7221 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 192186960) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 192186960) ec53842_526_1_633 (ec53842_526_1_7105 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 192186960) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 192186960) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 192186960) ec53842_526_1_633 (ec53842_526_1_7105 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_633 d) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 192186960) ec53842_526_1_633 (ec53842_526_1_7105 s)

private theorem ec53842_526_1_7222 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6607 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6526 s)) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec53842_526_1_6607 s) (ec53842_526_1_6526 s) (ec53842_526_1_6506 s)

private theorem ec53842_526_1_7223 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 192186960) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 192186960) ec53842_526_1_633 (ec53842_526_1_7105 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 192186960) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 192186960) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 192186960) ec53842_526_1_633 (ec53842_526_1_7105 s)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_633 d) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 192186960) ec53842_526_1_633 (ec53842_526_1_7105 s)

private theorem ec53842_526_1_7232 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 192186960) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 192186960) ec53842_526_1_633 (ec53842_526_1_7105 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 192186960) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 192186960) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 192186960) ec53842_526_1_633 (ec53842_526_1_7105 s) d t :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 192186960) ec53842_526_1_633 (ec53842_526_1_7105 s)

private theorem ec53842_526_1_7234 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6602 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6513 s)) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec53842_526_1_6602 s) (ec53842_526_1_6513 s) (ec53842_526_1_6541 s)

private theorem ec53842_526_1_7240 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 192186960) ec53842_526_1_633 (ec53842_526_1_7105 s) ec53842_526_1_633 (ec53842_526_1_7105 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 192186960) ec53842_526_1_633 (ec53842_526_1_7105 s)

private theorem ec53842_526_1_7254 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7052 s) ec53842_526_1_2355 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7052 s) (Nat.mul (Nat.succ (nat_lit 9)) ec53842_526_1_2355) Bool.true :=
  fun (s : Nat) ↦ ec53842_526_1_7098 s ec53842_526_1_2355 Bool.true (nat_lit 9)

private theorem ec53842_526_1_7265 :
    ∀ (s k : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7252 s) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7252 s) (Nat.mul (Nat.succ n) k) s_1 :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53842_526_1_7252 s)

private theorem ec53842_526_1_7283 :
    ∀ (s : Nat) (p : Nat.Primes), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6747 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6761 s p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6747 s) (ec53842_526_1_6761 s p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6747 s) → @LT.lt Real Real.instLT (ec53842_526_1_6761 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6747 s) (ec53842_526_1_6761 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_526_1_6747 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6761 s p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6747 s) (ec53842_526_1_6761 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_526_1_6747 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec53842_526_1_6761 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6747 s) (ec53842_526_1_6761 s p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6747 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6761 s p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6747 s) (ec53842_526_1_6761 s p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6747 s) → @LE.le Real Real.instLE (ec53842_526_1_6761 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6747 s) (ec53842_526_1_6761 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_526_1_6747 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6761 s p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6747 s) (ec53842_526_1_6761 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_526_1_6747 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec53842_526_1_6761 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6747 s) (ec53842_526_1_6761 s p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6747 s) → @LE.le Real Real.instLE (ec53842_526_1_6747 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6747 s) (ec53842_526_1_6761 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6761 s p) → @LE.le Real Real.instLE (ec53842_526_1_6761 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6747 s) (ec53842_526_1_6761 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6747 s) (ec53842_526_1_6761 s p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6747 s) (ec53842_526_1_6761 s p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6747 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6761 s p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6747 s) (ec53842_526_1_6761 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6747 s) (ec53842_526_1_6761 s p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6747 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6761 s p)))))))))))))) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec53842_526_1_6747 s) (ec53842_526_1_6761 s p)

private theorem ec53842_526_1_7292 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7052 s) ec53842_526_1_2562 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7052 s) ec53842_526_1_1368 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7052 s) (Nat.add ec53842_526_1_2562 ec53842_526_1_1368) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) ↦ ec53842_526_1_7110 s ec53842_526_1_2562 ec53842_526_1_1368 Bool.true Bool.true

private theorem ec53842_526_1_7294 :
    ∀ (s : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7252 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7252 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53842_526_1_7252 s)

private theorem ec53842_526_1_7296 :
    ∀ (s k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7252 s) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7252 s) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7252 s) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53842_526_1_7252 s)

private theorem ec53842_526_1_7307 :
    ∀ (s : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7252 s) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7252 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53842_526_1_7252 s)

private theorem ec53842_526_1_7309 :
    ∀ (s : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7252 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7252 s) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7252 s) (Nat.add k l) Bool.true :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53842_526_1_7252 s)

private theorem ec53842_526_1_7310 :
    ∀ (s : Nat) (p : Nat.Primes) (y : Real), @LT.lt Real Real.instLT (ec53842_526_1_7187 s p) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_7187 s p) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_7187 s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec53842_526_1_7187 s p)

private theorem ec53842_526_1_7323 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_1246 (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_140 s)) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_1490 (nat_lit 2) (ec53842_526_1_140 s) (ec53842_526_1_7136 s genericMarker)

private theorem ec53842_526_1_7328 :
    ∀ (s : Nat) (p : Nat.Primes), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6554 p) (ec53842_526_1_6516 s)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6554 p) (ec53842_526_1_6516 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6554 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6516 s))) :=
  fun (s : Nat) (p : Nat.Primes) ↦ (ec53842_526_1_7076 s p).2.2.2.2.2.2.2.2.2.2.1

private theorem ec53842_526_1_7332 :
    ∀ (s : Nat) (p : Nat.Primes), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6747 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6761 s p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6747 s) (ec53842_526_1_6761 s p)) :=
  fun (s : Nat) (p : Nat.Primes) ↦ (ec53842_526_1_7283 s p).1

private theorem ec53842_526_1_7335 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec53842_526_1_2272 (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_140 s)) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_6484 s (ec53842_526_1_7142 s genericMarker)

private theorem ec53842_526_1_7364 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_140 s) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_6476 s (ec53842_526_1_6426 s (ec53842_526_1_7030 s genericMarker))

private theorem ec53842_526_1_7370 :
    ∀ (s : Nat) (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6589 s) B) :=
  fun (s : Nat) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ (ec53842_526_1_6811 s B).1 (ec53842_526_1_6605 s).1 (ec53842_526_1_6539 B hB)

private theorem ec53842_526_1_7375 :
    ∀ (s : Nat) (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6563 s) B) :=
  fun (s : Nat) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ (ec53842_526_1_6867 s B).1 (ec53842_526_1_6556 s).1 (ec53842_526_1_6539 B hB)

private theorem ec53842_526_1_7384 :
    ∀ (s : Nat), (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_526_1_6726 s) ec53842_526_1_543 → @LE.le Real Real.instLE (ec53842_526_1_6814 s) ec53842_526_1_2433) → @LT.lt Real Real.instLT ec53842_526_1_2433 (ec53842_526_1_6814 s) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_526_1_6726 s) ec53842_526_1_543 → False :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_526_1_6726 s) ec53842_526_1_543) (ec53842_526_1_6814 s) ec53842_526_1_2433

private theorem ec53842_526_1_7394 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3673 (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6523 s)) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_6565 s (ec53842_526_1_7180 s genericMarker)

private theorem ec53842_526_1_7395 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @LT.lt Real Real.instLT ec53842_526_1_3673 (ec53842_526_1_6523 s) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_6581 s (ec53842_526_1_7180 s genericMarker)

private theorem ec53842_526_1_7406 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_464 (ec53842_526_1_7377 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_464 (ec53842_526_1_7377 s) d t :=
  fun (s : Nat) ↦ ec53842_526_1_755 (ec53842_526_1_7377 s)

private theorem ec53842_526_1_7416 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_464 (ec53842_526_1_7377 s) ec53842_526_1_464 (ec53842_526_1_7377 s) :=
  fun (s : Nat) ↦ ec53842_526_1_631 (ec53842_526_1_7377 s)

private theorem ec53842_526_1_7425 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_464 (ec53842_526_1_7377 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_464 (ec53842_526_1_7377 s)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_464 d) :=
  fun (s : Nat) ↦ ec53842_526_1_685 (ec53842_526_1_7377 s)

private theorem ec53842_526_1_7436 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_464 (ec53842_526_1_7377 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_464 (ec53842_526_1_7377 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_464 d) :=
  fun (s : Nat) ↦ ec53842_526_1_754 (ec53842_526_1_7377 s)

private theorem ec53842_526_1_7447 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_186 (ec53842_526_1_7418 s B) ec53842_526_1_186 (ec53842_526_1_7418 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_440 (ec53842_526_1_7418 s B)

private theorem ec53842_526_1_7449 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7419 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53842_526_1_7419 s)

private theorem ec53842_526_1_7452 :
    ∀ (p : Nat.Primes), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6554 p) :=
  fun (p : Nat.Primes) ↦ ec53842_526_1_1763 (ec53842_526_1_6554 p) ec53842_526_1_6342 (ec53842_526_1_7171 p)

private theorem ec53842_526_1_7458 :
    ∀ (s k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7419 s) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7419 s) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7419 s) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53842_526_1_7419 s)

private theorem ec53842_526_1_7462 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_186 (ec53842_526_1_7418 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_186 (ec53842_526_1_7418 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_186 d) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_375 (ec53842_526_1_7418 s B)

private theorem ec53842_526_1_7463 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7419 s) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec53842_526_1_7419 s)

private theorem ec53842_526_1_7465 :
    ∀ (s : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7419 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7419 s) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7419 s) (Nat.add k l) Bool.false :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53842_526_1_7419 s)

private theorem ec53842_526_1_7473 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_186 (ec53842_526_1_7418 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_186 (ec53842_526_1_7418 s B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_186 d) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_454 (ec53842_526_1_7418 s B)

private theorem ec53842_526_1_7474 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_140 s) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_1468 (ec53842_526_1_140 s) ec53842_526_1_6333 (ec53842_526_1_1430 (nat_lit 3) (ec53842_526_1_140 s) (ec53842_526_1_7136 s genericMarker))

private theorem ec53842_526_1_7498 :
    ∀ (s : Nat) (B : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6783 s) (ec53842_526_1_6802 s B)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6783 s) (ec53842_526_1_6802 s B))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6783 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6802 s B))) :=
  fun (s : Nat) (B : Real) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec53842_526_1_6783 s) (ec53842_526_1_6802 s B)).2.2.2.2.2.2.2.2.2.2.1

private theorem ec53842_526_1_7500 :
    ∀ (s : Nat) (p : Nat.Primes), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6747 s) (ec53842_526_1_6761 s p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6747 s) (ec53842_526_1_6761 s p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6747 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6761 s p))) :=
  fun (s : Nat) (p : Nat.Primes) ↦ (ec53842_526_1_7283 s p).2.2.2.2.2.2.2.2.2.2.1

private theorem ec53842_526_1_7501 :
    ∀ (p : Nat.Primes), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_1638) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6554 p)) :=
  fun (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec53842_526_1_1638 (ec53842_526_1_6554 p) (ec53842_526_1_7171 p) ec53842_526_1_6342

private theorem ec53842_526_1_7503 :
    ∀ (s : Nat) (B : Real), @Eq Real (ec53842_526_1_6451 s B) (ec53842_526_1_6664 s B) :=
  fun (s : Nat) (B : Real) ↦ @ec53842_526_1_29 (ec53842_526_1_6451 s) (ec53842_526_1_6664 s) (@ec53842_526_1_170 (OAI.NumberTheory.Transcendence.MixedTate.Kalman.precision s) (ec53842_526_1_6589 s) ec53842_526_1_473 (OAI.NumberTheory.Transcendence.MixedTate.Kalman.precision_def s)) B

private theorem ec53842_526_1_7504 :
    ∀ (s : Nat) (p : Nat.Primes), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6998 s p) → @LE.le Real Real.instLE (ec53842_526_1_6998 s p) (ec53842_526_1_6987 s p) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6987 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6998 s p) (ec53842_526_1_6987 s p)

private theorem ec53842_526_1_7509 :
    ∀ (s : Nat) (p : Nat.Primes), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_6444 p) (ec53842_526_1_6449 s)) :=
  fun (s : Nat) (p : Nat.Primes) ↦ (ec53842_526_1_6903 s p).1 (ec53842_526_1_7160 p)

private theorem ec53842_526_1_7517 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_1246 (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6523 s)) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_1490 (nat_lit 1) (ec53842_526_1_6523 s) (ec53842_526_1_7323 s genericMarker)

private theorem ec53842_526_1_7528 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec53842_526_1_2272 (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_6522 s)) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_6689 s (ec53842_526_1_7335 s genericMarker)

private theorem ec53842_526_1_7552 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6721 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6721 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (s : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec53842_526_1_6721 s)).2.1 ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec53842_526_1_6469 s) ec53842_526_1_780).2.2.2.2.1 (ec53842_526_1_6547 s) ec53842_526_1_6344)

private theorem ec53842_526_1_7554 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6678 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6678 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (s : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec53842_526_1_6678 s)).2.1 ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec53842_526_1_6473 s) ec53842_526_1_780).2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec53842_526_1_6436 s)).1 ec53842_526_1_6344)

private theorem ec53842_526_1_7605 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_295) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_6941 s (ec53842_526_1_7364 s genericMarker)

private theorem ec53842_526_1_7660 :
    ∀ (s : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6607 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6526 s) (ec53842_526_1_6607 s) ((ec53842_526_1_6548 s).1 ec53842_526_1_6338) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec53842_526_1_6607 s) (ec53842_526_1_6526 s) (ec53842_526_1_6506 s))

private theorem ec53842_526_1_7663 :
    ∀ (s : Nat) (p : Nat.Primes), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_7219 s p) → @LE.le Real Real.instLE (ec53842_526_1_7219 s p) (ec53842_526_1_7187 s p) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_7187 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_7219 s p) (ec53842_526_1_7187 s p)

private theorem ec53842_526_1_7667 :
    ∀ (s : Nat) (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6563 s) B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6563 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B)) :=
  fun (s : Nat) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ (ec53842_526_1_6867 s B).2.2.2.2.2.2.2.2.2.2.1 (ec53842_526_1_7375 s B hB)

private theorem ec53842_526_1_7668 :
    ∀ (s : Nat) (p : Nat.Primes), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6516 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6554 p) (ec53842_526_1_6516 s)) :=
  fun (s : Nat) (p : Nat.Primes) ↦ (ec53842_526_1_7076 s p).1 (ec53842_526_1_7452 p)

private theorem ec53842_526_1_7669 :
    ∀ (s : Nat) (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6589 s) B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6589 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B)) :=
  fun (s : Nat) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ (ec53842_526_1_6811 s B).2.2.2.2.2.2.2.2.2.2.1 (ec53842_526_1_7370 s B hB)

private theorem ec53842_526_1_7670 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec53842_526_1_652 (ec53842_526_1_6990 s) ec53842_526_1_374 ec53842_526_1_3519 :=
  fun (s : Nat) ↦ ec53842_526_1_7073 s ec53842_526_1_374 (ec53842_526_1_6814 s) ec53842_526_1_3519 (ec53842_526_1_7064 s)

private theorem ec53842_526_1_7676 :
    ∀ (s : Nat) (p : Nat.Primes), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_7247 s p) → @LE.le Real Real.instLE (ec53842_526_1_7247 s p) (ec53842_526_1_7219 s p) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_7219 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_7247 s p) (ec53842_526_1_7219 s p)

private theorem ec53842_526_1_7728 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6523 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6523 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_6785 s (ec53842_526_1_6651 s (ec53842_526_1_6740 s (ec53842_526_1_7395 s genericMarker)))

private theorem ec53842_526_1_7779 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 192186960) ec53842_526_1_633 (ec53842_526_1_7105 s) ec53842_526_1_395 ec53842_526_1_3528 :=
  fun (s : Nat) ↦ ec53842_526_1_7232 s ec53842_526_1_395 (ec53842_526_1_6814 s) ec53842_526_1_3528 (ec53842_526_1_7240 s)

private theorem ec53842_526_1_7786 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real) (a : Nat), @Eq Real (ec53842_526_1_6807 s p B a) (ec53842_526_1_6639 s a) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ @ec53842_526_1_42 (ec53842_526_1_6807 s p B) (ec53842_526_1_6639 s) (@ec53842_526_1_184 (ec53842_526_1_6710 s p B) (ec53842_526_1_6602 s) ec53842_526_1_1034 (ec53842_526_1_7167 s p B))

private theorem ec53842_526_1_7808 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6523 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6523 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_6785 s (ec53842_526_1_6651 s (ec53842_526_1_1468 (ec53842_526_1_6523 s) ec53842_526_1_6333 (ec53842_526_1_1430 (nat_lit 2) (ec53842_526_1_6523 s) (ec53842_526_1_7323 s genericMarker))))

private theorem ec53842_526_1_7809 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2417851639229258349543436001200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2417851639229258349543436001200) ec53842_526_1_1076 (ec53842_526_1_7775 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2417851639229258349543436001200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2417851639229258349543436001200) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2417851639229258349543436001200) ec53842_526_1_1076 (ec53842_526_1_7775 s) d t :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 2417851639229258349543436001200) ec53842_526_1_1076 (ec53842_526_1_7775 s)

private theorem ec53842_526_1_7813 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2417851639229258349543436001200) ec53842_526_1_1076 (ec53842_526_1_7775 s) ec53842_526_1_1076 (ec53842_526_1_7775 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 2417851639229258349543436001200) ec53842_526_1_1076 (ec53842_526_1_7775 s)

private theorem ec53842_526_1_7818 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2417851639229258349543436001200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2417851639229258349543436001200) ec53842_526_1_1076 (ec53842_526_1_7775 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2417851639229258349543436001200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2417851639229258349543436001200) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2417851639229258349543436001200) ec53842_526_1_1076 (ec53842_526_1_7775 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_1076 d) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 2417851639229258349543436001200) ec53842_526_1_1076 (ec53842_526_1_7775 s)

private theorem ec53842_526_1_7820 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2417851639229258349543436001200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2417851639229258349543436001200) ec53842_526_1_1076 (ec53842_526_1_7775 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2417851639229258349543436001200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2417851639229258349543436001200) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2417851639229258349543436001200) ec53842_526_1_1076 (ec53842_526_1_7775 s)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_1076 d) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 2417851639229258349543436001200) ec53842_526_1_1076 (ec53842_526_1_7775 s)

private theorem ec53842_526_1_7825 :
    ∀ (s : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7824 s) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7824 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53842_526_1_7824 s)

private theorem ec53842_526_1_7826 :
    ∀ (s k : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7824 s) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7824 s) (Nat.mul (Nat.succ n) k) s_1 :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53842_526_1_7824 s)

private theorem ec53842_526_1_7827 :
    ∀ (s : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7824 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7824 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53842_526_1_7824 s)

private theorem ec53842_526_1_7839 :
    ∀ (s k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7824 s) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7824 s) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7824 s) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53842_526_1_7824 s)

private theorem ec53842_526_1_7840 :
    ∀ (s : Nat) (p : Nat.Primes), @LE.le Real Real.instLE (ec53842_526_1_7219 s p) (ec53842_526_1_7187 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec53842_526_1_7187 s p) (ec53842_526_1_7219 s p) (ec53842_526_1_7150 s p)

private theorem ec53842_526_1_7845 :
    ∀ (s : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7824 s) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7824 s) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7824 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec53842_526_1_7824 s)

private theorem ec53842_526_1_7846 :
    ∀ (s : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7824 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7824 s) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7824 s) (Nat.add k l) Bool.true :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53842_526_1_7824 s)

private theorem ec53842_526_1_7849 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6480 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_1638) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6480 s))) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_7036 s (ec53842_526_1_6743 s (ec53842_526_1_6942 s (ec53842_526_1_7364 s genericMarker)))

private theorem ec53842_526_1_7851 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_7187 s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_7219 s p)) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec53842_526_1_7187 s p) (ec53842_526_1_7219 s p) (ec53842_526_1_7150 s p)

private theorem ec53842_526_1_7854 :
    ∀ (s : Nat), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_526_1_6607 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_526_1_6747 s))) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec53842_526_1_6607 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec53842_526_1_6747 s)) :=
  fun (s : Nat) ↦ ec53842_526_1_355 (ec53842_526_1_6607 s) (ec53842_526_1_6747 s) (ec53842_526_1_7660 s)

private theorem ec53842_526_1_7863 :
    ∀ (s n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7824 s) ec53842_526_1_335 ec53842_526_1_1273 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7824 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53842_526_1_335) (Nat.mul n ec53842_526_1_1273) :=
  fun (s : Nat) ↦ ec53842_526_1_7825 s ec53842_526_1_335 ec53842_526_1_1273

private theorem ec53842_526_1_7878 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec53842_526_1_652 (ec53842_526_1_6990 s) ec53842_526_1_245 ec53842_526_1_1852 :=
  fun (s : Nat) ↦ ec53842_526_1_7073 s ec53842_526_1_245 ec53842_526_1_1638 ec53842_526_1_1852 (ec53842_526_1_7670 s)

private theorem ec53842_526_1_7921 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Nat (ec53842_526_1_422 (ec53842_526_1_6440 s p) (OAI.NumberTheory.Transcendence.MixedTate.Kalman.extra s)) (ec53842_526_1_6759 s p (ec53842_526_1_6725 s)) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @congr Nat Nat (ec53842_526_1_422 (ec53842_526_1_6440 s p)) (ec53842_526_1_6759 s p) (OAI.NumberTheory.Transcendence.MixedTate.Kalman.extra s) (ec53842_526_1_6725 s) (@congrArg Nat (Nat → Nat) (ec53842_526_1_6440 s p) (ec53842_526_1_6719 s p) ec53842_526_1_422 (ec53842_526_1_7040 s p)) (OAI.NumberTheory.Transcendence.MixedTate.Kalman.extra_def s)

private theorem ec53842_526_1_7962 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_464 (ec53842_526_1_7377 s) ec53842_526_1_186 (ec53842_526_1_7303 s) :=
  fun (s : Nat) ↦ ec53842_526_1_7406 s ec53842_526_1_186 ec53842_526_1_563 (ec53842_526_1_7303 s) (ec53842_526_1_7416 s)

private theorem ec53842_526_1_7966 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_464 (ec53842_526_1_7377 s)) ec53842_526_1_563 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_464 ec53842_526_1_186) :=
  fun (s : Nat) ↦ ec53842_526_1_7425 s ec53842_526_1_186 ec53842_526_1_563 (ec53842_526_1_7303 s) (ec53842_526_1_7416 s)

private theorem ec53842_526_1_7972 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 635007951189246000008) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 635007951189246000008) ec53842_526_1_1460 (ec53842_526_1_7954 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 635007951189246000008) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 635007951189246000008) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 635007951189246000008) ec53842_526_1_1460 (ec53842_526_1_7954 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_1460 d) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 635007951189246000008) ec53842_526_1_1460 (ec53842_526_1_7954 s)

private theorem ec53842_526_1_7976 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 635007951189246000008) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 635007951189246000008) ec53842_526_1_1460 (ec53842_526_1_7954 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 635007951189246000008) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 635007951189246000008) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 635007951189246000008) ec53842_526_1_1460 (ec53842_526_1_7954 s) d t :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 635007951189246000008) ec53842_526_1_1460 (ec53842_526_1_7954 s)

private theorem ec53842_526_1_7977 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 635007951189246000008) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 635007951189246000008) ec53842_526_1_1460 (ec53842_526_1_7954 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 635007951189246000008) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 635007951189246000008) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 635007951189246000008) ec53842_526_1_1460 (ec53842_526_1_7954 s)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_1460 d) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 635007951189246000008) ec53842_526_1_1460 (ec53842_526_1_7954 s)

private theorem ec53842_526_1_7981 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 635007951189246000008) ec53842_526_1_1460 (ec53842_526_1_7954 s) ec53842_526_1_1460 (ec53842_526_1_7954 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 635007951189246000008) ec53842_526_1_1460 (ec53842_526_1_7954 s)

private theorem ec53842_526_1_7989 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 192186960) ec53842_526_1_633 (ec53842_526_1_7105 s) ec53842_526_1_185 ec53842_526_1_1850 :=
  fun (s : Nat) ↦ ec53842_526_1_7232 s ec53842_526_1_185 ec53842_526_1_1638 ec53842_526_1_1850 (ec53842_526_1_7779 s)

private theorem ec53842_526_1_7997 :
    ∀ (s : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7970 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7970 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53842_526_1_7970 s)

private theorem ec53842_526_1_7998 :
    ∀ (s : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7970 s) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7970 s) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7970 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec53842_526_1_7970 s)

private theorem ec53842_526_1_7999 :
    ∀ (s k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7970 s) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7970 s) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7970 s) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53842_526_1_7970 s)

private theorem ec53842_526_1_8000 :
    ∀ (s k : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7970 s) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7970 s) (Nat.mul (Nat.succ n) k) s_1 :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53842_526_1_7970 s)

private theorem ec53842_526_1_8002 :
    ∀ (s : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7970 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7970 s) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7970 s) (Nat.add k l) Bool.true :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53842_526_1_7970 s)

private theorem ec53842_526_1_8003 :
    ∀ (s : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7970 s) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7970 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53842_526_1_7970 s)

private theorem ec53842_526_1_8004 :
    ∀ (s : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7970 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7970 s) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7970 s) (Nat.add k l) Bool.false :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec53842_526_1_7970 s)

private theorem ec53842_526_1_8015 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_186 (ec53842_526_1_7418 s B) ec53842_526_1_94 (ec53842_526_1_7063 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_462 (ec53842_526_1_7418 s B) ec53842_526_1_94 (ec53842_526_1_6750 s B) (ec53842_526_1_7063 s B) (ec53842_526_1_7447 s B)

private theorem ec53842_526_1_8017 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec53842_526_1_652 (ec53842_526_1_6990 s) ec53842_526_1_133 ec53842_526_1_999 :=
  fun (s : Nat) ↦ ec53842_526_1_7073 s ec53842_526_1_133 ec53842_526_1_513 ec53842_526_1_999 (ec53842_526_1_7878 s)

private theorem ec53842_526_1_8037 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6554 p) (ec53842_526_1_6516 s)) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) ↦ ec53842_526_1_7668 s p (ec53842_526_1_6926 s (ec53842_526_1_7474 s genericMarker))

private theorem ec53842_526_1_8148 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @Eq Real (ec53842_526_1_140 (ec53842_526_1_6583 s p B)) (ec53842_526_1_140 (ec53842_526_1_7153 s p)) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ @ec53842_526_1_80 (ec53842_526_1_6583 s p B) (ec53842_526_1_7153 s p) ec53842_526_1_140 (ec53842_526_1_7921 s p)

private theorem ec53842_526_1_8187 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec53842_526_1_652 (ec53842_526_1_6990 s)) ec53842_526_1_335 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_652 (nat_lit 1)) :=
  fun (s : Nat) ↦ ec53842_526_1_7072 s (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 83888720)) (ec53842_526_1_8017 s)

private theorem ec53842_526_1_8191 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 192186960) ec53842_526_1_633 (ec53842_526_1_7105 s) ec53842_526_1_96 ec53842_526_1_791 :=
  fun (s : Nat) ↦ ec53842_526_1_7232 s ec53842_526_1_96 ec53842_526_1_513 ec53842_526_1_791 (ec53842_526_1_7989 s)

private theorem ec53842_526_1_8193 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200335566221169385594152550500) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2535301200335566221169385594152550500) ec53842_526_1_1666 (ec53842_526_1_8177 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169385594152550500) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2535301200335566221169385594152550500) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2535301200335566221169385594152550500) ec53842_526_1_1666 (ec53842_526_1_8177 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_1666 d) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 2535301200335566221169385594152550500) ec53842_526_1_1666 (ec53842_526_1_8177 s)

private theorem ec53842_526_1_8202 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200335566221169385594152550500) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2535301200335566221169385594152550500) ec53842_526_1_1666 (ec53842_526_1_8177 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169385594152550500) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2535301200335566221169385594152550500) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2535301200335566221169385594152550500) ec53842_526_1_1666 (ec53842_526_1_8177 s)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_1666 d) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 2535301200335566221169385594152550500) ec53842_526_1_1666 (ec53842_526_1_8177 s)

private theorem ec53842_526_1_8203 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2535301200335566221169385594152550500) ec53842_526_1_1666 (ec53842_526_1_8177 s) ec53842_526_1_1666 (ec53842_526_1_8177 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 2535301200335566221169385594152550500) ec53842_526_1_1666 (ec53842_526_1_8177 s)

private theorem ec53842_526_1_8204 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200335566221169385594152550500) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2535301200335566221169385594152550500) ec53842_526_1_1666 (ec53842_526_1_8177 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169385594152550500) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2535301200335566221169385594152550500) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2535301200335566221169385594152550500) ec53842_526_1_1666 (ec53842_526_1_8177 s) d t :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 2535301200335566221169385594152550500) ec53842_526_1_1666 (ec53842_526_1_8177 s)

private theorem ec53842_526_1_8205 :
    ∀ (s : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8200 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8200 s) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8200 s) (Nat.add k l) Bool.true :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53842_526_1_8200 s)

private theorem ec53842_526_1_8207 :
    ∀ (s : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8200 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8200 s) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8200 s) (Nat.add k l) Bool.false :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec53842_526_1_8200 s)

private theorem ec53842_526_1_8210 :
    ∀ (s k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8200 s) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8200 s) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8200 s) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53842_526_1_8200 s)

private theorem ec53842_526_1_8212 :
    ∀ (s : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8200 s) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8200 s) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8200 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec53842_526_1_8200 s)

private theorem ec53842_526_1_8213 :
    ∀ (s : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8200 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8200 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53842_526_1_8200 s)

private theorem ec53842_526_1_8215 :
    ∀ (s : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8200 s) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8200 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53842_526_1_8200 s)

private theorem ec53842_526_1_8218 :
    ∀ (s k : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8200 s) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8200 s) (Nat.mul (Nat.succ n) k) s_1 :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53842_526_1_8200 s)

private theorem ec53842_526_1_8227 :
    ∀ (s n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8200 s) ec53842_526_1_335 ec53842_526_1_1982 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8200 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53842_526_1_335) (Nat.mul n ec53842_526_1_1982) :=
  fun (s : Nat) ↦ ec53842_526_1_8215 s ec53842_526_1_335 ec53842_526_1_1982

private theorem ec53842_526_1_8271 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 967140655691703339817371601500) ec53842_526_1_1800 (ec53842_526_1_8253 s p) ec53842_526_1_1800 (ec53842_526_1_8253 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 967140655691703339817371601500) ec53842_526_1_1800 (ec53842_526_1_8253 s p)

private theorem ec53842_526_1_8272 :
    ∀ (s : Nat) (p : Nat.Primes) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 967140655691703339817371601500) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 967140655691703339817371601500) ec53842_526_1_1800 (ec53842_526_1_8253 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 967140655691703339817371601500) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 967140655691703339817371601500) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 967140655691703339817371601500) ec53842_526_1_1800 (ec53842_526_1_8253 s p) d t :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 967140655691703339817371601500) ec53842_526_1_1800 (ec53842_526_1_8253 s p)

private theorem ec53842_526_1_8288 :
    ∀ (s : Nat) (p : Nat.Primes) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 967140655691703339817371601500) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 967140655691703339817371601500) ec53842_526_1_1800 (ec53842_526_1_8253 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 967140655691703339817371601500) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 967140655691703339817371601500) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 967140655691703339817371601500) ec53842_526_1_1800 (ec53842_526_1_8253 s p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_1800 d) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 967140655691703339817371601500) ec53842_526_1_1800 (ec53842_526_1_8253 s p)

private theorem ec53842_526_1_8290 :
    ∀ (s : Nat) (p : Nat.Primes) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 967140655691703339817371601500) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 967140655691703339817371601500) ec53842_526_1_1800 (ec53842_526_1_8253 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 967140655691703339817371601500) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 967140655691703339817371601500) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 967140655691703339817371601500) ec53842_526_1_1800 (ec53842_526_1_8253 s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_1800 d) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 967140655691703339817371601500) ec53842_526_1_1800 (ec53842_526_1_8253 s p)

private theorem ec53842_526_1_8296 :
    ∀ (s : Nat) (p : Nat.Primes) (k : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8292 s p) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8292 s p) (Nat.mul (Nat.succ n) k) s_1 :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53842_526_1_8292 s p)

private theorem ec53842_526_1_8298 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8292 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53842_526_1_8292 s p)

private theorem ec53842_526_1_8301 :
    ∀ (s : Nat) (p : Nat.Primes) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8292 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8292 s p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8292 s p) (Nat.add k l) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53842_526_1_8292 s p)

private theorem ec53842_526_1_8304 :
    ∀ (s : Nat) (p : Nat.Primes) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8292 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8292 s p) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8292 s p) (Nat.add k l) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec53842_526_1_8292 s p)

private theorem ec53842_526_1_8306 :
    ∀ (s : Nat) (p : Nat.Primes) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8292 s p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8292 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53842_526_1_8292 s p)

private theorem ec53842_526_1_8307 :
    ∀ (s : Nat) (p : Nat.Primes) (k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8292 s p) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8292 s p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8292 s p) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53842_526_1_8292 s p)

private theorem ec53842_526_1_8309 :
    ∀ (s : Nat) (p : Nat.Primes) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8292 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8292 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53842_526_1_8292 s p)

private theorem ec53842_526_1_8312 :
    ∀ (s : Nat) (p : Nat.Primes) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8292 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8292 s p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8292 s p) (Nat.add k l) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53842_526_1_8292 s p)

private theorem ec53842_526_1_8313 :
    ∀ (s : Nat) (p : Nat.Primes) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8292 s p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8292 s p) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8292 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec53842_526_1_8292 s p)

private theorem ec53842_526_1_8320 :
    ∀ (s : Nat) (p : Nat.Primes) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8292 s p) ec53842_526_1_335 ec53842_526_1_1895 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8292 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53842_526_1_335) (Nat.mul n ec53842_526_1_1895) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8306 s p ec53842_526_1_335 ec53842_526_1_1895

private theorem ec53842_526_1_8324 :
    ∀ (s : Nat) (p : Nat.Primes) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8292 s p) ec53842_526_1_1638 ec53842_526_1_2474 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8292 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53842_526_1_1638) (Nat.mul n ec53842_526_1_2474) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8306 s p ec53842_526_1_1638 ec53842_526_1_2474

private theorem ec53842_526_1_8340 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_464 (ec53842_526_1_7377 s)) (ec53842_526_1_6607 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_464 ec53842_526_1_94) :=
  fun (s : Nat) ↦ ec53842_526_1_7425 s ec53842_526_1_94 (ec53842_526_1_6607 s) (ec53842_526_1_6983 s) (ec53842_526_1_7962 s)

private theorem ec53842_526_1_8346 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @Eq Real (ec53842_526_1_473 (ec53842_526_1_6863 s p B) (ec53842_526_1_6550 s p B)) (ec53842_526_1_6857 s (ec53842_526_1_6802 s B)) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ @ec53842_526_1_104 (ec53842_526_1_473 (ec53842_526_1_6863 s p B)) (ec53842_526_1_6857 s) (ec53842_526_1_6550 s p B) (ec53842_526_1_6802 s B) (@ec53842_526_1_170 (ec53842_526_1_6863 s p B) (ec53842_526_1_6783 s) ec53842_526_1_473 (ec53842_526_1_7786 s p B ec53842_526_1_302)) (ec53842_526_1_6441 s B)

private theorem ec53842_526_1_8360 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_464 (ec53842_526_1_7377 s) ec53842_526_1_94 (ec53842_526_1_6983 s) :=
  fun (s : Nat) ↦ ec53842_526_1_7406 s ec53842_526_1_94 (ec53842_526_1_6607 s) (ec53842_526_1_6983 s) (ec53842_526_1_7962 s)

private theorem ec53842_526_1_8407 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 192186960) ec53842_526_1_633 (ec53842_526_1_7105 s)) ec53842_526_1_335 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_633 (nat_lit 1)) :=
  fun (s : Nat) ↦ ec53842_526_1_7223 s (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 192186960)) (ec53842_526_1_8191 s)

private theorem ec53842_526_1_8590 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7052 s) (Nat.mul (Nat.succ (nat_lit 20971071)) ec53842_526_1_1167) Bool.true :=
  fun (s : Nat) ↦ ec53842_526_1_7098 s ec53842_526_1_1167 Bool.true (nat_lit 20971071) (ec53842_526_1_7133 s OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 (nat_lit 0) ec53842_526_1_918 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53842_526_1_7052 s)) (ec53842_526_1_8187 s) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)

private theorem ec53842_526_1_8594 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_464 (ec53842_526_1_7377 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53842_526_1_6747 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_464 (nat_lit 1)) :=
  fun (s : Nat) ↦ ec53842_526_1_7436 s (nat_lit 1) (ec53842_526_1_6747 s) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec53842_526_1_8360 s)

private theorem ec53842_526_1_8601 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2417851639229258349543436001200) ec53842_526_1_1076 (ec53842_526_1_7775 s) ec53842_526_1_800 (ec53842_526_1_7650 s) :=
  fun (s : Nat) ↦ ec53842_526_1_7809 s ec53842_526_1_800 (ec53842_526_1_6726 s) (ec53842_526_1_7650 s) (ec53842_526_1_7813 s)

private theorem ec53842_526_1_8657 :
    ∀ (s : Nat), @Eq Real (ec53842_526_1_6678 s) (ec53842_526_1_6597 s) :=
  fun (s : Nat) ↦ ec53842_526_1_1706 (ec53842_526_1_6473 s) (ec53842_526_1_6472 s) (ec53842_526_1_6678 s) (ec53842_526_1_6597 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec53842_526_1_2155 (ec53842_526_1_6473 s)) (ec53842_526_1_6678 s) (ec53842_526_1_6798 s) (ec53842_526_1_1719 (ec53842_526_1_6473 s) ec53842_526_1_2556 (ec53842_526_1_6701 s) (ec53842_526_1_6798 s) ec53842_526_1_1711 (ec53842_526_1_6560 s) (ec53842_526_1_2134 (ec53842_526_1_6701 s) (ec53842_526_1_6701 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec53842_526_1_6701 s)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec53842_526_1_6473 s) ec53842_526_1_1638 (ec53842_526_1_6701 s) ec53842_526_1_2556 (ec53842_526_1_6798 s) (ec53842_526_1_6560 s) ec53842_526_1_1711 (ec53842_526_1_1715 (ec53842_526_1_6701 s) ec53842_526_1_335 (ec53842_526_1_6701 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec53842_526_1_6701 s))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec53842_526_1_6597 s)) (ec53842_526_1_6438 s)

private theorem ec53842_526_1_8658 :
    ∀ (s : Nat), @Eq Real (ec53842_526_1_6721 s) (ec53842_526_1_6574 s) :=
  fun (s : Nat) ↦ ec53842_526_1_1706 (ec53842_526_1_6469 s) (ec53842_526_1_6480 s) (ec53842_526_1_6721 s) (ec53842_526_1_6574 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec53842_526_1_2155 (ec53842_526_1_6469 s)) (ec53842_526_1_6721 s) (ec53842_526_1_6752 s) (ec53842_526_1_1719 (ec53842_526_1_6469 s) ec53842_526_1_2556 (ec53842_526_1_6638 s) (ec53842_526_1_6752 s) ec53842_526_1_1711 (ec53842_526_1_6603 s) (ec53842_526_1_2134 (ec53842_526_1_6638 s) (ec53842_526_1_6638 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec53842_526_1_6638 s)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec53842_526_1_6469 s) ec53842_526_1_1638 (ec53842_526_1_6638 s) ec53842_526_1_2556 (ec53842_526_1_6752 s) (ec53842_526_1_6603 s) ec53842_526_1_1711 (ec53842_526_1_1715 (ec53842_526_1_6638 s) ec53842_526_1_335 (ec53842_526_1_6638 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec53842_526_1_6638 s))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec53842_526_1_6574 s)) (ec53842_526_1_6437 s)

private theorem ec53842_526_1_8664 :
    ∀ (s : Nat), @LT.lt Real Real.instLT ec53842_526_1_537 (ec53842_526_1_6814 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7052 s) (Nat.add ec53842_526_1_1144 ec53842_526_1_1438) Bool.true :=
  fun (s : Nat) ↦ ec53842_526_1_7133 s ec53842_526_1_537 (ec53842_526_1_6814 s) ec53842_526_1_1144 ec53842_526_1_1438 (ec53842_526_1_7085 s ec53842_526_1_335 ec53842_526_1_1012 (nat_lit 2097152) (ec53842_526_1_7067 s (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 83888720)) (ec53842_526_1_8017 s))) (ec53842_526_1_7072 s ec53842_526_1_374 (ec53842_526_1_6814 s) ec53842_526_1_3519 (ec53842_526_1_7064 s))

private theorem ec53842_526_1_8679 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6721 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6574 s)) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec53842_526_1_6721 s) (ec53842_526_1_6574 s) (ec53842_526_1_8658 s)

private theorem ec53842_526_1_8680 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6678 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6597 s)) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec53842_526_1_6678 s) (ec53842_526_1_6597 s) (ec53842_526_1_8657 s)

private theorem ec53842_526_1_8710 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 635007951189246000008) ec53842_526_1_1460 (ec53842_526_1_7954 s) ec53842_526_1_1261 (ec53842_526_1_7866 s) :=
  fun (s : Nat) ↦ ec53842_526_1_7976 s ec53842_526_1_1261 (ec53842_526_1_6703 s) (ec53842_526_1_7866 s) (ec53842_526_1_7981 s)

private theorem ec53842_526_1_8779 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2417851639229258349543436001200) ec53842_526_1_1076 (ec53842_526_1_7775 s)) (ec53842_526_1_6523 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_1076 ec53842_526_1_594) :=
  fun (s : Nat) ↦ ec53842_526_1_7820 s ec53842_526_1_594 (ec53842_526_1_6523 s) (ec53842_526_1_7543 s) (ec53842_526_1_8601 s)

private theorem ec53842_526_1_8783 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2417851639229258349543436001200) ec53842_526_1_1076 (ec53842_526_1_7775 s) ec53842_526_1_594 (ec53842_526_1_7543 s) :=
  fun (s : Nat) ↦ ec53842_526_1_7809 s ec53842_526_1_594 (ec53842_526_1_6523 s) (ec53842_526_1_7543 s) (ec53842_526_1_8601 s)

private theorem ec53842_526_1_8795 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec53842_526_1_652 (ec53842_526_1_6990 s)) ec53842_526_1_4918 Bool.true → @LT.lt Real Real.instLT ec53842_526_1_2433 (ec53842_526_1_6814 s) :=
  fun (s : Nat) ↦ ec53842_526_1_935 (ec53842_526_1_6990 s) ec53842_526_1_4918 ec53842_526_1_2433 (ec53842_526_1_6814 s) ec53842_526_1_2300 ec53842_526_1_1406 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec53842_526_1_7052 s) ec53842_526_1_513 ec53842_526_1_1774 ec53842_526_1_1211 ec53842_526_1_1424 (ec53842_526_1_7072 s ec53842_526_1_133 ec53842_526_1_513 ec53842_526_1_999 (ec53842_526_1_7878 s)) (ec53842_526_1_7081 s ec53842_526_1_1638 ec53842_526_1_1286 (nat_lit 64) (ec53842_526_1_7072 s ec53842_526_1_245 ec53842_526_1_1638 ec53842_526_1_1852 (ec53842_526_1_7670 s)))) (ec53842_526_1_7067 s ec53842_526_1_374 (ec53842_526_1_6814 s) ec53842_526_1_3519 (ec53842_526_1_7064 s)) (nat_lit 9) (@Eq.refl Bool Bool.true)

private theorem ec53842_526_1_8827 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7605903601369376409392542387904087600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7605903601369376409392542387904087600) ec53842_526_1_3327 (ec53842_526_1_8796 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904087600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7605903601369376409392542387904087600) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7605903601369376409392542387904087600) ec53842_526_1_3327 (ec53842_526_1_8796 s B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_3327 d) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 7605903601369376409392542387904087600) ec53842_526_1_3327 (ec53842_526_1_8796 s B)

private theorem ec53842_526_1_8829 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7605903601369376409392542387904087600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7605903601369376409392542387904087600) ec53842_526_1_3327 (ec53842_526_1_8796 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904087600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7605903601369376409392542387904087600) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7605903601369376409392542387904087600) ec53842_526_1_3327 (ec53842_526_1_8796 s B) d t :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 7605903601369376409392542387904087600) ec53842_526_1_3327 (ec53842_526_1_8796 s B)

private theorem ec53842_526_1_8830 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7605903601369376409392542387904087600) ec53842_526_1_3327 (ec53842_526_1_8796 s B) ec53842_526_1_3327 (ec53842_526_1_8796 s B) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 7605903601369376409392542387904087600) ec53842_526_1_3327 (ec53842_526_1_8796 s B)

private theorem ec53842_526_1_8831 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7605903601369376409392542387904087600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7605903601369376409392542387904087600) ec53842_526_1_3327 (ec53842_526_1_8796 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904087600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7605903601369376409392542387904087600) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7605903601369376409392542387904087600) ec53842_526_1_3327 (ec53842_526_1_8796 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_3327 d) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 7605903601369376409392542387904087600) ec53842_526_1_3327 (ec53842_526_1_8796 s B)

private theorem ec53842_526_1_8832 :
    ∀ (s : Nat) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8828 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8828 s B) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8828 s B) (Nat.add k l) Bool.false :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec53842_526_1_8828 s B)

private theorem ec53842_526_1_8833 :
    ∀ (s : Nat) (B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8828 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8828 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53842_526_1_8828 s B)

private theorem ec53842_526_1_8834 :
    ∀ (s : Nat) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8828 s B) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8828 s B) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8828 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec53842_526_1_8828 s B)

private theorem ec53842_526_1_8835 :
    ∀ (s : Nat) (B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8828 s B) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8828 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53842_526_1_8828 s B)

private theorem ec53842_526_1_8836 :
    ∀ (s : Nat) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8828 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8828 s B) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8828 s B) (Nat.add k l) Bool.true :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53842_526_1_8828 s B)

private theorem ec53842_526_1_8837 :
    ∀ (s : Nat) (B : Real) (k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8828 s B) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8828 s B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8828 s B) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53842_526_1_8828 s B)

private theorem ec53842_526_1_8839 :
    ∀ (s : Nat) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8828 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8828 s B) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8828 s B) (Nat.add k l) Bool.false :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec53842_526_1_8828 s B)

private theorem ec53842_526_1_8840 :
    ∀ (s : Nat) (B : Real) (k : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8828 s B) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8828 s B) (Nat.mul (Nat.succ n) k) s_1 :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53842_526_1_8828 s B)

private theorem ec53842_526_1_8841 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8828 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53842_526_1_8828 s B)

private theorem ec53842_526_1_8842 :
    ∀ (s : Nat) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8828 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8828 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8828 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec53842_526_1_8828 s B)

private theorem ec53842_526_1_8854 :
    ∀ (s : Nat) (B : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8828 s B) ec53842_526_1_335 ec53842_526_1_3432 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8828 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53842_526_1_335) (Nat.mul n ec53842_526_1_3432) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8835 s B ec53842_526_1_335 ec53842_526_1_3432

private theorem ec53842_526_1_8870 :
    ∀ (s : Nat) (p : Nat.Primes) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2701680341736413912086309326251636300) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2701680341736413912086309326251636300) ec53842_526_1_3191 (ec53842_526_1_8863 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2701680341736413912086309326251636300) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2701680341736413912086309326251636300) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2701680341736413912086309326251636300) ec53842_526_1_3191 (ec53842_526_1_8863 s p) d t :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 2701680341736413912086309326251636300) ec53842_526_1_3191 (ec53842_526_1_8863 s p)

private theorem ec53842_526_1_8873 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2701680341736413912086309326251636300) ec53842_526_1_3191 (ec53842_526_1_8863 s p) ec53842_526_1_3191 (ec53842_526_1_8863 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 2701680341736413912086309326251636300) ec53842_526_1_3191 (ec53842_526_1_8863 s p)

private theorem ec53842_526_1_8876 :
    ∀ (s : Nat) (p : Nat.Primes) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2701680341736413912086309326251636300) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2701680341736413912086309326251636300) ec53842_526_1_3191 (ec53842_526_1_8863 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2701680341736413912086309326251636300) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2701680341736413912086309326251636300) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2701680341736413912086309326251636300) ec53842_526_1_3191 (ec53842_526_1_8863 s p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_3191 d) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 2701680341736413912086309326251636300) ec53842_526_1_3191 (ec53842_526_1_8863 s p)

private theorem ec53842_526_1_8878 :
    ∀ (s : Nat) (p : Nat.Primes) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2701680341736413912086309326251636300) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2701680341736413912086309326251636300) ec53842_526_1_3191 (ec53842_526_1_8863 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2701680341736413912086309326251636300) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2701680341736413912086309326251636300) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2701680341736413912086309326251636300) ec53842_526_1_3191 (ec53842_526_1_8863 s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_3191 d) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 2701680341736413912086309326251636300) ec53842_526_1_3191 (ec53842_526_1_8863 s p)

private theorem ec53842_526_1_8880 :
    ∀ (s : Nat) (p : Nat.Primes) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8877 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8877 s p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8877 s p) (Nat.add k l) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53842_526_1_8877 s p)

private theorem ec53842_526_1_8881 :
    ∀ (s : Nat) (p : Nat.Primes) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8877 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8877 s p) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8877 s p) (Nat.add k l) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec53842_526_1_8877 s p)

private theorem ec53842_526_1_8882 :
    ∀ (s : Nat) (p : Nat.Primes) (k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8877 s p) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8877 s p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8877 s p) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53842_526_1_8877 s p)

private theorem ec53842_526_1_8884 :
    ∀ (s : Nat) (p : Nat.Primes) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8877 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8877 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53842_526_1_8877 s p)

private theorem ec53842_526_1_8885 :
    ∀ (s : Nat) (p : Nat.Primes) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8877 s p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8877 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53842_526_1_8877 s p)

private theorem ec53842_526_1_8887 :
    ∀ (s : Nat) (p : Nat.Primes) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8877 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8877 s p) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8877 s p) (Nat.add k l) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec53842_526_1_8877 s p)

private theorem ec53842_526_1_8888 :
    ∀ (s : Nat) (p : Nat.Primes) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8877 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8877 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8877 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec53842_526_1_8877 s p)

private theorem ec53842_526_1_8891 :
    ∀ (s : Nat) (p : Nat.Primes) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8877 s p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8877 s p) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8877 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec53842_526_1_8877 s p)

private theorem ec53842_526_1_8892 :
    ∀ (s : Nat) (p : Nat.Primes) (k : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8877 s p) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8877 s p) (Nat.mul (Nat.succ n) k) s_1 :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53842_526_1_8877 s p)

private theorem ec53842_526_1_8897 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8877 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53842_526_1_8877 s p)

private theorem ec53842_526_1_8899 :
    ∀ (s : Nat) (p : Nat.Primes) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8877 s p) ec53842_526_1_335 ec53842_526_1_3297 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8877 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53842_526_1_335) (Nat.mul n ec53842_526_1_3297) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8885 s p ec53842_526_1_335 ec53842_526_1_3297

private theorem ec53842_526_1_8901 :
    ∀ (s : Nat) (p : Nat.Primes) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8877 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53842_526_1_6523 s)) ec53842_526_1_3907 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8877 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (ec53842_526_1_6523 s))) (Nat.mul n ec53842_526_1_3907) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8884 s p (ec53842_526_1_6523 s) ec53842_526_1_3907

private theorem ec53842_526_1_8904 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2535301200335566221169385594152550500) ec53842_526_1_1666 (ec53842_526_1_8177 s) ec53842_526_1_1571 (ec53842_526_1_8078 s) :=
  fun (s : Nat) ↦ ec53842_526_1_8204 s ec53842_526_1_1571 (ec53842_526_1_6726 s) (ec53842_526_1_8078 s) (ec53842_526_1_8203 s)

private theorem ec53842_526_1_8909 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (ec53842_526_1_6987 s p) (ec53842_526_1_6998 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec53842_526_1_6554 p) (ec53842_526_1_6528 s) (ec53842_526_1_6516 s) (ec53842_526_1_6987 s p) (ec53842_526_1_6998 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec53842_526_1_6713 p (ec53842_526_1_6528 s)) (ec53842_526_1_6987 s p) (ec53842_526_1_7089 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec53842_526_1_6554 p) (ec53842_526_1_6528 s) (ec53842_526_1_6781 p) (ec53842_526_1_6671 s) (ec53842_526_1_7089 s p) (ec53842_526_1_6652 p) (ec53842_526_1_6587 s) (ec53842_526_1_6612 s (ec53842_526_1_6781 p) ec53842_526_1_335 (ec53842_526_1_6781 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec53842_526_1_6781 p)))) (ec53842_526_1_6559 s (ec53842_526_1_6554 p) (ec53842_526_1_6671 s) (ec53842_526_1_6781 p) (ec53842_526_1_7089 s p) (ec53842_526_1_6587 s) (ec53842_526_1_6652 p) (ec53842_526_1_6640 s (ec53842_526_1_6781 p) (ec53842_526_1_6781 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec53842_526_1_6781 p))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec53842_526_1_6998 s p)) (ec53842_526_1_6454 s)

private theorem ec53842_526_1_8923 :
    ∀ (s : Nat) (p : Nat.Primes), @LE.le Real Real.instLE (ec53842_526_1_6998 s p) (ec53842_526_1_6987 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec53842_526_1_6987 s p) (ec53842_526_1_6998 s p) (ec53842_526_1_8909 s p)

private theorem ec53842_526_1_8924 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6987 s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6998 s p)) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec53842_526_1_6987 s p) (ec53842_526_1_6998 s p) (ec53842_526_1_8909 s p)

private theorem ec53842_526_1_8928 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 967140655691703339817371601500) ec53842_526_1_1800 (ec53842_526_1_8253 s p) ec53842_526_1_1676 (ec53842_526_1_8186 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8272 s p ec53842_526_1_1676 (ec53842_526_1_6726 s) (ec53842_526_1_8186 s p) (ec53842_526_1_8271 s p)

private theorem ec53842_526_1_8930 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2417851639229258349543436001200) ec53842_526_1_1076 (ec53842_526_1_7775 s) ec53842_526_1_485 (ec53842_526_1_7208 s) :=
  fun (s : Nat) ↦ ec53842_526_1_7809 s ec53842_526_1_485 (ec53842_526_1_6717 s) (ec53842_526_1_7208 s) (ec53842_526_1_8783 s)

private theorem ec53842_526_1_8939 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 635007951189246000008) ec53842_526_1_1460 (ec53842_526_1_7954 s) ec53842_526_1_1086 (ec53842_526_1_7690 s) :=
  fun (s : Nat) ↦ ec53842_526_1_7976 s ec53842_526_1_1086 (ec53842_526_1_6866 s) (ec53842_526_1_7690 s) (ec53842_526_1_8710 s)

private theorem ec53842_526_1_9023 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2417851639229258349543436001200) ec53842_526_1_1076 (ec53842_526_1_7775 s) ec53842_526_1_195 (ec53842_526_1_7013 s) :=
  fun (s : Nat) ↦ ec53842_526_1_7809 s ec53842_526_1_195 ec53842_526_1_1638 (ec53842_526_1_7013 s) (ec53842_526_1_8930 s)

private theorem ec53842_526_1_9032 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7052 s) ec53842_526_1_3446 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7052 s) (Nat.add ec53842_526_1_3535 ec53842_526_1_3446) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) ↦ ec53842_526_1_7110 s ec53842_526_1_3535 ec53842_526_1_3446 Bool.true Bool.true (ec53842_526_1_7110 s ec53842_526_1_1514 ec53842_526_1_2568 Bool.false Bool.true (ec53842_526_1_7098 s ec53842_526_1_1349 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53842_526_1_7052 s) ec53842_526_1_513 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_1140 (nat_lit 0) (ec53842_526_1_7067 s ec53842_526_1_133 ec53842_526_1_513 ec53842_526_1_999 (ec53842_526_1_7878 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec53842_526_1_7052 s)) ec53842_526_1_1048)) (ec53842_526_1_7098 s ec53842_526_1_2400 Bool.true (nat_lit 63) (ec53842_526_1_7133 s ec53842_526_1_1786 ec53842_526_1_505 ec53842_526_1_1444 ec53842_526_1_1222 (ec53842_526_1_7085 s ec53842_526_1_1638 ec53842_526_1_1274 (nat_lit 10) (ec53842_526_1_7067 s ec53842_526_1_245 ec53842_526_1_1638 ec53842_526_1_1852 (ec53842_526_1_7670 s))) (ec53842_526_1_7081 s ec53842_526_1_335 ec53842_526_1_918 (nat_lit 7) (ec53842_526_1_8187 s)) ec53842_526_1_6331)))

private theorem ec53842_526_1_9036 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (ec53842_526_1_7219 s p) (ec53842_526_1_7247 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec53842_526_1_6747 s) (ec53842_526_1_6764 s p) (ec53842_526_1_6761 s p) (ec53842_526_1_7219 s p) (ec53842_526_1_7247 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec53842_526_1_6825 s (ec53842_526_1_6764 s p)) (ec53842_526_1_7219 s p) (ec53842_526_1_7344 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec53842_526_1_6747 s) (ec53842_526_1_6764 s p) (ec53842_526_1_6914 s) (ec53842_526_1_6936 s p) (ec53842_526_1_7344 s p) (ec53842_526_1_6858 s) (ec53842_526_1_6846 s p) (ec53842_526_1_6818 s p (ec53842_526_1_6914 s) ec53842_526_1_335 (ec53842_526_1_6914 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec53842_526_1_6914 s)))) (ec53842_526_1_6839 s p (ec53842_526_1_6747 s) (ec53842_526_1_6936 s p) (ec53842_526_1_6914 s) (ec53842_526_1_7344 s p) (ec53842_526_1_6846 s p) (ec53842_526_1_6858 s) (ec53842_526_1_6954 s p (ec53842_526_1_6914 s) (ec53842_526_1_6914 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec53842_526_1_6914 s))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec53842_526_1_7247 s p)) (ec53842_526_1_6645 s p)

private theorem ec53842_526_1_9042 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7419 s) (Nat.add ec53842_526_1_1870 ec53842_526_1_689) Bool.false :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec53842_526_1_7419 s) (ec53842_526_1_6796 s) (ec53842_526_1_6747 s) ec53842_526_1_1870 ec53842_526_1_689 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec53842_526_1_7419 s) (ec53842_526_1_6607 s) ec53842_526_1_563 ec53842_526_1_877 ec53842_526_1_1200 (ec53842_526_1_7436 s ec53842_526_1_94 (ec53842_526_1_6607 s) (ec53842_526_1_6983 s) (ec53842_526_1_7962 s)) (ec53842_526_1_7436 s ec53842_526_1_186 ec53842_526_1_563 (ec53842_526_1_7303 s) (ec53842_526_1_7416 s))) (ec53842_526_1_7425 s (nat_lit 1) (ec53842_526_1_6747 s) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec53842_526_1_8360 s)) (ec53842_526_1_6684 s)

private theorem ec53842_526_1_9046 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 635007951189246000008) ec53842_526_1_1460 (ec53842_526_1_7954 s) ec53842_526_1_816 (ec53842_526_1_7581 s) :=
  fun (s : Nat) ↦ ec53842_526_1_7976 s ec53842_526_1_816 (ec53842_526_1_6647 s) (ec53842_526_1_7581 s) (ec53842_526_1_8939 s)

private theorem ec53842_526_1_9050 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2417851639229258349543436001200) ec53842_526_1_1076 (ec53842_526_1_7775 s) ec53842_526_1_65 ec53842_526_1_995 :=
  fun (s : Nat) ↦ ec53842_526_1_7809 s ec53842_526_1_65 (ec53842_526_1_6650 s) ec53842_526_1_995 (ec53842_526_1_9023 s)

private theorem ec53842_526_1_9052 :
    ∀ (s : Nat) (p : Nat.Primes), @LE.le Real Real.instLE (ec53842_526_1_7247 s p) (ec53842_526_1_7219 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec53842_526_1_7219 s p) (ec53842_526_1_7247 s p) (ec53842_526_1_9036 s p)

private theorem ec53842_526_1_9053 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_7219 s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_7247 s p)) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec53842_526_1_7219 s p) (ec53842_526_1_7247 s p) (ec53842_526_1_9036 s p)

private theorem ec53842_526_1_9054 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2535301200335566221169385594152550500) ec53842_526_1_1666 (ec53842_526_1_8177 s) ec53842_526_1_1377 (ec53842_526_1_7974 s) :=
  fun (s : Nat) ↦ ec53842_526_1_8204 s ec53842_526_1_1377 (ec53842_526_1_6523 s) (ec53842_526_1_7974 s) (ec53842_526_1_8904 s)

private theorem ec53842_526_1_9055 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2535301200335566221169385594152550500) ec53842_526_1_1666 (ec53842_526_1_8177 s)) (ec53842_526_1_6523 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_1666 ec53842_526_1_1377) :=
  fun (s : Nat) ↦ ec53842_526_1_8202 s ec53842_526_1_1377 (ec53842_526_1_6523 s) (ec53842_526_1_7974 s) (ec53842_526_1_8904 s)

private theorem ec53842_526_1_9070 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2417851639229258349543436001200) ec53842_526_1_1076 (ec53842_526_1_7775 s)) ec53842_526_1_335 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_1076 (nat_lit 1)) :=
  fun (s : Nat) ↦ ec53842_526_1_7820 s (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2417851639229258349543436001200)) (ec53842_526_1_9050 s)

private theorem ec53842_526_1_9077 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 967140655691703339817371601500) ec53842_526_1_1800 (ec53842_526_1_8253 s p) ec53842_526_1_1537 (ec53842_526_1_8099 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8272 s p ec53842_526_1_1537 (ec53842_526_1_6523 s) (ec53842_526_1_8099 s p) (ec53842_526_1_8928 s p)

private theorem ec53842_526_1_9078 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 967140655691703339817371601500) ec53842_526_1_1800 (ec53842_526_1_8253 s p)) (ec53842_526_1_6523 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_1800 ec53842_526_1_1537) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8288 s p ec53842_526_1_1537 (ec53842_526_1_6523 s) (ec53842_526_1_8099 s p) (ec53842_526_1_8928 s p)

private theorem ec53842_526_1_9106 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 635007951189246000008) ec53842_526_1_1460 (ec53842_526_1_7954 s) ec53842_526_1_690 (ec53842_526_1_7382 s) :=
  fun (s : Nat) ↦ ec53842_526_1_7976 s ec53842_526_1_690 (ec53842_526_1_6522 s) (ec53842_526_1_7382 s) (ec53842_526_1_9046 s)

private theorem ec53842_526_1_9107 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 635007951189246000008) ec53842_526_1_1460 (ec53842_526_1_7954 s)) (ec53842_526_1_6522 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_1460 ec53842_526_1_690) :=
  fun (s : Nat) ↦ ec53842_526_1_7977 s ec53842_526_1_690 (ec53842_526_1_6522 s) (ec53842_526_1_7382 s) (ec53842_526_1_9046 s)

private theorem ec53842_526_1_9125 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2535301200335566221169385594152550500) ec53842_526_1_1666 (ec53842_526_1_8177 s) ec53842_526_1_1285 (ec53842_526_1_7952 s) :=
  fun (s : Nat) ↦ ec53842_526_1_8204 s ec53842_526_1_1285 ec53842_526_1_3673 (ec53842_526_1_7952 s) (ec53842_526_1_9054 s)

private theorem ec53842_526_1_9130 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 635007951189246000008) ec53842_526_1_1460 (ec53842_526_1_7954 s) ec53842_526_1_456 (ec53842_526_1_7199 s) :=
  fun (s : Nat) ↦ ec53842_526_1_7976 s ec53842_526_1_456 ec53842_526_1_2272 (ec53842_526_1_7199 s) (ec53842_526_1_9106 s)

private theorem ec53842_526_1_9143 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 967140655691703339817371601500) ec53842_526_1_1800 (ec53842_526_1_8253 s p) ec53842_526_1_1398 (ec53842_526_1_7993 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8272 s p ec53842_526_1_1398 (ec53842_526_1_6679 s) (ec53842_526_1_7993 s p) (ec53842_526_1_9077 s p)

private theorem ec53842_526_1_9146 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 635007951189246000008) ec53842_526_1_1460 (ec53842_526_1_7954 s) ec53842_526_1_193 (ec53842_526_1_7017 s) :=
  fun (s : Nat) ↦ ec53842_526_1_7976 s ec53842_526_1_193 ec53842_526_1_1576 (ec53842_526_1_7017 s) (ec53842_526_1_9130 s)

private theorem ec53842_526_1_9147 :
    ∀ (s : Nat) (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6890 s B) :=
  fun (s : Nat) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ ec53842_526_1_420 (ec53842_526_1_7418 s B) ec53842_526_1_2578 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6890 s B) (nat_lit 0) ec53842_526_1_418 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec53842_526_1_7448 s B)) (ec53842_526_1_7462 s B (nat_lit 1) (ec53842_526_1_6890 s B) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec53842_526_1_8015 s B)) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53842_526_1_7448 s B) ec53842_526_1_1237 ec53842_526_1_1588 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53842_526_1_7448 s B) ec53842_526_1_982 Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53842_526_1_7448 s B) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6750 s B) (nat_lit 0) ec53842_526_1_752 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53842_526_1_7448 s B)) (ec53842_526_1_7473 s B ec53842_526_1_94 (ec53842_526_1_6750 s B) (ec53842_526_1_7063 s B) (ec53842_526_1_7447 s B)) (ec53842_526_1_7370 s B hB))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec53842_526_1_7448 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec53842_526_1_6750 s B)) (ec53842_526_1_6890 s B) ec53842_526_1_916 ec53842_526_1_457 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53842_526_1_7448 s B) (ec53842_526_1_6750 s B) ec53842_526_1_730 (nat_lit 2) (ec53842_526_1_7462 s B ec53842_526_1_94 (ec53842_526_1_6750 s B) (ec53842_526_1_7063 s B) (ec53842_526_1_7447 s B))) (ec53842_526_1_7473 s B (nat_lit 1) (ec53842_526_1_6890 s B) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec53842_526_1_8015 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec53842_526_1_6890 s B) (ec53842_526_1_6750 s B) Bool.false (nat_lit 2) (nat_lit 0) (ec53842_526_1_7191 s B))))

private theorem ec53842_526_1_9155 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7605903601369376409392542387904087600) ec53842_526_1_3327 (ec53842_526_1_8796 s B) ec53842_526_1_3169 (ec53842_526_1_8778 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8829 s B ec53842_526_1_3169 (ec53842_526_1_6537 s) (ec53842_526_1_8778 s B) (ec53842_526_1_8830 s B)

private theorem ec53842_526_1_9161 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2535301200335566221169385594152550500) ec53842_526_1_1666 (ec53842_526_1_8177 s) ec53842_526_1_1220 (ec53842_526_1_7838 s) :=
  fun (s : Nat) ↦ ec53842_526_1_8204 s ec53842_526_1_1220 (ec53842_526_1_6790 s) (ec53842_526_1_7838 s) (ec53842_526_1_9125 s)

private theorem ec53842_526_1_9167 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2701680341736413912086309326251636300) ec53842_526_1_3191 (ec53842_526_1_8863 s p) ec53842_526_1_3116 (ec53842_526_1_8811 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8870 s p ec53842_526_1_3116 (ec53842_526_1_6987 s p) (ec53842_526_1_8811 s p) (ec53842_526_1_8873 s p)

private theorem ec53842_526_1_9168 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 635007951189246000008) ec53842_526_1_1460 (ec53842_526_1_7954 s) ec53842_526_1_5 ec53842_526_1_857 :=
  fun (s : Nat) ↦ ec53842_526_1_7976 s ec53842_526_1_5 (ec53842_526_1_6658 s) ec53842_526_1_857 (ec53842_526_1_9146 s)

private theorem ec53842_526_1_9186 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 635007951189246000008) ec53842_526_1_1460 (ec53842_526_1_7954 s)) ec53842_526_1_335 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_1460 (nat_lit 1)) :=
  fun (s : Nat) ↦ ec53842_526_1_7977 s (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 635007951189246000008)) (ec53842_526_1_9168 s)

private theorem ec53842_526_1_9187 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 967140655691703339817371601500) ec53842_526_1_1800 (ec53842_526_1_8253 s p) ec53842_526_1_1332 (ec53842_526_1_7955 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8272 s p ec53842_526_1_1332 ec53842_526_1_1804 (ec53842_526_1_7955 s p) (ec53842_526_1_9143 s p)

private theorem ec53842_526_1_9194 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2535301200335566221169385594152550500) ec53842_526_1_1666 (ec53842_526_1_8177 s) ec53842_526_1_868 (ec53842_526_1_7697 s) :=
  fun (s : Nat) ↦ ec53842_526_1_8204 s ec53842_526_1_868 (ec53842_526_1_6634 s) (ec53842_526_1_7697 s) (ec53842_526_1_9161 s)

private theorem ec53842_526_1_9200 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7970 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec53842_526_1_335) (Nat.mul (nat_lit 1048576) ec53842_526_1_1570) :=
  fun (s : Nat) ↦ ec53842_526_1_8003 s ec53842_526_1_335 ec53842_526_1_1570 (nat_lit 1048576) (ec53842_526_1_9186 s)

private theorem ec53842_526_1_9203 :
    ∀ (s : Nat), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec53842_526_1_6607 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec53842_526_1_6747 s)) :=
  fun (s : Nat) ↦ ec53842_526_1_7854 s (ec53842_526_1_656 (ec53842_526_1_7377 s) (Nat.add ec53842_526_1_2590 ec53842_526_1_1325) (ec53842_526_1_6607 s) (ec53842_526_1_6747 s) ec53842_526_1_953 ec53842_526_1_726 (ec53842_526_1_8340 s) (ec53842_526_1_8594 s) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (ec53842_526_1_7458 s ec53842_526_1_2590 ec53842_526_1_1325 Bool.false Bool.false (ec53842_526_1_9042 s) (ec53842_526_1_7465 s ec53842_526_1_669 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_1202 (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec53842_526_1_7419 s) ec53842_526_1_563 ec53842_526_1_1202 (ec53842_526_1_7966 s)) (ec53842_526_1_7463 s) ec53842_526_1_6295)))

private theorem ec53842_526_1_9220 :
    ∀ (s : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6747 s) :=
  fun (s : Nat) ↦ ec53842_526_1_753 (ec53842_526_1_7377 s) ec53842_526_1_4027 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6747 s) (nat_lit 0) ec53842_526_1_726 (ec53842_526_1_7463 s) (ec53842_526_1_8594 s) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec53842_526_1_7458 s ec53842_526_1_1094 ec53842_526_1_3452 Bool.false Bool.true (ec53842_526_1_7465 s OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6607 s) (nat_lit 0) ec53842_526_1_953 (ec53842_526_1_7449 s) (ec53842_526_1_8340 s) (ec53842_526_1_6626 s)) (ec53842_526_1_7458 s ec53842_526_1_1298 ec53842_526_1_2590 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53842_526_1_7419 s) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_563 (nat_lit 0) ec53842_526_1_1202 (ec53842_526_1_7449 s) (ec53842_526_1_7966 s) ec53842_526_1_3672) (ec53842_526_1_9042 s)))

private theorem ec53842_526_1_9229 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 967140655691703339817371601500) ec53842_526_1_1800 (ec53842_526_1_8253 s p) ec53842_526_1_1216 (ec53842_526_1_7865 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8272 s p ec53842_526_1_1216 (ec53842_526_1_6649 s) (ec53842_526_1_7865 s p) (ec53842_526_1_9187 s p)

private theorem ec53842_526_1_9231 :
    ∀ (s : Nat) (p : Nat.Primes), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6747 s) (ec53842_526_1_6761 s p)) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_7332 s p (ec53842_526_1_9220 s) (ec53842_526_1_7509 s p)

private theorem ec53842_526_1_9233 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2535301200335566221169385594152550500) ec53842_526_1_1666 (ec53842_526_1_8177 s) ec53842_526_1_705 (ec53842_526_1_7656 s) :=
  fun (s : Nat) ↦ ec53842_526_1_8204 s ec53842_526_1_705 ec53842_526_1_1804 (ec53842_526_1_7656 s) (ec53842_526_1_9194 s)

private theorem ec53842_526_1_9240 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6747 s) (ec53842_526_1_6761 s p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6747 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6761 s p))) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_7500 s p (ec53842_526_1_9231 s p)

private theorem ec53842_526_1_9258 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @LT.lt Real Real.instLT ec53842_526_1_543 (ec53842_526_1_6726 s) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_6859 s (ec53842_526_1_7384 s (ec53842_526_1_6850 s (ec53842_526_1_6889 s (ec53842_526_1_6782 s (ec53842_526_1_7394 s genericMarker)))) (ec53842_526_1_8795 s (ec53842_526_1_9032 s (ec53842_526_1_7292 s (ec53842_526_1_7254 s (ec53842_526_1_8664 s (ec53842_526_1_7008 s (ec53842_526_1_6910 s (ec53842_526_1_6767 s (ec53842_526_1_7394 s genericMarker)))))) (ec53842_526_1_8590 s)))))

private theorem ec53842_526_1_9267 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2535301200335566221169385594152550500) ec53842_526_1_1666 (ec53842_526_1_8177 s) ec53842_526_1_470 (ec53842_526_1_7409 s) :=
  fun (s : Nat) ↦ ec53842_526_1_8204 s ec53842_526_1_470 (ec53842_526_1_6862 s) (ec53842_526_1_7409 s) (ec53842_526_1_9233 s)

private theorem ec53842_526_1_9276 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 967140655691703339817371601500) ec53842_526_1_1800 (ec53842_526_1_8253 s p) ec53842_526_1_896 (ec53842_526_1_7643 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8272 s p ec53842_526_1_896 (ec53842_526_1_7130 s p) (ec53842_526_1_7643 s p) (ec53842_526_1_9229 s p)

private theorem ec53842_526_1_9277 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7605903601369376409392542387904087600) ec53842_526_1_3327 (ec53842_526_1_8796 s B)) (ec53842_526_1_6502 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_3327 ec53842_526_1_3066) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8827 s B ec53842_526_1_3066 (ec53842_526_1_6502 s) (ec53842_526_1_8753 s B) (ec53842_526_1_9155 s B)

private theorem ec53842_526_1_9278 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7605903601369376409392542387904087600) ec53842_526_1_3327 (ec53842_526_1_8796 s B) ec53842_526_1_3066 (ec53842_526_1_8753 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8829 s B ec53842_526_1_3066 (ec53842_526_1_6502 s) (ec53842_526_1_8753 s B) (ec53842_526_1_9155 s B)

private theorem ec53842_526_1_9297 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2535301200335566221169385594152550500) ec53842_526_1_1666 (ec53842_526_1_8177 s) ec53842_526_1_254 (ec53842_526_1_7255 s) :=
  fun (s : Nat) ↦ ec53842_526_1_8204 s ec53842_526_1_254 ec53842_526_1_1638 (ec53842_526_1_7255 s) (ec53842_526_1_9267 s)

private theorem ec53842_526_1_9298 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2701680341736413912086309326251636300) ec53842_526_1_3191 (ec53842_526_1_8863 s p) ec53842_526_1_2964 (ec53842_526_1_8744 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8870 s p ec53842_526_1_2964 (ec53842_526_1_7266 s p) (ec53842_526_1_8744 s p) (ec53842_526_1_9167 s p)

private theorem ec53842_526_1_9303 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 967140655691703339817371601500) ec53842_526_1_1800 (ec53842_526_1_8253 s p) ec53842_526_1_586 (ec53842_526_1_7592 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8272 s p ec53842_526_1_586 ec53842_526_1_1638 (ec53842_526_1_7592 s p) (ec53842_526_1_9276 s p)

private theorem ec53842_526_1_9304 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 967140655691703339817371601500) ec53842_526_1_1800 (ec53842_526_1_8253 s p)) ec53842_526_1_1638 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_1800 ec53842_526_1_586) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8288 s p ec53842_526_1_586 ec53842_526_1_1638 (ec53842_526_1_7592 s p) (ec53842_526_1_9276 s p)

private theorem ec53842_526_1_9317 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2535301200335566221169385594152550500) ec53842_526_1_1666 (ec53842_526_1_8177 s)) ec53842_526_1_335 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_1666 ec53842_526_1_70) :=
  fun (s : Nat) ↦ ec53842_526_1_8202 s ec53842_526_1_70 ec53842_526_1_335 (ec53842_526_1_7045 s) (ec53842_526_1_9297 s)

private theorem ec53842_526_1_9318 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2535301200335566221169385594152550500) ec53842_526_1_1666 (ec53842_526_1_8177 s) ec53842_526_1_70 (ec53842_526_1_7045 s) :=
  fun (s : Nat) ↦ ec53842_526_1_8204 s ec53842_526_1_70 ec53842_526_1_335 (ec53842_526_1_7045 s) (ec53842_526_1_9297 s)

private theorem ec53842_526_1_9325 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @LT.lt Real Real.instLT ec53842_526_1_543 (ec53842_526_1_6726 s) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_6859 s (ec53842_526_1_7384 s (ec53842_526_1_6850 s (ec53842_526_1_1468 (ec53842_526_1_6726 s) ec53842_526_1_6333 (ec53842_526_1_1430 (nat_lit 1) (ec53842_526_1_6726 s) (ec53842_526_1_7517 s genericMarker)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 192186960) ec53842_526_1_633 (ec53842_526_1_7105 s) (Nat.add ec53842_526_1_3549 ec53842_526_1_3442) ec53842_526_1_2433 (ec53842_526_1_6814 s) (Nat.add ec53842_526_1_1062 ec53842_526_1_1392) (ec53842_526_1_777 ec53842_526_1_395) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec53842_526_1_7252 s) ec53842_526_1_513 ec53842_526_1_1774 ec53842_526_1_1062 ec53842_526_1_1392 (ec53842_526_1_7223 s ec53842_526_1_96 ec53842_526_1_513 ec53842_526_1_791 (ec53842_526_1_7989 s)) (ec53842_526_1_7307 s ec53842_526_1_1638 ec53842_526_1_1333 (nat_lit 64) (ec53842_526_1_7223 s ec53842_526_1_185 ec53842_526_1_1638 ec53842_526_1_1850 (ec53842_526_1_7779 s)))) (ec53842_526_1_7221 s ec53842_526_1_395 (ec53842_526_1_6814 s) ec53842_526_1_3528 (ec53842_526_1_7240 s)) (nat_lit 9) (@Eq.refl Bool Bool.true) (ec53842_526_1_7296 s ec53842_526_1_3549 ec53842_526_1_3442 Bool.true Bool.true (ec53842_526_1_7296 s ec53842_526_1_1504 ec53842_526_1_2576 Bool.false Bool.true (ec53842_526_1_7265 s ec53842_526_1_1330 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53842_526_1_7252 s) ec53842_526_1_513 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_1194 (nat_lit 0) (ec53842_526_1_7221 s ec53842_526_1_96 ec53842_526_1_513 ec53842_526_1_791 (ec53842_526_1_7989 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec53842_526_1_7252 s)) ec53842_526_1_1048)) (ec53842_526_1_7265 s ec53842_526_1_2386 Bool.true (nat_lit 63) (ec53842_526_1_7309 s ec53842_526_1_1786 ec53842_526_1_505 ec53842_526_1_1459 ec53842_526_1_1204 (ec53842_526_1_7294 s ec53842_526_1_1638 ec53842_526_1_1266 (nat_lit 10) (ec53842_526_1_7221 s ec53842_526_1_185 ec53842_526_1_1638 ec53842_526_1_1850 (ec53842_526_1_7779 s))) (ec53842_526_1_7307 s ec53842_526_1_335 ec53842_526_1_996 (nat_lit 7) (ec53842_526_1_8407 s)) ec53842_526_1_6331))) (ec53842_526_1_7296 s ec53842_526_1_2555 ec53842_526_1_1371 Bool.true Bool.true (ec53842_526_1_7265 s ec53842_526_1_2407 Bool.true (nat_lit 9) (ec53842_526_1_7309 s ec53842_526_1_548 (ec53842_526_1_6814 s) ec53842_526_1_1067 ec53842_526_1_1479 (ec53842_526_1_7294 s ec53842_526_1_335 ec53842_526_1_819 (nat_lit 4804608) (ec53842_526_1_7221 s (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 192186960)) (ec53842_526_1_8191 s))) (ec53842_526_1_7223 s ec53842_526_1_395 (ec53842_526_1_6814 s) ec53842_526_1_3528 (ec53842_526_1_7240 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW ec53842_526_1_548 ec53842_526_1_1246 (ec53842_526_1_6814 s) ec53842_526_1_6416 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken ec53842_526_1_1246 (ec53842_526_1_6814 s) (ec53842_526_1_1430 (nat_lit 0) (ec53842_526_1_6814 s) (ec53842_526_1_1490 (nat_lit 0) (ec53842_526_1_6726 s) (ec53842_526_1_7517 s genericMarker))))))) (ec53842_526_1_7265 s ec53842_526_1_1215 Bool.true (nat_lit 48045631) (ec53842_526_1_7309 s OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 (nat_lit 0) ec53842_526_1_996 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53842_526_1_7252 s)) (ec53842_526_1_8407 s) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))))))

private theorem ec53842_526_1_9331 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 967140655691703339817371601500) ec53842_526_1_1800 (ec53842_526_1_8253 s p) ec53842_526_1_372 (ec53842_526_1_7317 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8272 s p ec53842_526_1_372 (ec53842_526_1_6762 p) (ec53842_526_1_7317 s p) (ec53842_526_1_9303 s p)

private theorem ec53842_526_1_9353 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 967140655691703339817371601500) ec53842_526_1_1800 (ec53842_526_1_8253 s p) ec53842_526_1_283 ec53842_526_1_1830 :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8272 s p ec53842_526_1_283 (ec53842_526_1_7103 s p) ec53842_526_1_1830 (ec53842_526_1_9331 s p)

private theorem ec53842_526_1_9357 :
    ∀ (s : Nat) (p : Nat.Primes), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_7187 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_7663 s p (ec53842_526_1_7676 s p (ec53842_526_1_9231 s p) (ec53842_526_1_9052 s p)) (ec53842_526_1_7840 s p)

private theorem ec53842_526_1_9370 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7605903601369376409392542387904087600) ec53842_526_1_3327 (ec53842_526_1_8796 s B) ec53842_526_1_2995 (ec53842_526_1_8738 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8829 s B ec53842_526_1_2995 (ec53842_526_1_6760 s) (ec53842_526_1_8738 s B) (ec53842_526_1_9278 s B)

private theorem ec53842_526_1_9377 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 967140655691703339817371601500) ec53842_526_1_1800 (ec53842_526_1_8253 s p) ec53842_526_1_49 ec53842_526_1_851 :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8272 s p ec53842_526_1_49 ec53842_526_1_513 ec53842_526_1_851 (ec53842_526_1_9353 s p)

private theorem ec53842_526_1_9390 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2701680341736413912086309326251636300) ec53842_526_1_3191 (ec53842_526_1_8863 s p) ec53842_526_1_2895 (ec53842_526_1_8708 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8870 s p ec53842_526_1_2895 (ec53842_526_1_6922 s p) (ec53842_526_1_8708 s p) (ec53842_526_1_9298 s p)

private theorem ec53842_526_1_9394 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 967140655691703339817371601500) ec53842_526_1_1800 (ec53842_526_1_8253 s p)) ec53842_526_1_335 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_1800 (nat_lit 1)) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8288 s p (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 967140655691703339817371601500)) (ec53842_526_1_9377 s p)

private theorem ec53842_526_1_9438 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7605903601369376409392542387904087600) ec53842_526_1_3327 (ec53842_526_1_8796 s B) ec53842_526_1_2857 (ec53842_526_1_8704 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8829 s B ec53842_526_1_2857 (ec53842_526_1_6772 s) (ec53842_526_1_8704 s B) (ec53842_526_1_9370 s B)

private theorem ec53842_526_1_9447 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2701680341736413912086309326251636300) ec53842_526_1_3191 (ec53842_526_1_8863 s p) ec53842_526_1_2748 (ec53842_526_1_8684 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8870 s p ec53842_526_1_2748 (ec53842_526_1_6679 s) (ec53842_526_1_8684 s p) (ec53842_526_1_9390 s p)

private theorem ec53842_526_1_9485 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7605903601369376409392542387904087600) ec53842_526_1_3327 (ec53842_526_1_8796 s B) ec53842_526_1_2729 (ec53842_526_1_8683 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8829 s B ec53842_526_1_2729 (ec53842_526_1_6445 B) (ec53842_526_1_8683 s B) (ec53842_526_1_9438 s B)

private theorem ec53842_526_1_9498 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2701680341736413912086309326251636300) ec53842_526_1_3191 (ec53842_526_1_8863 s p) ec53842_526_1_2650 (ec53842_526_1_8670 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8870 s p ec53842_526_1_2650 (ec53842_526_1_6789 s) (ec53842_526_1_8670 s p) (ec53842_526_1_9447 s p)

private theorem ec53842_526_1_9517 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7605903601369376409392542387904087600) ec53842_526_1_3327 (ec53842_526_1_8796 s B) ec53842_526_1_2584 (ec53842_526_1_8668 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8829 s B ec53842_526_1_2584 (ec53842_526_1_6779 s) (ec53842_526_1_8668 s B) (ec53842_526_1_9485 s B)

private theorem ec53842_526_1_9523 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2701680341736413912086309326251636300) ec53842_526_1_3191 (ec53842_526_1_8863 s p)) (ec53842_526_1_6536 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_3191 ec53842_526_1_2487) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8876 s p ec53842_526_1_2487 (ec53842_526_1_6536 s) (ec53842_526_1_8659 s p) (ec53842_526_1_9498 s p)

private theorem ec53842_526_1_9524 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2701680341736413912086309326251636300) ec53842_526_1_3191 (ec53842_526_1_8863 s p) ec53842_526_1_2487 (ec53842_526_1_8659 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8870 s p ec53842_526_1_2487 (ec53842_526_1_6536 s) (ec53842_526_1_8659 s p) (ec53842_526_1_9498 s p)

private theorem ec53842_526_1_9534 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7605903601369376409392542387904087600) ec53842_526_1_3327 (ec53842_526_1_8796 s B) ec53842_526_1_2552 (ec53842_526_1_8640 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8829 s B ec53842_526_1_2552 (ec53842_526_1_6930 s B) (ec53842_526_1_8640 s B) (ec53842_526_1_9517 s B)

private theorem ec53842_526_1_9540 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2701680341736413912086309326251636300) ec53842_526_1_3191 (ec53842_526_1_8863 s p) ec53842_526_1_2349 (ec53842_526_1_8628 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8870 s p ec53842_526_1_2349 (ec53842_526_1_6753 s) (ec53842_526_1_8628 s p) (ec53842_526_1_9524 s p)

private theorem ec53842_526_1_9551 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7605903601369376409392542387904087600) ec53842_526_1_3327 (ec53842_526_1_8796 s B) ec53842_526_1_2373 (ec53842_526_1_8612 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8829 s B ec53842_526_1_2373 (ec53842_526_1_6946 s B) (ec53842_526_1_8612 s B) (ec53842_526_1_9534 s B)

private theorem ec53842_526_1_9556 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2701680341736413912086309326251636300) ec53842_526_1_3191 (ec53842_526_1_8863 s p) ec53842_526_1_2193 (ec53842_526_1_8589 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8870 s p ec53842_526_1_2193 (ec53842_526_1_6932 s) (ec53842_526_1_8589 s p) (ec53842_526_1_9540 s p)

private theorem ec53842_526_1_9567 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7605903601369376409392542387904087600) ec53842_526_1_3327 (ec53842_526_1_8796 s B) ec53842_526_1_2244 (ec53842_526_1_8562 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8829 s B ec53842_526_1_2244 (ec53842_526_1_6929 s) (ec53842_526_1_8562 s B) (ec53842_526_1_9551 s B)

private theorem ec53842_526_1_9572 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2701680341736413912086309326251636300) ec53842_526_1_3191 (ec53842_526_1_8863 s p) ec53842_526_1_2015 (ec53842_526_1_8467 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8870 s p ec53842_526_1_2015 (ec53842_526_1_7346 s p) (ec53842_526_1_8467 s p) (ec53842_526_1_9556 s p)

private theorem ec53842_526_1_9580 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7605903601369376409392542387904087600) ec53842_526_1_3327 (ec53842_526_1_8796 s B) ec53842_526_1_2006 (ec53842_526_1_8332 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8829 s B ec53842_526_1_2006 (ec53842_526_1_7352 s B) (ec53842_526_1_8332 s B) (ec53842_526_1_9567 s B)

private theorem ec53842_526_1_9587 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2701680341736413912086309326251636300) ec53842_526_1_3191 (ec53842_526_1_8863 s p) ec53842_526_1_1968 (ec53842_526_1_8221 s) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8870 s p ec53842_526_1_1968 (ec53842_526_1_7347 s p) (ec53842_526_1_8221 s) (ec53842_526_1_9572 s p)

private theorem ec53842_526_1_9596 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7605903601369376409392542387904087600) ec53842_526_1_3327 (ec53842_526_1_8796 s B) ec53842_526_1_1880 (ec53842_526_1_8268 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8829 s B ec53842_526_1_1880 ec53842_526_1_180 (ec53842_526_1_8268 s B) (ec53842_526_1_9580 s B)

private theorem ec53842_526_1_9598 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2701680341736413912086309326251636300) ec53842_526_1_3191 (ec53842_526_1_8863 s p) ec53842_526_1_1810 (ec53842_526_1_8152 s) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8870 s p ec53842_526_1_1810 (ec53842_526_1_6588 s) (ec53842_526_1_8152 s) (ec53842_526_1_9587 s p)

private theorem ec53842_526_1_9606 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7605903601369376409392542387904087600) ec53842_526_1_3327 (ec53842_526_1_8796 s B) ec53842_526_1_1775 (ec53842_526_1_8179 s) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8829 s B ec53842_526_1_1775 (ec53842_526_1_7007 s B) (ec53842_526_1_8179 s) (ec53842_526_1_9596 s B)

private theorem ec53842_526_1_9613 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2701680341736413912086309326251636300) ec53842_526_1_3191 (ec53842_526_1_8863 s p) ec53842_526_1_1672 (ec53842_526_1_8009 s) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8870 s p ec53842_526_1_1672 (ec53842_526_1_6828 s) (ec53842_526_1_8009 s) (ec53842_526_1_9598 s p)

private theorem ec53842_526_1_9618 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7605903601369376409392542387904087600) ec53842_526_1_3327 (ec53842_526_1_8796 s B) ec53842_526_1_1621 (ec53842_526_1_8062 s) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8829 s B ec53842_526_1_1621 (ec53842_526_1_6726 s) (ec53842_526_1_8062 s) (ec53842_526_1_9606 s B)

private theorem ec53842_526_1_9624 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2701680341736413912086309326251636300) ec53842_526_1_3191 (ec53842_526_1_8863 s p) ec53842_526_1_1573 (ec53842_526_1_7934 s) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8870 s p ec53842_526_1_1573 (ec53842_526_1_6687 s) (ec53842_526_1_7934 s) (ec53842_526_1_9613 s p)

private theorem ec53842_526_1_9631 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7605903601369376409392542387904087600) ec53842_526_1_3327 (ec53842_526_1_8796 s B) ec53842_526_1_1522 (ec53842_526_1_7983 s) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8829 s B ec53842_526_1_1522 (ec53842_526_1_6523 s) (ec53842_526_1_7983 s) (ec53842_526_1_9618 s B)

private theorem ec53842_526_1_9637 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2701680341736413912086309326251636300) ec53842_526_1_3191 (ec53842_526_1_8863 s p) ec53842_526_1_1452 (ec53842_526_1_7796 s) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8870 s p ec53842_526_1_1452 (ec53842_526_1_6726 s) (ec53842_526_1_7796 s) (ec53842_526_1_9624 s p)

private theorem ec53842_526_1_9641 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7605903601369376409392542387904087600) ec53842_526_1_3327 (ec53842_526_1_8796 s B) ec53842_526_1_1391 (ec53842_526_1_7901 s) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8829 s B ec53842_526_1_1391 (ec53842_526_1_6790 s) (ec53842_526_1_7901 s) (ec53842_526_1_9631 s B)

private theorem ec53842_526_1_9647 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2701680341736413912086309326251636300) ec53842_526_1_3191 (ec53842_526_1_8863 s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53842_526_1_6523 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_3191 ec53842_526_1_1289) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8878 s p ec53842_526_1_1289 (ec53842_526_1_6523 s) (ec53842_526_1_7692 s) (ec53842_526_1_9637 s p)

private theorem ec53842_526_1_9648 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2701680341736413912086309326251636300) ec53842_526_1_3191 (ec53842_526_1_8863 s p) ec53842_526_1_1289 (ec53842_526_1_7692 s) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8870 s p ec53842_526_1_1289 (ec53842_526_1_6523 s) (ec53842_526_1_7692 s) (ec53842_526_1_9637 s p)

private theorem ec53842_526_1_9653 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7605903601369376409392542387904087600) ec53842_526_1_3327 (ec53842_526_1_8796 s B) ec53842_526_1_1319 (ec53842_526_1_7750 s) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8829 s B ec53842_526_1_1319 (ec53842_526_1_6634 s) (ec53842_526_1_7750 s) (ec53842_526_1_9641 s B)

private theorem ec53842_526_1_9659 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2701680341736413912086309326251636300) ec53842_526_1_3191 (ec53842_526_1_8863 s p) ec53842_526_1_1147 (ec53842_526_1_7653 s) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8870 s p ec53842_526_1_1147 ec53842_526_1_1804 (ec53842_526_1_7653 s) (ec53842_526_1_9648 s p)

private theorem ec53842_526_1_9662 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7605903601369376409392542387904087600) ec53842_526_1_3327 (ec53842_526_1_8796 s B) ec53842_526_1_1057 (ec53842_526_1_7695 s) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8829 s B ec53842_526_1_1057 ec53842_526_1_1804 (ec53842_526_1_7695 s) (ec53842_526_1_9653 s B)

private theorem ec53842_526_1_9668 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2701680341736413912086309326251636300) ec53842_526_1_3191 (ec53842_526_1_8863 s p) ec53842_526_1_1021 (ec53842_526_1_7434 s) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8870 s p ec53842_526_1_1021 (ec53842_526_1_6868 s) (ec53842_526_1_7434 s) (ec53842_526_1_9659 s p)

private theorem ec53842_526_1_9674 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7605903601369376409392542387904087600) ec53842_526_1_3327 (ec53842_526_1_8796 s B) ec53842_526_1_808 (ec53842_526_1_7545 s) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8829 s B ec53842_526_1_808 (ec53842_526_1_6862 s) (ec53842_526_1_7545 s) (ec53842_526_1_9662 s B)

private theorem ec53842_526_1_9678 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2701680341736413912086309326251636300) ec53842_526_1_3191 (ec53842_526_1_8863 s p) ec53842_526_1_591 (ec53842_526_1_6992 s) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8870 s p ec53842_526_1_591 (ec53842_526_1_6678 s) (ec53842_526_1_6992 s) (ec53842_526_1_9668 s p)

private theorem ec53842_526_1_9681 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7605903601369376409392542387904087600) ec53842_526_1_3327 (ec53842_526_1_8796 s B) ec53842_526_1_677 (ec53842_526_1_7404 s) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8829 s B ec53842_526_1_677 ec53842_526_1_1638 (ec53842_526_1_7404 s) (ec53842_526_1_9674 s B)

private theorem ec53842_526_1_9682 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7605903601369376409392542387904087600) ec53842_526_1_3327 (ec53842_526_1_8796 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53842_526_1_1638) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_3327 ec53842_526_1_677) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8831 s B ec53842_526_1_677 ec53842_526_1_1638 (ec53842_526_1_7404 s) (ec53842_526_1_9674 s B)

private theorem ec53842_526_1_9685 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2701680341736413912086309326251636300) ec53842_526_1_3191 (ec53842_526_1_8863 s p) ec53842_526_1_384 ec53842_526_1_3500 :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8870 s p ec53842_526_1_384 (ec53842_526_1_6659 s) ec53842_526_1_3500 (ec53842_526_1_9678 s p)

private theorem ec53842_526_1_9690 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7605903601369376409392542387904087600) ec53842_526_1_3327 (ec53842_526_1_8796 s B) ec53842_526_1_380 (ec53842_526_1_6982 s) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8829 s B ec53842_526_1_380 (ec53842_526_1_6721 s) (ec53842_526_1_6982 s) (ec53842_526_1_9681 s B)

private theorem ec53842_526_1_9691 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7605903601369376409392542387904087600) ec53842_526_1_3327 (ec53842_526_1_8796 s B)) (ec53842_526_1_6721 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_3327 ec53842_526_1_380) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8827 s B ec53842_526_1_380 (ec53842_526_1_6721 s) (ec53842_526_1_6982 s) (ec53842_526_1_9681 s B)

private theorem ec53842_526_1_9694 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2701680341736413912086309326251636300) ec53842_526_1_3191 (ec53842_526_1_8863 s p) ec53842_526_1_279 ec53842_526_1_1864 :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8870 s p ec53842_526_1_279 ec53842_526_1_1638 ec53842_526_1_1864 (ec53842_526_1_9685 s p)

private theorem ec53842_526_1_9697 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7605903601369376409392542387904087600) ec53842_526_1_3327 (ec53842_526_1_8796 s B) ec53842_526_1_292 ec53842_526_1_1837 :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8829 s B ec53842_526_1_292 (ec53842_526_1_6728 s) ec53842_526_1_1837 (ec53842_526_1_9690 s B)

private theorem ec53842_526_1_9700 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2701680341736413912086309326251636300) ec53842_526_1_3191 (ec53842_526_1_8863 s p) ec53842_526_1_95 ec53842_526_1_1017 :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8870 s p ec53842_526_1_95 ec53842_526_1_513 ec53842_526_1_1017 (ec53842_526_1_9694 s p)

private theorem ec53842_526_1_9702 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7605903601369376409392542387904087600) ec53842_526_1_3327 (ec53842_526_1_8796 s B) ec53842_526_1_137 ec53842_526_1_880 :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8829 s B ec53842_526_1_137 ec53842_526_1_513 ec53842_526_1_880 (ec53842_526_1_9697 s B)

private theorem ec53842_526_1_9705 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2701680341736413912086309326251636300) ec53842_526_1_3191 (ec53842_526_1_8863 s p)) ec53842_526_1_335 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_3191 (nat_lit 1)) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8876 s p (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2701680341736413912086309326251636300)) (ec53842_526_1_9700 s p)

private theorem ec53842_526_1_9706 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7605903601369376409392542387904087600) ec53842_526_1_3327 (ec53842_526_1_8796 s B)) ec53842_526_1_335 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_3327 (nat_lit 1)) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8827 s B (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7605903601369376409392542387904087600)) (ec53842_526_1_9702 s B)

private theorem ec53842_526_1_9709 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8877 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec53842_526_1_335) (Nat.mul (nat_lit 1048576) ec53842_526_1_3297) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8899 s p (nat_lit 1048576) (ec53842_526_1_9705 s p)

private theorem ec53842_526_1_9711 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8828 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec53842_526_1_335) (Nat.mul (nat_lit 1048576) ec53842_526_1_3432) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8854 s B (nat_lit 1048576) (ec53842_526_1_9706 s B)

private theorem ec53842_526_1_9756 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8877 s p) (Nat.mul (Nat.succ (nat_lit 24)) ec53842_526_1_5874) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8892 s p ec53842_526_1_5874 Bool.false (nat_lit 24) (ec53842_526_1_8881 s p (ec53842_526_1_7435 s p) (ec53842_526_1_7347 s p) ec53842_526_1_5536 ec53842_526_1_4217 (ec53842_526_1_8888 s p (ec53842_526_1_6932 s) (ec53842_526_1_6922 s p) ec53842_526_1_4320 ec53842_526_1_4602 (ec53842_526_1_8878 s p ec53842_526_1_2193 (ec53842_526_1_6932 s) (ec53842_526_1_8589 s p) (ec53842_526_1_9540 s p)) (ec53842_526_1_8878 s p ec53842_526_1_2895 (ec53842_526_1_6922 s p) (ec53842_526_1_8708 s p) (ec53842_526_1_9298 s p))) (ec53842_526_1_8876 s p ec53842_526_1_1968 (ec53842_526_1_7347 s p) (ec53842_526_1_8221 s) (ec53842_526_1_9572 s p)) (ec53842_526_1_9240 s p))

private theorem ec53842_526_1_9778 :
    ∀ (s : Nat) (B : Real), @Eq Real ec53842_526_1_180 ec53842_526_1_1638 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8828 s B) (Nat.add ec53842_526_1_3760 ec53842_526_1_4263) Bool.false :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8839 s B ec53842_526_1_1638 ec53842_526_1_180 ec53842_526_1_3760 ec53842_526_1_4263 (ec53842_526_1_9682 s B) (ec53842_526_1_8827 s B ec53842_526_1_1880 ec53842_526_1_180 (ec53842_526_1_8268 s B) (ec53842_526_1_9580 s B))

private theorem ec53842_526_1_9780 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8828 s B) (Nat.add ec53842_526_1_3760 ec53842_526_1_4263) Bool.false :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_9778 s B (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)

private theorem ec53842_526_1_9785 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8292 s p) (Nat.add ec53842_526_1_4979 ec53842_526_1_5670) (Bool.or Bool.false Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) ↦ ec53842_526_1_8307 s p ec53842_526_1_4979 ec53842_526_1_5670 Bool.false Bool.true (ec53842_526_1_8296 s p ec53842_526_1_4914 Bool.false (nat_lit 24) (ec53842_526_1_8304 s p (ec53842_526_1_7189 s p) (ec53842_526_1_7130 s p) ec53842_526_1_4149 ec53842_526_1_2663 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec53842_526_1_8292 s p) (ec53842_526_1_6762 p) (ec53842_526_1_6649 s) ec53842_526_1_2366 ec53842_526_1_2709 (ec53842_526_1_8290 s p ec53842_526_1_372 (ec53842_526_1_6762 p) (ec53842_526_1_7317 s p) (ec53842_526_1_9303 s p)) (ec53842_526_1_8290 s p ec53842_526_1_1216 (ec53842_526_1_6649 s) (ec53842_526_1_7865 s p) (ec53842_526_1_9187 s p))) (ec53842_526_1_8288 s p ec53842_526_1_896 (ec53842_526_1_7130 s p) (ec53842_526_1_7643 s p) (ec53842_526_1_9229 s p)) (ec53842_526_1_7328 s p (ec53842_526_1_8037 s genericMarker p)))) (ec53842_526_1_8307 s p ec53842_526_1_4942 ec53842_526_1_4355 Bool.true Bool.true (ec53842_526_1_8296 s p ec53842_526_1_4899 Bool.true (nat_lit 24) (ec53842_526_1_8301 s p ec53842_526_1_513 ec53842_526_1_3341 ec53842_526_1_2128 ec53842_526_1_4306 (ec53842_526_1_8290 s p ec53842_526_1_49 ec53842_526_1_513 ec53842_526_1_851 (ec53842_526_1_9353 s p)) (ec53842_526_1_8313 s p ec53842_526_1_1804 ec53842_526_1_1796 ec53842_526_1_2911 ec53842_526_1_2580 (ec53842_526_1_8288 s p ec53842_526_1_1332 ec53842_526_1_1804 (ec53842_526_1_7955 s p) (ec53842_526_1_9143 s p)) (ec53842_526_1_8324 s p (nat_lit 1) (ec53842_526_1_9304 s p))) ec53842_526_1_6360)) (ec53842_526_1_8296 s p ec53842_526_1_4254 Bool.true (nat_lit 13107199999) (ec53842_526_1_8301 s p ec53842_526_1_543 (ec53842_526_1_6726 s) ec53842_526_1_2041 ec53842_526_1_3166 (ec53842_526_1_8309 s p ec53842_526_1_335 ec53842_526_1_1926 (nat_lit 18446744073709551616) (ec53842_526_1_8290 s p (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 967140655691703339817371601500)) (ec53842_526_1_9377 s p))) (ec53842_526_1_8288 s p ec53842_526_1_1676 (ec53842_526_1_6726 s) (ec53842_526_1_8186 s p) (ec53842_526_1_8271 s p)) (ec53842_526_1_9325 s genericMarker))))

private theorem ec53842_526_1_9793 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (ec53842_526_1_6687 s) (ec53842_526_1_6738 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8877 s p) (Nat.add ec53842_526_1_3980 ec53842_526_1_4044) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8881 s p (ec53842_526_1_6738 s) (ec53842_526_1_6687 s) ec53842_526_1_3980 ec53842_526_1_4044 (ec53842_526_1_8901 s p (nat_lit 5000) (ec53842_526_1_9647 s p)) (ec53842_526_1_8876 s p ec53842_526_1_1573 (ec53842_526_1_6687 s) (ec53842_526_1_7934 s) (ec53842_526_1_9613 s p))

private theorem ec53842_526_1_9796 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8877 s p) (Nat.add ec53842_526_1_3980 ec53842_526_1_4044) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_9793 s p (ec53842_526_1_6961 s)

private theorem ec53842_526_1_9797 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8877 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec53842_526_1_1804 (ec53842_526_1_6687 s))) (Nat.add ec53842_526_1_3840 ec53842_526_1_4032) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8888 s p ec53842_526_1_1804 (ec53842_526_1_6687 s) ec53842_526_1_3840 ec53842_526_1_4032 (ec53842_526_1_8878 s p ec53842_526_1_1147 ec53842_526_1_1804 (ec53842_526_1_7653 s) (ec53842_526_1_9648 s p)) (ec53842_526_1_8878 s p ec53842_526_1_1573 (ec53842_526_1_6687 s) (ec53842_526_1_7934 s) (ec53842_526_1_9613 s p))

private theorem ec53842_526_1_9810 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8828 s B) (Nat.mul (Nat.succ (nat_lit 99)) ec53842_526_1_5274) Bool.false :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8840 s B ec53842_526_1_5274 Bool.false (nat_lit 99) (ec53842_526_1_9780 s B)

private theorem ec53842_526_1_9823 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8877 s p) (Nat.mul (Nat.succ (nat_lit 1638399)) ec53842_526_1_5266) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8892 s p ec53842_526_1_5266 Bool.false (nat_lit 1638399) (ec53842_526_1_9796 s p)

private theorem ec53842_526_1_9824 :
    ∀ (s : Nat) (B : Real), @Eq Real (ec53842_526_1_6634 s) (ec53842_526_1_6674 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8828 s B) (Nat.add ec53842_526_1_4166 ec53842_526_1_3985) Bool.false :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8839 s B (ec53842_526_1_6674 s) (ec53842_526_1_6634 s) ec53842_526_1_4166 ec53842_526_1_3985 (ec53842_526_1_8833 s B (ec53842_526_1_6523 s) ec53842_526_1_4067 (nat_lit 10000) (ec53842_526_1_8831 s B ec53842_526_1_1522 (ec53842_526_1_6523 s) (ec53842_526_1_7983 s) (ec53842_526_1_9618 s B))) (ec53842_526_1_8827 s B ec53842_526_1_1319 (ec53842_526_1_6634 s) (ec53842_526_1_7750 s) (ec53842_526_1_9641 s B))

private theorem ec53842_526_1_9825 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8828 s B) (Nat.add ec53842_526_1_4166 ec53842_526_1_3985) Bool.false :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_9824 s B (ec53842_526_1_6958 s)

private theorem ec53842_526_1_9826 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8877 s p) (ec53842_526_1_6753 s) ec53842_526_1_4369 → @Eq Real (ec53842_526_1_6753 s) (ec53842_526_1_6795 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8877 s p) (Nat.add ec53842_526_1_5218 ec53842_526_1_4369) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8881 s p (ec53842_526_1_6795 s) (ec53842_526_1_6753 s) ec53842_526_1_5218 ec53842_526_1_4369 (ec53842_526_1_9797 s p)

private theorem ec53842_526_1_9842 :
    ∀ (s : Nat) (B : Real), @Eq Real (ec53842_526_1_7352 s B) (ec53842_526_1_7405 s B) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8828 s B) (Nat.add ec53842_526_1_4316 ec53842_526_1_5496) Bool.false :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8832 s B (ec53842_526_1_7352 s B) (ec53842_526_1_7405 s B) ec53842_526_1_4316 ec53842_526_1_5496 (ec53842_526_1_8831 s B ec53842_526_1_2006 (ec53842_526_1_7352 s B) (ec53842_526_1_8332 s B) (ec53842_526_1_9567 s B)) (ec53842_526_1_8834 s B (ec53842_526_1_6929 s) (ec53842_526_1_6946 s B) ec53842_526_1_4375 ec53842_526_1_4457 (ec53842_526_1_8827 s B ec53842_526_1_2244 (ec53842_526_1_6929 s) (ec53842_526_1_8562 s B) (ec53842_526_1_9551 s B)) (ec53842_526_1_8827 s B ec53842_526_1_2373 (ec53842_526_1_6946 s B) (ec53842_526_1_8612 s B) (ec53842_526_1_9534 s B)))

private theorem ec53842_526_1_9849 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8828 s B) (Nat.mul (Nat.succ (nat_lit 157286399)) ec53842_526_1_5304) Bool.false :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8840 s B ec53842_526_1_5304 Bool.false (nat_lit 157286399) (ec53842_526_1_9825 s B)

private theorem ec53842_526_1_9850 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8877 s p) ec53842_526_1_5414 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8877 s p) (Nat.add ec53842_526_1_5290 ec53842_526_1_5414) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8882 s p ec53842_526_1_5290 ec53842_526_1_5414 Bool.false Bool.false (ec53842_526_1_9823 s p)

private theorem ec53842_526_1_9873 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8200 s) (Nat.add ec53842_526_1_5377 ec53842_526_1_6024) (Bool.or Bool.false Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_8210 s ec53842_526_1_5377 ec53842_526_1_6024 Bool.false Bool.true (ec53842_526_1_8210 s ec53842_526_1_4123 ec53842_526_1_4303 Bool.false Bool.false (ec53842_526_1_8218 s ec53842_526_1_4012 Bool.false (nat_lit 26214399) (ec53842_526_1_8207 s (ec53842_526_1_6862 s) (ec53842_526_1_6790 s) ec53842_526_1_2180 ec53842_526_1_2630 (ec53842_526_1_8193 s ec53842_526_1_470 (ec53842_526_1_6862 s) (ec53842_526_1_7409 s) (ec53842_526_1_9233 s)) (ec53842_526_1_8202 s ec53842_526_1_1220 (ec53842_526_1_6790 s) (ec53842_526_1_7838 s) (ec53842_526_1_9125 s)) (ec53842_526_1_8679 s))) (ec53842_526_1_8218 s ec53842_526_1_4228 Bool.false (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53842_526_1_8200 s) ec53842_526_1_1905 ec53842_526_1_3673 ec53842_526_1_2522 ec53842_526_1_2777 (ec53842_526_1_8213 s ec53842_526_1_1804 ec53842_526_1_2328 (nat_lit 1048576) (ec53842_526_1_8193 s ec53842_526_1_705 ec53842_526_1_1804 (ec53842_526_1_7656 s) (ec53842_526_1_9194 s))) (ec53842_526_1_8202 s ec53842_526_1_1285 ec53842_526_1_3673 (ec53842_526_1_7952 s) (ec53842_526_1_9054 s)) ec53842_526_1_6110))) (ec53842_526_1_8210 s ec53842_526_1_5081 ec53842_526_1_5638 Bool.true Bool.true (ec53842_526_1_8218 s ec53842_526_1_5041 Bool.true (nat_lit 524287999974) (ec53842_526_1_8205 s (ec53842_526_1_6870 s) (ec53842_526_1_6686 s) ec53842_526_1_3100 ec53842_526_1_4081 (ec53842_526_1_8213 s (ec53842_526_1_6726 s) ec53842_526_1_3006 (nat_lit 65536) (ec53842_526_1_8193 s ec53842_526_1_1571 (ec53842_526_1_6726 s) (ec53842_526_1_8078 s) (ec53842_526_1_8203 s))) (ec53842_526_1_8212 s (ec53842_526_1_6523 s) ec53842_526_1_512 ec53842_526_1_2824 ec53842_526_1_2029 (ec53842_526_1_9055 s) (ec53842_526_1_8227 s (nat_lit 1048576) (ec53842_526_1_9317 s))) (ec53842_526_1_7728 s genericMarker))) (ec53842_526_1_8210 s ec53842_526_1_4911 ec53842_526_1_4240 Bool.false Bool.true (ec53842_526_1_8218 s ec53842_526_1_4869 Bool.false (nat_lit 26214399) (ec53842_526_1_8207 s (ec53842_526_1_6790 s) (ec53842_526_1_6756 s) ec53842_526_1_2583 ec53842_526_1_4029 (ec53842_526_1_8193 s ec53842_526_1_1220 (ec53842_526_1_6790 s) (ec53842_526_1_7838 s) (ec53842_526_1_9125 s)) (ec53842_526_1_8212 s ec53842_526_1_1804 (ec53842_526_1_6634 s) ec53842_526_1_2327 ec53842_526_1_2521 (ec53842_526_1_8202 s ec53842_526_1_705 ec53842_526_1_1804 (ec53842_526_1_7656 s) (ec53842_526_1_9194 s)) (ec53842_526_1_8202 s ec53842_526_1_868 (ec53842_526_1_6634 s) (ec53842_526_1_7697 s) (ec53842_526_1_9161 s))) (ec53842_526_1_7849 s genericMarker))) (ec53842_526_1_8218 s ec53842_526_1_4164 Bool.true (nat_lit 34359738366361599) (ec53842_526_1_8205 s ec53842_526_1_543 (ec53842_526_1_6726 s) ec53842_526_1_2088 ec53842_526_1_3002 (ec53842_526_1_8213 s ec53842_526_1_335 ec53842_526_1_1956 (nat_lit 18446744073709551616) (ec53842_526_1_8193 s ec53842_526_1_70 ec53842_526_1_335 (ec53842_526_1_7045 s) (ec53842_526_1_9297 s))) (ec53842_526_1_8202 s ec53842_526_1_1571 (ec53842_526_1_6726 s) (ec53842_526_1_8078 s) (ec53842_526_1_8203 s)) (ec53842_526_1_9258 s genericMarker)))))

private theorem ec53842_526_1_9875 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8828 s B) ec53842_526_1_5955 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8828 s B) (Nat.add ec53842_526_1_5331 ec53842_526_1_5955) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8837 s B ec53842_526_1_5331 ec53842_526_1_5955 Bool.false Bool.false (ec53842_526_1_9849 s B)

private theorem ec53842_526_1_9891 :
    ∀ (s : Nat) (B : Real), @Eq Real (ec53842_526_1_6862 s) (ec53842_526_1_6790 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8828 s B) (Nat.add ec53842_526_1_4018 ec53842_526_1_3853) Bool.false :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8839 s B (ec53842_526_1_6790 s) (ec53842_526_1_6862 s) ec53842_526_1_4018 ec53842_526_1_3853 (ec53842_526_1_8831 s B ec53842_526_1_1391 (ec53842_526_1_6790 s) (ec53842_526_1_7901 s) (ec53842_526_1_9631 s B)) (ec53842_526_1_8827 s B ec53842_526_1_808 (ec53842_526_1_6862 s) (ec53842_526_1_7545 s) (ec53842_526_1_9662 s B))

private theorem ec53842_526_1_9892 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8828 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec53842_526_1_1804 (ec53842_526_1_6634 s))) (Nat.add ec53842_526_1_3938 ec53842_526_1_3969) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8842 s B ec53842_526_1_1804 (ec53842_526_1_6634 s) ec53842_526_1_3938 ec53842_526_1_3969 (ec53842_526_1_8831 s B ec53842_526_1_1057 ec53842_526_1_1804 (ec53842_526_1_7695 s) (ec53842_526_1_9653 s B)) (ec53842_526_1_8831 s B ec53842_526_1_1319 (ec53842_526_1_6634 s) (ec53842_526_1_7750 s) (ec53842_526_1_9641 s B))

private theorem ec53842_526_1_9910 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8828 s B) (Nat.add ec53842_526_1_4018 ec53842_526_1_3853) Bool.false :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_9891 s B (ec53842_526_1_8679 s)

private theorem ec53842_526_1_9916 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8828 s B) (ec53842_526_1_6790 s) ec53842_526_1_4028 → @Eq Real (ec53842_526_1_6790 s) (ec53842_526_1_6756 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8828 s B) (Nat.add ec53842_526_1_5222 ec53842_526_1_4028) Bool.false :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8839 s B (ec53842_526_1_6756 s) (ec53842_526_1_6790 s) ec53842_526_1_5222 ec53842_526_1_4028 (ec53842_526_1_9892 s B)

private theorem ec53842_526_1_9936 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8828 s B) (Nat.mul (Nat.succ (nat_lit 157286399)) ec53842_526_1_5211) Bool.false :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8840 s B ec53842_526_1_5211 Bool.false (nat_lit 157286399) (ec53842_526_1_9910 s B)

private theorem ec53842_526_1_9947 :
    ∀ (s : Nat) (B : Real), @Eq Real (ec53842_526_1_7007 s B) (ec53842_526_1_6995 s B ec53842_526_1_180) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8828 s B) (Nat.add ec53842_526_1_5486 ec53842_526_1_4234) Bool.false :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8839 s B (ec53842_526_1_6995 s B ec53842_526_1_180) (ec53842_526_1_7007 s B) ec53842_526_1_5486 ec53842_526_1_4234 (ec53842_526_1_8842 s B (ec53842_526_1_6930 s B) ec53842_526_1_180 ec53842_526_1_4499 ec53842_526_1_4255 (ec53842_526_1_8831 s B ec53842_526_1_2552 (ec53842_526_1_6930 s B) (ec53842_526_1_8640 s B) (ec53842_526_1_9517 s B)) (ec53842_526_1_8831 s B ec53842_526_1_1880 ec53842_526_1_180 (ec53842_526_1_8268 s B) (ec53842_526_1_9580 s B))) (ec53842_526_1_8827 s B ec53842_526_1_1775 (ec53842_526_1_7007 s B) (ec53842_526_1_8179 s) (ec53842_526_1_9596 s B))

private theorem ec53842_526_1_9953 :
    ∀ (s : Nat) (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8828 s B) (Nat.add ec53842_526_1_5486 ec53842_526_1_4234) Bool.false :=
  fun (s : Nat) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ ec53842_526_1_9947 s B ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec53842_526_1_6890 s B) (ec53842_526_1_6750 s B) Bool.false (nat_lit 2) (nat_lit 1) (ec53842_526_1_7191 s B) (@Eq.refl Bool Bool.true)).1 (ec53842_526_1_7370 s B hB))

private theorem ec53842_526_1_9955 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec53842_526_1_2272 (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_6522 s)) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_7528 s genericMarker

private theorem ec53842_526_1_9956 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → Not (ec53842_526_1_6596 s (ec53842_526_1_6536 s)) → False :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (h : Not (ec53842_526_1_6596 s (ec53842_526_1_6536 s))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 635007951189246000008) ec53842_526_1_1460 (ec53842_526_1_7954 s) (Nat.add ec53842_526_1_5706 ec53842_526_1_6092) (ec53842_526_1_7999 s ec53842_526_1_5706 ec53842_526_1_6092 Bool.true Bool.true (ec53842_526_1_7999 s ec53842_526_1_4485 ec53842_526_1_5018 Bool.true Bool.true (ec53842_526_1_7999 s ec53842_526_1_3627 ec53842_526_1_1823 Bool.true Bool.true (ec53842_526_1_8002 s (ec53842_526_1_6703 s) (ec53842_526_1_6658 s) ec53842_526_1_2481 ec53842_526_1_1694 (ec53842_526_1_7972 s ec53842_526_1_1261 (ec53842_526_1_6703 s) (ec53842_526_1_7866 s) (ec53842_526_1_7981 s)) (ec53842_526_1_7977 s ec53842_526_1_5 (ec53842_526_1_6658 s) ec53842_526_1_857 (ec53842_526_1_9146 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.true (ec53842_526_1_6536 s) (ec53842_526_1_6544 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec53842_526_1_6544 s) (ec53842_526_1_6536 s) h) ((ec53842_526_1_6906 s).1 (ec53842_526_1_6512 s (ec53842_526_1_6527 s (ec53842_526_1_7142 s genericMarker)))))) (ec53842_526_1_8000 s ec53842_526_1_1700 Bool.true (nat_lit 105833783777034239999) (ec53842_526_1_8002 s OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 (nat_lit 0) ec53842_526_1_1570 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53842_526_1_7970 s)) (ec53842_526_1_9186 s) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (ec53842_526_1_7999 s ec53842_526_1_3872 ec53842_526_1_3370 Bool.true Bool.false (ec53842_526_1_8000 s ec53842_526_1_3744 Bool.true (nat_lit 50465865727999) (ec53842_526_1_8002 s ec53842_526_1_2272 (ec53842_526_1_6866 s) ec53842_526_1_1960 ec53842_526_1_2417 (ec53842_526_1_7972 s ec53842_526_1_456 ec53842_526_1_2272 (ec53842_526_1_7199 s) (ec53842_526_1_9106 s)) (ec53842_526_1_7977 s ec53842_526_1_1086 (ec53842_526_1_6866 s) (ec53842_526_1_7690 s) (ec53842_526_1_8710 s)) (ec53842_526_1_6994 s (ec53842_526_1_6884 s (ec53842_526_1_9955 s genericMarker))))) (ec53842_526_1_8000 s ec53842_526_1_3175 Bool.false (nat_lit 52917295621603327999) (ec53842_526_1_8004 s ec53842_526_1_515 ec53842_526_1_1576 ec53842_526_1_1619 ec53842_526_1_1735 (ec53842_526_1_7997 s ec53842_526_1_335 ec53842_526_1_1526 (nat_lit 2) (ec53842_526_1_7972 s (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 635007951189246000008)) (ec53842_526_1_9168 s))) (ec53842_526_1_7977 s ec53842_526_1_193 ec53842_526_1_1576 (ec53842_526_1_7017 s) (ec53842_526_1_9130 s)) ec53842_526_1_2354)))) (ec53842_526_1_7999 s ec53842_526_1_5096 ec53842_526_1_5852 Bool.false Bool.true (ec53842_526_1_7999 s ec53842_526_1_3951 ec53842_526_1_3461 Bool.false Bool.false (ec53842_526_1_8004 s (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 12000) (ec53842_526_1_6522 s)) (ec53842_526_1_6703 s) ec53842_526_1_2169 ec53842_526_1_2513 (ec53842_526_1_7997 s (ec53842_526_1_6522 s) ec53842_526_1_2111 (nat_lit 12000) (ec53842_526_1_7972 s ec53842_526_1_690 (ec53842_526_1_6522 s) (ec53842_526_1_7382 s) (ec53842_526_1_9046 s))) (ec53842_526_1_7977 s ec53842_526_1_1261 (ec53842_526_1_6703 s) (ec53842_526_1_7866 s) (ec53842_526_1_7981 s)) (ec53842_526_1_6906 s).2.1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec53842_526_1_7970 s) (ec53842_526_1_6658 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 250) (ec53842_526_1_6522 s)) ec53842_526_1_1670 ec53842_526_1_2212 (ec53842_526_1_7972 s ec53842_526_1_5 (ec53842_526_1_6658 s) ec53842_526_1_857 (ec53842_526_1_9146 s)) (ec53842_526_1_8003 s (ec53842_526_1_6522 s) ec53842_526_1_2091 (nat_lit 250) (ec53842_526_1_9107 s)) (ec53842_526_1_6468 s ec53842_526_1_307 (@Eq.refl Bool Bool.true)).2.2.1)) (ec53842_526_1_7999 s ec53842_526_1_3591 ec53842_526_1_5610 Bool.false Bool.true (ec53842_526_1_8000 s ec53842_526_1_3473 Bool.false (nat_lit 50465865727999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53842_526_1_7970 s) ec53842_526_1_1644 ec53842_526_1_2272 ec53842_526_1_1916 ec53842_526_1_1873 (ec53842_526_1_7997 s ec53842_526_1_1576 ec53842_526_1_1792 (nat_lit 1048576) (ec53842_526_1_7972 s ec53842_526_1_193 ec53842_526_1_1576 (ec53842_526_1_7017 s) (ec53842_526_1_9130 s))) (ec53842_526_1_7977 s ec53842_526_1_456 ec53842_526_1_2272 (ec53842_526_1_7199 s) (ec53842_526_1_9106 s)) ec53842_526_1_5375)) (ec53842_526_1_7999 s ec53842_526_1_4590 ec53842_526_1_4681 Bool.true Bool.true (ec53842_526_1_8000 s ec53842_526_1_4494 Bool.true (nat_lit 11749) (ec53842_526_1_8002 s (ec53842_526_1_6817 s) (ec53842_526_1_6700 s) ec53842_526_1_2380 ec53842_526_1_3399 (ec53842_526_1_7997 s (ec53842_526_1_6647 s) ec53842_526_1_2207 (nat_lit 65536) (ec53842_526_1_7972 s ec53842_526_1_816 (ec53842_526_1_6647 s) (ec53842_526_1_7581 s) (ec53842_526_1_8939 s))) (ec53842_526_1_7998 s (ec53842_526_1_6522 s) ec53842_526_1_512 ec53842_526_1_2091 ec53842_526_1_1645 (ec53842_526_1_9107 s) (ec53842_526_1_9200 s)) (ec53842_526_1_6758 s (ec53842_526_1_6709 s (ec53842_526_1_6693 s (ec53842_526_1_6642 s (ec53842_526_1_7335 s genericMarker))))))) (ec53842_526_1_8000 s ec53842_526_1_4633 Bool.true (nat_lit 770047999) (ec53842_526_1_8002 s (ec53842_526_1_7018 s) (ec53842_526_1_6856 s) ec53842_526_1_2532 ec53842_526_1_3474 (ec53842_526_1_7997 s (ec53842_526_1_6866 s) ec53842_526_1_2411 (nat_lit 65536) (ec53842_526_1_7972 s ec53842_526_1_1086 (ec53842_526_1_6866 s) (ec53842_526_1_7690 s) (ec53842_526_1_8710 s))) (ec53842_526_1_7998 s (ec53842_526_1_6647 s) ec53842_526_1_512 ec53842_526_1_2162 ec53842_526_1_1645 (ec53842_526_1_7977 s ec53842_526_1_816 (ec53842_526_1_6647 s) (ec53842_526_1_7581 s) (ec53842_526_1_8939 s)) (ec53842_526_1_9200 s)) (ec53842_526_1_6957 s (ec53842_526_1_6831 s (ec53842_526_1_6838 s (ec53842_526_1_6861 s (ec53842_526_1_9955 s genericMarker))))))))))) (@Eq.refl Bool Bool.true)

private theorem ec53842_526_1_9958 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ec53842_526_1_6596 s (ec53842_526_1_6536 s) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ @Classical.byContradiction (ec53842_526_1_6596 s (ec53842_526_1_6536 s)) (ec53842_526_1_9956 s genericMarker)

private theorem ec53842_526_1_9966 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8828 s B) ec53842_526_1_5311 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8828 s B) (Nat.add ec53842_526_1_5251 ec53842_526_1_5311) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8837 s B ec53842_526_1_5251 ec53842_526_1_5311 Bool.false Bool.false (ec53842_526_1_9936 s B)

private theorem ec53842_526_1_9967 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes) (B : Real), ec53842_526_1_16 (ec53842_526_1_6875 s p B) (OAI.NumberTheory.Transcendence.LoopD.ampFrame s) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) (B : Real) ↦ @Eq.mpr (ec53842_526_1_16 (ec53842_526_1_6875 s p B) (OAI.NumberTheory.Transcendence.LoopD.ampFrame s)) (ec53842_526_1_6596 s (ec53842_526_1_6536 s)) (@id (@Eq Prop (ec53842_526_1_16 (ec53842_526_1_6875 s p B) (OAI.NumberTheory.Transcendence.LoopD.ampFrame s)) (ec53842_526_1_6596 s (ec53842_526_1_6536 s))) (@ec53842_526_1_10 (OAI.NumberTheory.Transcendence.LoopD.ampFrame s) (ec53842_526_1_6536 s) (ec53842_526_1_6596 s) (OAI.NumberTheory.Transcendence.LoopD.ampFrame_def s))) (ec53842_526_1_9958 s genericMarker)

private theorem ec53842_526_1_9968 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes) (B : Real), @LE.le Real Real.instLE (Real.exp (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (OAI.NumberTheory.Transcendence.LoopD.ampFrame s))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.n (ec53842_526_1_6534 s p B))) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Mobile.Config.goodPrec (ec53842_526_1_6534 s p B)) (ec53842_526_1_6432 s B) → OAI.NumberTheory.Transcendence.Mobile.Config.ValidAmp (ec53842_526_1_6534 s p B) (OAI.NumberTheory.Transcendence.LoopD.ampFrame s) (ec53842_526_1_6432 s B) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Mobile.Config.ValidAmp.mk (ec53842_526_1_6534 s p B) (OAI.NumberTheory.Transcendence.LoopD.ampFrame s) (ec53842_526_1_6432 s B) (ec53842_526_1_9967 s genericMarker p B)

private theorem ec53842_526_1_9988 :
    ∀ (s : Nat) (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8828 s B) (Nat.mul (Nat.succ (nat_lit 99)) ec53842_526_1_5849) Bool.false :=
  fun (s : Nat) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ ec53842_526_1_8840 s B ec53842_526_1_5849 Bool.false (nat_lit 99) (ec53842_526_1_9953 s B hB)

private theorem ec53842_526_1_9995 :
    ∀ (s : Nat) (B : Real), @LT.lt Real Real.instLT ec53842_526_1_543 (ec53842_526_1_6726 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8828 s B) (Nat.add ec53842_526_1_3441 ec53842_526_1_4142) Bool.true :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8836 s B ec53842_526_1_543 (ec53842_526_1_6726 s) ec53842_526_1_3441 ec53842_526_1_4142 (ec53842_526_1_8833 s B ec53842_526_1_335 ec53842_526_1_3413 (nat_lit 18446744073709551616) (ec53842_526_1_8831 s B (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7605903601369376409392542387904087600)) (ec53842_526_1_9702 s B))) (ec53842_526_1_8827 s B ec53842_526_1_1621 (ec53842_526_1_6726 s) (ec53842_526_1_8062 s) (ec53842_526_1_9606 s B))

private theorem ec53842_526_1_10007 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8828 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec53842_526_1_1804 ec53842_526_1_1796) (Nat.add ec53842_526_1_3912 ec53842_526_1_3850) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8834 s B ec53842_526_1_1804 ec53842_526_1_1796 ec53842_526_1_3912 ec53842_526_1_3850 (ec53842_526_1_8827 s B ec53842_526_1_1057 ec53842_526_1_1804 (ec53842_526_1_7695 s) (ec53842_526_1_9653 s B)) (ec53842_526_1_8835 s B ec53842_526_1_1638 ec53842_526_1_3704 (nat_lit 1) (ec53842_526_1_8827 s B ec53842_526_1_677 ec53842_526_1_1638 (ec53842_526_1_7404 s) (ec53842_526_1_9674 s B)))

private theorem ec53842_526_1_10009 :
    ∀ (s : Nat) (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8828 s B) ec53842_526_1_5721 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8828 s B) (Nat.add ec53842_526_1_5860 ec53842_526_1_5721) (Bool.or Bool.false Bool.true) :=
  fun (s : Nat) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ ec53842_526_1_8837 s B ec53842_526_1_5860 ec53842_526_1_5721 Bool.false Bool.true (ec53842_526_1_9988 s B hB)

private theorem ec53842_526_1_10010 :
    ∀ (s : Nat) (p : Nat.Primes), @LT.lt Real Real.instLT (ec53842_526_1_6892 s) (ec53842_526_1_6704 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8877 s p) (Nat.add ec53842_526_1_4610 ec53842_526_1_5265) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8880 s p (ec53842_526_1_6892 s) (ec53842_526_1_6704 s) ec53842_526_1_4610 ec53842_526_1_5265 (ec53842_526_1_8884 s p (ec53842_526_1_6679 s) ec53842_526_1_4557 (nat_lit 65536) (ec53842_526_1_8878 s p ec53842_526_1_2748 (ec53842_526_1_6679 s) (ec53842_526_1_8684 s p) (ec53842_526_1_9390 s p))) (ec53842_526_1_8891 s p (ec53842_526_1_6536 s) ec53842_526_1_512 ec53842_526_1_4448 ec53842_526_1_3388 (ec53842_526_1_9523 s p) (ec53842_526_1_9709 s p))

private theorem ec53842_526_1_10015 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8877 s p) (Nat.add ec53842_526_1_4610 ec53842_526_1_5265) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_10010 s p (ec53842_526_1_7176 s)

private theorem ec53842_526_1_10026 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8828 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6523 s) ec53842_526_1_512) (Nat.add ec53842_526_1_4083 ec53842_526_1_3478) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8834 s B (ec53842_526_1_6523 s) ec53842_526_1_512 ec53842_526_1_4083 ec53842_526_1_3478 (ec53842_526_1_8827 s B ec53842_526_1_1522 (ec53842_526_1_6523 s) (ec53842_526_1_7983 s) (ec53842_526_1_9618 s B)) (ec53842_526_1_9711 s B)

private theorem ec53842_526_1_10037 :
    ∀ (s : Nat) (p : Nat.Primes), @LT.lt Real Real.instLT ec53842_526_1_543 (ec53842_526_1_6726 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8877 s p) (Nat.add ec53842_526_1_3406 ec53842_526_1_3953) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8880 s p ec53842_526_1_543 (ec53842_526_1_6726 s) ec53842_526_1_3406 ec53842_526_1_3953 (ec53842_526_1_8884 s p ec53842_526_1_335 ec53842_526_1_3280 (nat_lit 18446744073709551616) (ec53842_526_1_8878 s p (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2701680341736413912086309326251636300)) (ec53842_526_1_9700 s p))) (ec53842_526_1_8876 s p ec53842_526_1_1452 (ec53842_526_1_6726 s) (ec53842_526_1_7796 s) (ec53842_526_1_9624 s p))

private theorem ec53842_526_1_10041 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8877 s p) (Nat.mul (Nat.succ (nat_lit 699)) ec53842_526_1_5803) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8892 s p ec53842_526_1_5803 Bool.true (nat_lit 699) (ec53842_526_1_10015 s p)

private theorem ec53842_526_1_10042 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8877 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec53842_526_1_1804 ec53842_526_1_1796) (Nat.add ec53842_526_1_3849 ec53842_526_1_3573) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8891 s p ec53842_526_1_1804 ec53842_526_1_1796 ec53842_526_1_3849 ec53842_526_1_3573 (ec53842_526_1_8876 s p ec53842_526_1_1147 ec53842_526_1_1804 (ec53842_526_1_7653 s) (ec53842_526_1_9648 s p)) (ec53842_526_1_8885 s p ec53842_526_1_1638 ec53842_526_1_3490 (nat_lit 1) (ec53842_526_1_8876 s p ec53842_526_1_279 ec53842_526_1_1638 ec53842_526_1_1864 (ec53842_526_1_9685 s p)))

private theorem ec53842_526_1_10076 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (ec53842_526_1_6659 s) (ec53842_526_1_6678 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8877 s p) (Nat.add ec53842_526_1_3665 ec53842_526_1_3575) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8881 s p (ec53842_526_1_6678 s) (ec53842_526_1_6659 s) ec53842_526_1_3665 ec53842_526_1_3575 (ec53842_526_1_8878 s p ec53842_526_1_591 (ec53842_526_1_6678 s) (ec53842_526_1_6992 s) (ec53842_526_1_9668 s p)) (ec53842_526_1_8876 s p ec53842_526_1_384 (ec53842_526_1_6659 s) ec53842_526_1_3500 (ec53842_526_1_9678 s p))

private theorem ec53842_526_1_10079 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8877 s p) (Nat.add ec53842_526_1_3665 ec53842_526_1_3575) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_10076 s p (ec53842_526_1_6625 s)

private theorem ec53842_526_1_10093 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8877 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6523 s) ec53842_526_1_512) (Nat.add ec53842_526_1_3934 ec53842_526_1_3388) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8891 s p (ec53842_526_1_6523 s) ec53842_526_1_512 ec53842_526_1_3934 ec53842_526_1_3388 (ec53842_526_1_8876 s p ec53842_526_1_1289 (ec53842_526_1_6523 s) (ec53842_526_1_7692 s) (ec53842_526_1_9637 s p)) (ec53842_526_1_9709 s p)

private theorem ec53842_526_1_10097 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8877 s p) ec53842_526_1_5649 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8877 s p) (Nat.add ec53842_526_1_5815 ec53842_526_1_5649) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8882 s p ec53842_526_1_5815 ec53842_526_1_5649 Bool.true Bool.true (ec53842_526_1_10041 s p)

private theorem ec53842_526_1_10103 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8877 s p) (Nat.mul (Nat.succ (nat_lit 24)) ec53842_526_1_5012) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8892 s p ec53842_526_1_5012 Bool.false (nat_lit 24) (ec53842_526_1_10079 s p)

private theorem ec53842_526_1_10123 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8828 s B) (Nat.add ec53842_526_1_3441 ec53842_526_1_4142) Bool.true :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (B : Real) ↦ ec53842_526_1_9995 s B (ec53842_526_1_9258 s genericMarker)

private theorem ec53842_526_1_10133 :
    ∀ (s : Nat) (B : Real), @Eq Real (ec53842_526_1_6728 s) (ec53842_526_1_6721 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8828 s B) (Nat.add ec53842_526_1_3546 ec53842_526_1_3633) Bool.false :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8832 s B (ec53842_526_1_6728 s) (ec53842_526_1_6721 s) ec53842_526_1_3546 ec53842_526_1_3633 (ec53842_526_1_8831 s B ec53842_526_1_292 (ec53842_526_1_6728 s) ec53842_526_1_1837 (ec53842_526_1_9690 s B)) (ec53842_526_1_9691 s B)

private theorem ec53842_526_1_10135 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8828 s B) (Nat.add ec53842_526_1_3546 ec53842_526_1_3633) Bool.false :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_10133 s B (ec53842_526_1_6617 s)

private theorem ec53842_526_1_10142 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8828 s B) (Nat.mul (Nat.succ (nat_lit 103079215103999999)) ec53842_526_1_5173) Bool.true :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (B : Real) ↦ ec53842_526_1_8840 s B ec53842_526_1_5173 Bool.true (nat_lit 103079215103999999) (ec53842_526_1_10123 s genericMarker B)

private theorem ec53842_526_1_10146 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8828 s B) (Nat.mul (Nat.succ (nat_lit 99999)) ec53842_526_1_5008) Bool.false :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8840 s B ec53842_526_1_5008 Bool.false (nat_lit 99999) (ec53842_526_1_10135 s B)

private theorem ec53842_526_1_10150 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8828 s B) ec53842_526_1_5448 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8828 s B) (Nat.add ec53842_526_1_5209 ec53842_526_1_5448) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (B : Real) ↦ ec53842_526_1_8837 s B ec53842_526_1_5209 ec53842_526_1_5448 Bool.true Bool.true (ec53842_526_1_10142 s genericMarker B)

private theorem ec53842_526_1_10151 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8877 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6678 s) ec53842_526_1_512) (Nat.add ec53842_526_1_3647 ec53842_526_1_3388) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8891 s p (ec53842_526_1_6678 s) ec53842_526_1_512 ec53842_526_1_3647 ec53842_526_1_3388 (ec53842_526_1_8876 s p ec53842_526_1_591 (ec53842_526_1_6678 s) (ec53842_526_1_6992 s) (ec53842_526_1_9668 s p)) (ec53842_526_1_9709 s p)

private theorem ec53842_526_1_10158 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8877 s p) (Nat.add ec53842_526_1_3406 ec53842_526_1_3953) Bool.true :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) ↦ ec53842_526_1_10037 s p (ec53842_526_1_9325 s genericMarker)

private theorem ec53842_526_1_10164 :
    ∀ (s : Nat) (B : Real), @LT.lt Real Real.instLT ec53842_526_1_1818 ec53842_526_1_569 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8828 s B) (Nat.add ec53842_526_1_3818 ec53842_526_1_3451) Bool.true :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8836 s B ec53842_526_1_1818 ec53842_526_1_569 ec53842_526_1_3818 ec53842_526_1_3451 (ec53842_526_1_8833 s B ec53842_526_1_1638 ec53842_526_1_3760 (nat_lit 100) (ec53842_526_1_9682 s B)) (ec53842_526_1_8854 s B (nat_lit 70) (ec53842_526_1_9706 s B))

private theorem ec53842_526_1_10165 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8828 s B) (Nat.add ec53842_526_1_3818 ec53842_526_1_3451) Bool.true :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_10164 s B OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2

private theorem ec53842_526_1_10166 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8828 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6721 s) ec53842_526_1_512) (Nat.add ec53842_526_1_3633 ec53842_526_1_3478) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8834 s B (ec53842_526_1_6721 s) ec53842_526_1_512 ec53842_526_1_3633 ec53842_526_1_3478 (ec53842_526_1_9691 s B) (ec53842_526_1_9711 s B)

private theorem ec53842_526_1_10167 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (ec53842_526_1_6753 s) (ec53842_526_1_6795 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8877 s p) (Nat.add ec53842_526_1_5218 ec53842_526_1_4369) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_9826 s p (ec53842_526_1_8876 s p ec53842_526_1_2349 (ec53842_526_1_6753 s) (ec53842_526_1_8628 s p) (ec53842_526_1_9524 s p))

private theorem ec53842_526_1_10172 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8877 s p) (Nat.add ec53842_526_1_5218 ec53842_526_1_4369) Bool.false :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) ↦ ec53842_526_1_10167 s p (ec53842_526_1_7035 s (ec53842_526_1_6745 s (ec53842_526_1_6934 s (ec53842_526_1_7474 s genericMarker))))

private theorem ec53842_526_1_10174 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8877 s p) (Nat.mul (Nat.succ (nat_lit 36614596198399999)) ec53842_526_1_5068) Bool.true :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) ↦ ec53842_526_1_8892 s p ec53842_526_1_5068 Bool.true (nat_lit 36614596198399999) (ec53842_526_1_10158 s genericMarker p)

private theorem ec53842_526_1_10178 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8828 s B) (Nat.mul (Nat.succ (nat_lit 1572862)) ec53842_526_1_5049) Bool.true :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8840 s B ec53842_526_1_5049 Bool.true (nat_lit 1572862) (ec53842_526_1_10165 s B)

private theorem ec53842_526_1_10183 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8877 s p) (Nat.mul (Nat.succ (nat_lit 1638399)) ec53842_526_1_5761) Bool.false :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) ↦ ec53842_526_1_8892 s p ec53842_526_1_5761 Bool.false (nat_lit 1638399) (ec53842_526_1_10172 s genericMarker p)

private theorem ec53842_526_1_10185 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8877 s p) ec53842_526_1_5523 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8877 s p) (Nat.add ec53842_526_1_5105 ec53842_526_1_5523) (Bool.or Bool.true Bool.false) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) ↦ ec53842_526_1_8882 s p ec53842_526_1_5105 ec53842_526_1_5523 Bool.true Bool.false (ec53842_526_1_10174 s genericMarker p)

private theorem ec53842_526_1_10186 :
    ∀ (s : Nat) (p : Nat.Primes), @LT.lt Real Real.instLT ec53842_526_1_1818 ec53842_526_1_569 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8877 s p) (Nat.add ec53842_526_1_3547 ec53842_526_1_3421) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8880 s p ec53842_526_1_1818 ec53842_526_1_569 ec53842_526_1_3547 ec53842_526_1_3421 (ec53842_526_1_8884 s p ec53842_526_1_1638 ec53842_526_1_3444 (nat_lit 100) (ec53842_526_1_8878 s p ec53842_526_1_279 ec53842_526_1_1638 ec53842_526_1_1864 (ec53842_526_1_9685 s p))) (ec53842_526_1_8899 s p (nat_lit 70) (ec53842_526_1_9705 s p))

private theorem ec53842_526_1_10187 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8877 s p) (Nat.add ec53842_526_1_3547 ec53842_526_1_3421) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_10186 s p OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2

private theorem ec53842_526_1_10191 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8828 s B) ec53842_526_1_6100 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8828 s B) (Nat.add ec53842_526_1_5082 ec53842_526_1_6100) (Bool.or Bool.true Bool.false) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8837 s B ec53842_526_1_5082 ec53842_526_1_6100 Bool.true Bool.false (ec53842_526_1_10178 s B)

private theorem ec53842_526_1_10196 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8877 s p) ec53842_526_1_5882 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8877 s p) (Nat.add ec53842_526_1_5771 ec53842_526_1_5882) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) ↦ ec53842_526_1_8882 s p ec53842_526_1_5771 ec53842_526_1_5882 Bool.false Bool.false (ec53842_526_1_10183 s genericMarker p)

private theorem ec53842_526_1_10200 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8877 s p) (Nat.mul (Nat.succ (nat_lit 16383)) ec53842_526_1_4880) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8892 s p ec53842_526_1_4880 Bool.true (nat_lit 16383) (ec53842_526_1_10187 s p)

private theorem ec53842_526_1_10209 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8877 s p) ec53842_526_1_5562 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8877 s p) (Nat.add ec53842_526_1_4943 ec53842_526_1_5562) (Bool.or Bool.true Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8882 s p ec53842_526_1_4943 ec53842_526_1_5562 Bool.true Bool.false (ec53842_526_1_10200 s p)

private theorem ec53842_526_1_10239 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8828 s B) (Nat.add ec53842_526_1_3592 ec53842_526_1_3691) (Bool.or Bool.true Bool.false) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8837 s B ec53842_526_1_3592 ec53842_526_1_3691 Bool.true Bool.false (ec53842_526_1_8840 s B ec53842_526_1_3482 Bool.true (nat_lit 1901475900342344100595787363773317189) (ec53842_526_1_8836 s B OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 (nat_lit 0) ec53842_526_1_3432 (ec53842_526_1_8841 s B) (ec53842_526_1_9706 s B) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec53842_526_1_8840 s B ec53842_526_1_3536 Bool.false (nat_lit 157286399) (ec53842_526_1_8839 s B OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_513 (nat_lit 0) ec53842_526_1_3465 (ec53842_526_1_8841 s B) (ec53842_526_1_8827 s B ec53842_526_1_137 ec53842_526_1_513 ec53842_526_1_880 (ec53842_526_1_9697 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)))

private theorem ec53842_526_1_10246 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8828 s B) ec53842_526_1_6196 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8828 s B) (Nat.add ec53842_526_1_5040 ec53842_526_1_6196) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8837 s B ec53842_526_1_5040 ec53842_526_1_6196 Bool.true Bool.true (ec53842_526_1_10239 s B)

private theorem ec53842_526_1_10251 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8877 s p) (Nat.add ec53842_526_1_5480 ec53842_526_1_5429) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8882 s p ec53842_526_1_5480 ec53842_526_1_5429 Bool.false Bool.false (ec53842_526_1_8892 s p ec53842_526_1_5438 Bool.false (nat_lit 24) (ec53842_526_1_8887 s p (ec53842_526_1_6588 s) (ec53842_526_1_6730 s) ec53842_526_1_4127 ec53842_526_1_4514 (ec53842_526_1_8878 s p ec53842_526_1_1810 (ec53842_526_1_6588 s) (ec53842_526_1_8152 s) (ec53842_526_1_9587 s p)) (ec53842_526_1_8885 s p (ec53842_526_1_6536 s) ec53842_526_1_4448 (nat_lit 100) (ec53842_526_1_9523 s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec53842_526_1_6588 s) (ec53842_526_1_6536 s) Bool.false (nat_lit 100) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec53842_526_1_1560 (ec53842_526_1_6536 s) Bool.false (nat_lit 100) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 100)))))) (ec53842_526_1_8892 s p ec53842_526_1_5402 Bool.false (nat_lit 45875199) (ec53842_526_1_8881 s p (ec53842_526_1_6711 s) (ec53842_526_1_6679 s) ec53842_526_1_3950 ec53842_526_1_4543 (ec53842_526_1_8901 s p (nat_lit 12000) (ec53842_526_1_9647 s p)) (ec53842_526_1_8876 s p ec53842_526_1_2748 (ec53842_526_1_6679 s) (ec53842_526_1_8684 s p) (ec53842_526_1_9390 s p)) (ec53842_526_1_6960 s)))

private theorem ec53842_526_1_10270 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8828 s B) (Nat.add ec53842_526_1_5680 ec53842_526_1_5060) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8837 s B ec53842_526_1_5680 ec53842_526_1_5060 Bool.false Bool.false (ec53842_526_1_8840 s B ec53842_526_1_5660 Bool.false (nat_lit 99) (ec53842_526_1_8832 s B (ec53842_526_1_6760 s) (ec53842_526_1_6537 s) ec53842_526_1_4708 ec53842_526_1_4773 (ec53842_526_1_8831 s B ec53842_526_1_2995 (ec53842_526_1_6760 s) (ec53842_526_1_8738 s B) (ec53842_526_1_9278 s B)) (ec53842_526_1_8827 s B ec53842_526_1_3169 (ec53842_526_1_6537 s) (ec53842_526_1_8778 s B) (ec53842_526_1_8830 s B)) (ec53842_526_1_6623 s))) (ec53842_526_1_10146 s B)

private theorem ec53842_526_1_10313 :
    ∀ (s : Nat) (B : Real), @Eq Real (ec53842_526_1_6790 s) (ec53842_526_1_6756 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8828 s B) (Nat.add ec53842_526_1_5222 ec53842_526_1_4028) Bool.false :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_9916 s B (ec53842_526_1_8827 s B ec53842_526_1_1391 (ec53842_526_1_6790 s) (ec53842_526_1_7901 s) (ec53842_526_1_9631 s B))

private theorem ec53842_526_1_10314 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8828 s B) (Nat.add ec53842_526_1_5222 ec53842_526_1_4028) Bool.false :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (B : Real) ↦ ec53842_526_1_10313 s B (ec53842_526_1_7849 s genericMarker)

private theorem ec53842_526_1_10322 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8828 s B) (Nat.mul (Nat.succ (nat_lit 157286399)) ec53842_526_1_5714) Bool.false :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (B : Real) ↦ ec53842_526_1_8840 s B ec53842_526_1_5714 Bool.false (nat_lit 157286399) (ec53842_526_1_10314 s genericMarker B)

private theorem ec53842_526_1_10324 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8828 s B) ec53842_526_1_6143 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8828 s B) (Nat.add ec53842_526_1_5724 ec53842_526_1_6143) (Bool.or Bool.false Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (B : Real) ↦ ec53842_526_1_8837 s B ec53842_526_1_5724 ec53842_526_1_6143 Bool.false Bool.true (ec53842_526_1_10322 s genericMarker B)

private theorem ec53842_526_1_10335 :
    ∀ (s : Nat) (B : Real), @LT.lt Real Real.instLT (ec53842_526_1_6870 s) (ec53842_526_1_6686 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8828 s B) (Nat.add ec53842_526_1_4218 ec53842_526_1_5147) Bool.true :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8836 s B (ec53842_526_1_6870 s) (ec53842_526_1_6686 s) ec53842_526_1_4218 ec53842_526_1_5147 (ec53842_526_1_8833 s B (ec53842_526_1_6726 s) ec53842_526_1_4137 (nat_lit 65536) (ec53842_526_1_8831 s B ec53842_526_1_1621 (ec53842_526_1_6726 s) (ec53842_526_1_8062 s) (ec53842_526_1_9606 s B))) (ec53842_526_1_10026 s B)

private theorem ec53842_526_1_10336 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8828 s B) (Nat.add ec53842_526_1_4218 ec53842_526_1_5147) Bool.true :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (B : Real) ↦ ec53842_526_1_10335 s B (ec53842_526_1_7728 s genericMarker)

private theorem ec53842_526_1_10345 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8828 s B) (Nat.mul (Nat.succ (nat_lit 1572863999999)) ec53842_526_1_5713) Bool.true :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (B : Real) ↦ ec53842_526_1_8840 s B ec53842_526_1_5713 Bool.true (nat_lit 1572863999999) (ec53842_526_1_10336 s genericMarker B)

private theorem ec53842_526_1_10372 :
    ∀ (s : Nat) (p : Nat.Primes), @LT.lt Real Real.instLT (ec53842_526_1_6870 s) (ec53842_526_1_6686 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8877 s p) (Nat.add ec53842_526_1_4036 ec53842_526_1_5046) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8880 s p (ec53842_526_1_6870 s) (ec53842_526_1_6686 s) ec53842_526_1_4036 ec53842_526_1_5046 (ec53842_526_1_8884 s p (ec53842_526_1_6726 s) ec53842_526_1_3979 (nat_lit 65536) (ec53842_526_1_8878 s p ec53842_526_1_1452 (ec53842_526_1_6726 s) (ec53842_526_1_7796 s) (ec53842_526_1_9624 s p))) (ec53842_526_1_10093 s p)

private theorem ec53842_526_1_10373 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8877 s p) (Nat.add ec53842_526_1_4036 ec53842_526_1_5046) Bool.true :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) ↦ ec53842_526_1_10372 s p (ec53842_526_1_7808 s genericMarker)

private theorem ec53842_526_1_10377 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8292 s p) (Nat.add ec53842_526_1_5963 ec53842_526_1_6022) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) ↦ ec53842_526_1_8307 s p ec53842_526_1_5963 ec53842_526_1_6022 Bool.true Bool.true (ec53842_526_1_8307 s p ec53842_526_1_4116 ec53842_526_1_5737 Bool.false Bool.true (ec53842_526_1_8296 s p ec53842_526_1_4031 Bool.false (nat_lit 24) (ec53842_526_1_8304 s p (ec53842_526_1_7130 s p) (ec53842_526_1_7103 s p) ec53842_526_1_2612 ec53842_526_1_2190 (ec53842_526_1_8290 s p ec53842_526_1_896 (ec53842_526_1_7130 s p) (ec53842_526_1_7643 s p) (ec53842_526_1_9229 s p)) (ec53842_526_1_8288 s p ec53842_526_1_283 (ec53842_526_1_7103 s p) ec53842_526_1_1830 (ec53842_526_1_9331 s p)) (ec53842_526_1_8924 s p))) (ec53842_526_1_8307 s p ec53842_526_1_5180 ec53842_526_1_4299 Bool.true Bool.false (ec53842_526_1_8296 s p ec53842_526_1_5136 Bool.true (nat_lit 199999) (ec53842_526_1_8301 s p (ec53842_526_1_6870 s) (ec53842_526_1_6686 s) ec53842_526_1_3290 ec53842_526_1_4223 (ec53842_526_1_8309 s p (ec53842_526_1_6726 s) ec53842_526_1_3228 (nat_lit 65536) (ec53842_526_1_8290 s p ec53842_526_1_1676 (ec53842_526_1_6726 s) (ec53842_526_1_8186 s p) (ec53842_526_1_8271 s p))) (ec53842_526_1_8313 s p (ec53842_526_1_6523 s) ec53842_526_1_512 ec53842_526_1_3098 ec53842_526_1_2103 (ec53842_526_1_9078 s p) (ec53842_526_1_8320 s p (nat_lit 1048576) (ec53842_526_1_9394 s p))) (ec53842_526_1_7808 s genericMarker))) (ec53842_526_1_8296 s p ec53842_526_1_4231 Bool.false (nat_lit 24) (ec53842_526_1_8312 s p ec53842_526_1_1804 (ec53842_526_1_6762 p) ec53842_526_1_2853 ec53842_526_1_2291 (ec53842_526_1_8290 s p ec53842_526_1_1332 ec53842_526_1_1804 (ec53842_526_1_7955 s p) (ec53842_526_1_9143 s p)) (ec53842_526_1_8288 s p ec53842_526_1_372 (ec53842_526_1_6762 p) (ec53842_526_1_7317 s p) (ec53842_526_1_9303 s p)) (ec53842_526_1_7501 p))))) (ec53842_526_1_9785 s genericMarker p)

private theorem ec53842_526_1_10383 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8877 s p) (Nat.mul (Nat.succ (nat_lit 558694399999)) ec53842_526_1_5634) Bool.true :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) ↦ ec53842_526_1_8892 s p ec53842_526_1_5634 Bool.true (nat_lit 558694399999) (ec53842_526_1_10373 s genericMarker p)

private theorem ec53842_526_1_10416 :
    ∀ (s : Nat) (B : Real), @LT.lt Real Real.instLT ec53842_526_1_513 ec53842_526_1_3341 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8828 s B) (Nat.add ec53842_526_1_3449 ec53842_526_1_5171) Bool.true :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8836 s B ec53842_526_1_513 ec53842_526_1_3341 ec53842_526_1_3449 ec53842_526_1_5171 (ec53842_526_1_8831 s B ec53842_526_1_137 ec53842_526_1_513 ec53842_526_1_880 (ec53842_526_1_9697 s B)) (ec53842_526_1_10007 s B)

private theorem ec53842_526_1_10417 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8828 s B) (Nat.add ec53842_526_1_3449 ec53842_526_1_5171) Bool.true :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_10416 s B ec53842_526_1_6360

private theorem ec53842_526_1_10423 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8828 s B) (Nat.mul (Nat.succ (nat_lit 157286399)) ec53842_526_1_5614) Bool.true :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8840 s B ec53842_526_1_5614 Bool.true (nat_lit 157286399) (ec53842_526_1_10417 s B)

private theorem ec53842_526_1_10424 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8877 s p) (Nat.add ec53842_526_1_5290 ec53842_526_1_5414) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_9850 s p (ec53842_526_1_8892 s p ec53842_526_1_5388 Bool.false (nat_lit 24) (ec53842_526_1_8881 s p (ec53842_526_1_7347 s p) (ec53842_526_1_7346 s p) ec53842_526_1_4199 ec53842_526_1_4270 (ec53842_526_1_8878 s p ec53842_526_1_1968 (ec53842_526_1_7347 s p) (ec53842_526_1_8221 s) (ec53842_526_1_9572 s p)) (ec53842_526_1_8876 s p ec53842_526_1_2015 (ec53842_526_1_7346 s p) (ec53842_526_1_8467 s p) (ec53842_526_1_9556 s p)) (ec53842_526_1_9053 s p)))

private theorem ec53842_526_1_10425 :
    ∀ (s : Nat) (p : Nat.Primes), @LT.lt Real Real.instLT ec53842_526_1_513 ec53842_526_1_3341 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8877 s p) (Nat.add ec53842_526_1_3394 ec53842_526_1_5069) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8880 s p ec53842_526_1_513 ec53842_526_1_3341 ec53842_526_1_3394 ec53842_526_1_5069 (ec53842_526_1_8878 s p ec53842_526_1_95 ec53842_526_1_513 ec53842_526_1_1017 (ec53842_526_1_9694 s p)) (ec53842_526_1_10042 s p)

private theorem ec53842_526_1_10426 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8877 s p) (Nat.add ec53842_526_1_3394 ec53842_526_1_5069) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_10425 s p ec53842_526_1_6360

private theorem ec53842_526_1_10430 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8828 s B) ec53842_526_1_5993 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8828 s B) (Nat.add ec53842_526_1_5630 ec53842_526_1_5993) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8837 s B ec53842_526_1_5630 ec53842_526_1_5993 Bool.true Bool.true (ec53842_526_1_10423 s B)

private theorem ec53842_526_1_10431 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8877 s p) ec53842_526_1_6238 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8877 s p) (Nat.add ec53842_526_1_6003 ec53842_526_1_6238) (Bool.or Bool.false Bool.true) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8882 s p ec53842_526_1_6003 ec53842_526_1_6238 Bool.false Bool.true (ec53842_526_1_10424 s p)

private theorem ec53842_526_1_10432 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8877 s p) (Nat.mul (Nat.succ (nat_lit 1638399)) ec53842_526_1_5552) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8892 s p ec53842_526_1_5552 Bool.true (nat_lit 1638399) (ec53842_526_1_10426 s p)

private theorem ec53842_526_1_10433 :
    ∀ (s : Nat) (p : Nat.Primes), @LT.lt Real Real.instLT (ec53842_526_1_7021 s) (ec53842_526_1_6896 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8877 s p) (Nat.add ec53842_526_1_3832 ec53842_526_1_4929) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8880 s p (ec53842_526_1_7021 s) (ec53842_526_1_6896 s) ec53842_526_1_3832 ec53842_526_1_4929 (ec53842_526_1_8884 s p (ec53842_526_1_6868 s) ec53842_526_1_3745 (nat_lit 65536) (ec53842_526_1_8878 s p ec53842_526_1_1021 (ec53842_526_1_6868 s) (ec53842_526_1_7434 s) (ec53842_526_1_9659 s p))) (ec53842_526_1_10151 s p)

private theorem ec53842_526_1_10434 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8877 s p) (Nat.add ec53842_526_1_3832 ec53842_526_1_4929) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_10433 s p (ec53842_526_1_7554 s)

private theorem ec53842_526_1_10435 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8877 s p) (Nat.add ec53842_526_1_4943 ec53842_526_1_5562) (Bool.or Bool.true Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_10209 s p (ec53842_526_1_8892 s p ec53842_526_1_5535 Bool.false (nat_lit 24) (ec53842_526_1_8881 s p (ec53842_526_1_7346 s p) (ec53842_526_1_7266 s p) ec53842_526_1_4273 ec53842_526_1_4654 (ec53842_526_1_8878 s p ec53842_526_1_2015 (ec53842_526_1_7346 s p) (ec53842_526_1_8467 s p) (ec53842_526_1_9556 s p)) (ec53842_526_1_8876 s p ec53842_526_1_2964 (ec53842_526_1_7266 s p) (ec53842_526_1_8744 s p) (ec53842_526_1_9167 s p)) (ec53842_526_1_7851 s p)))

private theorem ec53842_526_1_10441 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8200 s) (Nat.add ec53842_526_1_6063 ec53842_526_1_6176) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_8210 s ec53842_526_1_6063 ec53842_526_1_6176 Bool.true Bool.true (ec53842_526_1_8210 s ec53842_526_1_5047 ec53842_526_1_5775 Bool.true Bool.true (ec53842_526_1_8210 s ec53842_526_1_4480 ec53842_526_1_2284 Bool.true Bool.true (ec53842_526_1_8218 s ec53842_526_1_4381 Bool.true (nat_lit 24) (ec53842_526_1_8205 s ec53842_526_1_3673 (ec53842_526_1_6523 s) ec53842_526_1_2722 ec53842_526_1_2824 (ec53842_526_1_8193 s ec53842_526_1_1285 ec53842_526_1_3673 (ec53842_526_1_7952 s) (ec53842_526_1_9054 s)) (ec53842_526_1_9055 s) (ec53842_526_1_7395 s genericMarker))) (ec53842_526_1_8218 s ec53842_526_1_2086 Bool.true (nat_lit 633825300083891554708230059256709119) (ec53842_526_1_8205 s OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 (nat_lit 0) ec53842_526_1_1982 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53842_526_1_8200 s)) (ec53842_526_1_9317 s) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (ec53842_526_1_8210 s ec53842_526_1_3877 ec53842_526_1_5405 Bool.true Bool.false (ec53842_526_1_8218 s ec53842_526_1_3751 Bool.true (nat_lit 2883583) (ec53842_526_1_8205 s ec53842_526_1_1818 ec53842_526_1_569 ec53842_526_1_2201 ec53842_526_1_2033 (ec53842_526_1_8213 s ec53842_526_1_1638 ec53842_526_1_2031 (nat_lit 100) (ec53842_526_1_8193 s ec53842_526_1_254 ec53842_526_1_1638 (ec53842_526_1_7255 s) (ec53842_526_1_9267 s))) (ec53842_526_1_8227 s (nat_lit 70) (ec53842_526_1_9317 s)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2)) (ec53842_526_1_8210 s ec53842_526_1_4113 ec53842_526_1_4421 Bool.false Bool.false (ec53842_526_1_8218 s ec53842_526_1_4055 Bool.false (nat_lit 26214399) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec53842_526_1_8200 s) (ec53842_526_1_6669 s) (ec53842_526_1_6650 s) ec53842_526_1_2954 ec53842_526_1_1746 (ec53842_526_1_8213 s (ec53842_526_1_6523 s) ec53842_526_1_2858 (nat_lit 30000) (ec53842_526_1_8193 s ec53842_526_1_1377 (ec53842_526_1_6523 s) (ec53842_526_1_7974 s) (ec53842_526_1_8904 s))) (ec53842_526_1_8202 s (nat_lit 1) (ec53842_526_1_6650 s) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2535301200335566221169385594152550500)) (ec53842_526_1_9318 s)) (ec53842_526_1_6959 s))) (ec53842_526_1_8218 s ec53842_526_1_4314 Bool.false (nat_lit 26214399) (ec53842_526_1_8207 s (ec53842_526_1_6634 s) (ec53842_526_1_6674 s) ec53842_526_1_2524 ec53842_526_1_2967 (ec53842_526_1_8193 s ec53842_526_1_868 (ec53842_526_1_6634 s) (ec53842_526_1_7697 s) (ec53842_526_1_9161 s)) (ec53842_526_1_8215 s (ec53842_526_1_6523 s) ec53842_526_1_2824 (nat_lit 10000) (ec53842_526_1_9055 s)) (ec53842_526_1_6958 s)))))) (ec53842_526_1_9873 s genericMarker)

private theorem ec53842_526_1_10442 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8877 s p) ec53842_526_1_5990 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8877 s p) (Nat.add ec53842_526_1_5576 ec53842_526_1_5990) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8882 s p ec53842_526_1_5576 ec53842_526_1_5990 Bool.true Bool.true (ec53842_526_1_10432 s p)

private theorem ec53842_526_1_10446 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8877 s p) (Nat.mul (Nat.succ (nat_lit 24)) ec53842_526_1_5567) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8892 s p ec53842_526_1_5567 Bool.true (nat_lit 24) (ec53842_526_1_10434 s p)

private theorem ec53842_526_1_10452 :
    ∀ (s : Nat) (B : Real), @LT.lt Real Real.instLT (ec53842_526_1_6991 s) (ec53842_526_1_6820 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8828 s B) (Nat.add ec53842_526_1_3911 ec53842_526_1_4975) Bool.true :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8836 s B (ec53842_526_1_6991 s) (ec53842_526_1_6820 s) ec53842_526_1_3911 ec53842_526_1_4975 (ec53842_526_1_8833 s B (ec53842_526_1_6862 s) ec53842_526_1_3819 (nat_lit 65536) (ec53842_526_1_8831 s B ec53842_526_1_808 (ec53842_526_1_6862 s) (ec53842_526_1_7545 s) (ec53842_526_1_9662 s B))) (ec53842_526_1_10166 s B)

private theorem ec53842_526_1_10453 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8828 s B) (Nat.add ec53842_526_1_3911 ec53842_526_1_4975) Bool.true :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_10452 s B (ec53842_526_1_7552 s)

private theorem ec53842_526_1_10454 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8877 s p) ec53842_526_1_6179 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8877 s p) (Nat.add ec53842_526_1_5586 ec53842_526_1_6179) (Bool.or Bool.true Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8882 s p ec53842_526_1_5586 ec53842_526_1_6179 Bool.true Bool.false (ec53842_526_1_10446 s p)

private theorem ec53842_526_1_10460 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8828 s B) (Nat.mul (Nat.succ (nat_lit 2399)) ec53842_526_1_5592) Bool.true :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8840 s B ec53842_526_1_5592 Bool.true (nat_lit 2399) (ec53842_526_1_10453 s B)

private theorem ec53842_526_1_10471 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8877 s p) (Nat.add ec53842_526_1_5105 ec53842_526_1_5523) (Bool.or Bool.true Bool.false) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) ↦ ec53842_526_1_10185 s genericMarker p (ec53842_526_1_8892 s p ec53842_526_1_5492 Bool.false (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53842_526_1_8877 s p) (ec53842_526_1_6789 s) (ec53842_526_1_6932 s) ec53842_526_1_4489 ec53842_526_1_4345 (ec53842_526_1_8878 s p ec53842_526_1_2650 (ec53842_526_1_6789 s) (ec53842_526_1_8670 s p) (ec53842_526_1_9447 s p)) (ec53842_526_1_8876 s p ec53842_526_1_2193 (ec53842_526_1_6932 s) (ec53842_526_1_8589 s p) (ec53842_526_1_9540 s p)) (ec53842_526_1_9203 s)))

private theorem ec53842_526_1_10513 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8877 s p) (Nat.add ec53842_526_1_5351 ec53842_526_1_5054) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8882 s p ec53842_526_1_5351 ec53842_526_1_5054 Bool.false Bool.false (ec53842_526_1_8892 s p ec53842_526_1_5318 Bool.false (nat_lit 24) (ec53842_526_1_8881 s p (ec53842_526_1_6659 s) (ec53842_526_1_6789 s) ec53842_526_1_3561 ec53842_526_1_4498 (ec53842_526_1_8878 s p ec53842_526_1_384 (ec53842_526_1_6659 s) ec53842_526_1_3500 (ec53842_526_1_9678 s p)) (ec53842_526_1_8876 s p ec53842_526_1_2650 (ec53842_526_1_6789 s) (ec53842_526_1_8670 s p) (ec53842_526_1_9447 s p)) (ec53842_526_1_7222 s))) (ec53842_526_1_10103 s p)

private theorem ec53842_526_1_10543 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8828 s B) (Nat.add ec53842_526_1_5251 ec53842_526_1_5311) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_9966 s B (ec53842_526_1_9810 s B)

private theorem ec53842_526_1_10564 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @LT.lt Real Real.instLT (ec53842_526_1_7010 s) (ec53842_526_1_6650 s) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 2535301200335566221169385594152550500) ec53842_526_1_1666 (ec53842_526_1_8177 s) (Nat.add ec53842_526_1_6063 ec53842_526_1_6176) (ec53842_526_1_7010 s) (ec53842_526_1_6650 s) (Nat.add ec53842_526_1_2246 ec53842_526_1_2225) (ec53842_526_1_1709 (nat_lit 1)) (ec53842_526_1_8212 s (ec53842_526_1_6862 s) ec53842_526_1_1769 ec53842_526_1_2246 ec53842_526_1_2225 (ec53842_526_1_8202 s ec53842_526_1_470 (ec53842_526_1_6862 s) (ec53842_526_1_7409 s) (ec53842_526_1_9233 s)) (ec53842_526_1_8215 s ec53842_526_1_1638 ec53842_526_1_2098 (nat_lit 11) (ec53842_526_1_8202 s ec53842_526_1_254 ec53842_526_1_1638 (ec53842_526_1_7255 s) (ec53842_526_1_9267 s)))) (ec53842_526_1_8193 s (nat_lit 1) (ec53842_526_1_6650 s) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2535301200335566221169385594152550500)) (ec53842_526_1_9318 s)) (nat_lit 26214399) (@Eq.refl Bool Bool.true) (ec53842_526_1_10441 s genericMarker)

private theorem ec53842_526_1_10566 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ec53842_526_1_6598 s (ec53842_526_1_6881 s) → False :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (ec53842_526_1_6598 s (ec53842_526_1_6881 s)) (ec53842_526_1_6650 s) (ec53842_526_1_7010 s) (ec53842_526_1_202 (nat_lit 11) (ec53842_526_1_6502 s) (ec53842_526_1_6721 s) (ec53842_526_1_7605 s genericMarker)) (ec53842_526_1_10564 s genericMarker)

private theorem ec53842_526_1_10567 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @LT.lt Real Real.instLT (ec53842_526_1_6881 s) (ec53842_526_1_6502 s) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_6592 s (ec53842_526_1_6881 s) (ec53842_526_1_10566 s genericMarker)

private theorem ec53842_526_1_10600 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8828 s B) (Nat.add ec53842_526_1_5082 ec53842_526_1_6100) (Bool.or Bool.true Bool.false) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_10191 s B (ec53842_526_1_8837 s B ec53842_526_1_5597 ec53842_526_1_5641 Bool.false Bool.false (ec53842_526_1_8840 s B ec53842_526_1_5580 Bool.false (nat_lit 99) (ec53842_526_1_8832 s B (ec53842_526_1_6929 s) (ec53842_526_1_6943 s) ec53842_526_1_4378 ec53842_526_1_4693 (ec53842_526_1_8831 s B ec53842_526_1_2244 (ec53842_526_1_6929 s) (ec53842_526_1_8562 s B) (ec53842_526_1_9551 s B)) (ec53842_526_1_8835 s B (ec53842_526_1_6772 s) ec53842_526_1_4653 (nat_lit 1000) (ec53842_526_1_8827 s B ec53842_526_1_2857 (ec53842_526_1_6772 s) (ec53842_526_1_8704 s B) (ec53842_526_1_9370 s B))) (ec53842_526_1_7147 s))) (ec53842_526_1_8840 s B ec53842_526_1_5626 Bool.false (nat_lit 99) (ec53842_526_1_8839 s B (ec53842_526_1_6502 s) (ec53842_526_1_6779 s) ec53842_526_1_4730 ec53842_526_1_4562 (ec53842_526_1_8831 s B ec53842_526_1_3066 (ec53842_526_1_6502 s) (ec53842_526_1_8753 s B) (ec53842_526_1_9155 s B)) (ec53842_526_1_8827 s B ec53842_526_1_2584 (ec53842_526_1_6779 s) (ec53842_526_1_8668 s B) (ec53842_526_1_9485 s B)) (ec53842_526_1_6618 s))))

private theorem ec53842_526_1_10604 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8877 s p) (Nat.add ec53842_526_1_5771 ec53842_526_1_5882) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) ↦ ec53842_526_1_10196 s genericMarker p (ec53842_526_1_9756 s p)

private theorem ec53842_526_1_10612 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8877 s p) (Nat.add ec53842_526_1_5644 ec53842_526_1_5922) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8882 s p ec53842_526_1_5644 ec53842_526_1_5922 Bool.false Bool.false (ec53842_526_1_8892 s p ec53842_526_1_5620 Bool.false (nat_lit 24) (ec53842_526_1_8881 s p (ec53842_526_1_6987 s p) (ec53842_526_1_6922 s p) ec53842_526_1_4690 ec53842_526_1_4624 (ec53842_526_1_8878 s p ec53842_526_1_3116 (ec53842_526_1_6987 s p) (ec53842_526_1_8811 s p) (ec53842_526_1_8873 s p)) (ec53842_526_1_8876 s p ec53842_526_1_2895 (ec53842_526_1_6922 s p) (ec53842_526_1_8708 s p) (ec53842_526_1_9298 s p)) (ec53842_526_1_6967 s p))) (ec53842_526_1_10513 s p)

private theorem ec53842_526_1_10617 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8828 s B) (Nat.add ec53842_526_1_5386 ec53842_526_1_6034) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8837 s B ec53842_526_1_5386 ec53842_526_1_6034 Bool.false Bool.false (ec53842_526_1_8840 s B ec53842_526_1_5368 Bool.false (nat_lit 99999) (ec53842_526_1_8832 s B (ec53842_526_1_6772 s) (ec53842_526_1_6728 s) ec53842_526_1_4660 ec53842_526_1_3566 (ec53842_526_1_8831 s B ec53842_526_1_2857 (ec53842_526_1_6772 s) (ec53842_526_1_8704 s B) (ec53842_526_1_9370 s B)) (ec53842_526_1_8827 s B ec53842_526_1_292 (ec53842_526_1_6728 s) ec53842_526_1_1837 (ec53842_526_1_9690 s B)) (ec53842_526_1_7234 s))) (ec53842_526_1_10270 s B)

private theorem ec53842_526_1_10620 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8877 s p) (Nat.add ec53842_526_1_5361 ec53842_526_1_6043) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8882 s p ec53842_526_1_5361 ec53842_526_1_6043 Bool.false Bool.false (ec53842_526_1_8892 s p ec53842_526_1_5339 Bool.false (nat_lit 24) (ec53842_526_1_8887 s p (ec53842_526_1_6828 s) (ec53842_526_1_6588 s) ec53842_526_1_4108 ec53842_526_1_4145 (ec53842_526_1_8878 s p ec53842_526_1_1672 (ec53842_526_1_6828 s) (ec53842_526_1_8009 s) (ec53842_526_1_9598 s p)) (ec53842_526_1_8876 s p ec53842_526_1_1810 (ec53842_526_1_6588 s) (ec53842_526_1_8152 s) (ec53842_526_1_9587 s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec53842_526_1_6588 s)).2)) (ec53842_526_1_10251 s p)

private theorem ec53842_526_1_10626 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8828 s B) ec53842_526_1_6151 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8828 s B) (Nat.add ec53842_526_1_6181 ec53842_526_1_6151) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8837 s B ec53842_526_1_6181 ec53842_526_1_6151 Bool.false Bool.false (ec53842_526_1_10617 s B)

private theorem ec53842_526_1_10627 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8877 s p) ec53842_526_1_6171 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8877 s p) (Nat.add ec53842_526_1_6183 ec53842_526_1_6171) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8882 s p ec53842_526_1_6183 ec53842_526_1_6171 Bool.false Bool.false (ec53842_526_1_10620 s p)

private theorem ec53842_526_1_10664 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8877 s p) (Nat.add ec53842_526_1_3593 ec53842_526_1_5975) (Bool.or Bool.false Bool.true) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8882 s p ec53842_526_1_3593 ec53842_526_1_5975 Bool.false Bool.true (ec53842_526_1_8892 s p ec53842_526_1_3495 Bool.false (nat_lit 1638399) (ec53842_526_1_8881 s p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_513 (nat_lit 0) ec53842_526_1_3403 (ec53842_526_1_8897 s p) (ec53842_526_1_8876 s p ec53842_526_1_95 ec53842_526_1_513 ec53842_526_1_1017 (ec53842_526_1_9694 s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false))) (ec53842_526_1_10435 s p)

private theorem ec53842_526_1_10672 :
    ∀ (s : Nat) (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8828 s B) (Nat.add ec53842_526_1_5944 ec53842_526_1_5607) (Bool.or Bool.false Bool.true) :=
  fun (s : Nat) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ ec53842_526_1_8837 s B ec53842_526_1_5944 ec53842_526_1_5607 Bool.false Bool.true (ec53842_526_1_8840 s B ec53842_526_1_5940 Bool.false (nat_lit 99) (ec53842_526_1_8832 s B (ec53842_526_1_6946 s B) (ec53842_526_1_7044 s B) ec53842_526_1_4447 ec53842_526_1_5623 (ec53842_526_1_8831 s B ec53842_526_1_2373 (ec53842_526_1_6946 s B) (ec53842_526_1_8612 s B) (ec53842_526_1_9534 s B)) (ec53842_526_1_8834 s B (ec53842_526_1_6760 s) (ec53842_526_1_6445 B) ec53842_526_1_4697 ec53842_526_1_4611 (ec53842_526_1_8827 s B ec53842_526_1_2995 (ec53842_526_1_6760 s) (ec53842_526_1_8738 s B) (ec53842_526_1_9278 s B)) (ec53842_526_1_8827 s B ec53842_526_1_2729 (ec53842_526_1_6445 B) (ec53842_526_1_8683 s B) (ec53842_526_1_9438 s B))) (ec53842_526_1_7667 s B hB))) (ec53842_526_1_10460 s B)

private theorem ec53842_526_1_10702 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8828 s B) (Nat.add ec53842_526_1_5860 ec53842_526_1_5721) (Bool.or Bool.false Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ ec53842_526_1_10009 s B hB (ec53842_526_1_10345 s genericMarker B)

private theorem ec53842_526_1_10704 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8828 s B) ec53842_526_1_6278 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8828 s B) (Nat.add ec53842_526_1_6166 ec53842_526_1_6278) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ ec53842_526_1_8837 s B ec53842_526_1_6166 ec53842_526_1_6278 Bool.true Bool.true (ec53842_526_1_10702 s genericMarker B hB)

private theorem ec53842_526_1_10722 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8877 s p) (Nat.add ec53842_526_1_5815 ec53842_526_1_5649) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) ↦ ec53842_526_1_10097 s p (ec53842_526_1_10383 s genericMarker p)

private theorem ec53842_526_1_10723 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8828 s B) (Nat.add ec53842_526_1_3737 ec53842_526_1_4745) Bool.true :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (B : Real) ↦ ec53842_526_1_8836 s B (ec53842_526_1_6881 s) (ec53842_526_1_6502 s) ec53842_526_1_3737 ec53842_526_1_4745 (ec53842_526_1_8833 s B (ec53842_526_1_6721 s) ec53842_526_1_3658 (nat_lit 2048) (ec53842_526_1_8831 s B ec53842_526_1_380 (ec53842_526_1_6721 s) (ec53842_526_1_6982 s) (ec53842_526_1_9681 s B))) (ec53842_526_1_9277 s B) (ec53842_526_1_10567 s genericMarker)

private theorem ec53842_526_1_10727 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8828 s B) (Nat.mul (Nat.succ (nat_lit 49)) ec53842_526_1_5415) Bool.true :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (B : Real) ↦ ec53842_526_1_8840 s B ec53842_526_1_5415 Bool.true (nat_lit 49) (ec53842_526_1_10723 s genericMarker B)

private theorem ec53842_526_1_10750 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8828 s B) (Nat.add ec53842_526_1_5331 ec53842_526_1_5955) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_9875 s B (ec53842_526_1_10543 s B)

private theorem ec53842_526_1_10779 :
    ∀ (s : Nat) (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8828 s B) (Nat.add ec53842_526_1_5932 ec53842_526_1_6173) (Bool.or Bool.false Bool.true) :=
  fun (s : Nat) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ ec53842_526_1_8837 s B ec53842_526_1_5932 ec53842_526_1_6173 Bool.false Bool.true (ec53842_526_1_8840 s B ec53842_526_1_5919 Bool.false (nat_lit 99) (ec53842_526_1_8839 s B (ec53842_526_1_7070 s B) (ec53842_526_1_6930 s B) ec53842_526_1_5590 ec53842_526_1_4510 (ec53842_526_1_8842 s B (ec53842_526_1_6779 s) (ec53842_526_1_6445 B) ec53842_526_1_4551 ec53842_526_1_4619 (ec53842_526_1_8831 s B ec53842_526_1_2584 (ec53842_526_1_6779 s) (ec53842_526_1_8668 s B) (ec53842_526_1_9485 s B)) (ec53842_526_1_8831 s B ec53842_526_1_2729 (ec53842_526_1_6445 B) (ec53842_526_1_8683 s B) (ec53842_526_1_9438 s B))) (ec53842_526_1_8827 s B ec53842_526_1_2552 (ec53842_526_1_6930 s B) (ec53842_526_1_8640 s B) (ec53842_526_1_9517 s B)) (ec53842_526_1_7669 s B hB))) (ec53842_526_1_10672 s B hB)

private theorem ec53842_526_1_10811 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8828 s B) (Nat.add ec53842_526_1_5040 ec53842_526_1_6196) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_10246 s B (ec53842_526_1_10600 s B)

private theorem ec53842_526_1_10812 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8828 s B) ec53842_526_1_6311 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8828 s B) (Nat.add ec53842_526_1_6251 ec53842_526_1_6311) (Bool.or Bool.true Bool.false) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8837 s B ec53842_526_1_6251 ec53842_526_1_6311 Bool.true Bool.false (ec53842_526_1_10811 s B)

private theorem ec53842_526_1_10817 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8877 s p) (Nat.add ec53842_526_1_5576 ec53842_526_1_5990) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) ↦ ec53842_526_1_10442 s p (ec53842_526_1_10471 s genericMarker p)

private theorem ec53842_526_1_10818 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8877 s p) (Nat.add ec53842_526_1_5348 ec53842_526_1_6150) (Bool.or Bool.false Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) ↦ ec53842_526_1_8882 s p ec53842_526_1_5348 ec53842_526_1_6150 Bool.false Bool.true (ec53842_526_1_8892 s p ec53842_526_1_5325 Bool.false (nat_lit 1638399) (ec53842_526_1_8881 s p (ec53842_526_1_6753 s) (ec53842_526_1_6868 s) ec53842_526_1_4400 ec53842_526_1_3707 (ec53842_526_1_8878 s p ec53842_526_1_2349 (ec53842_526_1_6753 s) (ec53842_526_1_8628 s p) (ec53842_526_1_9524 s p)) (ec53842_526_1_8876 s p ec53842_526_1_1021 (ec53842_526_1_6868 s) (ec53842_526_1_7434 s) (ec53842_526_1_9659 s p)) (ec53842_526_1_8680 s))) (ec53842_526_1_10722 s genericMarker p)

private theorem ec53842_526_1_10833 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8877 s p) (Nat.add ec53842_526_1_5586 ec53842_526_1_6179) (Bool.or Bool.true Bool.false) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) ↦ ec53842_526_1_10454 s p (ec53842_526_1_10604 s genericMarker p)

private theorem ec53842_526_1_10835 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8828 s B) (Nat.add ec53842_526_1_5209 ec53842_526_1_5448) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (B : Real) ↦ ec53842_526_1_10150 s genericMarker B (ec53842_526_1_10727 s genericMarker B)

private theorem ec53842_526_1_10836 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8877 s p) ec53842_526_1_6180 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8877 s p) (Nat.add ec53842_526_1_6261 ec53842_526_1_6180) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) ↦ ec53842_526_1_8882 s p ec53842_526_1_6261 ec53842_526_1_6180 Bool.true Bool.true (ec53842_526_1_10833 s genericMarker p)

private theorem ec53842_526_1_10869 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8877 s p) (Nat.add ec53842_526_1_6183 ec53842_526_1_6171) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_10627 s p (ec53842_526_1_10612 s p)

private theorem ec53842_526_1_10931 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8828 s B) (Nat.add ec53842_526_1_6181 ec53842_526_1_6151) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_10626 s B (ec53842_526_1_10750 s B)

private theorem ec53842_526_1_10935 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8877 s p) (Nat.add ec53842_526_1_6003 ec53842_526_1_6238) (Bool.or Bool.false Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) ↦ ec53842_526_1_10431 s p (ec53842_526_1_10818 s genericMarker p)

private theorem ec53842_526_1_10936 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8877 s p) ec53842_526_1_6329 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8877 s p) (Nat.add ec53842_526_1_6307 ec53842_526_1_6329) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) ↦ ec53842_526_1_8882 s p ec53842_526_1_6307 ec53842_526_1_6329 Bool.true Bool.true (ec53842_526_1_10935 s genericMarker p)

private theorem ec53842_526_1_10943 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8828 s B) (Nat.add ec53842_526_1_5630 ec53842_526_1_5993) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (B : Real) ↦ ec53842_526_1_10430 s B (ec53842_526_1_10835 s genericMarker B)

private theorem ec53842_526_1_10962 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8828 s B) (Nat.add ec53842_526_1_6166 ec53842_526_1_6278) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ ec53842_526_1_10704 s genericMarker B hB (ec53842_526_1_10779 s B hB)

private theorem ec53842_526_1_10963 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8828 s B) ec53842_526_1_6328 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8828 s B) (Nat.add ec53842_526_1_6336 ec53842_526_1_6328) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ ec53842_526_1_8837 s B ec53842_526_1_6336 ec53842_526_1_6328 Bool.true Bool.true (ec53842_526_1_10962 s genericMarker B hB)

private theorem ec53842_526_1_11000 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8877 s p) (Nat.add ec53842_526_1_6261 ec53842_526_1_6180) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) ↦ ec53842_526_1_10836 s genericMarker p (ec53842_526_1_10817 s genericMarker p)

private theorem ec53842_526_1_11006 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8828 s B) (Nat.add ec53842_526_1_6251 ec53842_526_1_6311) (Bool.or Bool.true Bool.false) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_10812 s B (ec53842_526_1_10931 s B)

private theorem ec53842_526_1_11007 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8828 s B) ec53842_526_1_6375 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8828 s B) (Nat.add ec53842_526_1_6353 ec53842_526_1_6375) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8837 s B ec53842_526_1_6353 ec53842_526_1_6375 Bool.true Bool.true (ec53842_526_1_11006 s B)

private theorem ec53842_526_1_11092 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8877 s p) (Nat.add ec53842_526_1_6307 ec53842_526_1_6329) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) ↦ ec53842_526_1_10936 s genericMarker p (ec53842_526_1_11000 s genericMarker p)

private theorem ec53842_526_1_11232 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 967140655691703339817371601500) ec53842_526_1_1800 (ec53842_526_1_8253 s p) ec53842_526_1_1537 (ec53842_526_1_8099 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_9077 s p

private theorem ec53842_526_1_11233 :
    ∀ (s : Nat) (p : Nat.Primes) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 967140655691703339817371601500) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 967140655691703339817371601500) ec53842_526_1_1800 (ec53842_526_1_8253 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 967140655691703339817371601500) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 967140655691703339817371601500) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 967140655691703339817371601500) ec53842_526_1_1800 (ec53842_526_1_8253 s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_1800 d) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8290 s p

private theorem ec53842_526_1_11234 :
    ∀ (s : Nat) (p : Nat.Primes) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 967140655691703339817371601500) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 967140655691703339817371601500) ec53842_526_1_1800 (ec53842_526_1_8253 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 967140655691703339817371601500) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 967140655691703339817371601500) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 967140655691703339817371601500) ec53842_526_1_1800 (ec53842_526_1_8253 s p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_1800 d) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8288 s p

private theorem ec53842_526_1_11235 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 967140655691703339817371601500) ec53842_526_1_1800 (ec53842_526_1_8253 s p)) ec53842_526_1_335 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_1800 (nat_lit 1)) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_9394 s p

private theorem ec53842_526_1_11236 :
    ∀ (s : Nat) (p : Nat.Primes) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8877 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8877 s p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8877 s p) (Nat.add k l) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8880 s p

private theorem ec53842_526_1_11238 :
    ∀ (s : Nat) (p : Nat.Primes) (k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8877 s p) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8877 s p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8877 s p) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8882 s p

private theorem ec53842_526_1_11241 :
    ∀ (s : Nat) (p : Nat.Primes) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2701680341736413912086309326251636300) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2701680341736413912086309326251636300) ec53842_526_1_3191 (ec53842_526_1_8863 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2701680341736413912086309326251636300) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2701680341736413912086309326251636300) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2701680341736413912086309326251636300) ec53842_526_1_3191 (ec53842_526_1_8863 s p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_3191 d) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8876 s p

private theorem ec53842_526_1_11242 :
    ∀ (s : Nat) (p : Nat.Primes) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8292 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8292 s p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8292 s p) (Nat.add k l) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8301 s p

private theorem ec53842_526_1_11243 :
    ∀ (s : Nat) (p : Nat.Primes) (k : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8292 s p) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8292 s p) (Nat.mul (Nat.succ n) k) s_1 :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8296 s p

private theorem ec53842_526_1_11244 :
    ∀ (s : Nat) (p : Nat.Primes) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8292 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8292 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8309 s p

private theorem ec53842_526_1_11245 :
    ∀ (s : Nat) (p : Nat.Primes) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2701680341736413912086309326251636300) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2701680341736413912086309326251636300) ec53842_526_1_3191 (ec53842_526_1_8863 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2701680341736413912086309326251636300) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2701680341736413912086309326251636300) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2701680341736413912086309326251636300) ec53842_526_1_3191 (ec53842_526_1_8863 s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_3191 d) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8878 s p

private theorem ec53842_526_1_11247 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8292 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8298 s p

private theorem ec53842_526_1_11248 :
    ∀ (s : Nat) (p : Nat.Primes) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8292 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8292 s p) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8292 s p) (Nat.add k l) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8304 s p

private theorem ec53842_526_1_11249 :
    ∀ (s : Nat) (p : Nat.Primes) (k : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8877 s p) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8877 s p) (Nat.mul (Nat.succ n) k) s_1 :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8892 s p

private theorem ec53842_526_1_11250 :
    ∀ (s : Nat) (p : Nat.Primes) (k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8292 s p) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8292 s p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8292 s p) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8307 s p

private theorem ec53842_526_1_11251 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), Not (ec53842_526_1_6748 s (ec53842_526_1_7187 s p)) → False :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) (h : Not (ec53842_526_1_6748 s (ec53842_526_1_7187 s p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 967140655691703339817371601500) ec53842_526_1_1800 (ec53842_526_1_8253 s p) (Nat.add ec53842_526_1_6165 ec53842_526_1_6246) (ec53842_526_1_11250 s p ec53842_526_1_6165 ec53842_526_1_6246 Bool.true Bool.true (ec53842_526_1_11250 s p ec53842_526_1_5616 ec53842_526_1_5904 Bool.true Bool.true (ec53842_526_1_11250 s p ec53842_526_1_5020 ec53842_526_1_3956 Bool.false Bool.true (ec53842_526_1_11243 s p ec53842_526_1_4954 Bool.false (nat_lit 24) (ec53842_526_1_8312 s p (ec53842_526_1_11239 s p) (ec53842_526_1_6793 s ec53842_526_1_1779) ec53842_526_1_2251 ec53842_526_1_4388 (ec53842_526_1_11233 s p ec53842_526_1_283 (ec53842_526_1_11239 s p) ec53842_526_1_1830 (ec53842_526_1_9331 s p)) (ec53842_526_1_8313 s p (ec53842_526_1_6679 s) ec53842_526_1_1779 ec53842_526_1_3018 ec53842_526_1_2602 (ec53842_526_1_11234 s p ec53842_526_1_1398 (ec53842_526_1_6679 s) (ec53842_526_1_11246 s p) (ec53842_526_1_11232 s p)) (ec53842_526_1_8324 s p (nat_lit 7) (ec53842_526_1_9304 s p))) (ec53842_526_1_202 (nat_lit 7) (ec53842_526_1_11240 s p) (ec53842_526_1_6536 s) (ec53842_526_1_7504 s p (ec53842_526_1_8037 s genericMarker p) (ec53842_526_1_8923 s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 2701680341736413912086309326251636300) ec53842_526_1_3191 (ec53842_526_1_8863 s p) (Nat.add ec53842_526_1_6352 ec53842_526_1_6371) (ec53842_526_1_11240 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128) (ec53842_526_1_6536 s)) (ec53842_526_1_3275 ec53842_526_1_3116) (Nat.mul (nat_lit 128) ec53842_526_1_4460) (ec53842_526_1_11241 s p ec53842_526_1_3116 (ec53842_526_1_11240 s p) (ec53842_526_1_8811 s p) (ec53842_526_1_8873 s p)) (ec53842_526_1_8884 s p (ec53842_526_1_6536 s) ec53842_526_1_4460 (nat_lit 128) (ec53842_526_1_11245 s p ec53842_526_1_2487 (ec53842_526_1_6536 s) (ec53842_526_1_8659 s p) (ec53842_526_1_9498 s p))) (nat_lit 24) (@Eq.refl Bool Bool.true) Bool.true (ec53842_526_1_11238 s p ec53842_526_1_6352 ec53842_526_1_6371 Bool.true Bool.true (ec53842_526_1_11238 s p ec53842_526_1_6237 ec53842_526_1_6313 Bool.true Bool.false (ec53842_526_1_11238 s p ec53842_526_1_5789 ec53842_526_1_6072 Bool.true Bool.true (ec53842_526_1_11238 s p ec53842_526_1_5506 ec53842_526_1_3526 Bool.true Bool.true (ec53842_526_1_11249 s p ec53842_526_1_5482 Bool.true (nat_lit 24) (ec53842_526_1_11236 s p (ec53842_526_1_11237 s p) (ec53842_526_1_6828 s) ec53842_526_1_4666 ec53842_526_1_4089 (ec53842_526_1_11245 s p ec53842_526_1_2964 (ec53842_526_1_11237 s p) (ec53842_526_1_8744 s p) (ec53842_526_1_9167 s p)) (ec53842_526_1_11241 s p ec53842_526_1_1672 (ec53842_526_1_6828 s) (ec53842_526_1_8009 s) (ec53842_526_1_9598 s p)) (ec53842_526_1_7310 s p (ec53842_526_1_6630 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec53842_526_1_6630 s) (ec53842_526_1_7187 s p) h) (ec53842_526_1_9357 s p)))) (ec53842_526_1_11249 s p ec53842_526_1_3392 Bool.true (nat_lit 675420085434103477399128636678635519) (ec53842_526_1_11236 s p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 (nat_lit 0) ec53842_526_1_3297 (ec53842_526_1_8897 s p) (ec53842_526_1_9705 s p) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (ec53842_526_1_10664 s p)) (ec53842_526_1_10869 s p)) (ec53842_526_1_11092 s genericMarker p)))))) (ec53842_526_1_11250 s p ec53842_526_1_2271 ec53842_526_1_2439 Bool.true Bool.false (ec53842_526_1_11243 s p ec53842_526_1_2030 Bool.true (nat_lit 241785163922925834731519999859) (ec53842_526_1_11242 s p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 (nat_lit 0) ec53842_526_1_1895 (ec53842_526_1_11247 s p) (ec53842_526_1_11235 s p) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec53842_526_1_11243 s p ec53842_526_1_2185 Bool.false (nat_lit 24) (ec53842_526_1_11248 s p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_513 (nat_lit 0) ec53842_526_1_2050 (ec53842_526_1_11247 s p) (ec53842_526_1_11234 s p ec53842_526_1_49 ec53842_526_1_513 ec53842_526_1_851 (ec53842_526_1_9353 s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false))))) (ec53842_526_1_11250 s p ec53842_526_1_4063 ec53842_526_1_5632 Bool.true Bool.false (ec53842_526_1_11243 s p ec53842_526_1_3983 Bool.true (nat_lit 1) (ec53842_526_1_11242 s p ec53842_526_1_1818 ec53842_526_1_569 ec53842_526_1_2649 ec53842_526_1_2127 (ec53842_526_1_11244 s p ec53842_526_1_1638 ec53842_526_1_2509 (nat_lit 100) (ec53842_526_1_11233 s p ec53842_526_1_586 ec53842_526_1_1638 (ec53842_526_1_7592 s p) (ec53842_526_1_9276 s p))) (ec53842_526_1_8320 s p (nat_lit 70) (ec53842_526_1_11235 s p)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2)) (ec53842_526_1_11250 s p ec53842_526_1_4718 ec53842_526_1_4638 Bool.false Bool.false (ec53842_526_1_11243 s p ec53842_526_1_4659 Bool.false (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec53842_526_1_8292 s p) (ec53842_526_1_6679 s) (ec53842_526_1_6711 s) ec53842_526_1_3031 ec53842_526_1_3220 (ec53842_526_1_11233 s p ec53842_526_1_1398 (ec53842_526_1_6679 s) (ec53842_526_1_11246 s p) (ec53842_526_1_11232 s p)) (ec53842_526_1_8306 s p (ec53842_526_1_6523 s) ec53842_526_1_3098 (nat_lit 12000) (ec53842_526_1_9078 s p)) (ec53842_526_1_6960 s))) (ec53842_526_1_11243 s p ec53842_526_1_4556 Bool.false (nat_lit 24) (ec53842_526_1_11248 s p (ec53842_526_1_6732 s) (ec53842_526_1_6649 s) ec53842_526_1_3258 ec53842_526_1_2743 (ec53842_526_1_11244 s p (ec53842_526_1_6523 s) ec53842_526_1_3137 (nat_lit 20000) (ec53842_526_1_11233 s p ec53842_526_1_1537 (ec53842_526_1_6523 s) (ec53842_526_1_8099 s p) (ec53842_526_1_8928 s p))) (ec53842_526_1_11234 s p ec53842_526_1_1216 (ec53842_526_1_6649 s) (ec53842_526_1_7865 s p) (ec53842_526_1_9187 s p)) (ec53842_526_1_6962 s)))))) (ec53842_526_1_10377 s genericMarker p)) (@Eq.refl Bool Bool.true)

private theorem ec53842_526_1_11252 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), ec53842_526_1_6748 s (ec53842_526_1_7187 s p) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) ↦ @Classical.byContradiction (ec53842_526_1_6748 s (ec53842_526_1_7187 s p)) (ec53842_526_1_11251 s genericMarker p)

private theorem ec53842_526_1_11253 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes) (B : Real), ec53842_526_1_6578 s (ec53842_526_1_6648 s p B) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) (B : Real) ↦ @Eq.mpr (ec53842_526_1_6578 s (ec53842_526_1_6648 s p B)) (ec53842_526_1_6748 s (ec53842_526_1_7187 s p)) (@id (@Eq Prop (ec53842_526_1_6578 s (ec53842_526_1_6648 s p B)) (ec53842_526_1_6748 s (ec53842_526_1_7187 s p))) (@ec53842_526_1_117 (ec53842_526_1_6578 s) (ec53842_526_1_6748 s) (ec53842_526_1_6648 s p B) (ec53842_526_1_7187 s p) (@ec53842_526_1_178 (ec53842_526_1_6518 s) (ec53842_526_1_6630 s) ec53842_526_1_16 (@ec53842_526_1_91 (ec53842_526_1_6427 s) (ec53842_526_1_6588 s) Real.exp (ec53842_526_1_6765 s ec53842_526_1_2002 (OAI.NumberTheory.Transcendence.LoopD.ampFrame_def s)))) (ec53842_526_1_8148 s p B))) (ec53842_526_1_11252 s genericMarker p)

private theorem ec53842_526_1_11254 :
    ∀ (s : Nat) (B : Real) (k : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8828 s B) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8828 s B) (Nat.mul (Nat.succ n) k) s_1 :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8840 s B

private theorem ec53842_526_1_11256 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7605903601369376409392542387904087600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7605903601369376409392542387904087600) ec53842_526_1_3327 (ec53842_526_1_8796 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904087600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7605903601369376409392542387904087600) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7605903601369376409392542387904087600) ec53842_526_1_3327 (ec53842_526_1_8796 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_3327 d) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8831 s B

private theorem ec53842_526_1_11257 :
    ∀ (s : Nat) (B : Real) (k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8828 s B) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8828 s B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8828 s B) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8837 s B

private theorem ec53842_526_1_11261 :
    ∀ (s : Nat) (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6890 s B) :=
  fun (s : Nat) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ ec53842_526_1_9147 s B hB

private theorem ec53842_526_1_11262 :
    ∀ (s : Nat) (B : Real), Not (ec53842_526_1_7289 s B (ec53842_526_1_6890 s B)) → @LT.lt Real Real.instLT (ec53842_526_1_11259 s B) (ec53842_526_1_11260 s B) :=
  fun (s : Nat) (B : Real) (h : Not (ec53842_526_1_7289 s B (ec53842_526_1_6890 s B))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec53842_526_1_11260 s B) (ec53842_526_1_11259 s B) h

private theorem ec53842_526_1_11263 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → Not (ec53842_526_1_7289 s B (ec53842_526_1_6890 s B)) → False :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) (h : Not (ec53842_526_1_7289 s B (ec53842_526_1_6890 s B))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 2417851639229258349543436001200) ec53842_526_1_1076 (ec53842_526_1_7775 s) (Nat.add ec53842_526_1_5227 ec53842_526_1_5810) (ec53842_526_1_7839 s ec53842_526_1_5227 ec53842_526_1_5810 Bool.true Bool.true (ec53842_526_1_7839 s ec53842_526_1_3998 ec53842_526_1_3870 Bool.false Bool.true (ec53842_526_1_7826 s ec53842_526_1_3924 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53842_526_1_7824 s) (ec53842_526_1_6650 s) (ec53842_526_1_6766 s ec53842_526_1_1796) ec53842_526_1_1429 ec53842_526_1_3082 (ec53842_526_1_7818 s ec53842_526_1_65 (ec53842_526_1_6650 s) ec53842_526_1_995 (ec53842_526_1_9023 s)) (ec53842_526_1_7845 s (ec53842_526_1_6717 s) ec53842_526_1_1796 ec53842_526_1_1662 ec53842_526_1_1634 (ec53842_526_1_7820 s ec53842_526_1_485 (ec53842_526_1_6717 s) (ec53842_526_1_7208 s) (ec53842_526_1_8783 s)) (ec53842_526_1_7825 s ec53842_526_1_1638 ec53842_526_1_1562 (nat_lit 1) (ec53842_526_1_7820 s ec53842_526_1_195 ec53842_526_1_1638 (ec53842_526_1_7013 s) (ec53842_526_1_8930 s)))) (ec53842_526_1_6604 s (ec53842_526_1_6537 s) (ec53842_526_1_7605 s genericMarker) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 7605903601369376409392542387904087600) ec53842_526_1_3327 (ec53842_526_1_8796 s B) (Nat.add ec53842_526_1_6353 ec53842_526_1_6375) (ec53842_526_1_6502 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec53842_526_1_6537 s)) ec53842_526_1_4745 (Nat.mul (nat_lit 2) ec53842_526_1_4764) (ec53842_526_1_9277 s B) (ec53842_526_1_8833 s B (ec53842_526_1_6537 s) ec53842_526_1_4764 (nat_lit 2) (ec53842_526_1_11256 s B ec53842_526_1_3169 (ec53842_526_1_6537 s) (ec53842_526_1_8778 s B) (ec53842_526_1_8830 s B))) (nat_lit 49) (@Eq.refl Bool Bool.true) Bool.true (ec53842_526_1_11007 s B (ec53842_526_1_10963 s genericMarker B hB (ec53842_526_1_11257 s B ec53842_526_1_6253 ec53842_526_1_6191 Bool.true Bool.true (ec53842_526_1_10324 s genericMarker B (ec53842_526_1_11257 s B ec53842_526_1_5428 ec53842_526_1_5883 Bool.true Bool.false (ec53842_526_1_11254 s B ec53842_526_1_5403 Bool.true (nat_lit 99) (ec53842_526_1_8836 s B (ec53842_526_1_11255 s B) (ec53842_526_1_11258 s B) ec53842_526_1_4200 ec53842_526_1_4343 (ec53842_526_1_11256 s B ec53842_526_1_1775 (ec53842_526_1_11255 s B) (ec53842_526_1_8179 s) (ec53842_526_1_9596 s B)) (ec53842_526_1_8827 s B ec53842_526_1_2006 (ec53842_526_1_11258 s B) (ec53842_526_1_8332 s B) (ec53842_526_1_9567 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec53842_526_1_11259 s B) (ec53842_526_1_11260 s B) (ec53842_526_1_11262 s B h) (ec53842_526_1_11261 s B hB)))) (ec53842_526_1_11254 s B ec53842_526_1_5877 Bool.false (nat_lit 99) (ec53842_526_1_9842 s B (ec53842_526_1_7498 s B (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_11259 s B) (ec53842_526_1_11260 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_11259 s B) (ec53842_526_1_11261 s B hB)) (ec53842_526_1_11262 s B h))))))) (ec53842_526_1_10943 s genericMarker B)))))))) (ec53842_526_1_7839 s ec53842_526_1_1600 ec53842_526_1_2890 Bool.true Bool.true (ec53842_526_1_7826 s ec53842_526_1_1495 Bool.true (nat_lit 604462909807314586828799999929) (ec53842_526_1_7846 s OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 (nat_lit 0) ec53842_526_1_1273 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53842_526_1_7824 s)) (ec53842_526_1_9070 s) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec53842_526_1_7846 s ec53842_526_1_1818 ec53842_526_1_569 ec53842_526_1_1653 ec53842_526_1_1383 (ec53842_526_1_7827 s ec53842_526_1_1638 ec53842_526_1_1583 (nat_lit 100) (ec53842_526_1_7818 s ec53842_526_1_195 ec53842_526_1_1638 (ec53842_526_1_7013 s) (ec53842_526_1_8930 s))) (ec53842_526_1_7863 s (nat_lit 70) (ec53842_526_1_9070 s)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2))) (ec53842_526_1_7839 s ec53842_526_1_4821 ec53842_526_1_5152 Bool.false Bool.true (ec53842_526_1_7839 s ec53842_526_1_3265 ec53842_526_1_3437 Bool.false Bool.false (ec53842_526_1_7826 s ec53842_526_1_3078 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec53842_526_1_7824 s) (ec53842_526_1_6669 s) (ec53842_526_1_6650 s) ec53842_526_1_1987 ec53842_526_1_1486 (ec53842_526_1_7827 s (ec53842_526_1_6523 s) ec53842_526_1_1729 (nat_lit 30000) (ec53842_526_1_7818 s ec53842_526_1_594 (ec53842_526_1_6523 s) (ec53842_526_1_7543 s) (ec53842_526_1_8601 s))) (ec53842_526_1_7820 s ec53842_526_1_65 (ec53842_526_1_6650 s) ec53842_526_1_995 (ec53842_526_1_9023 s)) (ec53842_526_1_6959 s))) (ec53842_526_1_7826 s ec53842_526_1_3286 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec53842_526_1_7824 s) (ec53842_526_1_6717 s) (ec53842_526_1_6724 s) ec53842_526_1_1651 ec53842_526_1_1955 (ec53842_526_1_7818 s ec53842_526_1_485 (ec53842_526_1_6717 s) (ec53842_526_1_7208 s) (ec53842_526_1_8783 s)) (ec53842_526_1_7825 s (ec53842_526_1_6523 s) ec53842_526_1_1747 (nat_lit 25000) (ec53842_526_1_8779 s)) (ec53842_526_1_6968 s)))) (ec53842_526_1_7839 s ec53842_526_1_4243 ec53842_526_1_3268 Bool.true Bool.true (ec53842_526_1_7826 s ec53842_526_1_4139 Bool.true (nat_lit 499999) (ec53842_526_1_7846 s (ec53842_526_1_6870 s) (ec53842_526_1_6686 s) ec53842_526_1_2049 ec53842_526_1_2971 (ec53842_526_1_7827 s (ec53842_526_1_6726 s) ec53842_526_1_1966 (nat_lit 65536) (ec53842_526_1_7818 s ec53842_526_1_800 (ec53842_526_1_6726 s) (ec53842_526_1_7650 s) (ec53842_526_1_7813 s))) (ec53842_526_1_7845 s (ec53842_526_1_6523 s) ec53842_526_1_512 ec53842_526_1_1747 ec53842_526_1_1480 (ec53842_526_1_8779 s) (ec53842_526_1_7863 s (nat_lit 1048576) (ec53842_526_1_9070 s))) (ec53842_526_1_7728 s genericMarker))) (ec53842_526_1_7826 s ec53842_526_1_3124 Bool.true (nat_lit 32767999999) (ec53842_526_1_7846 s ec53842_526_1_543 (ec53842_526_1_6726 s) ec53842_526_1_1432 ec53842_526_1_1985 (ec53842_526_1_7827 s ec53842_526_1_335 ec53842_526_1_1345 (nat_lit 18446744073709551616) (ec53842_526_1_7818 s (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2417851639229258349543436001200)) (ec53842_526_1_9050 s))) (ec53842_526_1_7820 s ec53842_526_1_800 (ec53842_526_1_6726 s) (ec53842_526_1_7650 s) (ec53842_526_1_7813 s)) (ec53842_526_1_9258 s genericMarker)))))) (@Eq.refl Bool Bool.true)

private theorem ec53842_526_1_11264 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → ec53842_526_1_7289 s B (ec53842_526_1_6890 s B) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ @Classical.byContradiction (ec53842_526_1_7289 s B (ec53842_526_1_6890 s B)) (ec53842_526_1_11263 s genericMarker B hB)

private theorem ec53842_526_1_11265 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes) (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → ec53842_526_1_6731 s p B (ec53842_526_1_6432 s B) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ @Eq.mpr (ec53842_526_1_6731 s p B (ec53842_526_1_6432 s B)) (ec53842_526_1_7289 s B (ec53842_526_1_6890 s B)) (@id (@Eq Prop (ec53842_526_1_6731 s p B (ec53842_526_1_6432 s B)) (ec53842_526_1_7289 s B (ec53842_526_1_6890 s B))) (@ec53842_526_1_117 (ec53842_526_1_6731 s p B) (ec53842_526_1_7289 s B) (ec53842_526_1_6432 s B) (ec53842_526_1_6890 s B) (@ec53842_526_1_178 (ec53842_526_1_6599 s p B) (ec53842_526_1_7249 s B) ec53842_526_1_16 (ec53842_526_1_8346 s p B)) (@ec53842_526_1_91 (ec53842_526_1_6478 s B) (ec53842_526_1_6750 s B) ec53842_526_1_1278 (ec53842_526_1_7503 s B)))) (ec53842_526_1_11264 s genericMarker B hB)

private theorem ec53842_526_1_11266 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes) (B : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Mobile.Config.goodPrec (ec53842_526_1_6534 s p B)) (ec53842_526_1_6432 s B) → OAI.NumberTheory.Transcendence.Mobile.Config.ValidAmp (ec53842_526_1_6534 s p B) (OAI.NumberTheory.Transcendence.LoopD.ampFrame s) (ec53842_526_1_6432 s B) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_9968 s genericMarker p B (ec53842_526_1_11253 s genericMarker p B)

private theorem ec53842_526_1_11319_oai :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes) (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → OAI.NumberTheory.Transcendence.Mobile.Config.ValidAmp (ec53842_526_1_6534 s p B) (OAI.NumberTheory.Transcendence.LoopD.ampFrame s) (ec53842_526_1_6432 s B) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ ec53842_526_1_11266 s genericMarker p B (ec53842_526_1_11265 s genericMarker p B hB)

end OAI.NumberTheory.Transcendence.LoopD
end

theorem solution : type_of% @OAI.NumberTheory.Transcendence.LoopD.ec53842_526_1_11319_oai := @OAI.NumberTheory.Transcendence.LoopD.ec53842_526_1_11319_oai
