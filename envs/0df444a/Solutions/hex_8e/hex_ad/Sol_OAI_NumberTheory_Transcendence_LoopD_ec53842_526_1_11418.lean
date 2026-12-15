-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.LoopD.ec53842_526_1_11418
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-15T14:45:06.32531+00:00
-- url     : https://prove2.me/submissions/8552747b-4851-45c5-b6df-75ffb32c9870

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
import Theorems.hex_42.hex_fc.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_natLt
import Theorems.hex_37.hex_67.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_realNLe
import Theorems.hex_d3.hex_0a.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_wideHead
import Theorems.hex_b1.hex_f8.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_wideTail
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
import Theorems.hex_57.hex_98.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_linear
import Theorems.hex_ef.hex_57.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_nat
import Theorems.hex_a2.hex_8e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_zeroLinear
import Theorems.hex_c8.hex_89.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_compareEq
import Theorems.hex_1b.hex_29.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_compareLe
import Theorems.hex_2e.hex_f1.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_compareLt
import Theorems.hex_9d.hex_3b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_exp_false
import Theorems.hex_42.hex_9b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_inv_rules
import Theorems.hex_10.hex_80.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_one_rule
import Theorems.hex_21.hex_b4.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_rules
import Theorems.hex_73.hex_f9.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_two_false
import Theorems.hex_a9.hex_3b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_mul_rules
import Theorems.hex_b6.hex_21.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_nat_add
import Theorems.hex_c9.hex_a2.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_nat_pow
import Theorems.hex_29.hex_e7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_nat_rules
import Theorems.hex_f9.hex_06.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_npowLit
import Theorems.hex_7f.hex_cf.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_one_rule
import Theorems.hex_43.hex_75.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEven
import Theorems.hex_83.hex_be.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEvenRules
import Theorems.hex_8e.hex_45.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_pow_rules
import Theorems.hex_85.hex_8f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainSW
import Theorems.hex_28.hex_e7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainWS
import Theorems.hex_7d.hex_26.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainWW
import Theorems.hex_ce.hex_cd.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_eqComp
import Theorems.hex_56.hex_2f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_eqFlip
import Theorems.hex_7c.hex_c5.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLe
import Theorems.hex_6f.hex_c7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLt
import Theorems.hex_e4.hex_c8.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_revLe
import Theorems.hex_b6.hex_8f.Thm_OAI_NumberTheory_Transcendence_LoopD_ec53842_526_1_11319
import Theorems.hex_48.hex_69.Thm_OAI_NumberTheory_Transcendence_LoopD_ec53842_526_1_11322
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
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.deg_pos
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

private theorem ec53842_526_1_9 :
    ∀ {f g : Real → Prop}, @Eq (Real → Prop) f g → ∀ (a : Real), @Eq Prop (f a) (g a) :=
  @congrFun' Real Prop

private theorem ec53842_526_1_29 :
    ∀ {f g : Real → Real}, @Eq (Real → Real) f g → ∀ (a : Real), @Eq Real (f a) (g a) :=
  @congrFun' Real Real

private theorem ec53842_526_1_42 :
    ∀ {f g : Nat → Real}, @Eq (Nat → Real) f g → ∀ (a : Nat), @Eq Real (f a) (g a) :=
  @congrFun' Nat Real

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

private theorem ec53842_526_1_312 :
    ∀ (n : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) ec53842_526_1_234 n)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast ec53842_526_1_234) n) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow ec53842_526_1_234

private theorem ec53842_526_1_316 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) y) :=
  ec53842_526_1_202 (nat_lit 1)

private theorem ec53842_526_1_318 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) y) :=
  ec53842_526_1_231 (nat_lit 1)

private theorem ec53842_526_1_322 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 64) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 64) y) :=
  ec53842_526_1_202 (nat_lit 64)

private theorem ec53842_526_1_353 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 2) y) :=
  ec53842_526_1_202 (nat_lit 2)

private theorem ec53842_526_1_367 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec53842_526_1_222) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_526_1_222 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_526_1_222 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 4194308) ec53842_526_1_222 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_526_1_222 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4194308) ec53842_526_1_222

private theorem ec53842_526_1_370 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec53842_526_1_222) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_526_1_222 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_526_1_222 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_222 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4194308) ec53842_526_1_222

private theorem ec53842_526_1_381 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec53842_526_1_222) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_526_1_222 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_526_1_222 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_222 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4194308) ec53842_526_1_222

private theorem ec53842_526_1_412 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec53842_526_1_222), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_526_1_222 s ec53842_526_1_222 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4194308) ec53842_526_1_222

private theorem ec53842_526_1_475 :
    @Eq Real ec53842_526_1_335 ec53842_526_1_335 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' ec53842_526_1_335

private theorem ec53842_526_1_477 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec53842_526_1_222) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_526_1_222 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_526_1_222 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4194308) ec53842_526_1_222

private theorem ec53842_526_1_533 :
    ∀ (c : Real), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 → @LE.le Real Real.instLE ec53842_526_1_335 c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335

private theorem ec53842_526_1_545 :
    ∀ (y : Real), @LE.le Real Real.instLE ec53842_526_1_335 y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_335 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_335) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec53842_526_1_335

private theorem ec53842_526_1_595 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) ec53842_526_1_369) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_526_1_369 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_526_1_369 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12582916) ec53842_526_1_369

private theorem ec53842_526_1_602 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) ec53842_526_1_369) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_526_1_369 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec53842_526_1_369 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_369 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12582916) ec53842_526_1_369

private theorem ec53842_526_1_624 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) ec53842_526_1_369) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_526_1_369 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec53842_526_1_369 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_369 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12582916) ec53842_526_1_369

private theorem ec53842_526_1_631 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_526_1_464), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_464 s ec53842_526_1_464 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec53842_526_1_464

private theorem ec53842_526_1_637 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) ec53842_526_1_369) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec53842_526_1_369 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec53842_526_1_369 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12582916) ec53842_526_1_369 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec53842_526_1_369 slots) k s → @LE.le Real Real.instLE x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 12582916) ec53842_526_1_369

private theorem ec53842_526_1_656 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_526_1_464) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_464 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_464 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec53842_526_1_464 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_464 slots) k s → @LE.le Real Real.instLE x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 12) ec53842_526_1_464

private theorem ec53842_526_1_685 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_526_1_464) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_464 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_464 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_464 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec53842_526_1_464

private theorem ec53842_526_1_713 :
    ∀ (b c : Real), @LE.le Real Real.instLE ec53842_526_1_537 b → @LT.lt Real Real.instLT b c → @LT.lt Real Real.instLT ec53842_526_1_537 c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWS ec53842_526_1_537

private theorem ec53842_526_1_751 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) ec53842_526_1_369), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_526_1_369 s ec53842_526_1_369 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12582916) ec53842_526_1_369

private theorem ec53842_526_1_754 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_526_1_464) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_464 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_464 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_464 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec53842_526_1_464

private theorem ec53842_526_1_755 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_526_1_464) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_464 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_464 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec53842_526_1_464

private theorem ec53842_526_1_758 :
    ∀ (c : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_513 → @LE.le Real Real.instLE ec53842_526_1_513 c → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_513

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

private theorem ec53842_526_1_1037 :
    @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_513 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec53842_526_1_513 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)

private theorem ec53842_526_1_1048 :
    @LE.le Real Real.instLE ec53842_526_1_513 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec53842_526_1_513 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)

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

private theorem ec53842_526_1_1781 :
    ∀ (y : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_1638 → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 y)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_1638 → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT ec53842_526_1_1638 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT ec53842_526_1_1638 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_1638 → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_1638 → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE ec53842_526_1_1638 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE ec53842_526_1_1638 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_1638 → @LE.le Real Real.instLE ec53842_526_1_1638 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 y) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_1638) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_1638) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))))))))))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false ec53842_526_1_1638

private theorem ec53842_526_1_1834 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec53842_526_1_540) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 10) ec53842_526_1_335)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec53842_526_1_540 ec53842_526_1_335 Bool.false (nat_lit 10) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec53842_526_1_220)

private theorem ec53842_526_1_2134 :
    ∀ (b c : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_335 b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 ec53842_526_1_335) b) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 c) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL ec53842_526_1_1638 ec53842_526_1_335

private theorem ec53842_526_1_2354 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec53842_526_1_1576) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 2) ec53842_526_1_335)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec53842_526_1_1576 ec53842_526_1_335 Bool.false (nat_lit 2) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2))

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

private theorem ec53842_526_1_3264 :
    ∀ (x y : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope x y) ec53842_526_1_3225 → @LE.le Real Real.instLE y ec53842_526_1_3225 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeRight ec53842_526_1_3225

private theorem ec53842_526_1_3267 :
    ∀ (x y : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope x y) ec53842_526_1_3225 → @LE.le Real Real.instLE x ec53842_526_1_3225 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeLeft ec53842_526_1_3225

private theorem ec53842_526_1_3272 :
    @LE.le Real Real.instLE ec53842_526_1_3225 ec53842_526_1_3225 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.reflex ec53842_526_1_3225

private theorem ec53842_526_1_3285 :
    ∀ (x : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) x) ec53842_526_1_3225 → And (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) x) ec53842_526_1_3225) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) ec53842_526_1_3225) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costSpecs ec53842_526_1_3225 (nat_lit 1048576)

private theorem ec53842_526_1_3294 :
    ∀ (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3225 (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) x → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3225 n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false x) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideTail Bool.false ec53842_526_1_3225

private theorem ec53842_526_1_3319 :
    ∀ (c : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_3225 → @LT.lt Real Real.instLT ec53842_526_1_3225 c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_3225

private theorem ec53842_526_1_3329 :
    ∀ (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3225 n x → @LT.lt Real Real.instLT ec53842_526_1_3225 x :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideHead Bool.false ec53842_526_1_3225

private theorem ec53842_526_1_3703 :
    @LE.le Real Real.instLE ec53842_526_1_3673 ec53842_526_1_3673 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.reflex ec53842_526_1_3673

private theorem ec53842_526_1_3728 :
    ∀ (x y : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope x y) ec53842_526_1_3673 → @LE.le Real Real.instLE x ec53842_526_1_3673 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeLeft ec53842_526_1_3673

private theorem ec53842_526_1_3769 :
    ∀ (x y : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope x y) ec53842_526_1_3673 → @LE.le Real Real.instLE y ec53842_526_1_3673 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeRight ec53842_526_1_3673

private theorem ec53842_526_1_3784 :
    ∀ (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3673 (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) x → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3673 n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false x) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideTail Bool.false ec53842_526_1_3673

private theorem ec53842_526_1_3793 :
    ∀ (c : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_3673 → @LT.lt Real Real.instLT ec53842_526_1_3673 c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_3673

private theorem ec53842_526_1_3794 :
    ∀ (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3673 n x → @LT.lt Real Real.instLT ec53842_526_1_3673 x :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideHead Bool.false ec53842_526_1_3673

private theorem ec53842_526_1_3799 :
    ∀ (x : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) x) ec53842_526_1_3673 → And (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) x) ec53842_526_1_3673) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) ec53842_526_1_3673) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costSpecs ec53842_526_1_3673 (nat_lit 1048576)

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

private theorem ec53842_526_1_4114 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_526_1_222 ec53842_526_1_3900 ec53842_526_1_222 ec53842_526_1_3900 :=
  ec53842_526_1_412 ec53842_526_1_3900

private theorem ec53842_526_1_4119 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_526_1_222 ec53842_526_1_3900 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_526_1_222 ec53842_526_1_3900) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_222 d) :=
  ec53842_526_1_370 ec53842_526_1_3900

private theorem ec53842_526_1_4124 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_526_1_222 ec53842_526_1_3900 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_526_1_222 ec53842_526_1_3900) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_222 d) :=
  ec53842_526_1_381 ec53842_526_1_3900

private theorem ec53842_526_1_4432 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_526_1_222 ec53842_526_1_4236 ec53842_526_1_222 ec53842_526_1_4236 :=
  ec53842_526_1_412 ec53842_526_1_4236

private theorem ec53842_526_1_4438 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_526_1_222 ec53842_526_1_4236 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_526_1_222 ec53842_526_1_4236) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_222 d) :=
  ec53842_526_1_381 ec53842_526_1_4236

private theorem ec53842_526_1_4462 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_526_1_222 ec53842_526_1_4236 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_526_1_222 ec53842_526_1_4236) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_222 d) :=
  ec53842_526_1_370 ec53842_526_1_4236

private theorem ec53842_526_1_4595 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 46137348) ec53842_526_1_474 ec53842_526_1_4353 ec53842_526_1_474 ec53842_526_1_4353 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 46137348) ec53842_526_1_474 ec53842_526_1_4353

private theorem ec53842_526_1_4599 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 46137348) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 46137348) ec53842_526_1_474 ec53842_526_1_4353 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46137348) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 46137348) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 46137348) ec53842_526_1_474 ec53842_526_1_4353 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 46137348) ec53842_526_1_474 ec53842_526_1_4353

private theorem ec53842_526_1_4628 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 46137348) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 46137348) ec53842_526_1_474 ec53842_526_1_4353 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46137348) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 46137348) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 46137348) ec53842_526_1_474 ec53842_526_1_4353) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_474 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 46137348) ec53842_526_1_474 ec53842_526_1_4353

private theorem ec53842_526_1_4632 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 46137348) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 46137348) ec53842_526_1_474 ec53842_526_1_4353 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46137348) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 46137348) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 46137348) ec53842_526_1_474 ec53842_526_1_4353) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_474 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 46137348) ec53842_526_1_474 ec53842_526_1_4353

private theorem ec53842_526_1_4634 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_4609 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_4609 y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_4609 (Nat.add k l) Bool.false :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec53842_526_1_4609

private theorem ec53842_526_1_4639 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_4609 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_4609 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53842_526_1_4609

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

private theorem ec53842_526_1_5185 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec53842_526_1_306 ec53842_526_1_2741 ec53842_526_1_1 ec53842_526_1_908 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 680) ec53842_526_1_306 ec53842_526_1_2741 ec53842_526_1_1 ec53842_526_1_1638 ec53842_526_1_908 ec53842_526_1_3155

private theorem ec53842_526_1_5191 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1352) ec53842_526_1_218 ec53842_526_1_2745 ec53842_526_1_15 ec53842_526_1_969 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1352) ec53842_526_1_218 ec53842_526_1_2745 ec53842_526_1_15 ec53842_526_1_1638 ec53842_526_1_969 ec53842_526_1_3145

private theorem ec53842_526_1_5193 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec53842_526_1_214 ec53842_526_1_2717 ec53842_526_1_149 ec53842_526_1_898 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 676) ec53842_526_1_214 ec53842_526_1_2717 ec53842_526_1_149 ec53842_526_1_1638 ec53842_526_1_898 ec53842_526_1_3165

private theorem ec53842_526_1_5336 :
    @LE.le Real Real.instLE ec53842_526_1_2699 ec53842_526_1_3225 :=
  ec53842_526_1_3264 ec53842_526_1_539 ec53842_526_1_2699 ec53842_526_1_3272

private theorem ec53842_526_1_5354 :
    ∀ (i : Nat), ec53842_526_1_4005 i → ec53842_526_1_4005 i :=
  @ec53842_526_1_262 ec53842_526_1_4005 ec53842_526_1_4189

private theorem ec53842_526_1_5588 :
    @LE.le Real Real.instLE ec53842_526_1_3282 ec53842_526_1_3673 :=
  ec53842_526_1_3769 ec53842_526_1_539 ec53842_526_1_3282 ec53842_526_1_3703

private theorem ec53842_526_1_5631 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1352) ec53842_526_1_218 ec53842_526_1_2745) ec53842_526_1_335 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_218 (nat_lit 1)) :=
  ec53842_526_1_3156 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1352)) ec53842_526_1_5191

private theorem ec53842_526_1_5727 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_526_1_222 ec53842_526_1_3900 ec53842_526_1_130 ec53842_526_1_1009 :=
  ec53842_526_1_477 ec53842_526_1_3900 ec53842_526_1_130 ec53842_526_1_3225 ec53842_526_1_1009 ec53842_526_1_4114

private theorem ec53842_526_1_5854 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_526_1_222 ec53842_526_1_4236 ec53842_526_1_130 ec53842_526_1_1009 :=
  ec53842_526_1_477 ec53842_526_1_4236 ec53842_526_1_130 ec53842_526_1_3673 ec53842_526_1_1009 ec53842_526_1_4432

private theorem ec53842_526_1_5903 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 46137348) ec53842_526_1_474 ec53842_526_1_4353 ec53842_526_1_192 ec53842_526_1_3918 :=
  ec53842_526_1_4599 ec53842_526_1_192 ec53842_526_1_540 ec53842_526_1_3918 ec53842_526_1_4595

private theorem ec53842_526_1_6052 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_526_1_369 ec53842_526_1_4829 ec53842_526_1_213 ec53842_526_1_2678 :=
  ec53842_526_1_4958 ec53842_526_1_213 ec53842_526_1_3673 ec53842_526_1_2678 ec53842_526_1_4947

private theorem ec53842_526_1_6101 :
    @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec53842_526_1_1576) ec53842_526_1_3673 :=
  (ec53842_526_1_3799 ec53842_526_1_1576 (ec53842_526_1_3728 ec53842_526_1_1675 ec53842_526_1_1989 ec53842_526_1_5588)).1

private theorem ec53842_526_1_6110 :
    @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec53842_526_1_1804) ec53842_526_1_3673 :=
  (ec53842_526_1_3799 ec53842_526_1_1804 (ec53842_526_1_3769 ec53842_526_1_1675 ec53842_526_1_1989 ec53842_526_1_5588)).1

private theorem ec53842_526_1_6144 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 46137348) ec53842_526_1_474 ec53842_526_1_4353 ec53842_526_1_54 ec53842_526_1_964 :=
  ec53842_526_1_4599 ec53842_526_1_54 ec53842_526_1_3225 ec53842_526_1_964 ec53842_526_1_5903

private theorem ec53842_526_1_6187 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_526_1_369 ec53842_526_1_4829 ec53842_526_1_52 ec53842_526_1_844 :=
  ec53842_526_1_4958 ec53842_526_1_52 ec53842_526_1_1576 ec53842_526_1_844 ec53842_526_1_6052

private theorem ec53842_526_1_6331 :
    @LT.lt Real Real.instLT ec53842_526_1_1786 ec53842_526_1_505 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 680) ec53842_526_1_306 ec53842_526_1_2741 (Nat.add ec53842_526_1_925 ec53842_526_1_728) ec53842_526_1_1786 ec53842_526_1_505 (Nat.mul (nat_lit 10) ec53842_526_1_670) (Nat.mul (nat_lit 7) ec53842_526_1_482) (ec53842_526_1_3209 ec53842_526_1_1638 ec53842_526_1_670 (nat_lit 10) (ec53842_526_1_3142 ec53842_526_1_1 ec53842_526_1_1638 ec53842_526_1_908 ec53842_526_1_3155)) (ec53842_526_1_3254 ec53842_526_1_335 ec53842_526_1_482 (nat_lit 7) (ec53842_526_1_3154 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec53842_526_1_5185)) (nat_lit 9) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53842_526_1_3152 ec53842_526_1_1818 ec53842_526_1_569 ec53842_526_1_925 ec53842_526_1_728 (ec53842_526_1_3254 ec53842_526_1_1638 ec53842_526_1_651 (nat_lit 100) (ec53842_526_1_3154 ec53842_526_1_1 ec53842_526_1_1638 ec53842_526_1_908 ec53842_526_1_3155)) (ec53842_526_1_3209 ec53842_526_1_335 ec53842_526_1_385 (nat_lit 70) (ec53842_526_1_3142 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec53842_526_1_5185)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2)

private theorem ec53842_526_1_6342 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_1638 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 676) ec53842_526_1_214 ec53842_526_1_2717 (Nat.add ec53842_526_1_1028 ec53842_526_1_1618) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_1638 (nat_lit 0) (ec53842_526_1_362 ec53842_526_1_149) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec53842_526_1_3150) (ec53842_526_1_3148 ec53842_526_1_149 ec53842_526_1_1638 ec53842_526_1_898 ec53842_526_1_3165) (nat_lit 99) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec53842_526_1_3150 ec53842_526_1_1028 ec53842_526_1_1618 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec53842_526_1_3150 ec53842_526_1_693 Bool.false (nat_lit 68) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec53842_526_1_3150 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 (nat_lit 0) ec53842_526_1_368 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec53842_526_1_3150) (ec53842_526_1_3162 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676)) ec53842_526_1_5193) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53842_526_1_3150 ec53842_526_1_561 ec53842_526_1_1818 ec53842_526_1_743 ec53842_526_1_843 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53842_526_1_3150 ec53842_526_1_335 ec53842_526_1_417 (nat_lit 69) (ec53842_526_1_3148 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676)) ec53842_526_1_5193)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec53842_526_1_3150 ec53842_526_1_1638 ec53842_526_1_748 (nat_lit 100) (ec53842_526_1_3162 ec53842_526_1_149 ec53842_526_1_1638 ec53842_526_1_898 ec53842_526_1_3165)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1))

private theorem ec53842_526_1_6344 :
    @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_1638 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_1638 ec53842_526_1_6342

private theorem ec53842_526_1_6360 :
    @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) ec53842_526_1_335) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) ec53842_526_1_1638) :=
  ec53842_526_1_318 ec53842_526_1_335 ec53842_526_1_1638 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1352) ec53842_526_1_218 ec53842_526_1_2745 (Nat.add ec53842_526_1_1861 ec53842_526_1_1039) ec53842_526_1_335 ec53842_526_1_1778 ec53842_526_1_466 (Nat.mul (nat_lit 2) ec53842_526_1_708) ec53842_526_1_5631 (ec53842_526_1_3190 ec53842_526_1_1638 ec53842_526_1_708 (nat_lit 2) (ec53842_526_1_3153 ec53842_526_1_15 ec53842_526_1_1638 ec53842_526_1_969 ec53842_526_1_3145)) (nat_lit 99) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec53842_526_1_3141 ec53842_526_1_1861 ec53842_526_1_1039 Bool.true Bool.true (ec53842_526_1_3196 ec53842_526_1_1648 Bool.true (nat_lit 1) (ec53842_526_1_3244 ec53842_526_1_561 ec53842_526_1_1818 ec53842_526_1_629 ec53842_526_1_1003 (ec53842_526_1_3190 ec53842_526_1_335 ec53842_526_1_437 (nat_lit 69) (ec53842_526_1_3153 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1352)) ec53842_526_1_5191)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec53842_526_1_3141 ec53842_526_1_1638 ec53842_526_1_600 (nat_lit 100) (ec53842_526_1_3156 ec53842_526_1_15 ec53842_526_1_1638 ec53842_526_1_969 ec53842_526_1_3145)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1)) (ec53842_526_1_3196 ec53842_526_1_674 Bool.true (nat_lit 37) (ec53842_526_1_3244 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 (nat_lit 0) ec53842_526_1_466 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec53842_526_1_3141) ec53842_526_1_5631 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))))

private theorem ec53842_526_1_6372 :
    @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_3225 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_3225 (ec53842_526_1_367 ec53842_526_1_3900 ec53842_526_1_2437 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_3225 (nat_lit 0) ec53842_526_1_604 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec53842_526_1_4122) (ec53842_526_1_4124 ec53842_526_1_130 ec53842_526_1_3225 ec53842_526_1_1009 ec53842_526_1_4114) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec53842_526_1_4122 ec53842_526_1_1032 ec53842_526_1_1550 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec53842_526_1_4122 ec53842_526_1_589 Bool.true (nat_lit 1048575) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53842_526_1_4122 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 (nat_lit 0) ec53842_526_1_438 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec53842_526_1_4122) (ec53842_526_1_4119 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) ec53842_526_1_5727) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec53842_526_1_4122 ec53842_526_1_512 ec53842_526_1_3225 ec53842_526_1_598 ec53842_526_1_592 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53842_526_1_4122 ec53842_526_1_335 ec53842_526_1_492 (nat_lit 1048576) (ec53842_526_1_4124 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) ec53842_526_1_5727)) (ec53842_526_1_4119 ec53842_526_1_130 ec53842_526_1_3225 ec53842_526_1_1009 ec53842_526_1_4114) (ec53842_526_1_3285 ec53842_526_1_335 (ec53842_526_1_3267 ec53842_526_1_539 ec53842_526_1_2699 ec53842_526_1_3272)).1)))

private theorem ec53842_526_1_6377 :
    @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_3673 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_3673 (ec53842_526_1_367 ec53842_526_1_4236 ec53842_526_1_2437 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_3673 (nat_lit 0) ec53842_526_1_604 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec53842_526_1_4428) (ec53842_526_1_4438 ec53842_526_1_130 ec53842_526_1_3673 ec53842_526_1_1009 ec53842_526_1_4432) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec53842_526_1_4428 ec53842_526_1_1032 ec53842_526_1_1550 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec53842_526_1_4428 ec53842_526_1_589 Bool.true (nat_lit 1048575) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53842_526_1_4428 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 (nat_lit 0) ec53842_526_1_438 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec53842_526_1_4428) (ec53842_526_1_4462 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) ec53842_526_1_5854) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec53842_526_1_4428 ec53842_526_1_512 ec53842_526_1_3673 ec53842_526_1_598 ec53842_526_1_592 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53842_526_1_4428 ec53842_526_1_335 ec53842_526_1_492 (nat_lit 1048576) (ec53842_526_1_4438 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) ec53842_526_1_5854)) (ec53842_526_1_4462 ec53842_526_1_130 ec53842_526_1_3673 ec53842_526_1_1009 ec53842_526_1_4432) (ec53842_526_1_3799 ec53842_526_1_335 (ec53842_526_1_3728 ec53842_526_1_539 ec53842_526_1_3282 ec53842_526_1_3703)).1)))

private theorem ec53842_526_1_6388 :
    @LE.le Real Real.instLE ec53842_526_1_537 ec53842_526_1_3673 :=
  ec53842_526_1_637 ec53842_526_1_4829 ec53842_526_1_3594 ec53842_526_1_537 ec53842_526_1_3673 ec53842_526_1_864 ec53842_526_1_1120 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec53842_526_1_4952 ec53842_526_1_335 ec53842_526_1_709 (nat_lit 2097152) (ec53842_526_1_4972 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12582916)) ec53842_526_1_6187)) (ec53842_526_1_4967 ec53842_526_1_213 ec53842_526_1_3673 ec53842_526_1_2678 ec53842_526_1_4947) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec53842_526_1_4952 ec53842_526_1_1997 ec53842_526_1_2115 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec53842_526_1_4952 ec53842_526_1_1757 Bool.false (nat_lit 1048575) (ec53842_526_1_4985 ec53842_526_1_515 ec53842_526_1_1576 ec53842_526_1_936 ec53842_526_1_1025 (ec53842_526_1_4980 ec53842_526_1_335 ec53842_526_1_603 (nat_lit 2) (ec53842_526_1_4967 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12582916)) ec53842_526_1_6187)) (ec53842_526_1_4972 ec53842_526_1_52 ec53842_526_1_1576 ec53842_526_1_844 ec53842_526_1_6052) ec53842_526_1_3844)) (ec53842_526_1_4985 ec53842_526_1_1644 ec53842_526_1_3673 ec53842_526_1_1149 ec53842_526_1_1093 (ec53842_526_1_4980 ec53842_526_1_1576 ec53842_526_1_818 (nat_lit 1048576) (ec53842_526_1_4967 ec53842_526_1_52 ec53842_526_1_1576 ec53842_526_1_844 ec53842_526_1_6052)) (ec53842_526_1_4972 ec53842_526_1_213 ec53842_526_1_3673 ec53842_526_1_2678 ec53842_526_1_4947) ec53842_526_1_6101))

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

private theorem ec53842_526_1_6439 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec53842_526_1_140 s))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec53842_526_1_140 s))) (ec53842_526_1_140 s)) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec53842_526_1_140 s)

private theorem ec53842_526_1_6441 :
    ∀ (s : Nat) (B : Real), @Eq Real (OAI.NumberTheory.Transcendence.LoopD.overhead s B) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast s) (@OfNat.ofNat Nat (nat_lit 25000) (instOfNatNat (nat_lit 25000))))) B) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.LoopD.overhead_def s B

private theorem ec53842_526_1_6450 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3673 (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec53842_526_1_140 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3673 (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_140 s)) :=
  fun (s : Nat) ↦ ec53842_526_1_3831 (ec53842_526_1_140 s)

private theorem ec53842_526_1_6458 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec53842_526_1_64 (ec53842_526_1_233 (ec53842_526_1_233 ec53842_526_1_6006 (ec53842_526_1_4754 (ec53842_526_1_271 ec53842_526_1_3372 ec53842_526_1_3655))) (ec53842_526_1_233 (ec53842_526_1_4751 ec53842_526_1_4657) (ec53842_526_1_4751 ec53842_526_1_5352))) s :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ genericMarker.1.2.1.2

private theorem ec53842_526_1_6461 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec53842_526_1_140 s))) (ec53842_526_1_140 s) :=
  fun (s : Nat) ↦ (ec53842_526_1_6439 s).2

private theorem ec53842_526_1_6462 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec53842_526_1_64 (ec53842_526_1_233 ec53842_526_1_6006 (ec53842_526_1_4754 (ec53842_526_1_271 ec53842_526_1_3372 ec53842_526_1_3655))) s :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ (ec53842_526_1_6458 s genericMarker).1

private theorem ec53842_526_1_6463 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec53842_526_1_140 s)) :=
  fun (s : Nat) ↦ (ec53842_526_1_6439 s).1

private theorem ec53842_526_1_6464 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec53842_526_1_64 (ec53842_526_1_233 (ec53842_526_1_4754 (ec53842_526_1_271 ec53842_526_1_1756 ec53842_526_1_2163)) ec53842_526_1_6006) s :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ (ec53842_526_1_6424 s genericMarker).2

private theorem ec53842_526_1_6465 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec53842_526_1_64 (ec53842_526_1_233 (ec53842_526_1_4751 ec53842_526_1_4661) (ec53842_526_1_5384 (ec53842_526_1_271 ec53842_526_1_3558 ec53842_526_1_3838))) s :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ (ec53842_526_1_6424 s genericMarker).1

private theorem ec53842_526_1_6476 :
    ∀ (s : Nat), @LT.lt Real Real.instLT ec53842_526_1_3673 (ec53842_526_1_140 s) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_140 s) :=
  fun (s : Nat) ↦ ec53842_526_1_3793 (ec53842_526_1_140 s) ec53842_526_1_6377

private theorem ec53842_526_1_6488 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec53842_526_1_64 (ec53842_526_1_5384 (ec53842_526_1_271 ec53842_526_1_3558 ec53842_526_1_3838)) s :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ (ec53842_526_1_6465 s genericMarker).2

private theorem ec53842_526_1_6490 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec53842_526_1_64 ec53842_526_1_6006 s :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ (ec53842_526_1_6462 s genericMarker).1

private theorem ec53842_526_1_6507 :
    ∀ (b : Type) (inst : Fintype b), Nonempty b → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (@Fintype.card b inst) :=
  fun (b : Type) (inst : Fintype b) (inst_1 : Nonempty b) ↦ @Fintype.card_pos b inst inst_1

private theorem ec53842_526_1_6517 :
    ∀ (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_335) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B) :=
  fun (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ ec53842_526_1_545 B hB OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

private theorem ec53842_526_1_6520 :
    ∀ (s : Nat), ec53842_526_1_3857 (ec53842_526_1_140 s) → ec53842_526_1_3857 (ec53842_526_1_140 s) :=
  fun (s : Nat) ↦ @id (ec53842_526_1_3857 (ec53842_526_1_140 s))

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

private theorem ec53842_526_1_6552 :
    ∀ (s : Nat) (y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_526_1_6537 s)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_526_1_6537 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec53842_526_1_6537 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) y) :=
  fun (s : Nat) ↦ ec53842_526_1_316 (ec53842_526_1_6537 s)

private theorem ec53842_526_1_6556 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec53842_526_1_6537 s))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec53842_526_1_6537 s))) (ec53842_526_1_6537 s)) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec53842_526_1_6537 s)

private theorem ec53842_526_1_6562 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_1638 → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6480 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6480 s))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_1638 → @LT.lt Real Real.instLT (ec53842_526_1_6480 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6480 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT ec53842_526_1_1638 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6480 s) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6480 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT ec53842_526_1_1638 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec53842_526_1_6480 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6480 s))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_1638 → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6480 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6480 s))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_1638 → @LE.le Real Real.instLE (ec53842_526_1_6480 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6480 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE ec53842_526_1_1638 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6480 s) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6480 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE ec53842_526_1_1638 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec53842_526_1_6480 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6480 s))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_1638 → @LE.le Real Real.instLE ec53842_526_1_1638 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6480 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6480 s) → @LE.le Real Real.instLE (ec53842_526_1_6480 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6480 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6480 s)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6480 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_1638) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6480 s)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6480 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6480 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_1638) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6480 s)))))))))))))) :=
  fun (s : Nat) ↦ ec53842_526_1_1781 (ec53842_526_1_6480 s)

private theorem ec53842_526_1_6565 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3673 (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 1) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec53842_526_1_6523 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3673 (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6523 s)) :=
  fun (s : Nat) ↦ ec53842_526_1_3828 (ec53842_526_1_6523 s)

private theorem ec53842_526_1_6571 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec53842_526_1_6496 s))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec53842_526_1_6496 s))) (ec53842_526_1_6496 s)) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec53842_526_1_6496 s)

private theorem ec53842_526_1_6579 :
    ∀ (s : Nat) (y : Real), @LT.lt Real Real.instLT (ec53842_526_1_6453 s) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6453 s) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6453 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec53842_526_1_6453 s)

private theorem ec53842_526_1_6581 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3673 (nat_lit 2) (ec53842_526_1_6523 s) → @LT.lt Real Real.instLT ec53842_526_1_3673 (ec53842_526_1_6523 s) :=
  fun (s : Nat) ↦ ec53842_526_1_3864 (ec53842_526_1_6523 s)

private theorem ec53842_526_1_6585 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec53842_526_1_6498 s))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec53842_526_1_6498 s))) (ec53842_526_1_6498 s)) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec53842_526_1_6498 s)

private theorem ec53842_526_1_6592 :
    ∀ (s : Nat) (b : Real), (@LE.le Real Real.instLE (ec53842_526_1_6502 s) b → False) → @LT.lt Real Real.instLT b (ec53842_526_1_6502 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec53842_526_1_6502 s)

private theorem ec53842_526_1_6603 :
    ∀ (s : Nat), @Eq Real (ec53842_526_1_6469 s) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6469 s) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec53842_526_1_6469 s)

private theorem ec53842_526_1_6605 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec53842_526_1_6502 s))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec53842_526_1_6502 s))) (ec53842_526_1_6502 s)) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec53842_526_1_6502 s)

private theorem ec53842_526_1_6617 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_520 (ec53842_526_1_6456 s))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec53842_526_1_6456 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_520)) :=
  fun (s : Nat) ↦ (ec53842_526_1_6546 s).2.1

private theorem ec53842_526_1_6618 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec53842_526_1_6502 s))) (ec53842_526_1_6502 s) :=
  fun (s : Nat) ↦ (ec53842_526_1_6605 s).2

private theorem ec53842_526_1_6619 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec53842_526_1_6496 s))) (ec53842_526_1_6496 s) :=
  fun (s : Nat) ↦ (ec53842_526_1_6571 s).2

private theorem ec53842_526_1_6623 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec53842_526_1_6537 s))) (ec53842_526_1_6537 s) :=
  fun (s : Nat) ↦ (ec53842_526_1_6556 s).2

private theorem ec53842_526_1_6651 :
    ∀ (s : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6523 s) → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6523 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6523 s)

private theorem ec53842_526_1_6656 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), ec53842_526_1_45 (@Fintype.card b inst) s → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (ec53842_526_1_6459 b inst)) (@Nat.cast Real Real.instNatCast s) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) (hb : ec53842_526_1_45 (@Fintype.card b inst) s) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (ec53842_526_1_6459 b inst) s hb

private theorem ec53842_526_1_6740 :
    ∀ (s : Nat), @LT.lt Real Real.instLT ec53842_526_1_3673 (ec53842_526_1_6523 s) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6523 s) :=
  fun (s : Nat) ↦ ec53842_526_1_3793 (ec53842_526_1_6523 s) ec53842_526_1_6377

private theorem ec53842_526_1_6743 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6480 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6480 s)) :=
  fun (s : Nat) ↦ (ec53842_526_1_6562 s).1 ec53842_526_1_6342

private theorem ec53842_526_1_6746 :
    ∀ (s : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_253) :=
  fun (s : Nat) ↦ (ec53842_526_1_6435 s ec53842_526_1_253 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 12500))).1

private theorem ec53842_526_1_6767 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3673 (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec53842_526_1_6726 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3673 (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6726 s)) :=
  fun (s : Nat) ↦ ec53842_526_1_3843 (ec53842_526_1_6726 s)

private theorem ec53842_526_1_6782 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3673 (nat_lit 1) (ec53842_526_1_6726 s) → @LT.lt Real Real.instLT ec53842_526_1_3673 (ec53842_526_1_6726 s) :=
  fun (s : Nat) ↦ ec53842_526_1_3812 (ec53842_526_1_6726 s)

private theorem ec53842_526_1_6785 :
    ∀ (s : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6523 s) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6523 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6523 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (s : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec53842_526_1_6523 s)).2.1

private theorem ec53842_526_1_6786 :
    ∀ (b : Type) (inst : Fintype b), @Eq Real (ec53842_526_1_6699 b inst) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6699 b inst) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec53842_526_1_6699 b inst)

private theorem ec53842_526_1_6788 :
    ∀ (s : Nat), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec53842_526_1_6586 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6586 s)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6586 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec53842_526_1_6586 s))) (And (@LT.lt Real Real.instLT (ec53842_526_1_6586 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec53842_526_1_6586 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6586 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec53842_526_1_6586 s))) (@LE.le Real Real.instLE (ec53842_526_1_6586 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec53842_526_1_6586 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.false (ec53842_526_1_6586 s)

private theorem ec53842_526_1_6808 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_140 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_140 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (s : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec53842_526_1_140 s)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules s).1

private theorem ec53842_526_1_6809 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec53842_526_1_6586 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6586 s))) :=
  fun (s : Nat) ↦ (ec53842_526_1_6788 s).1

private theorem ec53842_526_1_6811 :
    ∀ (s : Nat) (B : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6589 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6589 s) B)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6589 s) → @LT.lt Real Real.instLT B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6589 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_526_1_6589 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6589 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_526_1_6589 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6589 s) B)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6589 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6589 s) B)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6589 s) → @LE.le Real Real.instLE B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6589 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_526_1_6589 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6589 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_526_1_6589 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6589 s) B)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6589 s) → @LE.le Real Real.instLE (ec53842_526_1_6589 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6589 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LE.le Real Real.instLE B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6589 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6589 s) B) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6589 s) B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6589 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6589 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6589 s) B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6589 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B))))))))))))) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec53842_526_1_6589 s) B

private theorem ec53842_526_1_6813 :
    ∀ (s : Nat) (y a b c : Real), @Eq Real (ec53842_526_1_6772 s) a → @Eq Real y b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6772 s) y) c :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec53842_526_1_6772 s)

private theorem ec53842_526_1_6823 :
    ∀ (s : Nat) (y z : Real), @Eq Real (ec53842_526_1_6772 s) y → @Eq Real y z → @Eq Real (ec53842_526_1_6772 s) z :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.eqComp (ec53842_526_1_6772 s)

private theorem ec53842_526_1_6836 :
    ∀ (s : Nat) (y : Real), @Eq Real (ec53842_526_1_6772 s) y → @Eq Real y (ec53842_526_1_6772 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.eqFlip (ec53842_526_1_6772 s)

private theorem ec53842_526_1_6850 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_526_1_6726 s)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_526_1_6726 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 64) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false ec53842_526_1_335)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec53842_526_1_6726 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 64) ec53842_526_1_335) :=
  fun (s : Nat) ↦ ec53842_526_1_322 (ec53842_526_1_6726 s) ec53842_526_1_335

private theorem ec53842_526_1_6852 :
    ∀ (s : Nat), @Eq Real (ec53842_526_1_6772 s) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6772 s) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec53842_526_1_6772 s)

private theorem ec53842_526_1_6859 :
    ∀ (s : Nat), (@LE.le Real Real.instLE (ec53842_526_1_6726 s) ec53842_526_1_543 → False) → @LT.lt Real Real.instLT ec53842_526_1_543 (ec53842_526_1_6726 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec53842_526_1_6726 s) ec53842_526_1_543

private theorem ec53842_526_1_6867 :
    ∀ (s : Nat) (B : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6563 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6563 s) B)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6563 s) → @LT.lt Real Real.instLT B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6563 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_526_1_6563 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6563 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_526_1_6563 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6563 s) B)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6563 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6563 s) B)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6563 s) → @LE.le Real Real.instLE B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6563 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_526_1_6563 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6563 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_526_1_6563 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6563 s) B)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6563 s) → @LE.le Real Real.instLE (ec53842_526_1_6563 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6563 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LE.le Real Real.instLE B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6563 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6563 s) B) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6563 s) B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6563 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6563 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6563 s) B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6563 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B))))))))))))) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec53842_526_1_6563 s) B

private theorem ec53842_526_1_6883 :
    ∀ (s : Nat) (x y a b : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6772 s) x) a → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6772 s) y) b → @Eq Real x y → @Eq Real a b :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec53842_526_1_6772 s)

private theorem ec53842_526_1_6889 :
    ∀ (s : Nat), @LT.lt Real Real.instLT ec53842_526_1_3673 (ec53842_526_1_6726 s) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6726 s) :=
  fun (s : Nat) ↦ ec53842_526_1_3793 (ec53842_526_1_6726 s) ec53842_526_1_6377

private theorem ec53842_526_1_6897 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_225)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_225)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53842_526_1_225 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_140 s)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LE.le Real Real.instLE (ec53842_526_1_140 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_225) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (s : Nat) ↦ (ec53842_526_1_6543 s ec53842_526_1_225 (@Eq.refl Bool Bool.true)).2

private theorem ec53842_526_1_6902 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_228)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_228)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53842_526_1_228 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_140 s)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LE.le Real Real.instLE (ec53842_526_1_140 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_228) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (s : Nat) ↦ (ec53842_526_1_6543 s ec53842_526_1_228 (@Eq.refl Bool Bool.true)).2

private theorem ec53842_526_1_6904 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_295)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_295)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53842_526_1_295 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_140 s)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LE.le Real Real.instLE (ec53842_526_1_140 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_295) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (s : Nat) ↦ (ec53842_526_1_6543 s ec53842_526_1_295 (@Eq.refl Bool Bool.true)).2

private theorem ec53842_526_1_6905 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_253)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_253)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53842_526_1_253 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_140 s)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LE.le Real Real.instLE (ec53842_526_1_140 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_253) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (s : Nat) ↦ (ec53842_526_1_6543 s ec53842_526_1_253 (@Eq.refl Bool Bool.true)).2

private theorem ec53842_526_1_6910 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3673 (nat_lit 0) (ec53842_526_1_6814 s) → @LT.lt Real Real.instLT ec53842_526_1_3673 (ec53842_526_1_6814 s) :=
  fun (s : Nat) ↦ ec53842_526_1_3834 (ec53842_526_1_6814 s)

private theorem ec53842_526_1_6923 :
    ∀ (s : Nat) (y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_526_1_6721 s)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 10) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_526_1_6721 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 10) (ec53842_526_1_6721 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) y) :=
  fun (s : Nat) ↦ ec53842_526_1_176 (nat_lit 10) (nat_lit 0) (ec53842_526_1_6721 s)

private theorem ec53842_526_1_6925 :
    ∀ (s : Nat) (B y : Real), @LT.lt Real Real.instLT (ec53842_526_1_6802 s B) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6802 s B) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6802 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec53842_526_1_6802 s B)

private theorem ec53842_526_1_6939 :
    ∀ (s : Nat) (b : Real), (@LE.le Real Real.instLE (ec53842_526_1_6878 s) b → False) → @LT.lt Real Real.instLT b (ec53842_526_1_6878 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec53842_526_1_6878 s)

private theorem ec53842_526_1_6941 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_295) :=
  fun (s : Nat) ↦ (ec53842_526_1_6904 s).1

private theorem ec53842_526_1_6942 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_228) :=
  fun (s : Nat) ↦ (ec53842_526_1_6902 s).1

private theorem ec53842_526_1_6944 :
    ∀ (s : Nat) (y : Real), @Eq Real (ec53842_526_1_6772 s) y → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6772 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec53842_526_1_6772 s)

private theorem ec53842_526_1_6951 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_253) :=
  fun (s : Nat) ↦ (ec53842_526_1_6905 s).1

private theorem ec53842_526_1_6958 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_228)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53842_526_1_228 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_140 s))) :=
  fun (s : Nat) ↦ (ec53842_526_1_6902 s).2.1

private theorem ec53842_526_1_6959 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_295)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53842_526_1_295 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_140 s))) :=
  fun (s : Nat) ↦ (ec53842_526_1_6904 s).2.1

private theorem ec53842_526_1_6964 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_225)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53842_526_1_225 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_140 s))) :=
  fun (s : Nat) ↦ (ec53842_526_1_6897 s).2.1

private theorem ec53842_526_1_6968 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_253)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53842_526_1_253 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_140 s))) :=
  fun (s : Nat) ↦ (ec53842_526_1_6905 s).2.1

private theorem ec53842_526_1_6972 :
    ∀ (s : Nat), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6913 s) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (ec53842_526_1_6913 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec53842_526_1_6913 s)

private theorem ec53842_526_1_7000 :
    ∀ (s : Nat), @Eq Real (ec53842_526_1_140 (OAI.NumberTheory.Transcendence.MixedTate.Kalman.alphabet s)) (ec53842_526_1_140 (ec53842_526_1_6514 s)) :=
  fun (s : Nat) ↦ @ec53842_526_1_80 (OAI.NumberTheory.Transcendence.MixedTate.Kalman.alphabet s) (ec53842_526_1_6514 s) ec53842_526_1_140 (OAI.NumberTheory.Transcendence.MixedTate.Kalman.alphabet_def s)

private theorem ec53842_526_1_7008 :
    ∀ (s : Nat), @LT.lt Real Real.instLT ec53842_526_1_3673 (ec53842_526_1_6814 s) → @LT.lt Real Real.instLT ec53842_526_1_537 (ec53842_526_1_6814 s) :=
  fun (s : Nat) ↦ ec53842_526_1_4020 (ec53842_526_1_6814 s) ec53842_526_1_6388

private theorem ec53842_526_1_7014 :
    ∀ (s : Nat), @Eq Real (ec53842_526_1_6940 s) (ec53842_526_1_6940 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec53842_526_1_6940 s)

private theorem ec53842_526_1_7032 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ec53842_526_1_3857 (ec53842_526_1_140 s) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_6520 s (ec53842_526_1_5354 s (ec53842_526_1_6490 s genericMarker).1)

private theorem ec53842_526_1_7034 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ec53842_526_1_3857 (ec53842_526_1_140 s) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_6520 s (ec53842_526_1_5354 s (ec53842_526_1_6533 s genericMarker).2)

private theorem ec53842_526_1_7036 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6480 s)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6480 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_1638) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6480 s))) :=
  fun (s : Nat) ↦ (ec53842_526_1_6562 s).2.2.2.2.2.2.2.2.2.2.1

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

private theorem ec53842_526_1_7140 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ec53842_526_1_3358 (ec53842_526_1_140 s) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ @id (ec53842_526_1_3358 (ec53842_526_1_140 s)) (@ec53842_526_1_262 ec53842_526_1_3558 ec53842_526_1_3838 s (ec53842_526_1_6488 s genericMarker).2)

private theorem ec53842_526_1_7147 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_6602 s) ec53842_526_1_302)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53842_526_1_302 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6602 s))) :=
  fun (s : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec53842_526_1_6602 s) ec53842_526_1_302 (@Eq.refl Bool Bool.true)).2.2.1

private theorem ec53842_526_1_7149 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6772 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6519 b inst) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6772 s) (ec53842_526_1_6519 b inst))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6772 s) → @LT.lt Real Real.instLT (ec53842_526_1_6519 b inst) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6772 s) (ec53842_526_1_6519 b inst)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_526_1_6772 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6519 b inst) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6772 s) (ec53842_526_1_6519 b inst)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_526_1_6772 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec53842_526_1_6519 b inst) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6772 s) (ec53842_526_1_6519 b inst))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6772 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6519 b inst) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6772 s) (ec53842_526_1_6519 b inst))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6772 s) → @LE.le Real Real.instLE (ec53842_526_1_6519 b inst) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6772 s) (ec53842_526_1_6519 b inst)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_526_1_6772 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6519 b inst) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6772 s) (ec53842_526_1_6519 b inst)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_526_1_6772 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec53842_526_1_6519 b inst) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6772 s) (ec53842_526_1_6519 b inst))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6772 s) → @LE.le Real Real.instLE (ec53842_526_1_6772 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6772 s) (ec53842_526_1_6519 b inst)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6519 b inst) → @LE.le Real Real.instLE (ec53842_526_1_6519 b inst) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6772 s) (ec53842_526_1_6519 b inst)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6772 s) (ec53842_526_1_6519 b inst)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6772 s) (ec53842_526_1_6519 b inst))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6772 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6519 b inst)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6772 s) (ec53842_526_1_6519 b inst)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6772 s) (ec53842_526_1_6519 b inst))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6772 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6519 b inst)))))))))))))) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec53842_526_1_6772 s) (ec53842_526_1_6519 b inst)

private theorem ec53842_526_1_7158 :
    ∀ (s : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6574 s) → @LE.le Real Real.instLE (ec53842_526_1_6574 s) (ec53842_526_1_6721 s) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6721 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6574 s) (ec53842_526_1_6721 s)

private theorem ec53842_526_1_7167 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @Eq Real (ec53842_526_1_140 (ec53842_526_1_6557 s p B)) (ec53842_526_1_140 (ec53842_526_1_6514 s)) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ @ec53842_526_1_80 (ec53842_526_1_6557 s p B) (ec53842_526_1_6514 s) ec53842_526_1_140 (OAI.NumberTheory.Transcendence.MixedTate.Kalman.alphabet_def s)

private theorem ec53842_526_1_7173 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3673 (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_140 s)) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_6450 s (ec53842_526_1_7032 s genericMarker)

private theorem ec53842_526_1_7174 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3673 (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_140 s)) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_6450 s (ec53842_526_1_7034 s genericMarker)

private theorem ec53842_526_1_7177 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_6602 s) (ec53842_526_1_6573 b inst))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec53842_526_1_6573 b inst)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6602 s))) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.pow_rules Bool.false (ec53842_526_1_6602 s) (ec53842_526_1_6573 b inst)).2.2.1

private theorem ec53842_526_1_7224 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 419433040) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 419433040) ec53842_526_1_668 (ec53842_526_1_7122 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 419433040) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 419433040) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 419433040) ec53842_526_1_668 (ec53842_526_1_7122 s) d t :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 419433040) ec53842_526_1_668 (ec53842_526_1_7122 s)

private theorem ec53842_526_1_7228 :
    ∀ (s : Nat) (B : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6750 s B) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6695 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6750 s B) (ec53842_526_1_6695 s))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6750 s B) → @LT.lt Real Real.instLT (ec53842_526_1_6695 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6750 s B) (ec53842_526_1_6695 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_526_1_6750 s B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6695 s) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6750 s B) (ec53842_526_1_6695 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_526_1_6750 s B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec53842_526_1_6695 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6750 s B) (ec53842_526_1_6695 s))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6750 s B) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6695 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6750 s B) (ec53842_526_1_6695 s))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6750 s B) → @LE.le Real Real.instLE (ec53842_526_1_6695 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6750 s B) (ec53842_526_1_6695 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_526_1_6750 s B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6695 s) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6750 s B) (ec53842_526_1_6695 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_526_1_6750 s B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec53842_526_1_6695 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6750 s B) (ec53842_526_1_6695 s))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6750 s B) → @LE.le Real Real.instLE (ec53842_526_1_6750 s B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6750 s B) (ec53842_526_1_6695 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6695 s) → @LE.le Real Real.instLE (ec53842_526_1_6695 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6750 s B) (ec53842_526_1_6695 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6750 s B) (ec53842_526_1_6695 s)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6750 s B) (ec53842_526_1_6695 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6750 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6695 s)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6750 s B) (ec53842_526_1_6695 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6750 s B) (ec53842_526_1_6695 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6750 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6695 s)))))))))))))) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec53842_526_1_6750 s B) (ec53842_526_1_6695 s)

private theorem ec53842_526_1_7233 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 419433040) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 419433040) ec53842_526_1_668 (ec53842_526_1_7122 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 419433040) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 419433040) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 419433040) ec53842_526_1_668 (ec53842_526_1_7122 s)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_668 d) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 419433040) ec53842_526_1_668 (ec53842_526_1_7122 s)

private theorem ec53842_526_1_7234 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6602 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6513 s)) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec53842_526_1_6602 s) (ec53842_526_1_6513 s) (ec53842_526_1_6541 s)

private theorem ec53842_526_1_7253 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 419433040) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 419433040) ec53842_526_1_668 (ec53842_526_1_7122 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 419433040) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 419433040) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 419433040) ec53842_526_1_668 (ec53842_526_1_7122 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_668 d) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 419433040) ec53842_526_1_668 (ec53842_526_1_7122 s)

private theorem ec53842_526_1_7254 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7052 s) ec53842_526_1_2355 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7052 s) (Nat.mul (Nat.succ (nat_lit 9)) ec53842_526_1_2355) Bool.true :=
  fun (s : Nat) ↦ ec53842_526_1_7098 s ec53842_526_1_2355 Bool.true (nat_lit 9)

private theorem ec53842_526_1_7260 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 419433040) ec53842_526_1_668 (ec53842_526_1_7122 s) ec53842_526_1_668 (ec53842_526_1_7122 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 419433040) ec53842_526_1_668 (ec53842_526_1_7122 s)

private theorem ec53842_526_1_7267 :
    ∀ (s k : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7237 s) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7237 s) (Nat.mul (Nat.succ n) k) s_1 :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53842_526_1_7237 s)

private theorem ec53842_526_1_7272 :
    ∀ (s : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7237 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7237 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53842_526_1_7237 s)

private theorem ec53842_526_1_7275 :
    ∀ (s : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7237 s) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7237 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53842_526_1_7237 s)

private theorem ec53842_526_1_7280 :
    ∀ (s k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7237 s) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7237 s) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7237 s) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53842_526_1_7237 s)

private theorem ec53842_526_1_7292 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7052 s) ec53842_526_1_2562 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7052 s) ec53842_526_1_1368 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7052 s) (Nat.add ec53842_526_1_2562 ec53842_526_1_1368) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) ↦ ec53842_526_1_7110 s ec53842_526_1_2562 ec53842_526_1_1368 Bool.true Bool.true

private theorem ec53842_526_1_7302 :
    ∀ (s : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7237 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7237 s) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7237 s) (Nat.add k l) Bool.true :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53842_526_1_7237 s)

private theorem ec53842_526_1_7326 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3225 (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_140 s)) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_3294 (nat_lit 2) (ec53842_526_1_140 s) (ec53842_526_1_7140 s genericMarker)

private theorem ec53842_526_1_7365 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_140 s) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_6476 s (ec53842_526_1_6426 s (ec53842_526_1_7034 s genericMarker))

private theorem ec53842_526_1_7370 :
    ∀ (s : Nat) (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6589 s) B) :=
  fun (s : Nat) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ (ec53842_526_1_6811 s B).1 (ec53842_526_1_6605 s).1 (ec53842_526_1_6539 B hB)

private theorem ec53842_526_1_7375 :
    ∀ (s : Nat) (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6563 s) B) :=
  fun (s : Nat) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ (ec53842_526_1_6867 s B).1 (ec53842_526_1_6556 s).1 (ec53842_526_1_6539 B hB)

private theorem ec53842_526_1_7384 :
    ∀ (s : Nat), (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_526_1_6726 s) ec53842_526_1_543 → @LE.le Real Real.instLE (ec53842_526_1_6814 s) ec53842_526_1_2433) → @LT.lt Real Real.instLT ec53842_526_1_2433 (ec53842_526_1_6814 s) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_526_1_6726 s) ec53842_526_1_543 → False :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_526_1_6726 s) ec53842_526_1_543) (ec53842_526_1_6814 s) ec53842_526_1_2433

private theorem ec53842_526_1_7392 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3673 (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6523 s)) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_6565 s (ec53842_526_1_7173 s genericMarker)

private theorem ec53842_526_1_7396 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3673 (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6523 s)) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_6565 s (ec53842_526_1_7174 s genericMarker)

private theorem ec53842_526_1_7397 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @LT.lt Real Real.instLT ec53842_526_1_3673 (ec53842_526_1_6523 s) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_6581 s (ec53842_526_1_7174 s genericMarker)

private theorem ec53842_526_1_7476 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_140 s) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_3319 (ec53842_526_1_140 s) ec53842_526_1_6372 (ec53842_526_1_3329 (nat_lit 3) (ec53842_526_1_140 s) (ec53842_526_1_7140 s genericMarker))

private theorem ec53842_526_1_7498 :
    ∀ (s : Nat) (B : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6783 s) (ec53842_526_1_6802 s B)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6783 s) (ec53842_526_1_6802 s B))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6783 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6802 s B))) :=
  fun (s : Nat) (B : Real) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec53842_526_1_6783 s) (ec53842_526_1_6802 s B)).2.2.2.2.2.2.2.2.2.2.1

private theorem ec53842_526_1_7503 :
    ∀ (s : Nat) (B : Real), @Eq Real (ec53842_526_1_6451 s B) (ec53842_526_1_6664 s B) :=
  fun (s : Nat) (B : Real) ↦ @ec53842_526_1_29 (ec53842_526_1_6451 s) (ec53842_526_1_6664 s) (@ec53842_526_1_170 (OAI.NumberTheory.Transcendence.MixedTate.Kalman.precision s) (ec53842_526_1_6589 s) ec53842_526_1_473 (OAI.NumberTheory.Transcendence.MixedTate.Kalman.precision_def s)) B

private theorem ec53842_526_1_7518 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @LT.lt Real Real.instLT ec53842_526_1_3225 (ec53842_526_1_6523 s) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_3329 (nat_lit 2) (ec53842_526_1_6523 s) (ec53842_526_1_7326 s genericMarker)

private theorem ec53842_526_1_7519 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3225 (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6523 s)) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_3294 (nat_lit 1) (ec53842_526_1_6523 s) (ec53842_526_1_7326 s genericMarker)

private theorem ec53842_526_1_7552 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6721 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6721 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (s : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec53842_526_1_6721 s)).2.1 ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec53842_526_1_6469 s) ec53842_526_1_780).2.2.2.2.1 (ec53842_526_1_6547 s) ec53842_526_1_6344)

private theorem ec53842_526_1_7565 :
    ∀ (s : Nat) (B : Real), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6575 s) → @LE.le Real Real.instLE (ec53842_526_1_7249 s B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6575 s) (ec53842_526_1_7249 s B)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_526_1_6575 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_7249 s B) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6575 s) (ec53842_526_1_7249 s B)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_526_1_6575 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec53842_526_1_7249 s B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6575 s) (ec53842_526_1_7249 s B))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6575 s) → @LE.le Real Real.instLE (ec53842_526_1_6575 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6575 s) (ec53842_526_1_7249 s B)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_7249 s B) → @LE.le Real Real.instLE (ec53842_526_1_7249 s B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6575 s) (ec53842_526_1_7249 s B)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6575 s) (ec53842_526_1_7249 s B)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6575 s) (ec53842_526_1_7249 s B))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6575 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_7249 s B)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6575 s) (ec53842_526_1_7249 s B)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6575 s) (ec53842_526_1_7249 s B))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6575 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_7249 s B))))))))) :=
  fun (s : Nat) (B : Real) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec53842_526_1_6575 s) (ec53842_526_1_7249 s B)).2.2.2.2.2

private theorem ec53842_526_1_7567 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_464 (ec53842_526_1_7562 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_464 (ec53842_526_1_7562 s B) d t :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_755 (ec53842_526_1_7562 s B)

private theorem ec53842_526_1_7568 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_464 (ec53842_526_1_7562 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_464 (ec53842_526_1_7562 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_464 d) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_754 (ec53842_526_1_7562 s B)

private theorem ec53842_526_1_7576 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_464 (ec53842_526_1_7562 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_464 (ec53842_526_1_7562 s B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_464 d) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_685 (ec53842_526_1_7562 s B)

private theorem ec53842_526_1_7579 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_464 (ec53842_526_1_7562 s B) ec53842_526_1_464 (ec53842_526_1_7562 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_631 (ec53842_526_1_7562 s B)

private theorem ec53842_526_1_7586 :
    ∀ (s : Nat) (B : Real) (k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7578 s B) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7578 s B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7578 s B) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53842_526_1_7578 s B)

private theorem ec53842_526_1_7597 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7578 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53842_526_1_7578 s B)

private theorem ec53842_526_1_7603 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_295) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_6941 s (ec53842_526_1_7365 s genericMarker)

private theorem ec53842_526_1_7604 :
    ∀ (b : Type) (inst : Fintype b), Nonempty b → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6519 b inst) :=
  fun (b : Type) (inst : Fintype b) (inst_1 : Nonempty b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_558 (ec53842_526_1_6519 b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec53842_526_1_558 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.zeroLinear ec53842_526_1_558 ec53842_526_1_335 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec53842_526_1_303))) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLt ec53842_526_1_303 (ec53842_526_1_6459 b inst) (ec53842_526_1_6507 b inst inst_1)).1

private theorem ec53842_526_1_7607 :
    ∀ (s : Nat) (B y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7578 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7578 s B) y l → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7578 s B) (Nat.add k l) Bool.false :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53842_526_1_7578 s B) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero

private theorem ec53842_526_1_7642 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_253) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_6951 s (ec53842_526_1_7476 s genericMarker)

private theorem ec53842_526_1_7667 :
    ∀ (s : Nat) (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6563 s) B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6563 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B)) :=
  fun (s : Nat) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ (ec53842_526_1_6867 s B).2.2.2.2.2.2.2.2.2.2.1 (ec53842_526_1_7375 s B hB)

private theorem ec53842_526_1_7669 :
    ∀ (s : Nat) (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6589 s) B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6589 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B)) :=
  fun (s : Nat) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ (ec53842_526_1_6811 s B).2.2.2.2.2.2.2.2.2.2.1 (ec53842_526_1_7370 s B hB)

private theorem ec53842_526_1_7670 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec53842_526_1_652 (ec53842_526_1_6990 s) ec53842_526_1_374 ec53842_526_1_3519 :=
  fun (s : Nat) ↦ ec53842_526_1_7073 s ec53842_526_1_374 (ec53842_526_1_6814 s) ec53842_526_1_3519 (ec53842_526_1_7064 s)

private theorem ec53842_526_1_7686 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6480 s)) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_6743 s (ec53842_526_1_6942 s (ec53842_526_1_7365 s genericMarker))

private theorem ec53842_526_1_7729 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6523 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6523 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_6785 s (ec53842_526_1_6651 s (ec53842_526_1_6740 s (ec53842_526_1_7397 s genericMarker)))

private theorem ec53842_526_1_7782 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 419433040) ec53842_526_1_668 (ec53842_526_1_7122 s) ec53842_526_1_480 ec53842_526_1_3522 :=
  fun (s : Nat) ↦ ec53842_526_1_7224 s ec53842_526_1_480 (ec53842_526_1_6814 s) ec53842_526_1_3522 (ec53842_526_1_7260 s)

private theorem ec53842_526_1_7786 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real) (a : Nat), @Eq Real (ec53842_526_1_6807 s p B a) (ec53842_526_1_6639 s a) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ @ec53842_526_1_42 (ec53842_526_1_6807 s p B) (ec53842_526_1_6639 s) (@ec53842_526_1_184 (ec53842_526_1_6710 s p B) (ec53842_526_1_6602 s) ec53842_526_1_1034 (ec53842_526_1_7167 s p B))

private theorem ec53842_526_1_7802 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6523 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6523 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_6785 s (ec53842_526_1_6651 s (ec53842_526_1_3319 (ec53842_526_1_6523 s) ec53842_526_1_6372 (ec53842_526_1_7518 s genericMarker)))

private theorem ec53842_526_1_7814 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1208925819614629174771718000800) ec53842_526_1_1103 (ec53842_526_1_7755 s) ec53842_526_1_1103 (ec53842_526_1_7755 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1208925819614629174771718000800) ec53842_526_1_1103 (ec53842_526_1_7755 s)

private theorem ec53842_526_1_7817 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1208925819614629174771718000800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1208925819614629174771718000800) ec53842_526_1_1103 (ec53842_526_1_7755 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1208925819614629174771718000800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1208925819614629174771718000800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1208925819614629174771718000800) ec53842_526_1_1103 (ec53842_526_1_7755 s)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_1103 d) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1208925819614629174771718000800) ec53842_526_1_1103 (ec53842_526_1_7755 s)

private theorem ec53842_526_1_7822 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1208925819614629174771718000800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1208925819614629174771718000800) ec53842_526_1_1103 (ec53842_526_1_7755 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1208925819614629174771718000800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1208925819614629174771718000800) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1208925819614629174771718000800) ec53842_526_1_1103 (ec53842_526_1_7755 s) d t :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1208925819614629174771718000800) ec53842_526_1_1103 (ec53842_526_1_7755 s)

private theorem ec53842_526_1_7823 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1208925819614629174771718000800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1208925819614629174771718000800) ec53842_526_1_1103 (ec53842_526_1_7755 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1208925819614629174771718000800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1208925819614629174771718000800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1208925819614629174771718000800) ec53842_526_1_1103 (ec53842_526_1_7755 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_1103 d) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1208925819614629174771718000800) ec53842_526_1_1103 (ec53842_526_1_7755 s)

private theorem ec53842_526_1_7829 :
    ∀ (s : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7815 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7815 s) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7815 s) (Nat.add k l) Bool.true :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53842_526_1_7815 s)

private theorem ec53842_526_1_7836 :
    ∀ (s : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7815 s) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7815 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53842_526_1_7815 s)

private theorem ec53842_526_1_7837 :
    ∀ (s k : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7815 s) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7815 s) (Nat.mul (Nat.succ n) k) s_1 :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53842_526_1_7815 s)

private theorem ec53842_526_1_7841 :
    ∀ (s k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7815 s) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7815 s) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7815 s) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53842_526_1_7815 s)

private theorem ec53842_526_1_7843 :
    ∀ (s : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7815 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7815 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53842_526_1_7815 s)

private theorem ec53842_526_1_7844 :
    ∀ (s : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7815 s) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7815 s) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7815 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec53842_526_1_7815 s)

private theorem ec53842_526_1_7847 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6480 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_1638) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6480 s))) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_7036 s (ec53842_526_1_7686 s genericMarker)

private theorem ec53842_526_1_7862 :
    ∀ (s n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7815 s) ec53842_526_1_335 ec53842_526_1_1244 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7815 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53842_526_1_335) (Nat.mul n ec53842_526_1_1244) :=
  fun (s : Nat) ↦ ec53842_526_1_7836 s ec53842_526_1_335 ec53842_526_1_1244

private theorem ec53842_526_1_7878 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec53842_526_1_652 (ec53842_526_1_6990 s) ec53842_526_1_245 ec53842_526_1_1852 :=
  fun (s : Nat) ↦ ec53842_526_1_7073 s ec53842_526_1_245 ec53842_526_1_1638 ec53842_526_1_1852 (ec53842_526_1_7670 s)

private theorem ec53842_526_1_7880 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6480 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_1638) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6480 s))) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_7036 s (ec53842_526_1_6743 s (ec53842_526_1_6942 s (ec53842_526_1_7476 s genericMarker)))

private theorem ec53842_526_1_7892 :
    ∀ (s : Nat) (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6750 s B) (ec53842_526_1_6695 s)) :=
  fun (s : Nat) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ (ec53842_526_1_7228 s B).1 (ec53842_526_1_7370 s B hB) ((ec53842_526_1_6788 s).2.1 (ec53842_526_1_6571 s).1)

private theorem ec53842_526_1_7996 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 419433040) ec53842_526_1_668 (ec53842_526_1_7122 s) ec53842_526_1_294 ec53842_526_1_1844 :=
  fun (s : Nat) ↦ ec53842_526_1_7224 s ec53842_526_1_294 ec53842_526_1_1638 ec53842_526_1_1844 (ec53842_526_1_7782 s)

private theorem ec53842_526_1_8017 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec53842_526_1_652 (ec53842_526_1_6990 s) ec53842_526_1_133 ec53842_526_1_999 :=
  fun (s : Nat) ↦ ec53842_526_1_7073 s ec53842_526_1_133 ec53842_526_1_513 ec53842_526_1_999 (ec53842_526_1_7878 s)

private theorem ec53842_526_1_8070 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 380295180044290304077334745635880980) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 380295180044290304077334745635880980) ec53842_526_1_1697 (ec53842_526_1_8034 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 380295180044290304077334745635880980) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 380295180044290304077334745635880980) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 380295180044290304077334745635880980) ec53842_526_1_1697 (ec53842_526_1_8034 s) d t :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 380295180044290304077334745635880980) ec53842_526_1_1697 (ec53842_526_1_8034 s)

private theorem ec53842_526_1_8071 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 380295180044290304077334745635880980) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 380295180044290304077334745635880980) ec53842_526_1_1697 (ec53842_526_1_8034 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 380295180044290304077334745635880980) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 380295180044290304077334745635880980) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 380295180044290304077334745635880980) ec53842_526_1_1697 (ec53842_526_1_8034 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_1697 d) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 380295180044290304077334745635880980) ec53842_526_1_1697 (ec53842_526_1_8034 s)

private theorem ec53842_526_1_8075 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 380295180044290304077334745635880980) ec53842_526_1_1697 (ec53842_526_1_8034 s) ec53842_526_1_1697 (ec53842_526_1_8034 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 380295180044290304077334745635880980) ec53842_526_1_1697 (ec53842_526_1_8034 s)

private theorem ec53842_526_1_8079 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 380295180044290304077334745635880980) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 380295180044290304077334745635880980) ec53842_526_1_1697 (ec53842_526_1_8034 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 380295180044290304077334745635880980) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 380295180044290304077334745635880980) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 380295180044290304077334745635880980) ec53842_526_1_1697 (ec53842_526_1_8034 s)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_1697 d) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 380295180044290304077334745635880980) ec53842_526_1_1697 (ec53842_526_1_8034 s)

private theorem ec53842_526_1_8080 :
    ∀ (s k : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8064 s) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8064 s) (Nat.mul (Nat.succ n) k) s_1 :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53842_526_1_8064 s)

private theorem ec53842_526_1_8081 :
    ∀ (s : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8064 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8064 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53842_526_1_8064 s)

private theorem ec53842_526_1_8083 :
    ∀ (s : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8064 s) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8064 s) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8064 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec53842_526_1_8064 s)

private theorem ec53842_526_1_8084 :
    ∀ (s : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8064 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8064 s) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8064 s) (Nat.add k l) Bool.true :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53842_526_1_8064 s)

private theorem ec53842_526_1_8085 :
    ∀ (s k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8064 s) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8064 s) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8064 s) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53842_526_1_8064 s)

private theorem ec53842_526_1_8087 :
    ∀ (s : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8064 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8064 s) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8064 s) (Nat.add k l) Bool.false :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec53842_526_1_8064 s)

private theorem ec53842_526_1_8090 :
    ∀ (s : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8064 s) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8064 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53842_526_1_8064 s)

private theorem ec53842_526_1_8095 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4816360465344682632290504616884) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4816360465344682632290504616884) ec53842_526_1_1657 (ec53842_526_1_8063 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4816360465344682632290504616884) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4816360465344682632290504616884) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4816360465344682632290504616884) ec53842_526_1_1657 (ec53842_526_1_8063 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_1657 d) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4816360465344682632290504616884) ec53842_526_1_1657 (ec53842_526_1_8063 s)

private theorem ec53842_526_1_8097 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4792181948952390048795070376884) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4792181948952390048795070376884) ec53842_526_1_1658 (ec53842_526_1_8060 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4792181948952390048795070376884) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4792181948952390048795070376884) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4792181948952390048795070376884) ec53842_526_1_1658 (ec53842_526_1_8060 s) d t :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4792181948952390048795070376884) ec53842_526_1_1658 (ec53842_526_1_8060 s)

private theorem ec53842_526_1_8098 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4816360465344682632290504616884) ec53842_526_1_1657 (ec53842_526_1_8063 s) ec53842_526_1_1657 (ec53842_526_1_8063 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4816360465344682632290504616884) ec53842_526_1_1657 (ec53842_526_1_8063 s)

private theorem ec53842_526_1_8104 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4792181948952390048795070376884) ec53842_526_1_1658 (ec53842_526_1_8060 s) ec53842_526_1_1658 (ec53842_526_1_8060 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4792181948952390048795070376884) ec53842_526_1_1658 (ec53842_526_1_8060 s)

private theorem ec53842_526_1_8107 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4792181948952390048795070376884) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4792181948952390048795070376884) ec53842_526_1_1658 (ec53842_526_1_8060 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4792181948952390048795070376884) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4792181948952390048795070376884) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4792181948952390048795070376884) ec53842_526_1_1658 (ec53842_526_1_8060 s)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_1658 d) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4792181948952390048795070376884) ec53842_526_1_1658 (ec53842_526_1_8060 s)

private theorem ec53842_526_1_8108 :
    ∀ (s n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8064 s) ec53842_526_1_335 ec53842_526_1_1730 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8064 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53842_526_1_335) (Nat.mul n ec53842_526_1_1730) :=
  fun (s : Nat) ↦ ec53842_526_1_8090 s ec53842_526_1_335 ec53842_526_1_1730

private theorem ec53842_526_1_8109 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4816360465344682632290504616884) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4816360465344682632290504616884) ec53842_526_1_1657 (ec53842_526_1_8063 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4816360465344682632290504616884) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4816360465344682632290504616884) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4816360465344682632290504616884) ec53842_526_1_1657 (ec53842_526_1_8063 s) d t :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4816360465344682632290504616884) ec53842_526_1_1657 (ec53842_526_1_8063 s)

private theorem ec53842_526_1_8110 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4816360465344682632290504616884) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4816360465344682632290504616884) ec53842_526_1_1657 (ec53842_526_1_8063 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4816360465344682632290504616884) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4816360465344682632290504616884) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4816360465344682632290504616884) ec53842_526_1_1657 (ec53842_526_1_8063 s)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_1657 d) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4816360465344682632290504616884) ec53842_526_1_1657 (ec53842_526_1_8063 s)

private theorem ec53842_526_1_8111 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4792181948952390048795070376884) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4792181948952390048795070376884) ec53842_526_1_1658 (ec53842_526_1_8060 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4792181948952390048795070376884) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4792181948952390048795070376884) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4792181948952390048795070376884) ec53842_526_1_1658 (ec53842_526_1_8060 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_1658 d) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4792181948952390048795070376884) ec53842_526_1_1658 (ec53842_526_1_8060 s)

private theorem ec53842_526_1_8112 :
    ∀ (s : Nat) (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6750 s B) (ec53842_526_1_6695 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6750 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6695 s))) :=
  fun (s : Nat) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ (ec53842_526_1_7228 s B).2.2.2.2.2.2.2.2.2.2.1 (ec53842_526_1_7892 s B hB)

private theorem ec53842_526_1_8113 :
    ∀ (s : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8105 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8105 s) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8105 s) (Nat.add k l) Bool.true :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53842_526_1_8105 s)

private theorem ec53842_526_1_8115 :
    ∀ (s k : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8105 s) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8105 s) (Nat.mul (Nat.succ n) k) s_1 :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53842_526_1_8105 s)

private theorem ec53842_526_1_8116 :
    ∀ (s : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8106 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8106 s) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8106 s) (Nat.add k l) Bool.false :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec53842_526_1_8106 s)

private theorem ec53842_526_1_8117 :
    ∀ (s k : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8106 s) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8106 s) (Nat.mul (Nat.succ n) k) s_1 :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53842_526_1_8106 s)

private theorem ec53842_526_1_8118 :
    ∀ (s : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8105 s) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8105 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53842_526_1_8105 s)

private theorem ec53842_526_1_8119 :
    ∀ (s : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8106 s) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8106 s) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8106 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec53842_526_1_8106 s)

private theorem ec53842_526_1_8120 :
    ∀ (s k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8106 s) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8106 s) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8106 s) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53842_526_1_8106 s)

private theorem ec53842_526_1_8121 :
    ∀ (s : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8106 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8106 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53842_526_1_8106 s)

private theorem ec53842_526_1_8122 :
    ∀ (s : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8105 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8105 s) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8105 s) (Nat.add k l) Bool.false :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec53842_526_1_8105 s)

private theorem ec53842_526_1_8124 :
    ∀ (s : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8105 s) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8105 s) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8105 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec53842_526_1_8105 s)

private theorem ec53842_526_1_8125 :
    ∀ (s : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8106 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8106 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8106 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec53842_526_1_8106 s)

private theorem ec53842_526_1_8126 :
    ∀ (s : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8106 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8106 s) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8106 s) (Nat.add k l) Bool.true :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53842_526_1_8106 s)

private theorem ec53842_526_1_8131 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8106 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53842_526_1_8106 s)

private theorem ec53842_526_1_8133 :
    ∀ (s : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8106 s) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8106 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53842_526_1_8106 s)

private theorem ec53842_526_1_8134 :
    ∀ (s : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8105 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8105 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8105 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec53842_526_1_8105 s)

private theorem ec53842_526_1_8136 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8105 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53842_526_1_8105 s)

private theorem ec53842_526_1_8138 :
    ∀ (s : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8105 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8105 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53842_526_1_8105 s)

private theorem ec53842_526_1_8140 :
    ∀ (s k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8105 s) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8105 s) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8105 s) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53842_526_1_8105 s)

private theorem ec53842_526_1_8141 :
    ∀ (s : Nat), @Eq Real (ec53842_526_1_6772 s) (ec53842_526_1_6721 s) :=
  fun (s : Nat) ↦ ec53842_526_1_6823 s (ec53842_526_1_6728 s) (ec53842_526_1_6721 s) (OAI.NumberTheory.Transcendence.Arith.Scl.eqFlip (ec53842_526_1_6728 s) (ec53842_526_1_6772 s) (ec53842_526_1_6836 s (ec53842_526_1_6728 s) (ec53842_526_1_7234 s))) (ec53842_526_1_6617 s)

private theorem ec53842_526_1_8150 :
    ∀ (s n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8105 s) ec53842_526_1_1638 ec53842_526_1_2227 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8105 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53842_526_1_1638) (Nat.mul n ec53842_526_1_2227) :=
  fun (s : Nat) ↦ ec53842_526_1_8118 s ec53842_526_1_1638 ec53842_526_1_2227

private theorem ec53842_526_1_8151 :
    ∀ (s n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8105 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53842_526_1_335) ec53842_526_1_1794 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8105 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53842_526_1_335)) (Nat.mul n ec53842_526_1_1794) :=
  fun (s : Nat) ↦ ec53842_526_1_8138 s ec53842_526_1_335 ec53842_526_1_1794

private theorem ec53842_526_1_8155 :
    ∀ (s n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8106 s) ec53842_526_1_1638 ec53842_526_1_2195 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8106 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53842_526_1_1638) (Nat.mul n ec53842_526_1_2195) :=
  fun (s : Nat) ↦ ec53842_526_1_8133 s ec53842_526_1_1638 ec53842_526_1_2195

private theorem ec53842_526_1_8156 :
    ∀ (s n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8106 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53842_526_1_335) ec53842_526_1_1750 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8106 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53842_526_1_335)) (Nat.mul n ec53842_526_1_1750) :=
  fun (s : Nat) ↦ ec53842_526_1_8121 s ec53842_526_1_335 ec53842_526_1_1750

private theorem ec53842_526_1_8158 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200335566221169385594257408100) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2535301200335566221169385594257408100) ec53842_526_1_1639 (ec53842_526_1_8132 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169385594257408100) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2535301200335566221169385594257408100) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2535301200335566221169385594257408100) ec53842_526_1_1639 (ec53842_526_1_8132 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_1639 d) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 2535301200335566221169385594257408100) ec53842_526_1_1639 (ec53842_526_1_8132 s)

private theorem ec53842_526_1_8159 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200335566221169385594257408100) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2535301200335566221169385594257408100) ec53842_526_1_1639 (ec53842_526_1_8132 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169385594257408100) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2535301200335566221169385594257408100) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2535301200335566221169385594257408100) ec53842_526_1_1639 (ec53842_526_1_8132 s) d t :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 2535301200335566221169385594257408100) ec53842_526_1_1639 (ec53842_526_1_8132 s)

private theorem ec53842_526_1_8160 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200335566221169385594257408100) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2535301200335566221169385594257408100) ec53842_526_1_1639 (ec53842_526_1_8132 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169385594257408100) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2535301200335566221169385594257408100) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2535301200335566221169385594257408100) ec53842_526_1_1639 (ec53842_526_1_8132 s)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_1639 d) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 2535301200335566221169385594257408100) ec53842_526_1_1639 (ec53842_526_1_8132 s)

private theorem ec53842_526_1_8163 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2535301200335566221169385594257408100) ec53842_526_1_1639 (ec53842_526_1_8132 s) ec53842_526_1_1639 (ec53842_526_1_8132 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 2535301200335566221169385594257408100) ec53842_526_1_1639 (ec53842_526_1_8132 s)

private theorem ec53842_526_1_8165 :
    ∀ (s : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8161 s) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8161 s) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8161 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec53842_526_1_8161 s)

private theorem ec53842_526_1_8166 :
    ∀ (s : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8161 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8161 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53842_526_1_8161 s)

private theorem ec53842_526_1_8167 :
    ∀ (s k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8161 s) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8161 s) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8161 s) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53842_526_1_8161 s)

private theorem ec53842_526_1_8169 :
    ∀ (s : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8161 s) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8161 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53842_526_1_8161 s)

private theorem ec53842_526_1_8172 :
    ∀ (s k : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8161 s) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8161 s) (Nat.mul (Nat.succ n) k) s_1 :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53842_526_1_8161 s)

private theorem ec53842_526_1_8175 :
    ∀ (s : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8161 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8161 s) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8161 s) (Nat.add k l) Bool.true :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53842_526_1_8161 s)

private theorem ec53842_526_1_8176 :
    ∀ (s : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8161 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8161 s) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8161 s) (Nat.add k l) Bool.false :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec53842_526_1_8161 s)

private theorem ec53842_526_1_8182 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_464 (ec53842_526_1_7562 s B) ec53842_526_1_186 (ec53842_526_1_7460 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_7567 s B ec53842_526_1_186 (ec53842_526_1_6445 B) (ec53842_526_1_7460 s B) (ec53842_526_1_7579 s B)

private theorem ec53842_526_1_8183 :
    ∀ (s n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8161 s) ec53842_526_1_335 ec53842_526_1_1728 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8161 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53842_526_1_335) (Nat.mul n ec53842_526_1_1728) :=
  fun (s : Nat) ↦ ec53842_526_1_8169 s ec53842_526_1_335 ec53842_526_1_1728

private theorem ec53842_526_1_8187 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec53842_526_1_652 (ec53842_526_1_6990 s)) ec53842_526_1_335 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_652 (nat_lit 1)) :=
  fun (s : Nat) ↦ ec53842_526_1_7072 s (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 83888720)) (ec53842_526_1_8017 s)

private theorem ec53842_526_1_8198 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 419433040) ec53842_526_1_668 (ec53842_526_1_7122 s) ec53842_526_1_48 ec53842_526_1_930 :=
  fun (s : Nat) ↦ ec53842_526_1_7224 s ec53842_526_1_48 ec53842_526_1_513 ec53842_526_1_930 (ec53842_526_1_7996 s)

private theorem ec53842_526_1_8263 :
    ∀ (s : Nat) (B : Real), @Eq Real (ec53842_526_1_6429 s B) (ec53842_526_1_7148 s B) :=
  fun (s : Nat) (B : Real) ↦ @Eq.trans Real (ec53842_526_1_6429 s B) (ec53842_526_1_6564 s B (ec53842_526_1_6586 s)) (ec53842_526_1_7148 s B) (OAI.NumberTheory.Transcendence.LoopD.hcap_def s B) (@ec53842_526_1_29 (ec53842_526_1_6564 s B) (ec53842_526_1_6855 s B) (@ec53842_526_1_170 (ec53842_526_1_6478 s B) (ec53842_526_1_6750 s B) ec53842_526_1_634 (ec53842_526_1_7503 s B)) (ec53842_526_1_6586 s))

private theorem ec53842_526_1_8266 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 475337283820580319851995025794662800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 475337283820580319851995025794662800) ec53842_526_1_1766 (ec53842_526_1_8254 s b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 475337283820580319851995025794662800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 475337283820580319851995025794662800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 475337283820580319851995025794662800) ec53842_526_1_1766 (ec53842_526_1_8254 s b inst)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_1766 d) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 475337283820580319851995025794662800) ec53842_526_1_1766 (ec53842_526_1_8254 s b inst)

private theorem ec53842_526_1_8276 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 475337283820580319851995025794662800) ec53842_526_1_1766 (ec53842_526_1_8254 s b inst) ec53842_526_1_1766 (ec53842_526_1_8254 s b inst) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 475337283820580319851995025794662800) ec53842_526_1_1766 (ec53842_526_1_8254 s b inst)

private theorem ec53842_526_1_8277 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 475337283820580319851995025794662800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 475337283820580319851995025794662800) ec53842_526_1_1766 (ec53842_526_1_8254 s b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 475337283820580319851995025794662800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 475337283820580319851995025794662800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 475337283820580319851995025794662800) ec53842_526_1_1766 (ec53842_526_1_8254 s b inst)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_1766 d) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 475337283820580319851995025794662800) ec53842_526_1_1766 (ec53842_526_1_8254 s b inst)

private theorem ec53842_526_1_8281 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 475337283820580319851995025794662800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 475337283820580319851995025794662800) ec53842_526_1_1766 (ec53842_526_1_8254 s b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 475337283820580319851995025794662800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 475337283820580319851995025794662800) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 475337283820580319851995025794662800) ec53842_526_1_1766 (ec53842_526_1_8254 s b inst) d t :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 475337283820580319851995025794662800) ec53842_526_1_1766 (ec53842_526_1_8254 s b inst)

private theorem ec53842_526_1_8295 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8267 s b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8267 s b inst) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8267 s b inst) (Nat.add k l) Bool.false :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec53842_526_1_8267 s b inst)

private theorem ec53842_526_1_8299 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b) (k : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8267 s b inst) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8267 s b inst) (Nat.mul (Nat.succ n) k) s_1 :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53842_526_1_8267 s b inst)

private theorem ec53842_526_1_8302 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8267 s b inst) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8267 s b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53842_526_1_8267 s b inst)

private theorem ec53842_526_1_8305 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8267 s b inst) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8267 s b inst) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8267 s b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec53842_526_1_8267 s b inst)

private theorem ec53842_526_1_8308 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b) (k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8267 s b inst) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8267 s b inst) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8267 s b inst) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53842_526_1_8267 s b inst)

private theorem ec53842_526_1_8310 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8267 s b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8267 s b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53842_526_1_8267 s b inst)

private theorem ec53842_526_1_8314 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8267 s b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8267 s b inst) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8267 s b inst) (Nat.add k l) Bool.false :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53842_526_1_8267 s b inst)

private theorem ec53842_526_1_8315 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8267 s b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8267 s b inst) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8267 s b inst) (Nat.add k l) Bool.true :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53842_526_1_8267 s b inst)

private theorem ec53842_526_1_8323 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8267 s b inst) ec53842_526_1_335 ec53842_526_1_1894 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8267 s b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53842_526_1_335) (Nat.mul n ec53842_526_1_1894) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8302 s b inst ec53842_526_1_335 ec53842_526_1_1894

private theorem ec53842_526_1_8346 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @Eq Real (ec53842_526_1_473 (ec53842_526_1_6863 s p B) (ec53842_526_1_6550 s p B)) (ec53842_526_1_6857 s (ec53842_526_1_6802 s B)) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ @ec53842_526_1_104 (ec53842_526_1_473 (ec53842_526_1_6863 s p B)) (ec53842_526_1_6857 s) (ec53842_526_1_6550 s p B) (ec53842_526_1_6802 s B) (@ec53842_526_1_170 (ec53842_526_1_6863 s p B) (ec53842_526_1_6783 s) ec53842_526_1_473 (ec53842_526_1_7786 s p B ec53842_526_1_302)) (ec53842_526_1_6441 s B)

private theorem ec53842_526_1_8363 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3147138140822320538567311360) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3147138140822320538567311360) ec53842_526_1_1888 (ec53842_526_1_8321 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3147138140822320538567311360) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3147138140822320538567311360) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3147138140822320538567311360) ec53842_526_1_1888 (ec53842_526_1_8321 s)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_1888 d) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 3147138140822320538567311360) ec53842_526_1_1888 (ec53842_526_1_8321 s)

private theorem ec53842_526_1_8364 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3147138140822320538567311360) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3147138140822320538567311360) ec53842_526_1_1888 (ec53842_526_1_8321 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3147138140822320538567311360) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3147138140822320538567311360) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3147138140822320538567311360) ec53842_526_1_1888 (ec53842_526_1_8321 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_1888 d) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 3147138140822320538567311360) ec53842_526_1_1888 (ec53842_526_1_8321 s)

private theorem ec53842_526_1_8365 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3147138140822320538567311360) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3147138140822320538567311360) ec53842_526_1_1888 (ec53842_526_1_8321 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3147138140822320538567311360) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3147138140822320538567311360) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3147138140822320538567311360) ec53842_526_1_1888 (ec53842_526_1_8321 s) d t :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 3147138140822320538567311360) ec53842_526_1_1888 (ec53842_526_1_8321 s)

private theorem ec53842_526_1_8366 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3147138140822320538567311360) ec53842_526_1_1888 (ec53842_526_1_8321 s) ec53842_526_1_1888 (ec53842_526_1_8321 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 3147138140822320538567311360) ec53842_526_1_1888 (ec53842_526_1_8321 s)

private theorem ec53842_526_1_8373 :
    ∀ (s : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8367 s) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8367 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53842_526_1_8367 s)

private theorem ec53842_526_1_8375 :
    ∀ (s : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8367 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8367 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53842_526_1_8367 s)

private theorem ec53842_526_1_8376 :
    ∀ (s k : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8367 s) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8367 s) (Nat.mul (Nat.succ n) k) s_1 :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53842_526_1_8367 s)

private theorem ec53842_526_1_8378 :
    ∀ (s : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8367 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8367 s) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8367 s) (Nat.add k l) Bool.false :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53842_526_1_8367 s)

private theorem ec53842_526_1_8381 :
    ∀ (s k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8367 s) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8367 s) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8367 s) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53842_526_1_8367 s)

private theorem ec53842_526_1_8384 :
    ∀ (s : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8367 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8367 s) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8367 s) (Nat.add k l) Bool.false :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec53842_526_1_8367 s)

private theorem ec53842_526_1_8385 :
    ∀ (s : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8367 s) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8367 s) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8367 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec53842_526_1_8367 s)

private theorem ec53842_526_1_8387 :
    ∀ (s : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8367 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8367 s) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8367 s) (Nat.add k l) Bool.true :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53842_526_1_8367 s)

private theorem ec53842_526_1_8388 :
    ∀ (s : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8367 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8367 s) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8367 s) (Nat.add k l) Bool.false :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec53842_526_1_8367 s)

private theorem ec53842_526_1_8406 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 419433040) ec53842_526_1_668 (ec53842_526_1_7122 s)) ec53842_526_1_335 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_668 (nat_lit 1)) :=
  fun (s : Nat) ↦ ec53842_526_1_7233 s (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 419433040)) (ec53842_526_1_8198 s)

private theorem ec53842_526_1_8590 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7052 s) (Nat.mul (Nat.succ (nat_lit 20971071)) ec53842_526_1_1167) Bool.true :=
  fun (s : Nat) ↦ ec53842_526_1_7098 s ec53842_526_1_1167 Bool.true (nat_lit 20971071) (ec53842_526_1_7133 s OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 (nat_lit 0) ec53842_526_1_918 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53842_526_1_7052 s)) (ec53842_526_1_8187 s) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)

private theorem ec53842_526_1_8591 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_464 (ec53842_526_1_7562 s B) ec53842_526_1_94 (ec53842_526_1_7099 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_7567 s B ec53842_526_1_94 (ec53842_526_1_6760 s) (ec53842_526_1_7099 s B) (ec53842_526_1_8182 s B)

private theorem ec53842_526_1_8600 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1208925819614629174771718000800) ec53842_526_1_1103 (ec53842_526_1_7755 s) ec53842_526_1_834 (ec53842_526_1_7654 s) :=
  fun (s : Nat) ↦ ec53842_526_1_7822 s ec53842_526_1_834 (ec53842_526_1_6726 s) (ec53842_526_1_7654 s) (ec53842_526_1_7814 s)

private theorem ec53842_526_1_8658 :
    ∀ (s : Nat), @Eq Real (ec53842_526_1_6721 s) (ec53842_526_1_6574 s) :=
  fun (s : Nat) ↦ ec53842_526_1_1706 (ec53842_526_1_6469 s) (ec53842_526_1_6480 s) (ec53842_526_1_6721 s) (ec53842_526_1_6574 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec53842_526_1_2155 (ec53842_526_1_6469 s)) (ec53842_526_1_6721 s) (ec53842_526_1_6752 s) (ec53842_526_1_1719 (ec53842_526_1_6469 s) ec53842_526_1_2556 (ec53842_526_1_6638 s) (ec53842_526_1_6752 s) ec53842_526_1_1711 (ec53842_526_1_6603 s) (ec53842_526_1_2134 (ec53842_526_1_6638 s) (ec53842_526_1_6638 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec53842_526_1_6638 s)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec53842_526_1_6469 s) ec53842_526_1_1638 (ec53842_526_1_6638 s) ec53842_526_1_2556 (ec53842_526_1_6752 s) (ec53842_526_1_6603 s) ec53842_526_1_1711 (ec53842_526_1_1715 (ec53842_526_1_6638 s) ec53842_526_1_335 (ec53842_526_1_6638 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec53842_526_1_6638 s))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec53842_526_1_6574 s)) (ec53842_526_1_6437 s)

private theorem ec53842_526_1_8664 :
    ∀ (s : Nat), @LT.lt Real Real.instLT ec53842_526_1_537 (ec53842_526_1_6814 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7052 s) (Nat.add ec53842_526_1_1144 ec53842_526_1_1438) Bool.true :=
  fun (s : Nat) ↦ ec53842_526_1_7133 s ec53842_526_1_537 (ec53842_526_1_6814 s) ec53842_526_1_1144 ec53842_526_1_1438 (ec53842_526_1_7085 s ec53842_526_1_335 ec53842_526_1_1012 (nat_lit 2097152) (ec53842_526_1_7067 s (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 83888720)) (ec53842_526_1_8017 s))) (ec53842_526_1_7072 s ec53842_526_1_374 (ec53842_526_1_6814 s) ec53842_526_1_3519 (ec53842_526_1_7064 s))

private theorem ec53842_526_1_8678 :
    ∀ (s : Nat), @LE.le Real Real.instLE (ec53842_526_1_6574 s) (ec53842_526_1_6721 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec53842_526_1_6721 s) (ec53842_526_1_6574 s) (ec53842_526_1_8658 s)

private theorem ec53842_526_1_8679 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6721 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6574 s)) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec53842_526_1_6721 s) (ec53842_526_1_6574 s) (ec53842_526_1_8658 s)

private theorem ec53842_526_1_8773 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 380295180044290304077334745635880980) ec53842_526_1_1697 (ec53842_526_1_8034 s) ec53842_526_1_1547 (ec53842_526_1_7942 s) :=
  fun (s : Nat) ↦ ec53842_526_1_8070 s ec53842_526_1_1547 (ec53842_526_1_6717 s) (ec53842_526_1_7942 s) (ec53842_526_1_8075 s)

private theorem ec53842_526_1_8780 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1208925819614629174771718000800) ec53842_526_1_1103 (ec53842_526_1_7755 s)) (ec53842_526_1_6523 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_1103 ec53842_526_1_657) :=
  fun (s : Nat) ↦ ec53842_526_1_7817 s ec53842_526_1_657 (ec53842_526_1_6523 s) (ec53842_526_1_7538 s) (ec53842_526_1_8600 s)

private theorem ec53842_526_1_8781 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1208925819614629174771718000800) ec53842_526_1_1103 (ec53842_526_1_7755 s) ec53842_526_1_657 (ec53842_526_1_7538 s) :=
  fun (s : Nat) ↦ ec53842_526_1_7822 s ec53842_526_1_657 (ec53842_526_1_6523 s) (ec53842_526_1_7538 s) (ec53842_526_1_8600 s)

private theorem ec53842_526_1_8794 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4816360465344682632290504616884) ec53842_526_1_1657 (ec53842_526_1_8063 s) ec53842_526_1_1580 (ec53842_526_1_7956 s) :=
  fun (s : Nat) ↦ ec53842_526_1_8109 s ec53842_526_1_1580 (ec53842_526_1_6726 s) (ec53842_526_1_7956 s) (ec53842_526_1_8098 s)

private theorem ec53842_526_1_8795 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec53842_526_1_652 (ec53842_526_1_6990 s)) ec53842_526_1_4918 Bool.true → @LT.lt Real Real.instLT ec53842_526_1_2433 (ec53842_526_1_6814 s) :=
  fun (s : Nat) ↦ ec53842_526_1_935 (ec53842_526_1_6990 s) ec53842_526_1_4918 ec53842_526_1_2433 (ec53842_526_1_6814 s) ec53842_526_1_2300 ec53842_526_1_1406 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec53842_526_1_7052 s) ec53842_526_1_513 ec53842_526_1_1774 ec53842_526_1_1211 ec53842_526_1_1424 (ec53842_526_1_7072 s ec53842_526_1_133 ec53842_526_1_513 ec53842_526_1_999 (ec53842_526_1_7878 s)) (ec53842_526_1_7081 s ec53842_526_1_1638 ec53842_526_1_1286 (nat_lit 64) (ec53842_526_1_7072 s ec53842_526_1_245 ec53842_526_1_1638 ec53842_526_1_1852 (ec53842_526_1_7670 s)))) (ec53842_526_1_7067 s ec53842_526_1_374 (ec53842_526_1_6814 s) ec53842_526_1_3519 (ec53842_526_1_7064 s)) (nat_lit 9) (@Eq.refl Bool Bool.true)

private theorem ec53842_526_1_8800 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4792181948952390048795070376884) ec53842_526_1_1658 (ec53842_526_1_8060 s) ec53842_526_1_1591 (ec53842_526_1_7957 s) :=
  fun (s : Nat) ↦ ec53842_526_1_8097 s ec53842_526_1_1591 (ec53842_526_1_6726 s) (ec53842_526_1_7957 s) (ec53842_526_1_8104 s)

private theorem ec53842_526_1_8808 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 950737950171172051174067798566509800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 950737950171172051174067798566509800) ec53842_526_1_3103 (ec53842_526_1_8786 s B b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 950737950171172051174067798566509800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 950737950171172051174067798566509800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 950737950171172051174067798566509800) ec53842_526_1_3103 (ec53842_526_1_8786 s B b inst)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_3103 d) :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 950737950171172051174067798566509800) ec53842_526_1_3103 (ec53842_526_1_8786 s B b inst)

private theorem ec53842_526_1_8810 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 950737950171172051174067798566509800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 950737950171172051174067798566509800) ec53842_526_1_3103 (ec53842_526_1_8786 s B b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 950737950171172051174067798566509800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 950737950171172051174067798566509800) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 950737950171172051174067798566509800) ec53842_526_1_3103 (ec53842_526_1_8786 s B b inst) d t :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 950737950171172051174067798566509800) ec53842_526_1_3103 (ec53842_526_1_8786 s B b inst)

private theorem ec53842_526_1_8812 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 950737950171172051174067798566509800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 950737950171172051174067798566509800) ec53842_526_1_3103 (ec53842_526_1_8786 s B b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 950737950171172051174067798566509800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 950737950171172051174067798566509800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 950737950171172051174067798566509800) ec53842_526_1_3103 (ec53842_526_1_8786 s B b inst)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_3103 d) :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 950737950171172051174067798566509800) ec53842_526_1_3103 (ec53842_526_1_8786 s B b inst)

private theorem ec53842_526_1_8813 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 950737950171172051174067798566509800) ec53842_526_1_3103 (ec53842_526_1_8786 s B b inst) ec53842_526_1_3103 (ec53842_526_1_8786 s B b inst) :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 950737950171172051174067798566509800) ec53842_526_1_3103 (ec53842_526_1_8786 s B b inst)

private theorem ec53842_526_1_8814 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b) (k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53842_526_1_8809 s B b inst)

private theorem ec53842_526_1_8815 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8809 s B b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8809 s B b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8809 s B b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec53842_526_1_8809 s B b inst)

private theorem ec53842_526_1_8817 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8809 s B b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8809 s B b inst) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) (Nat.add k l) Bool.true :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53842_526_1_8809 s B b inst)

private theorem ec53842_526_1_8818 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8809 s B b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53842_526_1_8809 s B b inst)

private theorem ec53842_526_1_8819 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8809 s B b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8809 s B b inst) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) (Nat.add k l) Bool.false :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec53842_526_1_8809 s B b inst)

private theorem ec53842_526_1_8820 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6721 s) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_7158 s (ec53842_526_1_7686 s genericMarker) (ec53842_526_1_8678 s)

private theorem ec53842_526_1_8822 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8809 s B b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8809 s B b inst) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) (Nat.add k l) Bool.false :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec53842_526_1_8809 s B b inst)

private theorem ec53842_526_1_8823 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8809 s B b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8809 s B b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53842_526_1_8809 s B b inst)

private theorem ec53842_526_1_8824 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b) (k : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) (Nat.mul (Nat.succ n) k) s_1 :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53842_526_1_8809 s B b inst)

private theorem ec53842_526_1_8825 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8809 s B b inst) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8809 s B b inst) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8809 s B b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec53842_526_1_8809 s B b inst)

private theorem ec53842_526_1_8826 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8809 s B b inst) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8809 s B b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53842_526_1_8809 s B b inst)

private theorem ec53842_526_1_8838 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8809 s B b inst) ec53842_526_1_335 ec53842_526_1_3193 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8809 s B b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53842_526_1_335) (Nat.mul n ec53842_526_1_3193) :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8826 s B b inst ec53842_526_1_335 ec53842_526_1_3193

private theorem ec53842_526_1_8862 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2535301200335566221169385594257408100) ec53842_526_1_1639 (ec53842_526_1_8132 s) ec53842_526_1_1549 (ec53842_526_1_8013 s) :=
  fun (s : Nat) ↦ ec53842_526_1_8159 s ec53842_526_1_1549 (ec53842_526_1_6726 s) (ec53842_526_1_8013 s) (ec53842_526_1_8163 s)

private theorem ec53842_526_1_8927 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 475337283820580319851995025794662800) ec53842_526_1_1766 (ec53842_526_1_8254 s b inst) ec53842_526_1_1683 (ec53842_526_1_8184 s b inst) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8281 s b inst ec53842_526_1_1683 (ec53842_526_1_6717 s) (ec53842_526_1_8184 s b inst) (ec53842_526_1_8276 s b inst)

private theorem ec53842_526_1_8929 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1208925819614629174771718000800) ec53842_526_1_1103 (ec53842_526_1_7755 s) ec53842_526_1_446 (ec53842_526_1_7210 s) :=
  fun (s : Nat) ↦ ec53842_526_1_7822 s ec53842_526_1_446 (ec53842_526_1_6650 s) (ec53842_526_1_7210 s) (ec53842_526_1_8781 s)

private theorem ec53842_526_1_8940 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7605903601369376409392542387904908800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_3758 (ec53842_526_1_8938 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904908800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7605903601369376409392542387904908800) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_3758 (ec53842_526_1_8938 s B) d t :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_3758 (ec53842_526_1_8938 s B)

private theorem ec53842_526_1_8942 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7605903601369376409392542387904908800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_3758 (ec53842_526_1_8938 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904908800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7605903601369376409392542387904908800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_3758 (ec53842_526_1_8938 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_3758 d) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_3758 (ec53842_526_1_8938 s B)

private theorem ec53842_526_1_8943 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7605903601369376409392542387904908800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_3758 (ec53842_526_1_8938 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904908800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7605903601369376409392542387904908800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_3758 (ec53842_526_1_8938 s B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_3758 d) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_3758 (ec53842_526_1_8938 s B)

private theorem ec53842_526_1_8944 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_3758 (ec53842_526_1_8938 s B) ec53842_526_1_3758 (ec53842_526_1_8938 s B) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_3758 (ec53842_526_1_8938 s B)

private theorem ec53842_526_1_8945 :
    ∀ (s : Nat) (B : Real) (k : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) (Nat.mul (Nat.succ n) k) s_1 :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53842_526_1_8941 s B)

private theorem ec53842_526_1_8946 :
    ∀ (s : Nat) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8941 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8941 s B) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) (Nat.add k l) Bool.false :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec53842_526_1_8941 s B)

private theorem ec53842_526_1_8948 :
    ∀ (s : Nat) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8941 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8941 s B) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) (Nat.add k l) Bool.true :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53842_526_1_8941 s B)

private theorem ec53842_526_1_8949 :
    ∀ (s : Nat) (B : Real) (k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53842_526_1_8941 s B)

private theorem ec53842_526_1_8950 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8941 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53842_526_1_8941 s B)

private theorem ec53842_526_1_8951 :
    ∀ (s : Nat) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8941 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8941 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8941 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec53842_526_1_8941 s B)

private theorem ec53842_526_1_8952 :
    ∀ (s : Nat) (B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8941 s B) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8941 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53842_526_1_8941 s B)

private theorem ec53842_526_1_8953 :
    ∀ (s : Nat) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8941 s B) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8941 s B) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8941 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec53842_526_1_8941 s B)

private theorem ec53842_526_1_8954 :
    ∀ (s : Nat) (B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8941 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8941 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53842_526_1_8941 s B)

private theorem ec53842_526_1_8955 :
    ∀ (s : Nat) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8941 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8941 s B) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) (Nat.add k l) Bool.false :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec53842_526_1_8941 s B)

private theorem ec53842_526_1_8956 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6772 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6574 s)) :=
  fun (s : Nat) ↦ ec53842_526_1_6944 s (ec53842_526_1_6574 s) (ec53842_526_1_6823 s (ec53842_526_1_6721 s) (ec53842_526_1_6574 s) (OAI.NumberTheory.Transcendence.Arith.Scl.eqFlip (ec53842_526_1_6721 s) (ec53842_526_1_6772 s) (ec53842_526_1_6836 s (ec53842_526_1_6721 s) (ec53842_526_1_8141 s))) (ec53842_526_1_8658 s))

private theorem ec53842_526_1_8957 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3147138140822320538567311360) ec53842_526_1_1888 (ec53842_526_1_8321 s) ec53842_526_1_1727 (ec53842_526_1_8222 s) :=
  fun (s : Nat) ↦ ec53842_526_1_8365 s ec53842_526_1_1727 (ec53842_526_1_6814 s) (ec53842_526_1_8222 s) (ec53842_526_1_8366 s)

private theorem ec53842_526_1_8958 :
    ∀ (s : Nat) (B : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8941 s B) ec53842_526_1_335 ec53842_526_1_3846 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8941 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53842_526_1_335) (Nat.mul n ec53842_526_1_3846) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8952 s B ec53842_526_1_335 ec53842_526_1_3846

private theorem ec53842_526_1_9020 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 380295180044290304077334745635880980) ec53842_526_1_1697 (ec53842_526_1_8034 s) ec53842_526_1_1469 (ec53842_526_1_7842 s) :=
  fun (s : Nat) ↦ ec53842_526_1_8070 s ec53842_526_1_1469 (ec53842_526_1_6726 s) (ec53842_526_1_7842 s) (ec53842_526_1_8773 s)

private theorem ec53842_526_1_9022 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1208925819614629174771718000800) ec53842_526_1_1103 (ec53842_526_1_7755 s) ec53842_526_1_191 (ec53842_526_1_7009 s) :=
  fun (s : Nat) ↦ ec53842_526_1_7822 s ec53842_526_1_191 ec53842_526_1_1638 (ec53842_526_1_7009 s) (ec53842_526_1_8929 s)

private theorem ec53842_526_1_9028 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4792181948952390048795070376884) ec53842_526_1_1658 (ec53842_526_1_8060 s) ec53842_526_1_1412 (ec53842_526_1_7910 s) :=
  fun (s : Nat) ↦ ec53842_526_1_8097 s ec53842_526_1_1412 (ec53842_526_1_6523 s) (ec53842_526_1_7910 s) (ec53842_526_1_8800 s)

private theorem ec53842_526_1_9029 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4816360465344682632290504616884) ec53842_526_1_1657 (ec53842_526_1_8063 s)) (ec53842_526_1_6523 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_1657 ec53842_526_1_1455) :=
  fun (s : Nat) ↦ ec53842_526_1_8110 s ec53842_526_1_1455 (ec53842_526_1_6523 s) (ec53842_526_1_7908 s) (ec53842_526_1_8794 s)

private theorem ec53842_526_1_9030 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4792181948952390048795070376884) ec53842_526_1_1658 (ec53842_526_1_8060 s)) (ec53842_526_1_6523 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_1658 ec53842_526_1_1412) :=
  fun (s : Nat) ↦ ec53842_526_1_8107 s ec53842_526_1_1412 (ec53842_526_1_6523 s) (ec53842_526_1_7910 s) (ec53842_526_1_8800 s)

private theorem ec53842_526_1_9031 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4816360465344682632290504616884) ec53842_526_1_1657 (ec53842_526_1_8063 s) ec53842_526_1_1455 (ec53842_526_1_7908 s) :=
  fun (s : Nat) ↦ ec53842_526_1_8109 s ec53842_526_1_1455 (ec53842_526_1_6523 s) (ec53842_526_1_7908 s) (ec53842_526_1_8794 s)

private theorem ec53842_526_1_9032 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7052 s) ec53842_526_1_3446 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7052 s) (Nat.add ec53842_526_1_3535 ec53842_526_1_3446) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) ↦ ec53842_526_1_7110 s ec53842_526_1_3535 ec53842_526_1_3446 Bool.true Bool.true (ec53842_526_1_7110 s ec53842_526_1_1514 ec53842_526_1_2568 Bool.false Bool.true (ec53842_526_1_7098 s ec53842_526_1_1349 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53842_526_1_7052 s) ec53842_526_1_513 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_1140 (nat_lit 0) (ec53842_526_1_7067 s ec53842_526_1_133 ec53842_526_1_513 ec53842_526_1_999 (ec53842_526_1_7878 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec53842_526_1_7052 s)) ec53842_526_1_1048)) (ec53842_526_1_7098 s ec53842_526_1_2400 Bool.true (nat_lit 63) (ec53842_526_1_7133 s ec53842_526_1_1786 ec53842_526_1_505 ec53842_526_1_1444 ec53842_526_1_1222 (ec53842_526_1_7085 s ec53842_526_1_1638 ec53842_526_1_1274 (nat_lit 10) (ec53842_526_1_7067 s ec53842_526_1_245 ec53842_526_1_1638 ec53842_526_1_1852 (ec53842_526_1_7670 s))) (ec53842_526_1_7081 s ec53842_526_1_335 ec53842_526_1_918 (nat_lit 7) (ec53842_526_1_8187 s)) ec53842_526_1_6331)))

private theorem ec53842_526_1_9040 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2535301200335566221169385594257408100) ec53842_526_1_1639 (ec53842_526_1_8132 s) ec53842_526_1_1397 (ec53842_526_1_7944 s) :=
  fun (s : Nat) ↦ ec53842_526_1_8159 s ec53842_526_1_1397 (ec53842_526_1_6523 s) (ec53842_526_1_7944 s) (ec53842_526_1_8862 s)

private theorem ec53842_526_1_9041 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2535301200335566221169385594257408100) ec53842_526_1_1639 (ec53842_526_1_8132 s)) (ec53842_526_1_6523 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_1639 ec53842_526_1_1397) :=
  fun (s : Nat) ↦ ec53842_526_1_8160 s ec53842_526_1_1397 (ec53842_526_1_6523 s) (ec53842_526_1_7944 s) (ec53842_526_1_8862 s)

private theorem ec53842_526_1_9051 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1208925819614629174771718000800) ec53842_526_1_1103 (ec53842_526_1_7755 s) ec53842_526_1_7 ec53842_526_1_933 :=
  fun (s : Nat) ↦ ec53842_526_1_7822 s ec53842_526_1_7 (ec53842_526_1_6717 s) ec53842_526_1_933 (ec53842_526_1_9022 s)

private theorem ec53842_526_1_9071 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1208925819614629174771718000800) ec53842_526_1_1103 (ec53842_526_1_7755 s)) ec53842_526_1_335 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_1103 (nat_lit 1)) :=
  fun (s : Nat) ↦ ec53842_526_1_7817 s (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1208925819614629174771718000800)) (ec53842_526_1_9051 s)

private theorem ec53842_526_1_9074 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 380295180044290304077334745635880980) ec53842_526_1_1697 (ec53842_526_1_8034 s)) (ec53842_526_1_6523 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_1697 ec53842_526_1_1312) :=
  fun (s : Nat) ↦ ec53842_526_1_8079 s ec53842_526_1_1312 (ec53842_526_1_6523 s) (ec53842_526_1_7714 s) (ec53842_526_1_9020 s)

private theorem ec53842_526_1_9075 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 380295180044290304077334745635880980) ec53842_526_1_1697 (ec53842_526_1_8034 s) ec53842_526_1_1312 (ec53842_526_1_7714 s) :=
  fun (s : Nat) ↦ ec53842_526_1_8070 s ec53842_526_1_1312 (ec53842_526_1_6523 s) (ec53842_526_1_7714 s) (ec53842_526_1_9020 s)

private theorem ec53842_526_1_9079 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 475337283820580319851995025794662800) ec53842_526_1_1766 (ec53842_526_1_8254 s b inst) ec53842_526_1_1542 (ec53842_526_1_8082 s b inst) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8281 s b inst ec53842_526_1_1542 (ec53842_526_1_6726 s) (ec53842_526_1_8082 s b inst) (ec53842_526_1_8927 s b inst)

private theorem ec53842_526_1_9098 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4816360465344682632290504616884) ec53842_526_1_1657 (ec53842_526_1_8063 s) ec53842_526_1_1315 (ec53842_526_1_7745 s) :=
  fun (s : Nat) ↦ ec53842_526_1_8109 s ec53842_526_1_1315 (ec53842_526_1_6790 s) (ec53842_526_1_7745 s) (ec53842_526_1_9031 s)

private theorem ec53842_526_1_9100 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4792181948952390048795070376884) ec53842_526_1_1658 (ec53842_526_1_8060 s) ec53842_526_1_1317 (ec53842_526_1_7762 s) :=
  fun (s : Nat) ↦ ec53842_526_1_8097 s ec53842_526_1_1317 (ec53842_526_1_6633 s) (ec53842_526_1_7762 s) (ec53842_526_1_9028 s)

private theorem ec53842_526_1_9108 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3147138140822320538567311360) ec53842_526_1_1888 (ec53842_526_1_8321 s) ec53842_526_1_1659 (ec53842_526_1_8143 s) :=
  fun (s : Nat) ↦ ec53842_526_1_8365 s ec53842_526_1_1659 (ec53842_526_1_6726 s) (ec53842_526_1_8143 s) (ec53842_526_1_8957 s)

private theorem ec53842_526_1_9112 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2535301200335566221169385594257408100) ec53842_526_1_1639 (ec53842_526_1_8132 s) ec53842_526_1_1340 (ec53842_526_1_7915 s) :=
  fun (s : Nat) ↦ ec53842_526_1_8159 s ec53842_526_1_1340 ec53842_526_1_3673 (ec53842_526_1_7915 s) (ec53842_526_1_9040 s)

private theorem ec53842_526_1_9128 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 380295180044290304077334745635880980) ec53842_526_1_1697 (ec53842_526_1_8034 s) ec53842_526_1_1087 (ec53842_526_1_7587 s) :=
  fun (s : Nat) ↦ ec53842_526_1_8070 s ec53842_526_1_1087 (ec53842_526_1_6790 s) (ec53842_526_1_7587 s) (ec53842_526_1_9075 s)

private theorem ec53842_526_1_9133 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4816360465344682632290504616884) ec53842_526_1_1657 (ec53842_526_1_8063 s) ec53842_526_1_1110 (ec53842_526_1_7640 s) :=
  fun (s : Nat) ↦ ec53842_526_1_8109 s ec53842_526_1_1110 (ec53842_526_1_6634 s) (ec53842_526_1_7640 s) (ec53842_526_1_9098 s)

private theorem ec53842_526_1_9134 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4792181948952390048795070376884) ec53842_526_1_1658 (ec53842_526_1_8060 s) ec53842_526_1_1193 (ec53842_526_1_7629 s) :=
  fun (s : Nat) ↦ ec53842_526_1_8097 s ec53842_526_1_1193 (ec53842_526_1_6790 s) (ec53842_526_1_7629 s) (ec53842_526_1_9100 s)

private theorem ec53842_526_1_9140 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 475337283820580319851995025794662800) ec53842_526_1_1766 (ec53842_526_1_8254 s b inst)) (ec53842_526_1_6523 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_1766 ec53842_526_1_1441) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8277 s b inst ec53842_526_1_1441 (ec53842_526_1_6523 s) (ec53842_526_1_7984 s b inst) (ec53842_526_1_9079 s b inst)

private theorem ec53842_526_1_9141 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 475337283820580319851995025794662800) ec53842_526_1_1766 (ec53842_526_1_8254 s b inst) ec53842_526_1_1441 (ec53842_526_1_7984 s b inst) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8281 s b inst ec53842_526_1_1441 (ec53842_526_1_6523 s) (ec53842_526_1_7984 s b inst) (ec53842_526_1_9079 s b inst)

private theorem ec53842_526_1_9145 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2535301200335566221169385594257408100) ec53842_526_1_1639 (ec53842_526_1_8132 s) ec53842_526_1_1221 (ec53842_526_1_7772 s) :=
  fun (s : Nat) ↦ ec53842_526_1_8159 s ec53842_526_1_1221 (ec53842_526_1_6650 s) (ec53842_526_1_7772 s) (ec53842_526_1_9112 s)

private theorem ec53842_526_1_9152 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 950737950171172051174067798566509800) ec53842_526_1_3103 (ec53842_526_1_8786 s B b inst) ec53842_526_1_3015 (ec53842_526_1_8761 s B b inst) :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8810 s B b inst ec53842_526_1_3015 (ec53842_526_1_6728 s) (ec53842_526_1_8761 s B b inst) (ec53842_526_1_8813 s B b inst)

private theorem ec53842_526_1_9154 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 380295180044290304077334745635880980) ec53842_526_1_1697 (ec53842_526_1_8034 s) ec53842_526_1_850 (ec53842_526_1_7213 s) :=
  fun (s : Nat) ↦ ec53842_526_1_8070 s ec53842_526_1_850 (ec53842_526_1_6952 s) (ec53842_526_1_7213 s) (ec53842_526_1_9128 s)

private theorem ec53842_526_1_9156 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3147138140822320538567311360) ec53842_526_1_1888 (ec53842_526_1_8321 s) ec53842_526_1_1554 (ec53842_526_1_8042 s) :=
  fun (s : Nat) ↦ ec53842_526_1_8365 s ec53842_526_1_1554 (ec53842_526_1_6523 s) (ec53842_526_1_8042 s) (ec53842_526_1_9108 s)

private theorem ec53842_526_1_9157 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3147138140822320538567311360) ec53842_526_1_1888 (ec53842_526_1_8321 s)) (ec53842_526_1_6523 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_1888 ec53842_526_1_1554) :=
  fun (s : Nat) ↦ ec53842_526_1_8363 s ec53842_526_1_1554 (ec53842_526_1_6523 s) (ec53842_526_1_8042 s) (ec53842_526_1_9108 s)

private theorem ec53842_526_1_9162 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4816360465344682632290504616884) ec53842_526_1_1657 (ec53842_526_1_8063 s) ec53842_526_1_977 (ec53842_526_1_7443 s) :=
  fun (s : Nat) ↦ ec53842_526_1_8109 s ec53842_526_1_977 (ec53842_526_1_6670 s) (ec53842_526_1_7443 s) (ec53842_526_1_9133 s)

private theorem ec53842_526_1_9163 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4792181948952390048795070376884) ec53842_526_1_1658 (ec53842_526_1_8060 s) ec53842_526_1_1019 (ec53842_526_1_7459 s) :=
  fun (s : Nat) ↦ ec53842_526_1_8097 s ec53842_526_1_1019 (ec53842_526_1_6634 s) (ec53842_526_1_7459 s) (ec53842_526_1_9134 s)

private theorem ec53842_526_1_9178 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 380295180044290304077334745635880980) ec53842_526_1_1697 (ec53842_526_1_8034 s) ec53842_526_1_680 (ec53842_526_1_6986 s) :=
  fun (s : Nat) ↦ ec53842_526_1_8070 s ec53842_526_1_680 ec53842_526_1_3225 (ec53842_526_1_6986 s) (ec53842_526_1_9154 s)

private theorem ec53842_526_1_9184 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2535301200335566221169385594257408100) ec53842_526_1_1639 (ec53842_526_1_8132 s) ec53842_526_1_789 (ec53842_526_1_7635 s) :=
  fun (s : Nat) ↦ ec53842_526_1_8159 s ec53842_526_1_789 (ec53842_526_1_6790 s) (ec53842_526_1_7635 s) (ec53842_526_1_9145 s)

private theorem ec53842_526_1_9185 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 475337283820580319851995025794662800) ec53842_526_1_1766 (ec53842_526_1_8254 s b inst) ec53842_526_1_1331 (ec53842_526_1_7905 s b inst) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8281 s b inst ec53842_526_1_1331 (ec53842_526_1_6790 s) (ec53842_526_1_7905 s b inst) (ec53842_526_1_9141 s b inst)

private theorem ec53842_526_1_9188 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4816360465344682632290504616884) ec53842_526_1_1657 (ec53842_526_1_8063 s) ec53842_526_1_654 (ec53842_526_1_7313 s) :=
  fun (s : Nat) ↦ ec53842_526_1_8109 s ec53842_526_1_654 ec53842_526_1_1804 (ec53842_526_1_7313 s) (ec53842_526_1_9162 s)

private theorem ec53842_526_1_9189 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4792181948952390048795070376884) ec53842_526_1_1658 (ec53842_526_1_8060 s) ec53842_526_1_666 (ec53842_526_1_7311 s) :=
  fun (s : Nat) ↦ ec53842_526_1_8097 s ec53842_526_1_666 ec53842_526_1_1804 (ec53842_526_1_7311 s) (ec53842_526_1_9163 s)

private theorem ec53842_526_1_9195 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 380295180044290304077334745635880980) ec53842_526_1_1697 (ec53842_526_1_8034 s) ec53842_526_1_386 ec53842_526_1_4095 :=
  fun (s : Nat) ↦ ec53842_526_1_8070 s ec53842_526_1_386 (ec53842_526_1_6634 s) ec53842_526_1_4095 (ec53842_526_1_9178 s)

private theorem ec53842_526_1_9198 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3147138140822320538567311360) ec53842_526_1_1888 (ec53842_526_1_8321 s) ec53842_526_1_1427 (ec53842_526_1_7988 s) :=
  fun (s : Nat) ↦ ec53842_526_1_8365 s ec53842_526_1_1427 ec53842_526_1_3673 (ec53842_526_1_7988 s) (ec53842_526_1_9156 s)

private theorem ec53842_526_1_9199 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3147138140822320538567311360) ec53842_526_1_1888 (ec53842_526_1_8321 s)) ec53842_526_1_3673 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_1888 ec53842_526_1_1427) :=
  fun (s : Nat) ↦ ec53842_526_1_8363 s ec53842_526_1_1427 ec53842_526_1_3673 (ec53842_526_1_7988 s) (ec53842_526_1_9156 s)

private theorem ec53842_526_1_9204 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2535301200335566221169385594257408100) ec53842_526_1_1639 (ec53842_526_1_8132 s) ec53842_526_1_607 (ec53842_526_1_7441 s) :=
  fun (s : Nat) ↦ ec53842_526_1_8159 s ec53842_526_1_607 (ec53842_526_1_6634 s) (ec53842_526_1_7441 s) (ec53842_526_1_9184 s)

private theorem ec53842_526_1_9207 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4816360465344682632290504616884) ec53842_526_1_1657 (ec53842_526_1_8063 s)) ec53842_526_1_1638 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_1657 ec53842_526_1_460) :=
  fun (s : Nat) ↦ ec53842_526_1_8110 s ec53842_526_1_460 ec53842_526_1_1638 (ec53842_526_1_7125 s) (ec53842_526_1_9188 s)

private theorem ec53842_526_1_9208 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4816360465344682632290504616884) ec53842_526_1_1657 (ec53842_526_1_8063 s) ec53842_526_1_460 (ec53842_526_1_7125 s) :=
  fun (s : Nat) ↦ ec53842_526_1_8109 s ec53842_526_1_460 ec53842_526_1_1638 (ec53842_526_1_7125 s) (ec53842_526_1_9188 s)

private theorem ec53842_526_1_9209 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4792181948952390048795070376884) ec53842_526_1_1658 (ec53842_526_1_8060 s)) ec53842_526_1_1638 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_1658 ec53842_526_1_453) :=
  fun (s : Nat) ↦ ec53842_526_1_8107 s ec53842_526_1_453 ec53842_526_1_1638 (ec53842_526_1_7115 s) (ec53842_526_1_9189 s)

private theorem ec53842_526_1_9210 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4792181948952390048795070376884) ec53842_526_1_1658 (ec53842_526_1_8060 s) ec53842_526_1_453 (ec53842_526_1_7115 s) :=
  fun (s : Nat) ↦ ec53842_526_1_8097 s ec53842_526_1_453 ec53842_526_1_1638 (ec53842_526_1_7115 s) (ec53842_526_1_9189 s)

private theorem ec53842_526_1_9215 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_3758 (ec53842_526_1_8938 s B) ec53842_526_1_3620 (ec53842_526_1_8932 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8940 s B ec53842_526_1_3620 (ec53842_526_1_6790 s) (ec53842_526_1_8932 s B) (ec53842_526_1_8944 s B)

private theorem ec53842_526_1_9222 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 380295180044290304077334745635880980) ec53842_526_1_1697 (ec53842_526_1_8034 s) ec53842_526_1_207 ec53842_526_1_2708 :=
  fun (s : Nat) ↦ ec53842_526_1_8070 s ec53842_526_1_207 ec53842_526_1_1804 ec53842_526_1_2708 (ec53842_526_1_9195 s)

private theorem ec53842_526_1_9228 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 475337283820580319851995025794662800) ec53842_526_1_1766 (ec53842_526_1_8254 s b inst) ec53842_526_1_1127 (ec53842_526_1_7715 s b inst) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8281 s b inst ec53842_526_1_1127 (ec53842_526_1_6952 s) (ec53842_526_1_7715 s b inst) (ec53842_526_1_9185 s b inst)

private theorem ec53842_526_1_9242 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2535301200335566221169385594257408100) ec53842_526_1_1639 (ec53842_526_1_8132 s) ec53842_526_1_414 (ec53842_526_1_7271 s) :=
  fun (s : Nat) ↦ ec53842_526_1_8159 s ec53842_526_1_414 ec53842_526_1_1804 (ec53842_526_1_7271 s) (ec53842_526_1_9204 s)

private theorem ec53842_526_1_9243 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4816360465344682632290504616884) ec53842_526_1_1657 (ec53842_526_1_8063 s) ec53842_526_1_217 ec53842_526_1_1863 :=
  fun (s : Nat) ↦ ec53842_526_1_8109 s ec53842_526_1_217 (ec53842_526_1_6862 s) ec53842_526_1_1863 (ec53842_526_1_9208 s)

private theorem ec53842_526_1_9244 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4792181948952390048795070376884) ec53842_526_1_1658 (ec53842_526_1_8060 s) ec53842_526_1_208 ec53842_526_1_1838 :=
  fun (s : Nat) ↦ ec53842_526_1_8097 s ec53842_526_1_208 (ec53842_526_1_6862 s) ec53842_526_1_1838 (ec53842_526_1_9210 s)

private theorem ec53842_526_1_9245 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 380295180044290304077334745635880980) ec53842_526_1_1697 (ec53842_526_1_8034 s) ec53842_526_1_167 ec53842_526_1_987 :=
  fun (s : Nat) ↦ ec53842_526_1_8070 s ec53842_526_1_167 ec53842_526_1_1638 ec53842_526_1_987 (ec53842_526_1_9222 s)

private theorem ec53842_526_1_9249 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3147138140822320538567311360) ec53842_526_1_1888 (ec53842_526_1_8321 s) ec53842_526_1_1290 (ec53842_526_1_7907 s) :=
  fun (s : Nat) ↦ ec53842_526_1_8365 s ec53842_526_1_1290 (ec53842_526_1_6790 s) (ec53842_526_1_7907 s) (ec53842_526_1_9198 s)

private theorem ec53842_526_1_9257 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @LT.lt Real Real.instLT ec53842_526_1_543 (ec53842_526_1_6726 s) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_6859 s (ec53842_526_1_7384 s (ec53842_526_1_6850 s (ec53842_526_1_6889 s (ec53842_526_1_6782 s (ec53842_526_1_7396 s genericMarker)))) (ec53842_526_1_8795 s (ec53842_526_1_9032 s (ec53842_526_1_7292 s (ec53842_526_1_7254 s (ec53842_526_1_8664 s (ec53842_526_1_7008 s (ec53842_526_1_6910 s (ec53842_526_1_6767 s (ec53842_526_1_7396 s genericMarker)))))) (ec53842_526_1_8590 s)))))

private theorem ec53842_526_1_9263 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4816360465344682632290504616884) ec53842_526_1_1657 (ec53842_526_1_8063 s) ec53842_526_1_162 ec53842_526_1_794 :=
  fun (s : Nat) ↦ ec53842_526_1_8109 s ec53842_526_1_162 ec53842_526_1_513 ec53842_526_1_794 (ec53842_526_1_9243 s)

private theorem ec53842_526_1_9264 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4792181948952390048795070376884) ec53842_526_1_1658 (ec53842_526_1_8060 s) ec53842_526_1_44 ec53842_526_1_795 :=
  fun (s : Nat) ↦ ec53842_526_1_8097 s ec53842_526_1_44 ec53842_526_1_513 ec53842_526_1_795 (ec53842_526_1_9244 s)

private theorem ec53842_526_1_9265 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 380295180044290304077334745635880980) ec53842_526_1_1697 (ec53842_526_1_8034 s)) ec53842_526_1_335 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_1697 (nat_lit 1)) :=
  fun (s : Nat) ↦ ec53842_526_1_8079 s (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 380295180044290304077334745635880980)) (ec53842_526_1_9245 s)

private theorem ec53842_526_1_9270 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2535301200335566221169385594257408100) ec53842_526_1_1639 (ec53842_526_1_8132 s) ec53842_526_1_238 (ec53842_526_1_7128 s) :=
  fun (s : Nat) ↦ ec53842_526_1_8159 s ec53842_526_1_238 ec53842_526_1_1638 (ec53842_526_1_7128 s) (ec53842_526_1_9242 s)

private theorem ec53842_526_1_9271 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 475337283820580319851995025794662800) ec53842_526_1_1766 (ec53842_526_1_8254 s b inst) ec53842_526_1_952 (ec53842_526_1_7610 s b inst) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8281 s b inst ec53842_526_1_952 (ec53842_526_1_6706 b inst) (ec53842_526_1_7610 s b inst) (ec53842_526_1_9228 s b inst)

private theorem ec53842_526_1_9272 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 950737950171172051174067798566509800) ec53842_526_1_3103 (ec53842_526_1_8786 s B b inst) ec53842_526_1_2869 (ec53842_526_1_8740 s B b inst) :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8810 s B b inst ec53842_526_1_2869 (ec53842_526_1_6952 s) (ec53842_526_1_8740 s B b inst) (ec53842_526_1_9152 s B b inst)

private theorem ec53842_526_1_9282 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4816360465344682632290504616884) ec53842_526_1_1657 (ec53842_526_1_8063 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53842_526_1_335) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_1657 (nat_lit 1)) :=
  fun (s : Nat) ↦ ec53842_526_1_8095 s (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4816360465344682632290504616884)) (ec53842_526_1_9263 s)

private theorem ec53842_526_1_9285 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4816360465344682632290504616884) ec53842_526_1_1657 (ec53842_526_1_8063 s)) ec53842_526_1_335 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_1657 (nat_lit 1)) :=
  fun (s : Nat) ↦ ec53842_526_1_8110 s (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4816360465344682632290504616884)) (ec53842_526_1_9263 s)

private theorem ec53842_526_1_9286 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4792181948952390048795070376884) ec53842_526_1_1658 (ec53842_526_1_8060 s)) ec53842_526_1_335 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_1658 (nat_lit 1)) :=
  fun (s : Nat) ↦ ec53842_526_1_8107 s (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4792181948952390048795070376884)) (ec53842_526_1_9264 s)

private theorem ec53842_526_1_9287 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4792181948952390048795070376884) ec53842_526_1_1658 (ec53842_526_1_8060 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53842_526_1_335) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_1658 (nat_lit 1)) :=
  fun (s : Nat) ↦ ec53842_526_1_8111 s (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4792181948952390048795070376884)) (ec53842_526_1_9264 s)

private theorem ec53842_526_1_9293 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2535301200335566221169385594257408100) ec53842_526_1_1639 (ec53842_526_1_8132 s) ec53842_526_1_12 ec53842_526_1_835 :=
  fun (s : Nat) ↦ ec53842_526_1_8159 s ec53842_526_1_12 (ec53842_526_1_6862 s) ec53842_526_1_835 (ec53842_526_1_9270 s)

private theorem ec53842_526_1_9296 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3147138140822320538567311360) ec53842_526_1_1888 (ec53842_526_1_8321 s) ec53842_526_1_1210 (ec53842_526_1_7759 s) :=
  fun (s : Nat) ↦ ec53842_526_1_8365 s ec53842_526_1_1210 (ec53842_526_1_6634 s) (ec53842_526_1_7759 s) (ec53842_526_1_9249 s)

private theorem ec53842_526_1_9300 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 475337283820580319851995025794662800) ec53842_526_1_1766 (ec53842_526_1_8254 s b inst) ec53842_526_1_672 (ec53842_526_1_6974 s) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8281 s b inst ec53842_526_1_672 (ec53842_526_1_7188 s b inst) (ec53842_526_1_6974 s) (ec53842_526_1_9271 s b inst)

private theorem ec53842_526_1_9311 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2535301200335566221169385594257408100) ec53842_526_1_1639 (ec53842_526_1_8132 s)) ec53842_526_1_335 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_1639 (nat_lit 1)) :=
  fun (s : Nat) ↦ ec53842_526_1_8160 s (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2535301200335566221169385594257408100)) (ec53842_526_1_9293 s)

private theorem ec53842_526_1_9326 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 475337283820580319851995025794662800) ec53842_526_1_1766 (ec53842_526_1_8254 s b inst) ec53842_526_1_409 ec53842_526_1_4079 :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8281 s b inst ec53842_526_1_409 (ec53842_526_1_6634 s) ec53842_526_1_4079 (ec53842_526_1_9300 s b inst)

private theorem ec53842_526_1_9328 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3147138140822320538567311360) ec53842_526_1_1888 (ec53842_526_1_8321 s) ec53842_526_1_924 (ec53842_526_1_7703 s) :=
  fun (s : Nat) ↦ ec53842_526_1_8365 s ec53842_526_1_924 ec53842_526_1_1804 (ec53842_526_1_7703 s) (ec53842_526_1_9296 s)

private theorem ec53842_526_1_9341 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @LT.lt Real Real.instLT ec53842_526_1_543 (ec53842_526_1_6726 s) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_6859 s (ec53842_526_1_7384 s (ec53842_526_1_6850 s (ec53842_526_1_3319 (ec53842_526_1_6726 s) ec53842_526_1_6372 (ec53842_526_1_3329 (nat_lit 1) (ec53842_526_1_6726 s) (ec53842_526_1_7519 s genericMarker)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 419433040) ec53842_526_1_668 (ec53842_526_1_7122 s) (Nat.add ec53842_526_1_3586 ec53842_526_1_3466) ec53842_526_1_2433 (ec53842_526_1_6814 s) (Nat.add ec53842_526_1_1099 ec53842_526_1_1442) (ec53842_526_1_768 ec53842_526_1_480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec53842_526_1_7237 s) ec53842_526_1_513 ec53842_526_1_1774 ec53842_526_1_1099 ec53842_526_1_1442 (ec53842_526_1_7233 s ec53842_526_1_48 ec53842_526_1_513 ec53842_526_1_930 (ec53842_526_1_7996 s)) (ec53842_526_1_7275 s ec53842_526_1_1638 ec53842_526_1_1251 (nat_lit 64) (ec53842_526_1_7233 s ec53842_526_1_294 ec53842_526_1_1638 ec53842_526_1_1844 (ec53842_526_1_7782 s)))) (ec53842_526_1_7253 s ec53842_526_1_480 (ec53842_526_1_6814 s) ec53842_526_1_3522 (ec53842_526_1_7260 s)) (nat_lit 9) (@Eq.refl Bool Bool.true) (ec53842_526_1_7280 s ec53842_526_1_3586 ec53842_526_1_3466 Bool.true Bool.true (ec53842_526_1_7280 s ec53842_526_1_1519 ec53842_526_1_2566 Bool.false Bool.true (ec53842_526_1_7267 s ec53842_526_1_1326 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53842_526_1_7237 s) ec53842_526_1_513 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_1092 (nat_lit 0) (ec53842_526_1_7253 s ec53842_526_1_48 ec53842_526_1_513 ec53842_526_1_930 (ec53842_526_1_7996 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec53842_526_1_7237 s)) ec53842_526_1_1048)) (ec53842_526_1_7267 s ec53842_526_1_2418 Bool.true (nat_lit 63) (ec53842_526_1_7302 s ec53842_526_1_1786 ec53842_526_1_505 ec53842_526_1_1433 ec53842_526_1_1069 (ec53842_526_1_7272 s ec53842_526_1_1638 ec53842_526_1_1305 (nat_lit 10) (ec53842_526_1_7253 s ec53842_526_1_294 ec53842_526_1_1638 ec53842_526_1_1844 (ec53842_526_1_7782 s))) (ec53842_526_1_7275 s ec53842_526_1_335 ec53842_526_1_846 (nat_lit 7) (ec53842_526_1_8406 s)) ec53842_526_1_6331))) (ec53842_526_1_7280 s ec53842_526_1_2558 ec53842_526_1_1370 Bool.true Bool.true (ec53842_526_1_7267 s ec53842_526_1_2378 Bool.true (nat_lit 9) (ec53842_526_1_7302 s ec53842_526_1_528 (ec53842_526_1_6814 s) ec53842_526_1_1054 ec53842_526_1_1478 (ec53842_526_1_7272 s ec53842_526_1_335 ec53842_526_1_973 (nat_lit 10485760) (ec53842_526_1_7253 s (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 419433040)) (ec53842_526_1_8198 s))) (ec53842_526_1_7233 s ec53842_526_1_480 (ec53842_526_1_6814 s) ec53842_526_1_3522 (ec53842_526_1_7260 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS ec53842_526_1_528 ec53842_526_1_3225 (ec53842_526_1_6814 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 46137348) ec53842_526_1_474 ec53842_526_1_4353 (Nat.add ec53842_526_1_2132 ec53842_526_1_2047) ec53842_526_1_528 ec53842_526_1_3225 (Nat.mul (nat_lit 10485760) ec53842_526_1_576) (ec53842_526_1_511 ec53842_526_1_54) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec53842_526_1_4609 ec53842_526_1_335 ec53842_526_1_576 (nat_lit 10485760) (ec53842_526_1_4632 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 46137348)) ec53842_526_1_6144)) (ec53842_526_1_4628 ec53842_526_1_54 ec53842_526_1_3225 ec53842_526_1_964 ec53842_526_1_5903) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec53842_526_1_4609 ec53842_526_1_2132 ec53842_526_1_2047 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec53842_526_1_4609 ec53842_526_1_1975 Bool.false (nat_lit 1048575) (ec53842_526_1_4634 ec53842_526_1_524 ec53842_526_1_540 ec53842_526_1_889 ec53842_526_1_1117 (ec53842_526_1_4639 ec53842_526_1_335 ec53842_526_1_665 (nat_lit 10) (ec53842_526_1_4628 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 46137348)) ec53842_526_1_6144)) (ec53842_526_1_4632 ec53842_526_1_192 ec53842_526_1_540 ec53842_526_1_3918 ec53842_526_1_4595) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec53842_526_1_540 ec53842_526_1_524 ec53842_526_1_1834))) (ec53842_526_1_4634 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec53842_526_1_540) ec53842_526_1_3225 ec53842_526_1_1282 ec53842_526_1_1010 (ec53842_526_1_4639 ec53842_526_1_540 ec53842_526_1_1223 (nat_lit 1048576) (ec53842_526_1_4628 ec53842_526_1_192 ec53842_526_1_540 ec53842_526_1_3918 ec53842_526_1_4595)) (ec53842_526_1_4632 ec53842_526_1_54 ec53842_526_1_3225 ec53842_526_1_964 ec53842_526_1_5903) (ec53842_526_1_3285 ec53842_526_1_540 (ec53842_526_1_3267 ec53842_526_1_767 ec53842_526_1_1989 ec53842_526_1_5336)).1))) (ec53842_526_1_3329 (nat_lit 0) (ec53842_526_1_6814 s) (ec53842_526_1_3294 (nat_lit 0) (ec53842_526_1_6726 s) (ec53842_526_1_7519 s genericMarker)))))) (ec53842_526_1_7267 s ec53842_526_1_1161 Bool.true (nat_lit 104857151) (ec53842_526_1_7302 s OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 (nat_lit 0) ec53842_526_1_846 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53842_526_1_7237 s)) (ec53842_526_1_8406 s) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))))))

private theorem ec53842_526_1_9343 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 475337283820580319851995025794662800) ec53842_526_1_1766 (ec53842_526_1_8254 s b inst) ec53842_526_1_196 ec53842_526_1_2756 :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8281 s b inst ec53842_526_1_196 ec53842_526_1_1804 ec53842_526_1_2756 (ec53842_526_1_9326 s b inst)

private theorem ec53842_526_1_9352 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3147138140822320538567311360) ec53842_526_1_1888 (ec53842_526_1_8321 s) ec53842_526_1_650 (ec53842_526_1_7657 s) :=
  fun (s : Nat) ↦ ec53842_526_1_8365 s ec53842_526_1_650 (ec53842_526_1_140 s) (ec53842_526_1_7657 s) (ec53842_526_1_9328 s)

private theorem ec53842_526_1_9359 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_3758 (ec53842_526_1_8938 s B) ec53842_526_1_3588 (ec53842_526_1_8920 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8940 s B ec53842_526_1_3588 (ec53842_526_1_6634 s) (ec53842_526_1_8920 s B) (ec53842_526_1_9215 s B)

private theorem ec53842_526_1_9362 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 950737950171172051174067798566509800) ec53842_526_1_3103 (ec53842_526_1_8786 s B b inst)) (ec53842_526_1_6772 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_3103 ec53842_526_1_2786) :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8808 s B b inst ec53842_526_1_2786 (ec53842_526_1_6772 s) (ec53842_526_1_8705 s B b inst) (ec53842_526_1_9272 s B b inst)

private theorem ec53842_526_1_9363 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 950737950171172051174067798566509800) ec53842_526_1_3103 (ec53842_526_1_8786 s B b inst) ec53842_526_1_2786 (ec53842_526_1_8705 s B b inst) :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8810 s B b inst ec53842_526_1_2786 (ec53842_526_1_6772 s) (ec53842_526_1_8705 s B b inst) (ec53842_526_1_9272 s B b inst)

private theorem ec53842_526_1_9364 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 475337283820580319851995025794662800) ec53842_526_1_1766 (ec53842_526_1_8254 s b inst) ec53842_526_1_68 ec53842_526_1_831 :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8281 s b inst ec53842_526_1_68 ec53842_526_1_1638 ec53842_526_1_831 (ec53842_526_1_9343 s b inst)

private theorem ec53842_526_1_9365 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 475337283820580319851995025794662800) ec53842_526_1_1766 (ec53842_526_1_8254 s b inst)) ec53842_526_1_1638 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_1766 ec53842_526_1_68) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8277 s b inst ec53842_526_1_68 ec53842_526_1_1638 ec53842_526_1_831 (ec53842_526_1_9343 s b inst)

private theorem ec53842_526_1_9385 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3147138140822320538567311360) ec53842_526_1_1888 (ec53842_526_1_8321 s) ec53842_526_1_441 (ec53842_526_1_7602 s) :=
  fun (s : Nat) ↦ ec53842_526_1_8365 s ec53842_526_1_441 ec53842_526_1_1576 (ec53842_526_1_7602 s) (ec53842_526_1_9352 s)

private theorem ec53842_526_1_9387 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 475337283820580319851995025794662800) ec53842_526_1_1766 (ec53842_526_1_8254 s b inst)) ec53842_526_1_335 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_1766 (nat_lit 1)) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8277 s b inst (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 475337283820580319851995025794662800)) (ec53842_526_1_9364 s b inst)

private theorem ec53842_526_1_9403 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8267 s b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec53842_526_1_335) (Nat.mul (nat_lit 1048576) ec53842_526_1_1894) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8323 s b inst (nat_lit 1048576) (ec53842_526_1_9387 s b inst)

private theorem ec53842_526_1_9408 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3147138140822320538567311360) ec53842_526_1_1888 (ec53842_526_1_8321 s) ec53842_526_1_261 (ec53842_526_1_7502 s) :=
  fun (s : Nat) ↦ ec53842_526_1_8365 s ec53842_526_1_261 ec53842_526_1_335 (ec53842_526_1_7502 s) (ec53842_526_1_9385 s)

private theorem ec53842_526_1_9409 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3147138140822320538567311360) ec53842_526_1_1888 (ec53842_526_1_8321 s)) ec53842_526_1_335 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_1888 ec53842_526_1_261) :=
  fun (s : Nat) ↦ ec53842_526_1_8363 s ec53842_526_1_261 ec53842_526_1_335 (ec53842_526_1_7502 s) (ec53842_526_1_9385 s)

private theorem ec53842_526_1_9420 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8367 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec53842_526_1_335) (Nat.mul (nat_lit 1048576) ec53842_526_1_2330) :=
  fun (s : Nat) ↦ ec53842_526_1_8373 s ec53842_526_1_335 ec53842_526_1_2330 (nat_lit 1048576) (ec53842_526_1_9409 s)

private theorem ec53842_526_1_9425 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3147138140822320538567311360) ec53842_526_1_1888 (ec53842_526_1_8321 s) ec53842_526_1_46 (ec53842_526_1_7202 s) :=
  fun (s : Nat) ↦ ec53842_526_1_8365 s ec53842_526_1_46 (ec53842_526_1_6611 s) (ec53842_526_1_7202 s) (ec53842_526_1_9408 s)

private theorem ec53842_526_1_9430 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 950737950171172051174067798566509800) ec53842_526_1_3103 (ec53842_526_1_8786 s B b inst) ec53842_526_1_2625 (ec53842_526_1_8682 s B b inst) :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8810 s B b inst ec53842_526_1_2625 (ec53842_526_1_6537 s) (ec53842_526_1_8682 s B b inst) (ec53842_526_1_9363 s B b inst)

private theorem ec53842_526_1_9431 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 950737950171172051174067798566509800) ec53842_526_1_3103 (ec53842_526_1_8786 s B b inst)) (ec53842_526_1_6537 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_3103 ec53842_526_1_2625) :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8808 s B b inst ec53842_526_1_2625 (ec53842_526_1_6537 s) (ec53842_526_1_8682 s B b inst) (ec53842_526_1_9363 s B b inst)

private theorem ec53842_526_1_9451 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_3758 (ec53842_526_1_8938 s B) ec53842_526_1_3483 (ec53842_526_1_8918 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8940 s B ec53842_526_1_3483 ec53842_526_1_1804 (ec53842_526_1_8918 s B) (ec53842_526_1_9359 s B)

private theorem ec53842_526_1_9480 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 950737950171172051174067798566509800) ec53842_526_1_3103 (ec53842_526_1_8786 s B b inst) ec53842_526_1_2507 (ec53842_526_1_8655 s B b inst) :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8810 s B b inst ec53842_526_1_2507 (ec53842_526_1_7209 s b inst) (ec53842_526_1_8655 s B b inst) (ec53842_526_1_9430 s B b inst)

private theorem ec53842_526_1_9510 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_3758 (ec53842_526_1_8938 s B) ec53842_526_1_3426 (ec53842_526_1_8912 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8940 s B ec53842_526_1_3426 (ec53842_526_1_6862 s) (ec53842_526_1_8912 s B) (ec53842_526_1_9451 s B)

private theorem ec53842_526_1_9512 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 950737950171172051174067798566509800) ec53842_526_1_3103 (ec53842_526_1_8786 s B b inst) ec53842_526_1_2336 (ec53842_526_1_8616 s B b inst) :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8810 s B b inst ec53842_526_1_2336 (ec53842_526_1_7165 s b inst) (ec53842_526_1_8616 s B b inst) (ec53842_526_1_9480 s B b inst)

private theorem ec53842_526_1_9531 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 950737950171172051174067798566509800) ec53842_526_1_3103 (ec53842_526_1_8786 s B b inst) ec53842_526_1_2203 (ec53842_526_1_8587 s B b inst) :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8810 s B b inst ec53842_526_1_2203 (ec53842_526_1_6445 B) (ec53842_526_1_8587 s B b inst) (ec53842_526_1_9512 s B b inst)

private theorem ec53842_526_1_9536 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_3758 (ec53842_526_1_8938 s B) ec53842_526_1_3310 (ec53842_526_1_8902 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8940 s B ec53842_526_1_3310 (ec53842_526_1_6721 s) (ec53842_526_1_8902 s B) (ec53842_526_1_9510 s B)

private theorem ec53842_526_1_9537 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_3758 (ec53842_526_1_8938 s B)) (ec53842_526_1_6721 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_3758 ec53842_526_1_3310) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8943 s B ec53842_526_1_3310 (ec53842_526_1_6721 s) (ec53842_526_1_8902 s B) (ec53842_526_1_9510 s B)

private theorem ec53842_526_1_9546 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 950737950171172051174067798566509800) ec53842_526_1_3103 (ec53842_526_1_8786 s B b inst) ec53842_526_1_2042 (ec53842_526_1_8551 s B b inst) :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8810 s B b inst ec53842_526_1_2042 (ec53842_526_1_6760 s) (ec53842_526_1_8551 s B b inst) (ec53842_526_1_9531 s B b inst)

private theorem ec53842_526_1_9552 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8941 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1024) (ec53842_526_1_6721 s)) (Nat.mul (nat_lit 1024) ec53842_526_1_4926) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8952 s B (ec53842_526_1_6721 s) ec53842_526_1_4926 (nat_lit 1024) (ec53842_526_1_9537 s B)

private theorem ec53842_526_1_9558 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 950737950171172051174067798566509800) ec53842_526_1_3103 (ec53842_526_1_8786 s B b inst) ec53842_526_1_1940 (ec53842_526_1_8416 s b inst) :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8810 s B b inst ec53842_526_1_1940 (ec53842_526_1_6946 s B) (ec53842_526_1_8416 s b inst) (ec53842_526_1_9546 s B b inst)

private theorem ec53842_526_1_9559 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_3758 (ec53842_526_1_8938 s B) ec53842_526_1_3198 (ec53842_526_1_8875 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8940 s B ec53842_526_1_3198 (ec53842_526_1_6728 s) (ec53842_526_1_8875 s B) (ec53842_526_1_9536 s B)

private theorem ec53842_526_1_9575 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 950737950171172051174067798566509800) ec53842_526_1_3103 (ec53842_526_1_8786 s B b inst) ec53842_526_1_1734 (ec53842_526_1_8293 s b inst) :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8810 s B b inst ec53842_526_1_1734 (ec53842_526_1_6726 s) (ec53842_526_1_8293 s b inst) (ec53842_526_1_9558 s B b inst)

private theorem ec53842_526_1_9585 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_3758 (ec53842_526_1_8938 s B) ec53842_526_1_3130 (ec53842_526_1_8861 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8940 s B ec53842_526_1_3130 (ec53842_526_1_6537 s) (ec53842_526_1_8861 s B) (ec53842_526_1_9559 s B)

private theorem ec53842_526_1_9588 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 950737950171172051174067798566509800) ec53842_526_1_3103 (ec53842_526_1_8786 s B b inst) ec53842_526_1_1664 (ec53842_526_1_8225 s b inst) :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8810 s B b inst ec53842_526_1_1664 (ec53842_526_1_6523 s) (ec53842_526_1_8225 s b inst) (ec53842_526_1_9575 s B b inst)

private theorem ec53842_526_1_9599 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 950737950171172051174067798566509800) ec53842_526_1_3103 (ec53842_526_1_8786 s B b inst) ec53842_526_1_1552 (ec53842_526_1_8144 s b inst) :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8810 s B b inst ec53842_526_1_1552 (ec53842_526_1_6790 s) (ec53842_526_1_8144 s b inst) (ec53842_526_1_9588 s B b inst)

private theorem ec53842_526_1_9604 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_3758 (ec53842_526_1_8938 s B) ec53842_526_1_2939 (ec53842_526_1_8806 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8940 s B ec53842_526_1_2939 (ec53842_526_1_6760 s) (ec53842_526_1_8806 s B) (ec53842_526_1_9585 s B)

private theorem ec53842_526_1_9612 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 950737950171172051174067798566509800) ec53842_526_1_3103 (ec53842_526_1_8786 s B b inst) ec53842_526_1_1399 (ec53842_526_1_7978 s b inst) :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8810 s B b inst ec53842_526_1_1399 (ec53842_526_1_6940 s) (ec53842_526_1_7978 s b inst) (ec53842_526_1_9599 s B b inst)

private theorem ec53842_526_1_9623 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 950737950171172051174067798566509800) ec53842_526_1_3103 (ec53842_526_1_8786 s B b inst) ec53842_526_1_1292 (ec53842_526_1_7819 s) :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8810 s B b inst ec53842_526_1_1292 (ec53842_526_1_7124 s b inst) (ec53842_526_1_7819 s) (ec53842_526_1_9612 s B b inst)

private theorem ec53842_526_1_9625 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_3758 (ec53842_526_1_8938 s B) ec53842_526_1_2889 (ec53842_526_1_8772 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8940 s B ec53842_526_1_2889 (ec53842_526_1_6772 s) (ec53842_526_1_8772 s B) (ec53842_526_1_9604 s B)

private theorem ec53842_526_1_9635 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 950737950171172051174067798566509800) ec53842_526_1_3103 (ec53842_526_1_8786 s B b inst) ec53842_526_1_1154 (ec53842_526_1_7681 s) :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8810 s B b inst ec53842_526_1_1154 (ec53842_526_1_6634 s) (ec53842_526_1_7681 s) (ec53842_526_1_9623 s B b inst)

private theorem ec53842_526_1_9644 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 950737950171172051174067798566509800) ec53842_526_1_3103 (ec53842_526_1_8786 s B b inst) ec53842_526_1_957 (ec53842_526_1_7630 s) :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8810 s B b inst ec53842_526_1_957 ec53842_526_1_1804 (ec53842_526_1_7630 s) (ec53842_526_1_9635 s B b inst)

private theorem ec53842_526_1_9646 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_3758 (ec53842_526_1_8938 s B) ec53842_526_1_2712 (ec53842_526_1_8747 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8940 s B ec53842_526_1_2712 (ec53842_526_1_6496 s) (ec53842_526_1_8747 s B) (ec53842_526_1_9625 s B)

private theorem ec53842_526_1_9654 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 950737950171172051174067798566509800) ec53842_526_1_3103 (ec53842_526_1_8786 s B b inst) ec53842_526_1_695 (ec53842_526_1_7570 s) :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8810 s B b inst ec53842_526_1_695 ec53842_526_1_1638 (ec53842_526_1_7570 s) (ec53842_526_1_9644 s B b inst)

private theorem ec53842_526_1_9663 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 950737950171172051174067798566509800) ec53842_526_1_3103 (ec53842_526_1_8786 s B b inst) ec53842_526_1_494 (ec53842_526_1_7211 s) :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8810 s B b inst ec53842_526_1_494 (ec53842_526_1_6862 s) (ec53842_526_1_7211 s) (ec53842_526_1_9654 s B b inst)

private theorem ec53842_526_1_9666 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_3758 (ec53842_526_1_8938 s B) ec53842_526_1_2655 (ec53842_526_1_8739 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8940 s B ec53842_526_1_2655 (ec53842_526_1_6502 s) (ec53842_526_1_8739 s B) (ec53842_526_1_9646 s B)

private theorem ec53842_526_1_9667 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_3758 (ec53842_526_1_8938 s B)) (ec53842_526_1_6502 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_3758 ec53842_526_1_2655) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8943 s B ec53842_526_1_2655 (ec53842_526_1_6502 s) (ec53842_526_1_8739 s B) (ec53842_526_1_9646 s B)

private theorem ec53842_526_1_9672 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 950737950171172051174067798566509800) ec53842_526_1_3103 (ec53842_526_1_8786 s B b inst) ec53842_526_1_288 (ec53842_526_1_7012 s) :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8810 s B b inst ec53842_526_1_288 ec53842_526_1_513 (ec53842_526_1_7012 s) (ec53842_526_1_9663 s B b inst)

private theorem ec53842_526_1_9673 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 950737950171172051174067798566509800) ec53842_526_1_3103 (ec53842_526_1_8786 s B b inst)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53842_526_1_513) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_3103 ec53842_526_1_288) :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8812 s B b inst ec53842_526_1_288 ec53842_526_1_513 (ec53842_526_1_7012 s) (ec53842_526_1_9663 s B b inst)

private theorem ec53842_526_1_9680 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 950737950171172051174067798566509800) ec53842_526_1_3103 (ec53842_526_1_8786 s B b inst) ec53842_526_1_90 ec53842_526_1_901 :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8810 s B b inst ec53842_526_1_90 (ec53842_526_1_6721 s) ec53842_526_1_901 (ec53842_526_1_9672 s B b inst)

private theorem ec53842_526_1_9683 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_3758 (ec53842_526_1_8938 s B) ec53842_526_1_2506 (ec53842_526_1_8702 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8940 s B ec53842_526_1_2506 (ec53842_526_1_6946 s B) (ec53842_526_1_8702 s B) (ec53842_526_1_9666 s B)

private theorem ec53842_526_1_9688 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 950737950171172051174067798566509800) ec53842_526_1_3103 (ec53842_526_1_8786 s B b inst)) ec53842_526_1_335 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_3103 (nat_lit 1)) :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8808 s B b inst (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 950737950171172051174067798566509800)) (ec53842_526_1_9680 s B b inst)

private theorem ec53842_526_1_9696 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8809 s B b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec53842_526_1_335) (Nat.mul (nat_lit 1048576) ec53842_526_1_3193) :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8838 s B b inst (nat_lit 1048576) (ec53842_526_1_9688 s B b inst)

private theorem ec53842_526_1_9698 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_3758 (ec53842_526_1_8938 s B) ec53842_526_1_2325 (ec53842_526_1_8672 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8940 s B ec53842_526_1_2325 (ec53842_526_1_6929 s) (ec53842_526_1_8672 s B) (ec53842_526_1_9683 s B)

private theorem ec53842_526_1_9707 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_3758 (ec53842_526_1_8938 s B) ec53842_526_1_2224 (ec53842_526_1_8660 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8940 s B ec53842_526_1_2224 (ec53842_526_1_6498 s) (ec53842_526_1_8660 s B) (ec53842_526_1_9698 s B)

private theorem ec53842_526_1_9714 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_3758 (ec53842_526_1_8938 s B) ec53842_526_1_2007 (ec53842_526_1_8629 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8940 s B ec53842_526_1_2007 (ec53842_526_1_6775 s) (ec53842_526_1_8629 s B) (ec53842_526_1_9707 s B)

private theorem ec53842_526_1_9718 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_3758 (ec53842_526_1_8938 s B) ec53842_526_1_1893 (ec53842_526_1_8618 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8940 s B ec53842_526_1_1893 (ec53842_526_1_6445 B) (ec53842_526_1_8618 s B) (ec53842_526_1_9714 s B)

private theorem ec53842_526_1_9721 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_3758 (ec53842_526_1_8938 s B) ec53842_526_1_1755 (ec53842_526_1_8584 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8940 s B ec53842_526_1_1755 (ec53842_526_1_6779 s) (ec53842_526_1_8584 s B) (ec53842_526_1_9718 s B)

private theorem ec53842_526_1_9725 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_3758 (ec53842_526_1_8938 s B) ec53842_526_1_1636 (ec53842_526_1_8403 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8940 s B ec53842_526_1_1636 (ec53842_526_1_7352 s B) (ec53842_526_1_8403 s B) (ec53842_526_1_9721 s B)

private theorem ec53842_526_1_9728 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_3758 (ec53842_526_1_8938 s B) ec53842_526_1_1531 (ec53842_526_1_8258 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8940 s B ec53842_526_1_1531 (ec53842_526_1_6754 s) (ec53842_526_1_8258 s B) (ec53842_526_1_9725 s B)

private theorem ec53842_526_1_9732 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_3758 (ec53842_526_1_8938 s B) ec53842_526_1_1422 (ec53842_526_1_8012 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8940 s B ec53842_526_1_1422 (ec53842_526_1_7539 s B) (ec53842_526_1_8012 s B) (ec53842_526_1_9728 s B)

private theorem ec53842_526_1_9736 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_3758 (ec53842_526_1_8938 s B) ec53842_526_1_1255 (ec53842_526_1_7913 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8940 s B ec53842_526_1_1255 (ec53842_526_1_6837 s) (ec53842_526_1_7913 s B) (ec53842_526_1_9732 s B)

private theorem ec53842_526_1_9739 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_3758 (ec53842_526_1_8938 s B) ec53842_526_1_1214 (ec53842_526_1_7712 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8940 s B ec53842_526_1_1214 (ec53842_526_1_6930 s B) (ec53842_526_1_7712 s B) (ec53842_526_1_9736 s B)

private theorem ec53842_526_1_9744 :
    ∀ (s : Nat) (B : Real) (s_1 : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_3758 (ec53842_526_1_8938 s B)) (Nat.add ec53842_526_1_6376 ec53842_526_1_6384) s_1 → @LE.le Real Real.instLE (ec53842_526_1_6502 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec53842_526_1_6537 s)) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_3758 (ec53842_526_1_8938 s B) (Nat.add ec53842_526_1_6376 ec53842_526_1_6384) (ec53842_526_1_6502 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec53842_526_1_6537 s)) ec53842_526_1_4767 (Nat.mul (nat_lit 4) ec53842_526_1_4866) (ec53842_526_1_9667 s B) (ec53842_526_1_8954 s B (ec53842_526_1_6537 s) ec53842_526_1_4866 (nat_lit 4) (ec53842_526_1_8942 s B ec53842_526_1_3130 (ec53842_526_1_6537 s) (ec53842_526_1_8861 s B) (ec53842_526_1_9559 s B))) (nat_lit 24) (@Eq.refl Bool Bool.true)

private theorem ec53842_526_1_9745 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_3758 (ec53842_526_1_8938 s B)) (Nat.add ec53842_526_1_6376 ec53842_526_1_6384) Bool.true → @LE.le Real Real.instLE (ec53842_526_1_6502 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec53842_526_1_6537 s)) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_9744 s B Bool.true

private theorem ec53842_526_1_9759 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8941 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53842_526_1_6837 s)) ec53842_526_1_4257 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8941 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6930 s B) (ec53842_526_1_6837 s))) (Nat.add ec53842_526_1_4225 ec53842_526_1_4257) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8951 s B (ec53842_526_1_6930 s B) (ec53842_526_1_6837 s) ec53842_526_1_4225 ec53842_526_1_4257 (ec53842_526_1_8942 s B ec53842_526_1_1214 (ec53842_526_1_6930 s B) (ec53842_526_1_7712 s B) (ec53842_526_1_9736 s B))

private theorem ec53842_526_1_9761 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_3758 (ec53842_526_1_8938 s B) ec53842_526_1_986 (ec53842_526_1_7343 s) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8940 s B ec53842_526_1_986 (ec53842_526_1_7287 s B) (ec53842_526_1_7343 s) (ec53842_526_1_9739 s B)

private theorem ec53842_526_1_9762 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_3758 (ec53842_526_1_8938 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53842_526_1_7287 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_3758 ec53842_526_1_986) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8942 s B ec53842_526_1_986 (ec53842_526_1_7287 s B) (ec53842_526_1_7343 s) (ec53842_526_1_9739 s B)

private theorem ec53842_526_1_9763 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_3758 (ec53842_526_1_8938 s B)) (ec53842_526_1_7287 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_3758 ec53842_526_1_986) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8943 s B ec53842_526_1_986 (ec53842_526_1_7287 s B) (ec53842_526_1_7343 s) (ec53842_526_1_9739 s B)

private theorem ec53842_526_1_9770 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) (Nat.add ec53842_526_1_5491 ec53842_526_1_5474) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8814 s B b inst ec53842_526_1_5491 ec53842_526_1_5474 Bool.false Bool.false (ec53842_526_1_8824 s B b inst ec53842_526_1_5473 Bool.false (nat_lit 49) (ec53842_526_1_8822 s B b inst (ec53842_526_1_7165 s b inst) (ec53842_526_1_7209 s b inst) ec53842_526_1_4339 ec53842_526_1_4360 (ec53842_526_1_8812 s B b inst ec53842_526_1_2336 (ec53842_526_1_7165 s b inst) (ec53842_526_1_8616 s B b inst) (ec53842_526_1_9480 s B b inst)) (ec53842_526_1_8808 s B b inst ec53842_526_1_2507 (ec53842_526_1_7209 s b inst) (ec53842_526_1_8655 s B b inst) (ec53842_526_1_9430 s B b inst)) (ec53842_526_1_7177 s b inst))) (ec53842_526_1_8824 s B b inst ec53842_526_1_5437 Bool.false (nat_lit 49) (ec53842_526_1_8819 s B b inst (ec53842_526_1_6537 s) (ec53842_526_1_6760 s) ec53842_526_1_4453 ec53842_526_1_4212 (ec53842_526_1_8812 s B b inst ec53842_526_1_2625 (ec53842_526_1_6537 s) (ec53842_526_1_8682 s B b inst) (ec53842_526_1_9363 s B b inst)) (ec53842_526_1_8808 s B b inst ec53842_526_1_2042 (ec53842_526_1_6760 s) (ec53842_526_1_8551 s B b inst) (ec53842_526_1_9531 s B b inst)) (ec53842_526_1_6623 s)))

private theorem ec53842_526_1_9773 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b), @LT.lt Real Real.instLT ec53842_526_1_543 (ec53842_526_1_6726 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) (Nat.add ec53842_526_1_3347 ec53842_526_1_4066) Bool.true :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8817 s B b inst ec53842_526_1_543 (ec53842_526_1_6726 s) ec53842_526_1_3347 ec53842_526_1_4066 (ec53842_526_1_8823 s B b inst ec53842_526_1_335 ec53842_526_1_3222 (nat_lit 18446744073709551616) (ec53842_526_1_8812 s B b inst (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 950737950171172051174067798566509800)) (ec53842_526_1_9680 s B b inst))) (ec53842_526_1_8808 s B b inst ec53842_526_1_1734 (ec53842_526_1_6726 s) (ec53842_526_1_8293 s b inst) (ec53842_526_1_9558 s B b inst))

private theorem ec53842_526_1_9776 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8809 s B b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec53842_526_1_1804 (ec53842_526_1_6634 s))) (Nat.add ec53842_526_1_3643 ec53842_526_1_3723) :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8815 s B b inst ec53842_526_1_1804 (ec53842_526_1_6634 s) ec53842_526_1_3643 ec53842_526_1_3723 (ec53842_526_1_8812 s B b inst ec53842_526_1_957 ec53842_526_1_1804 (ec53842_526_1_7630 s) (ec53842_526_1_9635 s B b inst)) (ec53842_526_1_8812 s B b inst ec53842_526_1_1154 (ec53842_526_1_6634 s) (ec53842_526_1_7681 s) (ec53842_526_1_9623 s B b inst))

private theorem ec53842_526_1_9788 :
    ∀ (s : Nat) (B : Real), @LT.lt Real Real.instLT (ec53842_526_1_6498 s) (ec53842_526_1_6878 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) (Nat.add ec53842_526_1_4647 ec53842_526_1_4959) Bool.true :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8948 s B (ec53842_526_1_6498 s) (ec53842_526_1_6878 s) ec53842_526_1_4647 ec53842_526_1_4959 (ec53842_526_1_8942 s B ec53842_526_1_2224 (ec53842_526_1_6498 s) (ec53842_526_1_8660 s B) (ec53842_526_1_9698 s B)) (ec53842_526_1_9552 s B)

private theorem ec53842_526_1_9799 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_3758 (ec53842_526_1_8938 s B)) (ec53842_526_1_6726 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_3758 ec53842_526_1_684) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8943 s B ec53842_526_1_684 (ec53842_526_1_6726 s) (ec53842_526_1_6810 s) (ec53842_526_1_9761 s B)

private theorem ec53842_526_1_9800 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_3758 (ec53842_526_1_8938 s B) ec53842_526_1_684 (ec53842_526_1_6810 s) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8940 s B ec53842_526_1_684 (ec53842_526_1_6726 s) (ec53842_526_1_6810 s) (ec53842_526_1_9761 s B)

private theorem ec53842_526_1_9801 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_3758 (ec53842_526_1_8938 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53842_526_1_6726 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_3758 ec53842_526_1_684) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8942 s B ec53842_526_1_684 (ec53842_526_1_6726 s) (ec53842_526_1_6810 s) (ec53842_526_1_9761 s B)

private theorem ec53842_526_1_9808 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8941 s B) (ec53842_526_1_7539 s B) ec53842_526_1_4312 → @LT.lt Real Real.instLT (ec53842_526_1_7287 s B) (ec53842_526_1_7539 s B) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) (Nat.add ec53842_526_1_4146 ec53842_526_1_4312) Bool.true :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8948 s B (ec53842_526_1_7287 s B) (ec53842_526_1_7539 s B) ec53842_526_1_4146 ec53842_526_1_4312 (ec53842_526_1_9762 s B)

private theorem ec53842_526_1_9813 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8809 s B b inst) (ec53842_526_1_6790 s) ec53842_526_1_3958 → @Eq Real (ec53842_526_1_6790 s) (ec53842_526_1_6756 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) (Nat.add ec53842_526_1_5075 ec53842_526_1_3958) Bool.false :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8819 s B b inst (ec53842_526_1_6756 s) (ec53842_526_1_6790 s) ec53842_526_1_5075 ec53842_526_1_3958 (ec53842_526_1_9776 s B b inst)

private theorem ec53842_526_1_9815 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8809 s B b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6523 s) ec53842_526_1_512) (Nat.add ec53842_526_1_4053 ec53842_526_1_3299) :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8825 s B b inst (ec53842_526_1_6523 s) ec53842_526_1_512 ec53842_526_1_4053 ec53842_526_1_3299 (ec53842_526_1_8808 s B b inst ec53842_526_1_1664 (ec53842_526_1_6523 s) (ec53842_526_1_8225 s b inst) (ec53842_526_1_9575 s B b inst)) (ec53842_526_1_9696 s B b inst)

private theorem ec53842_526_1_9817 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8064 s) (Nat.add ec53842_526_1_5341 ec53842_526_1_5980) (Bool.or Bool.false Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_8085 s ec53842_526_1_5341 ec53842_526_1_5980 Bool.false Bool.true (ec53842_526_1_8085 s ec53842_526_1_4237 ec53842_526_1_3996 Bool.false Bool.false (ec53842_526_1_8080 s ec53842_526_1_4173 Bool.false (nat_lit 5242879) (ec53842_526_1_8087 s (ec53842_526_1_6952 s) (ec53842_526_1_6790 s) ec53842_526_1_2461 ec53842_526_1_2609 (ec53842_526_1_8071 s ec53842_526_1_850 (ec53842_526_1_6952 s) (ec53842_526_1_7213 s) (ec53842_526_1_9128 s)) (ec53842_526_1_8079 s ec53842_526_1_1087 (ec53842_526_1_6790 s) (ec53842_526_1_7587 s) (ec53842_526_1_9075 s)) (ec53842_526_1_8956 s))) (ec53842_526_1_8080 s ec53842_526_1_3909 Bool.false (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53842_526_1_8064 s) ec53842_526_1_1905 ec53842_526_1_3225 ec53842_526_1_2219 ec53842_526_1_2323 (ec53842_526_1_8081 s ec53842_526_1_1804 ec53842_526_1_2018 (nat_lit 1048576) (ec53842_526_1_8071 s ec53842_526_1_207 ec53842_526_1_1804 ec53842_526_1_2708 (ec53842_526_1_9195 s))) (ec53842_526_1_8079 s ec53842_526_1_680 ec53842_526_1_3225 (ec53842_526_1_6986 s) (ec53842_526_1_9154 s)) (ec53842_526_1_3285 ec53842_526_1_1804 (ec53842_526_1_3264 ec53842_526_1_767 ec53842_526_1_1989 ec53842_526_1_5336)).1))) (ec53842_526_1_8085 s ec53842_526_1_4981 ec53842_526_1_5571 Bool.true Bool.true (ec53842_526_1_8080 s ec53842_526_1_4917 Bool.true (nat_lit 78643199994) (ec53842_526_1_8084 s (ec53842_526_1_6870 s) (ec53842_526_1_6686 s) ec53842_526_1_2940 ec53842_526_1_3981 (ec53842_526_1_8081 s (ec53842_526_1_6726 s) ec53842_526_1_2879 (nat_lit 65536) (ec53842_526_1_8071 s ec53842_526_1_1469 (ec53842_526_1_6726 s) (ec53842_526_1_7842 s) (ec53842_526_1_8773 s))) (ec53842_526_1_8083 s (ec53842_526_1_6523 s) ec53842_526_1_512 ec53842_526_1_2752 ec53842_526_1_1897 (ec53842_526_1_9074 s) (ec53842_526_1_8108 s (nat_lit 1048576) (ec53842_526_1_9265 s))) (ec53842_526_1_7802 s genericMarker))) (ec53842_526_1_8085 s ec53842_526_1_4805 ec53842_526_1_4117 Bool.false Bool.true (ec53842_526_1_8080 s ec53842_526_1_4778 Bool.false (nat_lit 5242879) (ec53842_526_1_8087 s (ec53842_526_1_6790 s) (ec53842_526_1_6756 s) ec53842_526_1_2617 ec53842_526_1_3768 (ec53842_526_1_8071 s ec53842_526_1_1087 (ec53842_526_1_6790 s) (ec53842_526_1_7587 s) (ec53842_526_1_9075 s)) (ec53842_526_1_8083 s ec53842_526_1_1804 (ec53842_526_1_6634 s) ec53842_526_1_2057 ec53842_526_1_2181 (ec53842_526_1_8079 s ec53842_526_1_207 ec53842_526_1_1804 ec53842_526_1_2708 (ec53842_526_1_9195 s)) (ec53842_526_1_8079 s ec53842_526_1_386 (ec53842_526_1_6634 s) ec53842_526_1_4095 (ec53842_526_1_9178 s))) (ec53842_526_1_7880 s genericMarker))) (ec53842_526_1_8080 s ec53842_526_1_4026 Bool.true (nat_lit 5153960754872319) (ec53842_526_1_8084 s ec53842_526_1_543 (ec53842_526_1_6726 s) ec53842_526_1_1927 ec53842_526_1_2855 (ec53842_526_1_8081 s ec53842_526_1_335 ec53842_526_1_1795 (nat_lit 18446744073709551616) (ec53842_526_1_8071 s (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 380295180044290304077334745635880980)) (ec53842_526_1_9245 s))) (ec53842_526_1_8079 s ec53842_526_1_1469 (ec53842_526_1_6726 s) (ec53842_526_1_7842 s) (ec53842_526_1_8773 s)) (ec53842_526_1_9341 s genericMarker)))))

private theorem ec53842_526_1_9833 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_3758 (ec53842_526_1_8938 s B) ec53842_526_1_463 ec53842_526_1_3514 :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8940 s B ec53842_526_1_463 (ec53842_526_1_6523 s) ec53842_526_1_3514 (ec53842_526_1_9800 s B)

private theorem ec53842_526_1_9834 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_3758 (ec53842_526_1_8938 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53842_526_1_6523 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_3758 ec53842_526_1_463) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8942 s B ec53842_526_1_463 (ec53842_526_1_6523 s) ec53842_526_1_3514 (ec53842_526_1_9800 s B)

private theorem ec53842_526_1_9835 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_3758 (ec53842_526_1_8938 s B)) (ec53842_526_1_6523 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_3758 ec53842_526_1_463) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8943 s B ec53842_526_1_463 (ec53842_526_1_6523 s) ec53842_526_1_3514 (ec53842_526_1_9800 s B)

private theorem ec53842_526_1_9836 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8941 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec53842_526_1_6726 s))) (Nat.mul (nat_lit 65536) ec53842_526_1_4082) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8954 s B (ec53842_526_1_6726 s) ec53842_526_1_4082 (nat_lit 65536) (ec53842_526_1_9801 s B)

private theorem ec53842_526_1_9858 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8106 s) (Nat.add ec53842_526_1_5654 ec53842_526_1_5976) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_8120 s ec53842_526_1_5654 ec53842_526_1_5976 Bool.true Bool.true (ec53842_526_1_8120 s ec53842_526_1_4115 ec53842_526_1_5063 Bool.false Bool.true (ec53842_526_1_8117 s ec53842_526_1_4035 Bool.false (nat_lit 99) (ec53842_526_1_8116 s (ec53842_526_1_6790 s) (ec53842_526_1_6862 s) ec53842_526_1_2727 ec53842_526_1_2080 (ec53842_526_1_8095 s ec53842_526_1_1315 (ec53842_526_1_6790 s) (ec53842_526_1_7745 s) (ec53842_526_1_9031 s)) (ec53842_526_1_8110 s ec53842_526_1_217 (ec53842_526_1_6862 s) ec53842_526_1_1863 (ec53842_526_1_9208 s)) (ec53842_526_1_8679 s))) (ec53842_526_1_8117 s ec53842_526_1_4995 Bool.true (nat_lit 995999) (ec53842_526_1_8126 s (ec53842_526_1_6870 s) (ec53842_526_1_6686 s) ec53842_526_1_3096 ec53842_526_1_4017 (ec53842_526_1_8121 s (ec53842_526_1_6726 s) ec53842_526_1_2961 (nat_lit 65536) (ec53842_526_1_8095 s ec53842_526_1_1580 (ec53842_526_1_6726 s) (ec53842_526_1_7956 s) (ec53842_526_1_8098 s))) (ec53842_526_1_8119 s (ec53842_526_1_6523 s) ec53842_526_1_512 ec53842_526_1_2901 ec53842_526_1_1924 (ec53842_526_1_9029 s) (ec53842_526_1_8133 s ec53842_526_1_335 ec53842_526_1_1739 (nat_lit 1048576) (ec53842_526_1_9285 s))) (ec53842_526_1_7729 s genericMarker)))) (ec53842_526_1_8120 s ec53842_526_1_4984 ec53842_526_1_5554 Bool.false Bool.true (ec53842_526_1_8117 s ec53842_526_1_4919 Bool.false (nat_lit 99) (ec53842_526_1_8116 s (ec53842_526_1_6756 s) (ec53842_526_1_6790 s) ec53842_526_1_4094 ec53842_526_1_2782 (ec53842_526_1_8125 s ec53842_526_1_1804 (ec53842_526_1_6634 s) ec53842_526_1_2387 ec53842_526_1_2654 (ec53842_526_1_8095 s ec53842_526_1_654 ec53842_526_1_1804 (ec53842_526_1_7313 s) (ec53842_526_1_9162 s)) (ec53842_526_1_8095 s ec53842_526_1_1110 (ec53842_526_1_6634 s) (ec53842_526_1_7640 s) (ec53842_526_1_9098 s))) (ec53842_526_1_8110 s ec53842_526_1_1315 (ec53842_526_1_6790 s) (ec53842_526_1_7745 s) (ec53842_526_1_9031 s)) (ec53842_526_1_7847 s genericMarker))) (ec53842_526_1_8120 s ec53842_526_1_4750 ec53842_526_1_4184 Bool.true Bool.true (ec53842_526_1_8117 s ec53842_526_1_4698 Bool.true (nat_lit 99) (ec53842_526_1_8126 s ec53842_526_1_513 ec53842_526_1_3341 ec53842_526_1_1876 ec53842_526_1_3970 (ec53842_526_1_8095 s ec53842_526_1_162 ec53842_526_1_513 ec53842_526_1_794 (ec53842_526_1_9243 s)) (ec53842_526_1_8119 s ec53842_526_1_1804 ec53842_526_1_1796 ec53842_526_1_2337 ec53842_526_1_2421 (ec53842_526_1_8110 s ec53842_526_1_654 ec53842_526_1_1804 (ec53842_526_1_7313 s) (ec53842_526_1_9162 s)) (ec53842_526_1_8155 s (nat_lit 1) (ec53842_526_1_9207 s))) ec53842_526_1_6360)) (ec53842_526_1_8117 s ec53842_526_1_4109 Bool.true (nat_lit 65273855999) (ec53842_526_1_8126 s ec53842_526_1_543 (ec53842_526_1_6726 s) ec53842_526_1_1932 ec53842_526_1_3004 (ec53842_526_1_8156 s (nat_lit 18446744073709551616) (ec53842_526_1_9282 s)) (ec53842_526_1_8110 s ec53842_526_1_1580 (ec53842_526_1_6726 s) (ec53842_526_1_7956 s) (ec53842_526_1_8098 s)) (ec53842_526_1_9257 s genericMarker)))))

private theorem ec53842_526_1_9860 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8809 s B b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec53842_526_1_1804 ec53842_526_1_1796) (Nat.add ec53842_526_1_3654 ec53842_526_1_3608) :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8825 s B b inst ec53842_526_1_1804 ec53842_526_1_1796 ec53842_526_1_3654 ec53842_526_1_3608 (ec53842_526_1_8808 s B b inst ec53842_526_1_957 ec53842_526_1_1804 (ec53842_526_1_7630 s) (ec53842_526_1_9635 s B b inst)) (ec53842_526_1_8826 s B b inst ec53842_526_1_1638 ec53842_526_1_3537 (nat_lit 1) (ec53842_526_1_8808 s B b inst ec53842_526_1_695 ec53842_526_1_1638 (ec53842_526_1_7570 s) (ec53842_526_1_9644 s B b inst)))

private theorem ec53842_526_1_9863 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_3758 (ec53842_526_1_8938 s B) ec53842_526_1_308 ec53842_526_1_1835 :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8940 s B ec53842_526_1_308 ec53842_526_1_1638 ec53842_526_1_1835 (ec53842_526_1_9833 s B)

private theorem ec53842_526_1_9864 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_3758 (ec53842_526_1_8938 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53842_526_1_1638) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_3758 ec53842_526_1_308) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8942 s B ec53842_526_1_308 ec53842_526_1_1638 ec53842_526_1_1835 (ec53842_526_1_9833 s B)

private theorem ec53842_526_1_9865 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_3758 (ec53842_526_1_8938 s B)) ec53842_526_1_1638 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_3758 ec53842_526_1_308) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8943 s B ec53842_526_1_308 ec53842_526_1_1638 ec53842_526_1_1835 (ec53842_526_1_9833 s B)

private theorem ec53842_526_1_9866 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8941 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (ec53842_526_1_6523 s))) (Nat.mul (nat_lit 10000) ec53842_526_1_4034) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8954 s B (ec53842_526_1_6523 s) ec53842_526_1_4034 (nat_lit 10000) (ec53842_526_1_9834 s B)

private theorem ec53842_526_1_9867 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8941 s B) ec53842_526_1_512 ec53842_526_1_3898 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8941 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6523 s) ec53842_526_1_512) (Nat.add ec53842_526_1_4045 ec53842_526_1_3898) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8953 s B (ec53842_526_1_6523 s) ec53842_526_1_512 ec53842_526_1_4045 ec53842_526_1_3898 (ec53842_526_1_9835 s B)

private theorem ec53842_526_1_9871 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8941 s B) (ec53842_526_1_6686 s) ec53842_526_1_5242 → @LT.lt Real Real.instLT (ec53842_526_1_6870 s) (ec53842_526_1_6686 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) (Nat.add ec53842_526_1_4135 ec53842_526_1_5242) Bool.true :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8948 s B (ec53842_526_1_6870 s) (ec53842_526_1_6686 s) ec53842_526_1_4135 ec53842_526_1_5242 (ec53842_526_1_9836 s B)

private theorem ec53842_526_1_9874 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8267 s b inst) (Nat.add ec53842_526_1_4726 ec53842_526_1_5831) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8308 s b inst ec53842_526_1_4726 ec53842_526_1_5831 Bool.true Bool.true (ec53842_526_1_8299 s b inst ec53842_526_1_4652 Bool.true (nat_lit 99) (ec53842_526_1_8315 s b inst (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) ec53842_526_1_1804) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec53842_526_1_1638 ec53842_526_1_512) ec53842_526_1_2394 ec53842_526_1_3624 (ec53842_526_1_8310 s b inst ec53842_526_1_1804 ec53842_526_1_2243 (nat_lit 65536) (ec53842_526_1_8266 s b inst ec53842_526_1_196 ec53842_526_1_1804 ec53842_526_1_2756 (ec53842_526_1_9326 s b inst))) (ec53842_526_1_8305 s b inst ec53842_526_1_1638 ec53842_526_1_512 ec53842_526_1_2112 ec53842_526_1_2119 (ec53842_526_1_9365 s b inst) (ec53842_526_1_9403 s b inst)) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false ec53842_526_1_1638).2.1 ec53842_526_1_6344))) (ec53842_526_1_8308 s b inst ec53842_526_1_5124 ec53842_526_1_4908 Bool.true Bool.false (ec53842_526_1_8299 s b inst ec53842_526_1_5100 Bool.true (nat_lit 98297446399) (ec53842_526_1_8315 s b inst (ec53842_526_1_6870 s) (ec53842_526_1_6686 s) ec53842_526_1_3173 ec53842_526_1_4153 (ec53842_526_1_8310 s b inst (ec53842_526_1_6726 s) ec53842_526_1_3086 (nat_lit 65536) (ec53842_526_1_8266 s b inst ec53842_526_1_1542 (ec53842_526_1_6726 s) (ec53842_526_1_8082 s b inst) (ec53842_526_1_8927 s b inst))) (ec53842_526_1_8305 s b inst (ec53842_526_1_6523 s) ec53842_526_1_512 ec53842_526_1_3029 ec53842_526_1_2119 (ec53842_526_1_9140 s b inst) (ec53842_526_1_9403 s b inst)) (ec53842_526_1_7802 s genericMarker))) (ec53842_526_1_8299 s b inst ec53842_526_1_4861 Bool.false (nat_lit 6553599) (ec53842_526_1_8295 s b inst (ec53842_526_1_6790 s) (ec53842_526_1_6756 s) ec53842_526_1_2871 ec53842_526_1_3933 (ec53842_526_1_8266 s b inst ec53842_526_1_1331 (ec53842_526_1_6790 s) (ec53842_526_1_7905 s b inst) (ec53842_526_1_9141 s b inst)) (ec53842_526_1_8305 s b inst ec53842_526_1_1804 (ec53842_526_1_6634 s) ec53842_526_1_2247 ec53842_526_1_2320 (ec53842_526_1_8277 s b inst ec53842_526_1_196 ec53842_526_1_1804 ec53842_526_1_2756 (ec53842_526_1_9326 s b inst)) (ec53842_526_1_8277 s b inst ec53842_526_1_409 (ec53842_526_1_6634 s) ec53842_526_1_4079 (ec53842_526_1_9300 s b inst))) (ec53842_526_1_7880 s genericMarker))))

private theorem ec53842_526_1_9887 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8161 s) (Nat.add ec53842_526_1_5321 ec53842_526_1_6005) (Bool.or Bool.false Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_8167 s ec53842_526_1_5321 ec53842_526_1_6005 Bool.false Bool.true (ec53842_526_1_8167 s ec53842_526_1_3945 ec53842_526_1_4250 Bool.false Bool.false (ec53842_526_1_8172 s ec53842_526_1_3841 Bool.false (nat_lit 26214399) (ec53842_526_1_8176 s (ec53842_526_1_6862 s) (ec53842_526_1_6790 s) ec53842_526_1_1929 ec53842_526_1_2500 (ec53842_526_1_8158 s ec53842_526_1_12 (ec53842_526_1_6862 s) ec53842_526_1_835 (ec53842_526_1_9270 s)) (ec53842_526_1_8160 s ec53842_526_1_789 (ec53842_526_1_6790 s) (ec53842_526_1_7635 s) (ec53842_526_1_9145 s)) (ec53842_526_1_8679 s))) (ec53842_526_1_8172 s ec53842_526_1_4134 Bool.false (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53842_526_1_8161 s) ec53842_526_1_1905 ec53842_526_1_3673 ec53842_526_1_2348 ec53842_526_1_2772 (ec53842_526_1_8166 s ec53842_526_1_1804 ec53842_526_1_2208 (nat_lit 1048576) (ec53842_526_1_8158 s ec53842_526_1_414 ec53842_526_1_1804 (ec53842_526_1_7271 s) (ec53842_526_1_9204 s))) (ec53842_526_1_8160 s ec53842_526_1_1340 ec53842_526_1_3673 (ec53842_526_1_7915 s) (ec53842_526_1_9040 s)) ec53842_526_1_6110))) (ec53842_526_1_8167 s ec53842_526_1_5051 ec53842_526_1_5589 Bool.true Bool.true (ec53842_526_1_8172 s ec53842_526_1_4999 Bool.true (nat_lit 524287999974) (ec53842_526_1_8175 s (ec53842_526_1_6870 s) (ec53842_526_1_6686 s) ec53842_526_1_3073 ec53842_526_1_4015 (ec53842_526_1_8166 s (ec53842_526_1_6726 s) ec53842_526_1_2945 (nat_lit 65536) (ec53842_526_1_8158 s ec53842_526_1_1549 (ec53842_526_1_6726 s) (ec53842_526_1_8013 s) (ec53842_526_1_8163 s))) (ec53842_526_1_8165 s (ec53842_526_1_6523 s) ec53842_526_1_512 ec53842_526_1_2856 ec53842_526_1_1868 (ec53842_526_1_9041 s) (ec53842_526_1_8183 s (nat_lit 1048576) (ec53842_526_1_9311 s))) (ec53842_526_1_7729 s genericMarker))) (ec53842_526_1_8167 s ec53842_526_1_4828 ec53842_526_1_4190 Bool.false Bool.true (ec53842_526_1_8172 s ec53842_526_1_4800 Bool.false (nat_lit 26214399) (ec53842_526_1_8176 s (ec53842_526_1_6790 s) (ec53842_526_1_6756 s) ec53842_526_1_2454 ec53842_526_1_3927 (ec53842_526_1_8158 s ec53842_526_1_789 (ec53842_526_1_6790 s) (ec53842_526_1_7635 s) (ec53842_526_1_9145 s)) (ec53842_526_1_8165 s ec53842_526_1_1804 (ec53842_526_1_6634 s) ec53842_526_1_2245 ec53842_526_1_2370 (ec53842_526_1_8160 s ec53842_526_1_414 ec53842_526_1_1804 (ec53842_526_1_7271 s) (ec53842_526_1_9204 s)) (ec53842_526_1_8160 s ec53842_526_1_607 (ec53842_526_1_6634 s) (ec53842_526_1_7441 s) (ec53842_526_1_9184 s))) (ec53842_526_1_7847 s genericMarker))) (ec53842_526_1_8172 s ec53842_526_1_4110 Bool.true (nat_lit 34359738366361599) (ec53842_526_1_8175 s ec53842_526_1_543 (ec53842_526_1_6726 s) ec53842_526_1_1917 ec53842_526_1_3003 (ec53842_526_1_8166 s ec53842_526_1_335 ec53842_526_1_1806 (nat_lit 18446744073709551616) (ec53842_526_1_8158 s (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2535301200335566221169385594257408100)) (ec53842_526_1_9293 s))) (ec53842_526_1_8160 s ec53842_526_1_1549 (ec53842_526_1_6726 s) (ec53842_526_1_8013 s) (ec53842_526_1_8163 s)) (ec53842_526_1_9257 s genericMarker)))))

private theorem ec53842_526_1_9890 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8267 s b inst) ec53842_526_1_6033 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8267 s b inst) (Nat.add ec53842_526_1_6057 ec53842_526_1_6033) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8308 s b inst ec53842_526_1_6057 ec53842_526_1_6033 Bool.true Bool.true (ec53842_526_1_9874 s genericMarker b inst)

private theorem ec53842_526_1_9901 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8105 s) (Nat.add ec53842_526_1_5647 ec53842_526_1_5967) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_8140 s ec53842_526_1_5647 ec53842_526_1_5967 Bool.true Bool.true (ec53842_526_1_8140 s ec53842_526_1_4060 ec53842_526_1_5064 Bool.false Bool.true (ec53842_526_1_8115 s ec53842_526_1_3976 Bool.false (nat_lit 99) (ec53842_526_1_8122 s (ec53842_526_1_6790 s) (ec53842_526_1_6862 s) ec53842_526_1_2664 ec53842_526_1_2065 (ec53842_526_1_8111 s ec53842_526_1_1193 (ec53842_526_1_6790 s) (ec53842_526_1_7629 s) (ec53842_526_1_9100 s)) (ec53842_526_1_8107 s ec53842_526_1_208 (ec53842_526_1_6862 s) ec53842_526_1_1838 (ec53842_526_1_9210 s)) (ec53842_526_1_8679 s))) (ec53842_526_1_8115 s ec53842_526_1_5001 Bool.true (nat_lit 990999) (ec53842_526_1_8113 s (ec53842_526_1_6870 s) (ec53842_526_1_6686 s) ec53842_526_1_3112 ec53842_526_1_4033 (ec53842_526_1_8138 s (ec53842_526_1_6726 s) ec53842_526_1_2948 (nat_lit 65536) (ec53842_526_1_8111 s ec53842_526_1_1591 (ec53842_526_1_6726 s) (ec53842_526_1_7957 s) (ec53842_526_1_8104 s))) (ec53842_526_1_8124 s (ec53842_526_1_6523 s) ec53842_526_1_512 ec53842_526_1_2875 ec53842_526_1_1946 (ec53842_526_1_9030 s) (ec53842_526_1_8118 s ec53842_526_1_335 ec53842_526_1_1736 (nat_lit 1048576) (ec53842_526_1_9286 s))) (ec53842_526_1_7729 s genericMarker)))) (ec53842_526_1_8140 s ec53842_526_1_4903 ec53842_526_1_5553 Bool.false Bool.true (ec53842_526_1_8115 s ec53842_526_1_4853 Bool.false (nat_lit 99) (ec53842_526_1_8122 s (ec53842_526_1_6756 s) (ec53842_526_1_6790 s) ec53842_526_1_4052 ec53842_526_1_2666 (ec53842_526_1_8134 s ec53842_526_1_1804 (ec53842_526_1_6634 s) ec53842_526_1_2334 ec53842_526_1_2486 (ec53842_526_1_8111 s ec53842_526_1_666 ec53842_526_1_1804 (ec53842_526_1_7311 s) (ec53842_526_1_9163 s)) (ec53842_526_1_8111 s ec53842_526_1_1019 (ec53842_526_1_6634 s) (ec53842_526_1_7459 s) (ec53842_526_1_9134 s))) (ec53842_526_1_8107 s ec53842_526_1_1193 (ec53842_526_1_6790 s) (ec53842_526_1_7629 s) (ec53842_526_1_9100 s)) (ec53842_526_1_7847 s genericMarker))) (ec53842_526_1_8140 s ec53842_526_1_4753 ec53842_526_1_4191 Bool.true Bool.true (ec53842_526_1_8115 s ec53842_526_1_4688 Bool.true (nat_lit 99) (ec53842_526_1_8113 s ec53842_526_1_513 ec53842_526_1_3341 ec53842_526_1_1920 ec53842_526_1_3971 (ec53842_526_1_8111 s ec53842_526_1_44 ec53842_526_1_513 ec53842_526_1_795 (ec53842_526_1_9244 s)) (ec53842_526_1_8124 s ec53842_526_1_1804 ec53842_526_1_1796 ec53842_526_1_2345 ec53842_526_1_2408 (ec53842_526_1_8107 s ec53842_526_1_666 ec53842_526_1_1804 (ec53842_526_1_7311 s) (ec53842_526_1_9163 s)) (ec53842_526_1_8150 s (nat_lit 1) (ec53842_526_1_9209 s))) ec53842_526_1_6360)) (ec53842_526_1_8115 s ec53842_526_1_4092 Bool.true (nat_lit 64946175999) (ec53842_526_1_8113 s ec53842_526_1_543 (ec53842_526_1_6726 s) ec53842_526_1_1988 ec53842_526_1_2958 (ec53842_526_1_8151 s (nat_lit 18446744073709551616) (ec53842_526_1_9287 s)) (ec53842_526_1_8107 s ec53842_526_1_1591 (ec53842_526_1_6726 s) (ec53842_526_1_7957 s) (ec53842_526_1_8104 s)) (ec53842_526_1_9257 s genericMarker)))))

private theorem ec53842_526_1_9903 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_3758 (ec53842_526_1_8938 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53842_526_1_513) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_3758 ec53842_526_1_106) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8942 s B ec53842_526_1_106 ec53842_526_1_513 ec53842_526_1_940 (ec53842_526_1_9863 s B)

private theorem ec53842_526_1_9904 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_3758 (ec53842_526_1_8938 s B) ec53842_526_1_106 ec53842_526_1_940 :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8940 s B ec53842_526_1_106 ec53842_526_1_513 ec53842_526_1_940 (ec53842_526_1_9863 s B)

private theorem ec53842_526_1_9905 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_3758 (ec53842_526_1_8938 s B)) ec53842_526_1_513 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_3758 ec53842_526_1_106) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8943 s B ec53842_526_1_106 ec53842_526_1_513 ec53842_526_1_940 (ec53842_526_1_9863 s B)

private theorem ec53842_526_1_9906 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8941 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec53842_526_1_1638) (Nat.mul (nat_lit 1) ec53842_526_1_3963) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8952 s B ec53842_526_1_1638 ec53842_526_1_3963 (nat_lit 1) (ec53842_526_1_9865 s B)

private theorem ec53842_526_1_9907 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8941 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec53842_526_1_1638)) (Nat.mul (nat_lit 100) ec53842_526_1_3982) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8954 s B ec53842_526_1_1638 ec53842_526_1_3982 (nat_lit 100) (ec53842_526_1_9864 s B)

private theorem ec53842_526_1_9909 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8941 s B) (ec53842_526_1_6634 s) ec53842_526_1_5045 → @Eq Real (ec53842_526_1_6634 s) (ec53842_526_1_6674 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) (Nat.add ec53842_526_1_4075 ec53842_526_1_5045) Bool.false :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8946 s B (ec53842_526_1_6674 s) (ec53842_526_1_6634 s) ec53842_526_1_4075 ec53842_526_1_5045 (ec53842_526_1_9866 s B)

private theorem ec53842_526_1_9934 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (B : Real) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) (Nat.add ec53842_526_1_3347 ec53842_526_1_4066) Bool.true :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9773 s B b inst (ec53842_526_1_9341 s genericMarker)

private theorem ec53842_526_1_9942 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_3758 (ec53842_526_1_8938 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53842_526_1_335) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_3758 (nat_lit 1)) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8942 s B (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7605903601369376409392542387904908800)) (ec53842_526_1_9904 s B)

private theorem ec53842_526_1_9943 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_3758 (ec53842_526_1_8938 s B)) ec53842_526_1_335 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_3758 (nat_lit 1)) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8943 s B (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7605903601369376409392542387904908800)) (ec53842_526_1_9904 s B)

private theorem ec53842_526_1_9944 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8941 s B) ec53842_526_1_3341 ec53842_526_1_5625 → @LT.lt Real Real.instLT ec53842_526_1_513 ec53842_526_1_3341 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) (Nat.add ec53842_526_1_3892 ec53842_526_1_5625) Bool.true :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8948 s B ec53842_526_1_513 ec53842_526_1_3341 ec53842_526_1_3892 ec53842_526_1_5625 (ec53842_526_1_9903 s B)

private theorem ec53842_526_1_9945 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8941 s B) ec53842_526_1_569 ec53842_526_1_3886 → @LT.lt Real Real.instLT ec53842_526_1_1818 ec53842_526_1_569 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) (Nat.add ec53842_526_1_4040 ec53842_526_1_3886) Bool.true :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8948 s B ec53842_526_1_1818 ec53842_526_1_569 ec53842_526_1_4040 ec53842_526_1_3886 (ec53842_526_1_9907 s B)

private theorem ec53842_526_1_9951 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b), @Eq Real (ec53842_526_1_7209 s b inst) (ec53842_526_1_7510 s b inst) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) (Nat.add ec53842_526_1_4358 ec53842_526_1_5172) Bool.false :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8822 s B b inst (ec53842_526_1_7209 s b inst) (ec53842_526_1_7510 s b inst) ec53842_526_1_4358 ec53842_526_1_5172 (ec53842_526_1_8812 s B b inst ec53842_526_1_2507 (ec53842_526_1_7209 s b inst) (ec53842_526_1_8655 s B b inst) (ec53842_526_1_9430 s B b inst)) (ec53842_526_1_8825 s B b inst (ec53842_526_1_7124 s b inst) (ec53842_526_1_6940 s) ec53842_526_1_3810 ec53842_526_1_3929 (ec53842_526_1_8808 s B b inst ec53842_526_1_1292 (ec53842_526_1_7124 s b inst) (ec53842_526_1_7819 s) (ec53842_526_1_9612 s B b inst)) (ec53842_526_1_8808 s B b inst ec53842_526_1_1399 (ec53842_526_1_6940 s) (ec53842_526_1_7978 s b inst) (ec53842_526_1_9599 s B b inst)))

private theorem ec53842_526_1_9961 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (B : Real) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) (Nat.mul (Nat.succ (nat_lit 12884901887999999)) ec53842_526_1_5085) Bool.true :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8824 s B b inst ec53842_526_1_5085 Bool.true (nat_lit 12884901887999999) (ec53842_526_1_9934 s genericMarker B b inst)

private theorem ec53842_526_1_9981 :
    ∀ (s : Nat) (B : Real), @Eq Real ec53842_526_1_513 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) (Nat.add (nat_lit 0) ec53842_526_1_3926) Bool.false :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8946 s B OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_513 (nat_lit 0) ec53842_526_1_3926 (ec53842_526_1_8950 s B) (ec53842_526_1_9905 s B)

private theorem ec53842_526_1_9982 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8941 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec53842_526_1_335) (Nat.mul (nat_lit 1048576) ec53842_526_1_3846) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8958 s B (nat_lit 1048576) (ec53842_526_1_9943 s B)

private theorem ec53842_526_1_9983 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) (Nat.add (nat_lit 0) ec53842_526_1_3926) Bool.false :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_9981 s B (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)

private theorem ec53842_526_1_9984 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8941 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec53842_526_1_335) (Nat.mul (nat_lit 70) ec53842_526_1_3846) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8958 s B (nat_lit 70) (ec53842_526_1_9943 s B)

private theorem ec53842_526_1_9985 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8941 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec53842_526_1_335)) (Nat.mul (nat_lit 18446744073709551616) ec53842_526_1_3836) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8954 s B ec53842_526_1_335 ec53842_526_1_3836 (nat_lit 18446744073709551616) (ec53842_526_1_9942 s B)

private theorem ec53842_526_1_9987 :
    ∀ (s : Nat) (B : Real), @Eq Real (ec53842_526_1_6929 s) (ec53842_526_1_6943 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) (Nat.add ec53842_526_1_4717 ec53842_526_1_4842) Bool.false :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8955 s B (ec53842_526_1_6929 s) (ec53842_526_1_6943 s) ec53842_526_1_4717 ec53842_526_1_4842 (ec53842_526_1_8942 s B ec53842_526_1_2325 (ec53842_526_1_6929 s) (ec53842_526_1_8672 s B) (ec53842_526_1_9683 s B)) (ec53842_526_1_8952 s B (ec53842_526_1_6772 s) ec53842_526_1_4822 (nat_lit 1000) (ec53842_526_1_8943 s B ec53842_526_1_2889 (ec53842_526_1_6772 s) (ec53842_526_1_8772 s B) (ec53842_526_1_9604 s B)))

private theorem ec53842_526_1_9990 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) (Nat.add ec53842_526_1_4717 ec53842_526_1_4842) Bool.false :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_9987 s B (ec53842_526_1_7147 s)

private theorem ec53842_526_1_9996 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (B : Real) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) ec53842_526_1_5575 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) (Nat.add ec53842_526_1_5130 ec53842_526_1_5575) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8814 s B b inst ec53842_526_1_5130 ec53842_526_1_5575 Bool.true Bool.true (ec53842_526_1_9961 s genericMarker B b inst)

private theorem ec53842_526_1_10001 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) (Nat.add ec53842_526_1_4358 ec53842_526_1_5172) Bool.false :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9951 s B b inst (ec53842_526_1_6883 s (ec53842_526_1_6699 b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6519 b inst) ec53842_526_1_540) (ec53842_526_1_7209 s b inst) (ec53842_526_1_7510 s b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec53842_526_1_6888 s (ec53842_526_1_6699 b inst)) (ec53842_526_1_7209 s b inst) (ec53842_526_1_7306 s b inst) (ec53842_526_1_6813 s (ec53842_526_1_6699 b inst) (ec53842_526_1_6913 s) (ec53842_526_1_6871 b inst) (ec53842_526_1_7306 s b inst) (ec53842_526_1_6852 s) (ec53842_526_1_6786 b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec53842_526_1_6699 b inst) (ec53842_526_1_6913 s) ec53842_526_1_335 (ec53842_526_1_6913 s) (ec53842_526_1_6972 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec53842_526_1_6699 b inst) (ec53842_526_1_6772 s) (ec53842_526_1_6871 b inst) (ec53842_526_1_6913 s) (ec53842_526_1_7306 s b inst) (ec53842_526_1_6786 b inst) (ec53842_526_1_6852 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec53842_526_1_6699 b inst) ec53842_526_1_335 (ec53842_526_1_6913 s) (ec53842_526_1_6913 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec53842_526_1_6913 s))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.add (ec53842_526_1_6772 s) (ec53842_526_1_6519 b inst) ec53842_526_1_540 (ec53842_526_1_7124 s b inst) (ec53842_526_1_6940 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec53842_526_1_7124 s b inst)) (ec53842_526_1_7014 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_add (ec53842_526_1_6459 b inst) ec53842_526_1_220))

private theorem ec53842_526_1_10016 :
    ∀ (s : Nat) (B : Real), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) (Nat.add (nat_lit 0) ec53842_526_1_3846) Bool.true :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8948 s B OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 (nat_lit 0) ec53842_526_1_3846 (ec53842_526_1_8950 s B) (ec53842_526_1_9943 s B)

private theorem ec53842_526_1_10017 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) (Nat.add (nat_lit 0) ec53842_526_1_3846) Bool.true :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_10016 s B OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

private theorem ec53842_526_1_10018 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) (Nat.mul (Nat.succ (nat_lit 157286399)) ec53842_526_1_3990) Bool.false :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8945 s B ec53842_526_1_3990 Bool.false (nat_lit 157286399) (ec53842_526_1_9983 s B)

private theorem ec53842_526_1_10019 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8941 s B) (ec53842_526_1_6726 s) ec53842_526_1_4099 → @LT.lt Real Real.instLT ec53842_526_1_543 (ec53842_526_1_6726 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) (Nat.add ec53842_526_1_3881 ec53842_526_1_4099) Bool.true :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8948 s B ec53842_526_1_543 (ec53842_526_1_6726 s) ec53842_526_1_3881 ec53842_526_1_4099 (ec53842_526_1_9985 s B)

private theorem ec53842_526_1_10022 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) (Nat.mul (Nat.succ (nat_lit 99)) ec53842_526_1_5698) Bool.false :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8945 s B ec53842_526_1_5698 Bool.false (nat_lit 99) (ec53842_526_1_9990 s B)

private theorem ec53842_526_1_10030 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), Nonempty b → ec53842_526_1_45 (@Fintype.card b inst) s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8267 s b inst) (Nat.add ec53842_526_1_5608 ec53842_526_1_5925) (Bool.or Bool.true Bool.false) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) (inst_1 : Nonempty b) (hb : ec53842_526_1_45 (@Fintype.card b inst) s) ↦ ec53842_526_1_8308 s b inst ec53842_526_1_5608 ec53842_526_1_5925 Bool.true Bool.false (ec53842_526_1_8308 s b inst ec53842_526_1_4484 ec53842_526_1_4746 Bool.false Bool.true (ec53842_526_1_8299 s b inst ec53842_526_1_4386 Bool.false (nat_lit 6553599) (ec53842_526_1_8314 s b inst (ec53842_526_1_6706 b inst) (ec53842_526_1_6523 s) ec53842_526_1_2623 ec53842_526_1_3029 (ec53842_526_1_8266 s b inst ec53842_526_1_952 (ec53842_526_1_6706 b inst) (ec53842_526_1_7610 s b inst) (ec53842_526_1_9228 s b inst)) (ec53842_526_1_9140 s b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec53842_526_1_6519 b inst) (ec53842_526_1_140 s) (ec53842_526_1_6656 s b inst hb) (ec53842_526_1_7604 b inst inst_1)))) (ec53842_526_1_8308 s b inst ec53842_526_1_2279 ec53842_526_1_3880 Bool.true Bool.true (ec53842_526_1_8299 s b inst ec53842_526_1_2066 Bool.true (nat_lit 118834320955145079853484227843194809) (ec53842_526_1_8315 s b inst OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 (nat_lit 0) ec53842_526_1_1894 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53842_526_1_8267 s b inst)) (ec53842_526_1_9387 s b inst) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec53842_526_1_8299 s b inst ec53842_526_1_3757 Bool.true (nat_lit 65536) (ec53842_526_1_8315 s b inst ec53842_526_1_1818 ec53842_526_1_569 ec53842_526_1_2157 ec53842_526_1_2035 (ec53842_526_1_8310 s b inst ec53842_526_1_1638 ec53842_526_1_2107 (nat_lit 100) (ec53842_526_1_8266 s b inst ec53842_526_1_68 ec53842_526_1_1638 ec53842_526_1_831 (ec53842_526_1_9343 s b inst))) (ec53842_526_1_8323 s b inst (nat_lit 70) (ec53842_526_1_9387 s b inst)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2)))) (ec53842_526_1_8308 s b inst ec53842_526_1_4752 ec53842_526_1_5508 Bool.false Bool.false (ec53842_526_1_8299 s b inst ec53842_526_1_4686 Bool.false (nat_lit 6553599) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec53842_526_1_8267 s b inst) (ec53842_526_1_6724 s) (ec53842_526_1_6717 s) ec53842_526_1_3077 ec53842_526_1_3246 (ec53842_526_1_8310 s b inst (ec53842_526_1_6523 s) ec53842_526_1_3012 (nat_lit 25000) (ec53842_526_1_8266 s b inst ec53842_526_1_1441 (ec53842_526_1_6523 s) (ec53842_526_1_7984 s b inst) (ec53842_526_1_9079 s b inst))) (ec53842_526_1_8277 s b inst ec53842_526_1_1683 (ec53842_526_1_6717 s) (ec53842_526_1_8184 s b inst) (ec53842_526_1_8276 s b inst)) (ec53842_526_1_6968 s))) (ec53842_526_1_8308 s b inst ec53842_526_1_4422 ec53842_526_1_4476 Bool.false Bool.false (ec53842_526_1_8299 s b inst ec53842_526_1_4333 Bool.false (nat_lit 6553599) (ec53842_526_1_8295 s b inst (ec53842_526_1_6634 s) (ec53842_526_1_6674 s) ec53842_526_1_2305 ec53842_526_1_3133 (ec53842_526_1_8266 s b inst ec53842_526_1_409 (ec53842_526_1_6634 s) ec53842_526_1_4079 (ec53842_526_1_9300 s b inst)) (ec53842_526_1_8302 s b inst (ec53842_526_1_6523 s) ec53842_526_1_3029 (nat_lit 10000) (ec53842_526_1_9140 s b inst)) (ec53842_526_1_6958 s))) (ec53842_526_1_8299 s b inst ec53842_526_1_4372 Bool.false (nat_lit 6553599) (ec53842_526_1_8295 s b inst (ec53842_526_1_6952 s) (ec53842_526_1_6790 s) ec53842_526_1_2705 ec53842_526_1_2877 (ec53842_526_1_8266 s b inst ec53842_526_1_1127 (ec53842_526_1_6952 s) (ec53842_526_1_7715 s b inst) (ec53842_526_1_9185 s b inst)) (ec53842_526_1_8277 s b inst ec53842_526_1_1331 (ec53842_526_1_6790 s) (ec53842_526_1_7905 s b inst) (ec53842_526_1_9141 s b inst)) (ec53842_526_1_8956 s)))))

private theorem ec53842_526_1_10031 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) (Nat.mul (Nat.succ (nat_lit 49)) ec53842_526_1_5742) Bool.false :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8824 s B b inst ec53842_526_1_5742 Bool.false (nat_lit 49) (ec53842_526_1_10001 s B b inst)

private theorem ec53842_526_1_10032 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b), @LT.lt Real Real.instLT ec53842_526_1_1818 ec53842_526_1_569 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) (Nat.add ec53842_526_1_3601 ec53842_526_1_3342) Bool.true :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8817 s B b inst ec53842_526_1_1818 ec53842_526_1_569 ec53842_526_1_3601 ec53842_526_1_3342 (ec53842_526_1_8823 s B b inst ec53842_526_1_1638 ec53842_526_1_3544 (nat_lit 100) (ec53842_526_1_8812 s B b inst ec53842_526_1_695 ec53842_526_1_1638 (ec53842_526_1_7570 s) (ec53842_526_1_9644 s B b inst))) (ec53842_526_1_8838 s B b inst (nat_lit 70) (ec53842_526_1_9688 s B b inst))

private theorem ec53842_526_1_10033 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) (Nat.add ec53842_526_1_3601 ec53842_526_1_3342) Bool.true :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10032 s B b inst OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2

private theorem ec53842_526_1_10038 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), Nonempty b → ec53842_526_1_45 (@Fintype.card b inst) s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8267 s b inst) ec53842_526_1_6262 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8267 s b inst) (Nat.add ec53842_526_1_6168 ec53842_526_1_6262) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) (inst_1 : Nonempty b) (hb : ec53842_526_1_45 (@Fintype.card b inst) s) ↦ ec53842_526_1_8308 s b inst ec53842_526_1_6168 ec53842_526_1_6262 Bool.true Bool.true (ec53842_526_1_10030 s b inst inst_1 hb)

private theorem ec53842_526_1_10044 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8941 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6760 s) (ec53842_526_1_6445 B)) (Nat.add ec53842_526_1_4844 ec53842_526_1_4555) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8953 s B (ec53842_526_1_6760 s) (ec53842_526_1_6445 B) ec53842_526_1_4844 ec53842_526_1_4555 (ec53842_526_1_8943 s B ec53842_526_1_2939 (ec53842_526_1_6760 s) (ec53842_526_1_8806 s B) (ec53842_526_1_9585 s B)) (ec53842_526_1_8943 s B ec53842_526_1_1893 (ec53842_526_1_6445 B) (ec53842_526_1_8618 s B) (ec53842_526_1_9714 s B))

private theorem ec53842_526_1_10081 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) (Nat.mul (Nat.succ (nat_lit 1901475900342344100595787363773317119)) ec53842_526_1_3919) Bool.true :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8945 s B ec53842_526_1_3919 Bool.true (nat_lit 1901475900342344100595787363773317119) (ec53842_526_1_10017 s B)

private theorem ec53842_526_1_10083 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) ec53842_526_1_5267 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) (Nat.add ec53842_526_1_4061 ec53842_526_1_5267) (Bool.or Bool.false Bool.true) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8949 s B ec53842_526_1_4061 ec53842_526_1_5267 Bool.false Bool.true (ec53842_526_1_10018 s B)

private theorem ec53842_526_1_10084 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) (Nat.mul (Nat.succ (nat_lit 196607)) ec53842_526_1_4878) Bool.true :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8824 s B b inst ec53842_526_1_4878 Bool.true (nat_lit 196607) (ec53842_526_1_10033 s B b inst)

private theorem ec53842_526_1_10085 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) ec53842_526_1_5765 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) (Nat.add ec53842_526_1_5715 ec53842_526_1_5765) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8949 s B ec53842_526_1_5715 ec53842_526_1_5765 Bool.false Bool.false (ec53842_526_1_10022 s B)

private theorem ec53842_526_1_10101 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) (Nat.add ec53842_526_1_5431 ec53842_526_1_5411) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8814 s B b inst ec53842_526_1_5431 ec53842_526_1_5411 Bool.false Bool.false (ec53842_526_1_8824 s B b inst ec53842_526_1_5401 Bool.false (nat_lit 19660799) (ec53842_526_1_8819 s B b inst (ec53842_526_1_6790 s) (ec53842_526_1_6952 s) ec53842_526_1_3965 ec53842_526_1_4549 (ec53842_526_1_8812 s B b inst ec53842_526_1_1552 (ec53842_526_1_6790 s) (ec53842_526_1_8144 s b inst) (ec53842_526_1_9588 s B b inst)) (ec53842_526_1_8808 s B b inst ec53842_526_1_2869 (ec53842_526_1_6952 s) (ec53842_526_1_8740 s B b inst) (ec53842_526_1_9152 s B b inst)) (ec53842_526_1_8956 s))) (ec53842_526_1_8824 s B b inst ec53842_526_1_5387 Bool.false (nat_lit 49) (ec53842_526_1_8822 s B b inst (ec53842_526_1_6940 s) (ec53842_526_1_6915 s) ec53842_526_1_3925 ec53842_526_1_4547 (ec53842_526_1_8812 s B b inst ec53842_526_1_1399 (ec53842_526_1_6940 s) (ec53842_526_1_7978 s b inst) (ec53842_526_1_9599 s B b inst)) (ec53842_526_1_8826 s B b inst (ec53842_526_1_6772 s) ec53842_526_1_4496 (nat_lit 10) (ec53842_526_1_9362 s B b inst)) (ec53842_526_1_6883 s ec53842_526_1_540 ec53842_526_1_524 (ec53842_526_1_6940 s) (ec53842_526_1_6915 s) (ec53842_526_1_7014 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.scale (ec53842_526_1_6772 s) (nat_lit 10) ec53842_526_1_335 (ec53842_526_1_6772 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec53842_526_1_6913 s) (ec53842_526_1_6772 s) (ec53842_526_1_6913 s) (ec53842_526_1_6813 s ec53842_526_1_335 (ec53842_526_1_6913 s) ec53842_526_1_335 (ec53842_526_1_6913 s) (ec53842_526_1_6852 s) ec53842_526_1_475 (ec53842_526_1_6972 s)) (ec53842_526_1_6852 s))) ec53842_526_1_1834)))

private theorem ec53842_526_1_10104 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) ec53842_526_1_6053 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) (Nat.add ec53842_526_1_4944 ec53842_526_1_6053) (Bool.or Bool.true Bool.false) :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8814 s B b inst ec53842_526_1_4944 ec53842_526_1_6053 Bool.true Bool.false (ec53842_526_1_10084 s B b inst)

private theorem ec53842_526_1_10106 :
    ∀ (s : Nat) (B : Real), @Eq Real (ec53842_526_1_6634 s) (ec53842_526_1_6674 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) (Nat.add ec53842_526_1_4075 ec53842_526_1_5045) Bool.false :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_9909 s B (ec53842_526_1_8943 s B ec53842_526_1_3588 (ec53842_526_1_6634 s) (ec53842_526_1_8920 s B) (ec53842_526_1_9215 s B))

private theorem ec53842_526_1_10107 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) (Nat.add ec53842_526_1_4075 ec53842_526_1_5045) Bool.false :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_10106 s B (ec53842_526_1_6958 s)

private theorem ec53842_526_1_10108 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8809 s B b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6721 s) ec53842_526_1_512) (Nat.add ec53842_526_1_3322 ec53842_526_1_3299) :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8825 s B b inst (ec53842_526_1_6721 s) ec53842_526_1_512 ec53842_526_1_3322 ec53842_526_1_3299 (ec53842_526_1_8808 s B b inst ec53842_526_1_90 (ec53842_526_1_6721 s) ec53842_526_1_901 (ec53842_526_1_9672 s B b inst)) (ec53842_526_1_9696 s B b inst)

private theorem ec53842_526_1_10109 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) ec53842_526_1_5730 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) (Nat.add ec53842_526_1_4004 ec53842_526_1_5730) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8949 s B ec53842_526_1_4004 ec53842_526_1_5730 Bool.true Bool.true (ec53842_526_1_10081 s B)

private theorem ec53842_526_1_10122 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) ec53842_526_1_6207 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) (Nat.add ec53842_526_1_6036 ec53842_526_1_6207) (Bool.or Bool.false Bool.true) :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8814 s B b inst ec53842_526_1_6036 ec53842_526_1_6207 Bool.false Bool.true (ec53842_526_1_10101 s B b inst)

private theorem ec53842_526_1_10124 :
    ∀ (s : Nat) (B : Real), @Eq Real (ec53842_526_1_6775 s) (ec53842_526_1_6496 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) (Nat.add ec53842_526_1_4615 ec53842_526_1_4788) Bool.false :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8955 s B (ec53842_526_1_6775 s) (ec53842_526_1_6496 s) ec53842_526_1_4615 ec53842_526_1_4788 (ec53842_526_1_8942 s B ec53842_526_1_2007 (ec53842_526_1_6775 s) (ec53842_526_1_8629 s B) (ec53842_526_1_9707 s B)) (ec53842_526_1_8943 s B ec53842_526_1_2712 (ec53842_526_1_6496 s) (ec53842_526_1_8747 s B) (ec53842_526_1_9625 s B))

private theorem ec53842_526_1_10126 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) (Nat.add ec53842_526_1_4615 ec53842_526_1_4788) Bool.false :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_10124 s B (ec53842_526_1_6619 s)

private theorem ec53842_526_1_10129 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) (Nat.mul (Nat.succ (nat_lit 157286399)) ec53842_526_1_5646) Bool.false :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8945 s B ec53842_526_1_5646 Bool.false (nat_lit 157286399) (ec53842_526_1_10107 s B)

private theorem ec53842_526_1_10130 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8941 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6929 s) (ec53842_526_1_6946 s B)) (Nat.add ec53842_526_1_4707 ec53842_526_1_4740) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8953 s B (ec53842_526_1_6929 s) (ec53842_526_1_6946 s B) ec53842_526_1_4707 ec53842_526_1_4740 (ec53842_526_1_8943 s B ec53842_526_1_2325 (ec53842_526_1_6929 s) (ec53842_526_1_8672 s B) (ec53842_526_1_9683 s B)) (ec53842_526_1_8943 s B ec53842_526_1_2506 (ec53842_526_1_6946 s B) (ec53842_526_1_8702 s B) (ec53842_526_1_9666 s B))

private theorem ec53842_526_1_10145 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) (Nat.mul (Nat.succ (nat_lit 99)) ec53842_526_1_5653) Bool.false :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8945 s B ec53842_526_1_5653 Bool.false (nat_lit 99) (ec53842_526_1_10126 s B)

private theorem ec53842_526_1_10148 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) ec53842_526_1_5838 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) (Nat.add ec53842_526_1_5658 ec53842_526_1_5838) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8949 s B ec53842_526_1_5658 ec53842_526_1_5838 Bool.false Bool.false (ec53842_526_1_10129 s B)

private theorem ec53842_526_1_10156 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) ec53842_526_1_6149 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) (Nat.add ec53842_526_1_5673 ec53842_526_1_6149) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8949 s B ec53842_526_1_5673 ec53842_526_1_6149 Bool.false Bool.false (ec53842_526_1_10145 s B)

private theorem ec53842_526_1_10157 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8941 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec53842_526_1_1804 ec53842_526_1_1796) (Nat.add ec53842_526_1_5010 ec53842_526_1_4041) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8953 s B ec53842_526_1_1804 ec53842_526_1_1796 ec53842_526_1_5010 ec53842_526_1_4041 (ec53842_526_1_8943 s B ec53842_526_1_3483 ec53842_526_1_1804 (ec53842_526_1_8918 s B) (ec53842_526_1_9359 s B)) (ec53842_526_1_9906 s B)

private theorem ec53842_526_1_10159 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) (Nat.add ec53842_526_1_3434 ec53842_526_1_3595) (Bool.or Bool.true Bool.false) :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8814 s B b inst ec53842_526_1_3434 ec53842_526_1_3595 Bool.true Bool.false (ec53842_526_1_8824 s B b inst ec53842_526_1_3309 Bool.true (nat_lit 237684487542793012574473420471664639) (ec53842_526_1_8817 s B b inst OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 (nat_lit 0) ec53842_526_1_3193 (ec53842_526_1_8818 s B b inst) (ec53842_526_1_9688 s B b inst) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec53842_526_1_8824 s B b inst ec53842_526_1_3496 Bool.false (nat_lit 19660849) (ec53842_526_1_8819 s B b inst OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_513 (nat_lit 0) ec53842_526_1_3402 (ec53842_526_1_8818 s B b inst) (ec53842_526_1_8808 s B b inst ec53842_526_1_288 ec53842_526_1_513 (ec53842_526_1_7012 s) (ec53842_526_1_9663 s B b inst)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)))

private theorem ec53842_526_1_10173 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8367 s) (Nat.add ec53842_526_1_5931 ec53842_526_1_5946) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_8381 s ec53842_526_1_5931 ec53842_526_1_5946 Bool.true Bool.true (ec53842_526_1_8381 s ec53842_526_1_5156 ec53842_526_1_5291 Bool.true Bool.true (ec53842_526_1_8376 s ec53842_526_1_5115 Bool.true (nat_lit 1048575) (ec53842_526_1_8387 s (ec53842_526_1_6735 s) (ec53842_526_1_6491 s) ec53842_526_1_3344 ec53842_526_1_4140 (ec53842_526_1_8375 s (ec53842_526_1_6523 s) ec53842_526_1_3218 (nat_lit 65536) (ec53842_526_1_8364 s ec53842_526_1_1554 (ec53842_526_1_6523 s) (ec53842_526_1_8042 s) (ec53842_526_1_9108 s))) (ec53842_526_1_8385 s (ec53842_526_1_140 s) ec53842_526_1_512 ec53842_526_1_2684 ec53842_526_1_2480 (ec53842_526_1_8363 s ec53842_526_1_650 (ec53842_526_1_140 s) (ec53842_526_1_7657 s) (ec53842_526_1_9328 s)) (ec53842_526_1_9420 s)) (ec53842_526_1_6808 s))) (ec53842_526_1_8376 s ec53842_526_1_5256 Bool.true (nat_lit 58233716735) (ec53842_526_1_8387 s (ec53842_526_1_6870 s) (ec53842_526_1_6686 s) ec53842_526_1_3380 ec53842_526_1_4434 (ec53842_526_1_8375 s (ec53842_526_1_6726 s) ec53842_526_1_3346 (nat_lit 65536) (ec53842_526_1_8364 s ec53842_526_1_1659 (ec53842_526_1_6726 s) (ec53842_526_1_8143 s) (ec53842_526_1_8957 s))) (ec53842_526_1_8385 s (ec53842_526_1_6523 s) ec53842_526_1_512 ec53842_526_1_3207 ec53842_526_1_2480 (ec53842_526_1_9157 s) (ec53842_526_1_9420 s)) (ec53842_526_1_6785 s (ec53842_526_1_6651 s (ec53842_526_1_6740 s (ec53842_526_1_6581 s (ec53842_526_1_7173 s genericMarker)))))))) (ec53842_526_1_8381 s ec53842_526_1_5334 ec53842_526_1_5175 Bool.true Bool.false (ec53842_526_1_8376 s ec53842_526_1_5297 Bool.true (nat_lit 3816404860010495) (ec53842_526_1_8387 s (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec53842_526_1_6814 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6726 s) ec53842_526_1_512) ec53842_526_1_3471 ec53842_526_1_4530 (ec53842_526_1_8375 s (ec53842_526_1_6814 s) ec53842_526_1_3385 (nat_lit 65536) (ec53842_526_1_8364 s ec53842_526_1_1727 (ec53842_526_1_6814 s) (ec53842_526_1_8222 s) (ec53842_526_1_8366 s))) (ec53842_526_1_8385 s (ec53842_526_1_6726 s) ec53842_526_1_512 ec53842_526_1_3295 ec53842_526_1_2480 (ec53842_526_1_8363 s ec53842_526_1_1659 (ec53842_526_1_6726 s) (ec53842_526_1_8143 s) (ec53842_526_1_8957 s)) (ec53842_526_1_9420 s)) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec53842_526_1_6726 s)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6726 s) (ec53842_526_1_6889 s (ec53842_526_1_6782 s (ec53842_526_1_7392 s genericMarker))))))) (ec53842_526_1_8376 s ec53842_526_1_5140 Bool.false (nat_lit 1048575) (ec53842_526_1_8384 s (ec53842_526_1_6790 s) (ec53842_526_1_6756 s) ec53842_526_1_3008 ec53842_526_1_4402 (ec53842_526_1_8364 s ec53842_526_1_1290 (ec53842_526_1_6790 s) (ec53842_526_1_7907 s) (ec53842_526_1_9198 s)) (ec53842_526_1_8385 s ec53842_526_1_1804 (ec53842_526_1_6634 s) ec53842_526_1_2734 ec53842_526_1_2882 (ec53842_526_1_8363 s ec53842_526_1_924 ec53842_526_1_1804 (ec53842_526_1_7703 s) (ec53842_526_1_9296 s)) (ec53842_526_1_8363 s ec53842_526_1_1210 (ec53842_526_1_6634 s) (ec53842_526_1_7759 s) (ec53842_526_1_9249 s))) (ec53842_526_1_7036 s (ec53842_526_1_6743 s (ec53842_526_1_6942 s (ec53842_526_1_6476 s (ec53842_526_1_6426 s (ec53842_526_1_7032 s genericMarker)))))))))

private theorem ec53842_526_1_10175 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) ec53842_526_1_6162 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) (Nat.add ec53842_526_1_4921 ec53842_526_1_6162) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8814 s B b inst ec53842_526_1_4921 ec53842_526_1_6162 Bool.true Bool.true (ec53842_526_1_10159 s B b inst)

private theorem ec53842_526_1_10195 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8367 s) (Nat.add ec53842_526_1_5809 ec53842_526_1_5861) (Bool.or Bool.true Bool.false) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_8381 s ec53842_526_1_5809 ec53842_526_1_5861 Bool.true Bool.false (ec53842_526_1_8381 s ec53842_526_1_4559 ec53842_526_1_5301 Bool.false Bool.true (ec53842_526_1_8378 s ec53842_526_1_1905 ec53842_526_1_3673 ec53842_526_1_2888 ec53842_526_1_3091 (ec53842_526_1_8375 s ec53842_526_1_1804 ec53842_526_1_2707 (nat_lit 1048576) (ec53842_526_1_8364 s ec53842_526_1_924 ec53842_526_1_1804 (ec53842_526_1_7703 s) (ec53842_526_1_9296 s))) (ec53842_526_1_9199 s) ec53842_526_1_6110) (ec53842_526_1_8381 s ec53842_526_1_2697 ec53842_526_1_4806 Bool.true Bool.true (ec53842_526_1_8376 s ec53842_526_1_2551 Bool.true (nat_lit 524518688133691165535895551) (ec53842_526_1_8387 s OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 (nat_lit 0) ec53842_526_1_2330 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53842_526_1_8367 s)) (ec53842_526_1_9409 s) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec53842_526_1_8376 s ec53842_526_1_4776 Bool.true (nat_lit 250111908905647865855) (ec53842_526_1_8387 s ec53842_526_1_3673 (ec53842_526_1_6814 s) ec53842_526_1_3102 ec53842_526_1_3409 (ec53842_526_1_8364 s ec53842_526_1_1427 ec53842_526_1_3673 (ec53842_526_1_7988 s) (ec53842_526_1_9156 s)) (ec53842_526_1_8363 s ec53842_526_1_1727 (ec53842_526_1_6814 s) (ec53842_526_1_8222 s) (ec53842_526_1_8366 s)) (ec53842_526_1_6910 s (ec53842_526_1_6767 s (ec53842_526_1_7392 s genericMarker))))))) (ec53842_526_1_8381 s ec53842_526_1_4186 ec53842_526_1_5512 Bool.false Bool.false (ec53842_526_1_8376 s ec53842_526_1_4070 Bool.false (nat_lit 262261344992648616586772479) (ec53842_526_1_8388 s ec53842_526_1_515 ec53842_526_1_1576 ec53842_526_1_2499 ec53842_526_1_2523 (ec53842_526_1_8375 s ec53842_526_1_335 ec53842_526_1_2384 (nat_lit 2) (ec53842_526_1_8364 s ec53842_526_1_261 ec53842_526_1_335 (ec53842_526_1_7502 s) (ec53842_526_1_9385 s))) (ec53842_526_1_8363 s ec53842_526_1_441 ec53842_526_1_1576 (ec53842_526_1_7602 s) (ec53842_526_1_9352 s)) ec53842_526_1_2354)) (ec53842_526_1_8381 s ec53842_526_1_4118 ec53842_526_1_4720 Bool.false Bool.false (ec53842_526_1_8376 s ec53842_526_1_4037 Bool.false (nat_lit 1048575) (ec53842_526_1_8388 s (ec53842_526_1_140 s) (ec53842_526_1_6611 s) ec53842_526_1_2586 ec53842_526_1_2192 (ec53842_526_1_8364 s ec53842_526_1_650 (ec53842_526_1_140 s) (ec53842_526_1_7657 s) (ec53842_526_1_9328 s)) (ec53842_526_1_8363 s ec53842_526_1_46 (ec53842_526_1_6611 s) (ec53842_526_1_7202 s) (ec53842_526_1_9408 s)) (ec53842_526_1_6461 s))) (ec53842_526_1_8376 s ec53842_526_1_4672 Bool.false (nat_lit 1048575) (ec53842_526_1_8384 s (ec53842_526_1_6634 s) (ec53842_526_1_6674 s) ec53842_526_1_2899 ec53842_526_1_3330 (ec53842_526_1_8364 s ec53842_526_1_1210 (ec53842_526_1_6634 s) (ec53842_526_1_7759 s) (ec53842_526_1_9249 s)) (ec53842_526_1_8373 s (ec53842_526_1_6523 s) ec53842_526_1_3207 (nat_lit 10000) (ec53842_526_1_9157 s)) (ec53842_526_1_6958 s)))))

private theorem ec53842_526_1_10197 :
    ∀ (s : Nat) (B : Real), @Eq Real (ec53842_526_1_6779 s) (ec53842_526_1_6502 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) (Nat.add ec53842_526_1_4761 ec53842_526_1_4524) Bool.false :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8946 s B (ec53842_526_1_6502 s) (ec53842_526_1_6779 s) ec53842_526_1_4761 ec53842_526_1_4524 (ec53842_526_1_8942 s B ec53842_526_1_2655 (ec53842_526_1_6502 s) (ec53842_526_1_8739 s B) (ec53842_526_1_9646 s B)) (ec53842_526_1_8943 s B ec53842_526_1_1755 (ec53842_526_1_6779 s) (ec53842_526_1_8584 s B) (ec53842_526_1_9718 s B))

private theorem ec53842_526_1_10198 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) (Nat.add ec53842_526_1_4761 ec53842_526_1_4524) Bool.false :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_10197 s B (ec53842_526_1_6618 s)

private theorem ec53842_526_1_10202 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8367 s) ec53842_526_1_6289 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8367 s) (Nat.add ec53842_526_1_6184 ec53842_526_1_6289) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_8381 s ec53842_526_1_6184 ec53842_526_1_6289 Bool.true Bool.true (ec53842_526_1_10195 s genericMarker)

private theorem ec53842_526_1_10211 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) (Nat.mul (Nat.succ (nat_lit 99)) ec53842_526_1_5624) Bool.false :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8945 s B ec53842_526_1_5624 Bool.false (nat_lit 99) (ec53842_526_1_10198 s B)

private theorem ec53842_526_1_10218 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b), @LT.lt Real Real.instLT (ec53842_526_1_6870 s) (ec53842_526_1_6686 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) (Nat.add ec53842_526_1_4128 ec53842_526_1_5077) Bool.true :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8817 s B b inst (ec53842_526_1_6870 s) (ec53842_526_1_6686 s) ec53842_526_1_4128 ec53842_526_1_5077 (ec53842_526_1_8823 s B b inst (ec53842_526_1_6726 s) ec53842_526_1_4071 (nat_lit 65536) (ec53842_526_1_8812 s B b inst ec53842_526_1_1734 (ec53842_526_1_6726 s) (ec53842_526_1_8293 s b inst) (ec53842_526_1_9558 s B b inst))) (ec53842_526_1_9815 s B b inst)

private theorem ec53842_526_1_10222 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (B : Real) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) (Nat.add ec53842_526_1_4128 ec53842_526_1_5077) Bool.true :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10218 s B b inst (ec53842_526_1_7802 s genericMarker)

private theorem ec53842_526_1_10224 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b), @Eq Real (ec53842_526_1_6790 s) (ec53842_526_1_6756 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) (Nat.add ec53842_526_1_5075 ec53842_526_1_3958) Bool.false :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9813 s B b inst (ec53842_526_1_8808 s B b inst ec53842_526_1_1552 (ec53842_526_1_6790 s) (ec53842_526_1_8144 s b inst) (ec53842_526_1_9588 s B b inst))

private theorem ec53842_526_1_10226 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (B : Real) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) (Nat.add ec53842_526_1_5075 ec53842_526_1_3958) Bool.false :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10224 s B b inst (ec53842_526_1_7880 s genericMarker)

private theorem ec53842_526_1_10233 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (B : Real) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) (Nat.mul (Nat.succ (nat_lit 196607999999)) ec53842_526_1_5669) Bool.true :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8824 s B b inst ec53842_526_1_5669 Bool.true (nat_lit 196607999999) (ec53842_526_1_10222 s genericMarker B b inst)

private theorem ec53842_526_1_10235 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (B : Real) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) (Nat.mul (Nat.succ (nat_lit 19660799)) ec53842_526_1_5633) Bool.false :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8824 s B b inst ec53842_526_1_5633 Bool.false (nat_lit 19660799) (ec53842_526_1_10226 s genericMarker B b inst)

private theorem ec53842_526_1_10237 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8941 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6721 s) ec53842_526_1_512) (Nat.add ec53842_526_1_4926 ec53842_526_1_3898) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8953 s B (ec53842_526_1_6721 s) ec53842_526_1_512 ec53842_526_1_4926 ec53842_526_1_3898 (ec53842_526_1_9537 s B) (ec53842_526_1_9982 s B)

private theorem ec53842_526_1_10241 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (B : Real) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) ec53842_526_1_6080 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) (Nat.add ec53842_526_1_5682 ec53842_526_1_6080) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8814 s B b inst ec53842_526_1_5682 ec53842_526_1_6080 Bool.true Bool.true (ec53842_526_1_10233 s genericMarker B b inst)

private theorem ec53842_526_1_10267 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) (Nat.add ec53842_526_1_5766 ec53842_526_1_5793) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8949 s B ec53842_526_1_5766 ec53842_526_1_5793 Bool.false Bool.false (ec53842_526_1_8945 s B ec53842_526_1_5752 Bool.false (nat_lit 99) (ec53842_526_1_8955 s B (ec53842_526_1_6760 s) (ec53842_526_1_6537 s) ec53842_526_1_4840 ec53842_526_1_4857 (ec53842_526_1_8942 s B ec53842_526_1_2939 (ec53842_526_1_6760 s) (ec53842_526_1_8806 s B) (ec53842_526_1_9585 s B)) (ec53842_526_1_8943 s B ec53842_526_1_3130 (ec53842_526_1_6537 s) (ec53842_526_1_8861 s B) (ec53842_526_1_9559 s B)) (ec53842_526_1_6623 s))) (ec53842_526_1_8945 s B ec53842_526_1_5777 Bool.false (nat_lit 99999) (ec53842_526_1_8955 s B (ec53842_526_1_6728 s) (ec53842_526_1_6721 s) ec53842_526_1_4879 ec53842_526_1_4926 (ec53842_526_1_8942 s B ec53842_526_1_3198 (ec53842_526_1_6728 s) (ec53842_526_1_8875 s B) (ec53842_526_1_9536 s B)) (ec53842_526_1_9537 s B) (ec53842_526_1_6617 s)))

private theorem ec53842_526_1_10282 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) ec53842_526_1_6154 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) (Nat.add ec53842_526_1_6161 ec53842_526_1_6154) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8949 s B ec53842_526_1_6161 ec53842_526_1_6154 Bool.false Bool.false (ec53842_526_1_10267 s B)

private theorem ec53842_526_1_10295 :
    ∀ (s : Nat) (B : Real), @Eq Real (ec53842_526_1_6754 s) (ec53842_526_1_6498 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) (Nat.add ec53842_526_1_4366 ec53842_526_1_4670) Bool.false :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8955 s B (ec53842_526_1_6754 s) (ec53842_526_1_6498 s) ec53842_526_1_4366 ec53842_526_1_4670 (ec53842_526_1_8942 s B ec53842_526_1_1531 (ec53842_526_1_6754 s) (ec53842_526_1_8258 s B) (ec53842_526_1_9725 s B)) (ec53842_526_1_8943 s B ec53842_526_1_2224 (ec53842_526_1_6498 s) (ec53842_526_1_8660 s B) (ec53842_526_1_9698 s B))

private theorem ec53842_526_1_10297 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) (Nat.add ec53842_526_1_4366 ec53842_526_1_4670) Bool.false :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_10295 s B (ec53842_526_1_6585 s).2

private theorem ec53842_526_1_10299 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8941 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6779 s) (ec53842_526_1_6445 B))) (Nat.add ec53842_526_1_4531 ec53842_526_1_4548) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8951 s B (ec53842_526_1_6779 s) (ec53842_526_1_6445 B) ec53842_526_1_4531 ec53842_526_1_4548 (ec53842_526_1_8942 s B ec53842_526_1_1755 (ec53842_526_1_6779 s) (ec53842_526_1_8584 s B) (ec53842_526_1_9718 s B)) (ec53842_526_1_8942 s B ec53842_526_1_1893 (ec53842_526_1_6445 B) (ec53842_526_1_8618 s B) (ec53842_526_1_9714 s B))

private theorem ec53842_526_1_10308 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) (Nat.mul (Nat.succ (nat_lit 99)) ec53842_526_1_5568) Bool.false :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8945 s B ec53842_526_1_5568 Bool.false (nat_lit 99) (ec53842_526_1_10297 s B)

private theorem ec53842_526_1_10311 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8941 s B) (ec53842_526_1_6930 s B) ec53842_526_1_4227 → @Eq Real (ec53842_526_1_6930 s B) (ec53842_526_1_7070 s B) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) (Nat.add ec53842_526_1_5566 ec53842_526_1_4227) Bool.false :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8946 s B (ec53842_526_1_7070 s B) (ec53842_526_1_6930 s B) ec53842_526_1_5566 ec53842_526_1_4227 (ec53842_526_1_10299 s B)

private theorem ec53842_526_1_10320 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) ec53842_526_1_5645 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) (Nat.add ec53842_526_1_5587 ec53842_526_1_5645) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8949 s B ec53842_526_1_5587 ec53842_526_1_5645 Bool.false Bool.false (ec53842_526_1_10308 s B)

private theorem ec53842_526_1_10325 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b), @LT.lt Real Real.instLT ec53842_526_1_513 ec53842_526_1_3341 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) (Nat.add ec53842_526_1_3410 ec53842_526_1_5042) Bool.true :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8817 s B b inst ec53842_526_1_513 ec53842_526_1_3341 ec53842_526_1_3410 ec53842_526_1_5042 (ec53842_526_1_9673 s B b inst) (ec53842_526_1_9860 s B b inst)

private theorem ec53842_526_1_10326 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) (Nat.add ec53842_526_1_3410 ec53842_526_1_5042) Bool.true :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10325 s B b inst ec53842_526_1_6360

private theorem ec53842_526_1_10328 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) (Nat.add ec53842_526_1_5658 ec53842_526_1_5838) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_10148 s B (ec53842_526_1_8945 s B ec53842_526_1_5823 Bool.false (nat_lit 157286399) (ec53842_526_1_8946 s B (ec53842_526_1_6790 s) (ec53842_526_1_6862 s) ec53842_526_1_5067 ec53842_526_1_4950 (ec53842_526_1_8942 s B ec53842_526_1_3620 (ec53842_526_1_6790 s) (ec53842_526_1_8932 s B) (ec53842_526_1_8944 s B)) (ec53842_526_1_8943 s B ec53842_526_1_3426 (ec53842_526_1_6862 s) (ec53842_526_1_8912 s B) (ec53842_526_1_9451 s B)) (ec53842_526_1_8679 s)))

private theorem ec53842_526_1_10333 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) (Nat.mul (Nat.succ (nat_lit 19660799)) ec53842_526_1_5529) Bool.true :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8824 s B b inst ec53842_526_1_5529 Bool.true (nat_lit 19660799) (ec53842_526_1_10326 s B b inst)

private theorem ec53842_526_1_10343 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) ec53842_526_1_6011 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) (Nat.add ec53842_526_1_5557 ec53842_526_1_6011) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8814 s B b inst ec53842_526_1_5557 ec53842_526_1_6011 Bool.true Bool.true (ec53842_526_1_10333 s B b inst)

private theorem ec53842_526_1_10349 :
    ∀ (s : Nat) (B : Real), @Eq Real (ec53842_526_1_6837 s) (ec53842_526_1_6821 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) (Nat.add ec53842_526_1_4629 ec53842_526_1_4281) Bool.false :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8946 s B (ec53842_526_1_6821 s) (ec53842_526_1_6837 s) ec53842_526_1_4629 ec53842_526_1_4281 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec53842_526_1_8941 s B) (ec53842_526_1_6775 s) ec53842_526_1_4629 (ec53842_526_1_8943 s B ec53842_526_1_2007 (ec53842_526_1_6775 s) (ec53842_526_1_8629 s B) (ec53842_526_1_9707 s B))) (ec53842_526_1_8943 s B ec53842_526_1_1255 (ec53842_526_1_6837 s) (ec53842_526_1_7913 s B) (ec53842_526_1_9732 s B))

private theorem ec53842_526_1_10350 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) (Nat.add ec53842_526_1_4629 ec53842_526_1_4281) Bool.false :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_10349 s B (ec53842_526_1_6809 s)

private theorem ec53842_526_1_10351 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8064 s) (Nat.add ec53842_526_1_6061 ec53842_526_1_6157) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_8085 s ec53842_526_1_6061 ec53842_526_1_6157 Bool.true Bool.true (ec53842_526_1_8085 s ec53842_526_1_4868 ec53842_526_1_5799 Bool.true Bool.true (ec53842_526_1_8085 s ec53842_526_1_4242 ec53842_526_1_2136 Bool.true Bool.true (ec53842_526_1_8080 s ec53842_526_1_4165 Bool.true (nat_lit 4) (ec53842_526_1_8084 s ec53842_526_1_3225 (ec53842_526_1_6523 s) ec53842_526_1_2309 ec53842_526_1_2752 (ec53842_526_1_8071 s ec53842_526_1_680 ec53842_526_1_3225 (ec53842_526_1_6986 s) (ec53842_526_1_9154 s)) (ec53842_526_1_9074 s) (ec53842_526_1_7518 s genericMarker))) (ec53842_526_1_8080 s ec53842_526_1_1980 Bool.true (nat_lit 95073795011072575931716222433361919) (ec53842_526_1_8084 s OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 (nat_lit 0) ec53842_526_1_1730 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53842_526_1_8064 s)) (ec53842_526_1_9265 s) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (ec53842_526_1_8085 s ec53842_526_1_3692 ec53842_526_1_5497 Bool.true Bool.false (ec53842_526_1_8080 s ec53842_526_1_3569 Bool.true (nat_lit 262143) (ec53842_526_1_8084 s ec53842_526_1_1818 ec53842_526_1_569 ec53842_526_1_2010 ec53842_526_1_1990 (ec53842_526_1_8081 s ec53842_526_1_1638 ec53842_526_1_1944 (nat_lit 100) (ec53842_526_1_8071 s ec53842_526_1_167 ec53842_526_1_1638 ec53842_526_1_987 (ec53842_526_1_9222 s))) (ec53842_526_1_8108 s (nat_lit 70) (ec53842_526_1_9265 s)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2)) (ec53842_526_1_8085 s ec53842_526_1_4581 ec53842_526_1_4244 Bool.false Bool.false (ec53842_526_1_8080 s ec53842_526_1_4511 Bool.false (nat_lit 5242879) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec53842_526_1_8064 s) (ec53842_526_1_6724 s) (ec53842_526_1_6717 s) ec53842_526_1_2836 ec53842_526_1_2968 (ec53842_526_1_8081 s (ec53842_526_1_6523 s) ec53842_526_1_2780 (nat_lit 25000) (ec53842_526_1_8071 s ec53842_526_1_1312 (ec53842_526_1_6523 s) (ec53842_526_1_7714 s) (ec53842_526_1_9020 s))) (ec53842_526_1_8079 s ec53842_526_1_1547 (ec53842_526_1_6717 s) (ec53842_526_1_7942 s) (ec53842_526_1_8075 s)) (ec53842_526_1_6968 s))) (ec53842_526_1_8080 s ec53842_526_1_4158 Bool.false (nat_lit 5242879) (ec53842_526_1_8087 s (ec53842_526_1_6634 s) (ec53842_526_1_6674 s) ec53842_526_1_2255 ec53842_526_1_2832 (ec53842_526_1_8071 s ec53842_526_1_386 (ec53842_526_1_6634 s) ec53842_526_1_4095 (ec53842_526_1_9178 s)) (ec53842_526_1_8090 s (ec53842_526_1_6523 s) ec53842_526_1_2752 (nat_lit 10000) (ec53842_526_1_9074 s)) (ec53842_526_1_6958 s)))))) (ec53842_526_1_9817 s genericMarker)

private theorem ec53842_526_1_10360 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8941 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6754 s) (ec53842_526_1_7352 s B)) (Nat.add ec53842_526_1_4404 ec53842_526_1_4425) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8953 s B (ec53842_526_1_6754 s) (ec53842_526_1_7352 s B) ec53842_526_1_4404 ec53842_526_1_4425 (ec53842_526_1_8943 s B ec53842_526_1_1531 (ec53842_526_1_6754 s) (ec53842_526_1_8258 s B) (ec53842_526_1_9725 s B)) (ec53842_526_1_8943 s B ec53842_526_1_1636 (ec53842_526_1_7352 s B) (ec53842_526_1_8403 s B) (ec53842_526_1_9721 s B))

private theorem ec53842_526_1_10362 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) (Nat.mul (Nat.succ (nat_lit 99)) ec53842_526_1_5515) Bool.false :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8945 s B ec53842_526_1_5515 Bool.false (nat_lit 99) (ec53842_526_1_10350 s B)

private theorem ec53842_526_1_10367 :
    ∀ (s : Nat) (B : Real), @LT.lt Real Real.instLT (ec53842_526_1_6991 s) (ec53842_526_1_6820 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) (Nat.add ec53842_526_1_4996 ec53842_526_1_5579) Bool.true :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8948 s B (ec53842_526_1_6991 s) (ec53842_526_1_6820 s) ec53842_526_1_4996 ec53842_526_1_5579 (ec53842_526_1_8954 s B (ec53842_526_1_6862 s) ec53842_526_1_4970 (nat_lit 65536) (ec53842_526_1_8942 s B ec53842_526_1_3426 (ec53842_526_1_6862 s) (ec53842_526_1_8912 s B) (ec53842_526_1_9451 s B))) (ec53842_526_1_10237 s B)

private theorem ec53842_526_1_10368 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) (Nat.add ec53842_526_1_4996 ec53842_526_1_5579) Bool.true :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_10367 s B (ec53842_526_1_7552 s)

private theorem ec53842_526_1_10374 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8106 s) (Nat.add ec53842_526_1_6002 ec53842_526_1_6190) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_8120 s ec53842_526_1_6002 ec53842_526_1_6190 Bool.true Bool.true (ec53842_526_1_8120 s ec53842_526_1_4716 ec53842_526_1_5707 Bool.true Bool.false (ec53842_526_1_8120 s ec53842_526_1_3879 ec53842_526_1_2147 Bool.true Bool.true (ec53842_526_1_8117 s ec53842_526_1_3713 Bool.true (nat_lit 8) (ec53842_526_1_8126 s ec53842_526_1_561 ec53842_526_1_1818 ec53842_526_1_1952 ec53842_526_1_2333 (ec53842_526_1_8156 s (nat_lit 69) (ec53842_526_1_9282 s)) (ec53842_526_1_8155 s (nat_lit 100) (ec53842_526_1_9207 s)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1)) (ec53842_526_1_8117 s ec53842_526_1_1933 Bool.true (nat_lit 1204090116336170656962969600620) (ec53842_526_1_8126 s OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 (nat_lit 0) ec53842_526_1_1739 (ec53842_526_1_8131 s) (ec53842_526_1_9285 s) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (ec53842_526_1_8120 s ec53842_526_1_2274 ec53842_526_1_5518 Bool.false Bool.false (ec53842_526_1_8117 s ec53842_526_1_2020 Bool.false (nat_lit 99) (ec53842_526_1_8116 s OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_513 (nat_lit 0) ec53842_526_1_1903 (ec53842_526_1_8131 s) (ec53842_526_1_8110 s ec53842_526_1_162 ec53842_526_1_513 ec53842_526_1_794 (ec53842_526_1_9243 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false))) (ec53842_526_1_8120 s ec53842_526_1_4412 ec53842_526_1_4473 Bool.false Bool.false (ec53842_526_1_8117 s ec53842_526_1_4336 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec53842_526_1_8106 s) (ec53842_526_1_6670 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 40) (ec53842_526_1_6523 s)) ec53842_526_1_2543 ec53842_526_1_2999 (ec53842_526_1_8095 s ec53842_526_1_977 (ec53842_526_1_6670 s) (ec53842_526_1_7443 s) (ec53842_526_1_9133 s)) (ec53842_526_1_8133 s (ec53842_526_1_6523 s) ec53842_526_1_2901 (nat_lit 40) (ec53842_526_1_9029 s)) (ec53842_526_1_6543 s ec53842_526_1_300 (@Eq.refl Bool Bool.true)).2.2.1)) (ec53842_526_1_8117 s ec53842_526_1_4387 Bool.false (nat_lit 99) (ec53842_526_1_8116 s (ec53842_526_1_6674 s) (ec53842_526_1_6634 s) ec53842_526_1_2957 ec53842_526_1_2668 (ec53842_526_1_8121 s (ec53842_526_1_6523 s) ec53842_526_1_2914 (nat_lit 10000) (ec53842_526_1_8095 s ec53842_526_1_1455 (ec53842_526_1_6523 s) (ec53842_526_1_7908 s) (ec53842_526_1_8794 s))) (ec53842_526_1_8110 s ec53842_526_1_1110 (ec53842_526_1_6634 s) (ec53842_526_1_7640 s) (ec53842_526_1_9098 s)) (ec53842_526_1_6958 s)))))) (ec53842_526_1_9858 s genericMarker)

private theorem ec53842_526_1_10375 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) ec53842_526_1_6098 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) (Nat.add ec53842_526_1_5542 ec53842_526_1_6098) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8949 s B ec53842_526_1_5542 ec53842_526_1_6098 Bool.false Bool.false (ec53842_526_1_10362 s B)

private theorem ec53842_526_1_10382 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) (Nat.mul (Nat.succ (nat_lit 2399)) ec53842_526_1_5989) Bool.true :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8945 s B ec53842_526_1_5989 Bool.true (nat_lit 2399) (ec53842_526_1_10368 s B)

private theorem ec53842_526_1_10386 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8105 s) (Nat.add ec53842_526_1_6004 ec53842_526_1_6185) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_8140 s ec53842_526_1_6004 ec53842_526_1_6185 Bool.true Bool.true (ec53842_526_1_8140 s ec53842_526_1_4705 ec53842_526_1_5718 Bool.true Bool.false (ec53842_526_1_8140 s ec53842_526_1_3869 ec53842_526_1_2146 Bool.true Bool.true (ec53842_526_1_8115 s ec53842_526_1_3772 Bool.true (nat_lit 8) (ec53842_526_1_8113 s ec53842_526_1_561 ec53842_526_1_1818 ec53842_526_1_1943 ec53842_526_1_2352 (ec53842_526_1_8151 s (nat_lit 69) (ec53842_526_1_9287 s)) (ec53842_526_1_8150 s (nat_lit 100) (ec53842_526_1_9209 s)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1)) (ec53842_526_1_8115 s ec53842_526_1_1977 Bool.true (nat_lit 1198045487238097511094681600620) (ec53842_526_1_8113 s OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 (nat_lit 0) ec53842_526_1_1736 (ec53842_526_1_8136 s) (ec53842_526_1_9286 s) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (ec53842_526_1_8140 s ec53842_526_1_2261 ec53842_526_1_5528 Bool.false Bool.false (ec53842_526_1_8115 s ec53842_526_1_2019 Bool.false (nat_lit 99) (ec53842_526_1_8122 s OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_513 (nat_lit 0) ec53842_526_1_1922 (ec53842_526_1_8136 s) (ec53842_526_1_8107 s ec53842_526_1_44 ec53842_526_1_513 ec53842_526_1_795 (ec53842_526_1_9244 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false))) (ec53842_526_1_8140 s ec53842_526_1_4538 ec53842_526_1_4415 Bool.false Bool.false (ec53842_526_1_8115 s ec53842_526_1_4442 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec53842_526_1_8105 s) (ec53842_526_1_6633 s) (ec53842_526_1_6637 s) ec53842_526_1_2751 ec53842_526_1_3014 (ec53842_526_1_8111 s ec53842_526_1_1317 (ec53842_526_1_6633 s) (ec53842_526_1_7762 s) (ec53842_526_1_9028 s)) (ec53842_526_1_8118 s (ec53842_526_1_6523 s) ec53842_526_1_2875 (nat_lit 90) (ec53842_526_1_9030 s)) (ec53842_526_1_6964 s))) (ec53842_526_1_8115 s ec53842_526_1_4307 Bool.false (nat_lit 99) (ec53842_526_1_8122 s (ec53842_526_1_6674 s) (ec53842_526_1_6634 s) ec53842_526_1_2955 ec53842_526_1_2495 (ec53842_526_1_8138 s (ec53842_526_1_6523 s) ec53842_526_1_2906 (nat_lit 10000) (ec53842_526_1_8111 s ec53842_526_1_1412 (ec53842_526_1_6523 s) (ec53842_526_1_7910 s) (ec53842_526_1_8800 s))) (ec53842_526_1_8107 s ec53842_526_1_1019 (ec53842_526_1_6634 s) (ec53842_526_1_7459 s) (ec53842_526_1_9134 s)) (ec53842_526_1_6958 s)))))) (ec53842_526_1_9901 s genericMarker)

private theorem ec53842_526_1_10397 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) ec53842_526_1_6089 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) (Nat.add ec53842_526_1_6000 ec53842_526_1_6089) (Bool.or Bool.true Bool.false) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8949 s B ec53842_526_1_6000 ec53842_526_1_6089 Bool.true Bool.false (ec53842_526_1_10382 s B)

private theorem ec53842_526_1_10405 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b), @LT.lt Real Real.instLT (ec53842_526_1_6991 s) (ec53842_526_1_6820 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) (Nat.add ec53842_526_1_3560 ec53842_526_1_4791) Bool.true :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8817 s B b inst (ec53842_526_1_6991 s) (ec53842_526_1_6820 s) ec53842_526_1_3560 ec53842_526_1_4791 (ec53842_526_1_8823 s B b inst (ec53842_526_1_6862 s) ec53842_526_1_3494 (nat_lit 65536) (ec53842_526_1_8812 s B b inst ec53842_526_1_494 (ec53842_526_1_6862 s) (ec53842_526_1_7211 s) (ec53842_526_1_9654 s B b inst))) (ec53842_526_1_10108 s B b inst)

private theorem ec53842_526_1_10406 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) (Nat.add ec53842_526_1_3560 ec53842_526_1_4791) Bool.true :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10405 s B b inst (ec53842_526_1_7552 s)

private theorem ec53842_526_1_10407 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8161 s) (Nat.add ec53842_526_1_6069 ec53842_526_1_6164) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_8167 s ec53842_526_1_6069 ec53842_526_1_6164 Bool.true Bool.true (ec53842_526_1_8167 s ec53842_526_1_5004 ec53842_526_1_5807 Bool.true Bool.true (ec53842_526_1_8167 s ec53842_526_1_4471 ec53842_526_1_2145 Bool.true Bool.true (ec53842_526_1_8172 s ec53842_526_1_4361 Bool.true (nat_lit 24) (ec53842_526_1_8175 s ec53842_526_1_3673 (ec53842_526_1_6523 s) ec53842_526_1_2759 ec53842_526_1_2856 (ec53842_526_1_8158 s ec53842_526_1_1340 ec53842_526_1_3673 (ec53842_526_1_7915 s) (ec53842_526_1_9040 s)) (ec53842_526_1_9041 s) (ec53842_526_1_7397 s genericMarker))) (ec53842_526_1_8172 s ec53842_526_1_1953 Bool.true (nat_lit 633825300083891554708230059238359039) (ec53842_526_1_8175 s OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 (nat_lit 0) ec53842_526_1_1728 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53842_526_1_8161 s)) (ec53842_526_1_9311 s) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (ec53842_526_1_8167 s ec53842_526_1_3786 ec53842_526_1_5495 Bool.true Bool.false (ec53842_526_1_8172 s ec53842_526_1_3640 Bool.true (nat_lit 3145727) (ec53842_526_1_8175 s ec53842_526_1_1818 ec53842_526_1_569 ec53842_526_1_2183 ec53842_526_1_1879 (ec53842_526_1_8166 s ec53842_526_1_1638 ec53842_526_1_2125 (nat_lit 100) (ec53842_526_1_8158 s ec53842_526_1_238 ec53842_526_1_1638 (ec53842_526_1_7128 s) (ec53842_526_1_9242 s))) (ec53842_526_1_8183 s (nat_lit 70) (ec53842_526_1_9311 s)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2)) (ec53842_526_1_8167 s ec53842_526_1_4478 ec53842_526_1_4348 Bool.false Bool.false (ec53842_526_1_8172 s ec53842_526_1_4405 Bool.false (nat_lit 26214399) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec53842_526_1_8161 s) (ec53842_526_1_6669 s) (ec53842_526_1_6650 s) ec53842_526_1_2936 ec53842_526_1_2640 (ec53842_526_1_8166 s (ec53842_526_1_6523 s) ec53842_526_1_2907 (nat_lit 30000) (ec53842_526_1_8158 s ec53842_526_1_1397 (ec53842_526_1_6523 s) (ec53842_526_1_7944 s) (ec53842_526_1_8862 s))) (ec53842_526_1_8160 s ec53842_526_1_1221 (ec53842_526_1_6650 s) (ec53842_526_1_7772 s) (ec53842_526_1_9112 s)) (ec53842_526_1_6959 s))) (ec53842_526_1_8172 s ec53842_526_1_4271 Bool.false (nat_lit 26214399) (ec53842_526_1_8176 s (ec53842_526_1_6634 s) (ec53842_526_1_6674 s) ec53842_526_1_2321 ec53842_526_1_2990 (ec53842_526_1_8158 s ec53842_526_1_607 (ec53842_526_1_6634 s) (ec53842_526_1_7441 s) (ec53842_526_1_9184 s)) (ec53842_526_1_8169 s (ec53842_526_1_6523 s) ec53842_526_1_2856 (nat_lit 10000) (ec53842_526_1_9041 s)) (ec53842_526_1_6958 s)))))) (ec53842_526_1_9887 s genericMarker)

private theorem ec53842_526_1_10408 :
    ∀ (s : Nat) (B : Real), @Eq Real (ec53842_526_1_6946 s B) (ec53842_526_1_7044 s B) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) (Nat.add ec53842_526_1_4739 ec53842_526_1_5664) Bool.false :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8955 s B (ec53842_526_1_6946 s B) (ec53842_526_1_7044 s B) ec53842_526_1_4739 ec53842_526_1_5664 (ec53842_526_1_8942 s B ec53842_526_1_2506 (ec53842_526_1_6946 s B) (ec53842_526_1_8702 s B) (ec53842_526_1_9666 s B)) (ec53842_526_1_10044 s B)

private theorem ec53842_526_1_10409 :
    ∀ (s : Nat) (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) (Nat.add ec53842_526_1_4739 ec53842_526_1_5664) Bool.false :=
  fun (s : Nat) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ ec53842_526_1_10408 s B (ec53842_526_1_7667 s B hB)

private theorem ec53842_526_1_10415 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) (Nat.mul (Nat.succ (nat_lit 299)) ec53842_526_1_5424) Bool.true :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8824 s B b inst ec53842_526_1_5424 Bool.true (nat_lit 299) (ec53842_526_1_10406 s B b inst)

private theorem ec53842_526_1_10421 :
    ∀ (s : Nat) (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) (Nat.mul (Nat.succ (nat_lit 99)) ec53842_526_1_5986) Bool.false :=
  fun (s : Nat) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ ec53842_526_1_8945 s B ec53842_526_1_5986 Bool.false (nat_lit 99) (ec53842_526_1_10409 s B hB)

private theorem ec53842_526_1_10422 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) ec53842_526_1_5651 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) (Nat.add ec53842_526_1_5450 ec53842_526_1_5651) (Bool.or Bool.true Bool.false) :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8814 s B b inst ec53842_526_1_5450 ec53842_526_1_5651 Bool.true Bool.false (ec53842_526_1_10415 s B b inst)

private theorem ec53842_526_1_10440 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @LT.lt Real Real.instLT (ec53842_526_1_7043 s) (ec53842_526_1_6717 s) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 380295180044290304077334745635880980) ec53842_526_1_1697 (ec53842_526_1_8034 s) (Nat.add ec53842_526_1_6061 ec53842_526_1_6157) (ec53842_526_1_7043 s) (ec53842_526_1_6717 s) (Nat.add ec53842_526_1_2511 ec53842_526_1_2011) (ec53842_526_1_1718 ec53842_526_1_1547) (ec53842_526_1_8083 s (ec53842_526_1_6952 s) ec53842_526_1_1762 ec53842_526_1_2511 ec53842_526_1_2011 (ec53842_526_1_8079 s ec53842_526_1_850 (ec53842_526_1_6952 s) (ec53842_526_1_7213 s) (ec53842_526_1_9128 s)) (ec53842_526_1_8090 s ec53842_526_1_1638 ec53842_526_1_1909 (nat_lit 5) (ec53842_526_1_8079 s ec53842_526_1_167 ec53842_526_1_1638 ec53842_526_1_987 (ec53842_526_1_9222 s)))) (ec53842_526_1_8071 s ec53842_526_1_1547 (ec53842_526_1_6717 s) (ec53842_526_1_7942 s) (ec53842_526_1_8075 s)) (nat_lit 5242879) (@Eq.refl Bool Bool.true) (ec53842_526_1_10351 s genericMarker)

private theorem ec53842_526_1_10444 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_526_1_6537 s) (ec53842_526_1_6924 s) → False :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_526_1_6537 s) (ec53842_526_1_6924 s)) (ec53842_526_1_6717 s) (ec53842_526_1_7043 s) (ec53842_526_1_202 (nat_lit 5) (ec53842_526_1_6537 s) (ec53842_526_1_6772 s) (ec53842_526_1_7642 s genericMarker)) (ec53842_526_1_10440 s genericMarker)

private theorem ec53842_526_1_10445 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @LT.lt Real Real.instLT (ec53842_526_1_6924 s) (ec53842_526_1_6537 s) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec53842_526_1_6537 s) (ec53842_526_1_6924 s) (ec53842_526_1_10444 s genericMarker)

private theorem ec53842_526_1_10448 :
    ∀ (s : Nat) (B : Real), @LT.lt Real Real.instLT (ec53842_526_1_7287 s B) (ec53842_526_1_7539 s B) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) (Nat.add ec53842_526_1_4146 ec53842_526_1_4312) Bool.true :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_9808 s B (ec53842_526_1_8943 s B ec53842_526_1_1422 (ec53842_526_1_7539 s B) (ec53842_526_1_8012 s B) (ec53842_526_1_9728 s B))

private theorem ec53842_526_1_10449 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8941 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6930 s B) (ec53842_526_1_6837 s))) (Nat.add ec53842_526_1_4225 ec53842_526_1_4257) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_9759 s B (ec53842_526_1_8942 s B ec53842_526_1_1255 (ec53842_526_1_6837 s) (ec53842_526_1_7913 s B) (ec53842_526_1_9732 s B))

private theorem ec53842_526_1_10459 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8941 s B) (ec53842_526_1_7287 s B) ec53842_526_1_4133 → @Eq Real (ec53842_526_1_7287 s B) (ec53842_526_1_7385 s B) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) (Nat.add ec53842_526_1_5389 ec53842_526_1_4133) Bool.false :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8946 s B (ec53842_526_1_7385 s B) (ec53842_526_1_7287 s B) ec53842_526_1_5389 ec53842_526_1_4133 (ec53842_526_1_10449 s B)

private theorem ec53842_526_1_10472 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @LT.lt Real Real.instLT (ec53842_526_1_6670 s) (ec53842_526_1_6970 s) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4816360465344682632290504616884) ec53842_526_1_1657 (ec53842_526_1_8063 s) (Nat.add ec53842_526_1_6002 ec53842_526_1_6190) (ec53842_526_1_6670 s) (ec53842_526_1_6970 s) (ec53842_526_1_1717 ec53842_526_1_977) (Nat.add ec53842_526_1_2108 ec53842_526_1_2406) (ec53842_526_1_8110 s ec53842_526_1_977 (ec53842_526_1_6670 s) (ec53842_526_1_7443 s) (ec53842_526_1_9133 s)) (ec53842_526_1_8125 s (ec53842_526_1_6862 s) ec53842_526_1_1786 ec53842_526_1_2108 ec53842_526_1_2406 (ec53842_526_1_8095 s ec53842_526_1_217 (ec53842_526_1_6862 s) ec53842_526_1_1863 (ec53842_526_1_9208 s)) (ec53842_526_1_8121 s ec53842_526_1_1638 ec53842_526_1_2235 (nat_lit 10) (ec53842_526_1_8095 s ec53842_526_1_460 ec53842_526_1_1638 (ec53842_526_1_7125 s) (ec53842_526_1_9188 s)))) (nat_lit 99) (@Eq.refl Bool Bool.true) (ec53842_526_1_10374 s genericMarker)

private theorem ec53842_526_1_10473 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @LT.lt Real Real.instLT (ec53842_526_1_6633 s) (ec53842_526_1_6970 s) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4792181948952390048795070376884) ec53842_526_1_1658 (ec53842_526_1_8060 s) (Nat.add ec53842_526_1_6004 ec53842_526_1_6185) (ec53842_526_1_6633 s) (ec53842_526_1_6970 s) (ec53842_526_1_1713 ec53842_526_1_1317) (Nat.add ec53842_526_1_2081 ec53842_526_1_2314) (ec53842_526_1_8107 s ec53842_526_1_1317 (ec53842_526_1_6633 s) (ec53842_526_1_7762 s) (ec53842_526_1_9028 s)) (ec53842_526_1_8134 s (ec53842_526_1_6862 s) ec53842_526_1_1786 ec53842_526_1_2081 ec53842_526_1_2314 (ec53842_526_1_8111 s ec53842_526_1_208 (ec53842_526_1_6862 s) ec53842_526_1_1838 (ec53842_526_1_9210 s)) (ec53842_526_1_8138 s ec53842_526_1_1638 ec53842_526_1_2231 (nat_lit 10) (ec53842_526_1_8111 s ec53842_526_1_453 ec53842_526_1_1638 (ec53842_526_1_7115 s) (ec53842_526_1_9189 s)))) (nat_lit 99) (@Eq.refl Bool Bool.true) (ec53842_526_1_10386 s genericMarker)

private theorem ec53842_526_1_10476 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ec53842_526_1_6912 s (ec53842_526_1_6498 s) → False :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (ec53842_526_1_6912 s (ec53842_526_1_6498 s)) (ec53842_526_1_6970 s) (ec53842_526_1_6670 s) (ec53842_526_1_6923 s (ec53842_526_1_6498 s) (ec53842_526_1_8820 s genericMarker)) (ec53842_526_1_10472 s genericMarker)

private theorem ec53842_526_1_10477 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @LT.lt Real Real.instLT (ec53842_526_1_6498 s) (ec53842_526_1_6878 s) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_6939 s (ec53842_526_1_6498 s) (ec53842_526_1_10476 s genericMarker)

private theorem ec53842_526_1_10478 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ec53842_526_1_6912 s (ec53842_526_1_6496 s) → False :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (ec53842_526_1_6912 s (ec53842_526_1_6496 s)) (ec53842_526_1_6970 s) (ec53842_526_1_6633 s) (ec53842_526_1_6923 s (ec53842_526_1_6496 s) (ec53842_526_1_8820 s genericMarker)) (ec53842_526_1_10473 s genericMarker)

private theorem ec53842_526_1_10479 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @LT.lt Real Real.instLT (ec53842_526_1_6496 s) (ec53842_526_1_6878 s) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_6939 s (ec53842_526_1_6496 s) (ec53842_526_1_10478 s genericMarker)

private theorem ec53842_526_1_10489 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) (Nat.add ec53842_526_1_5715 ec53842_526_1_5765) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_10085 s B (ec53842_526_1_8945 s B ec53842_526_1_5753 Bool.false (nat_lit 99999) (ec53842_526_1_8955 s B (ec53842_526_1_6772 s) (ec53842_526_1_6728 s) ec53842_526_1_4810 ec53842_526_1_4886 (ec53842_526_1_8942 s B ec53842_526_1_2889 (ec53842_526_1_6772 s) (ec53842_526_1_8772 s B) (ec53842_526_1_9604 s B)) (ec53842_526_1_8943 s B ec53842_526_1_3198 (ec53842_526_1_6728 s) (ec53842_526_1_8875 s B) (ec53842_526_1_9536 s B)) (ec53842_526_1_7234 s)))

private theorem ec53842_526_1_10507 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @LT.lt Real Real.instLT (ec53842_526_1_6988 s) (ec53842_526_1_6650 s) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 2535301200335566221169385594257408100) ec53842_526_1_1639 (ec53842_526_1_8132 s) (Nat.add ec53842_526_1_6069 ec53842_526_1_6164) (ec53842_526_1_6988 s) (ec53842_526_1_6650 s) (Nat.add ec53842_526_1_1949 ec53842_526_1_2189) (ec53842_526_1_1716 ec53842_526_1_1221) (ec53842_526_1_8165 s (ec53842_526_1_6862 s) ec53842_526_1_1789 ec53842_526_1_1949 ec53842_526_1_2189 (ec53842_526_1_8160 s ec53842_526_1_12 (ec53842_526_1_6862 s) ec53842_526_1_835 (ec53842_526_1_9270 s)) (ec53842_526_1_8169 s ec53842_526_1_1638 ec53842_526_1_2089 (nat_lit 12) (ec53842_526_1_8160 s ec53842_526_1_238 ec53842_526_1_1638 (ec53842_526_1_7128 s) (ec53842_526_1_9242 s)))) (ec53842_526_1_8158 s ec53842_526_1_1221 (ec53842_526_1_6650 s) (ec53842_526_1_7772 s) (ec53842_526_1_9112 s)) (nat_lit 26214399) (@Eq.refl Bool Bool.true) (ec53842_526_1_10407 s genericMarker)

private theorem ec53842_526_1_10511 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ec53842_526_1_6598 s (ec53842_526_1_6894 s) → False :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (ec53842_526_1_6598 s (ec53842_526_1_6894 s)) (ec53842_526_1_6650 s) (ec53842_526_1_6988 s) (ec53842_526_1_202 (nat_lit 12) (ec53842_526_1_6502 s) (ec53842_526_1_6721 s) (ec53842_526_1_7603 s genericMarker)) (ec53842_526_1_10507 s genericMarker)

private theorem ec53842_526_1_10512 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @LT.lt Real Real.instLT (ec53842_526_1_6894 s) (ec53842_526_1_6502 s) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_6592 s (ec53842_526_1_6894 s) (ec53842_526_1_10511 s genericMarker)

private theorem ec53842_526_1_10521 :
    ∀ (s : Nat) (B : Real), @Eq Real (ec53842_526_1_7352 s B) (ec53842_526_1_7405 s B) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) (Nat.add ec53842_526_1_4433 ec53842_526_1_5655) Bool.false :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8955 s B (ec53842_526_1_7352 s B) (ec53842_526_1_7405 s B) ec53842_526_1_4433 ec53842_526_1_5655 (ec53842_526_1_8942 s B ec53842_526_1_1636 (ec53842_526_1_7352 s B) (ec53842_526_1_8403 s B) (ec53842_526_1_9721 s B)) (ec53842_526_1_10130 s B)

private theorem ec53842_526_1_10529 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) (Nat.add ec53842_526_1_5250 ec53842_526_1_5755) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8814 s B b inst ec53842_526_1_5250 ec53842_526_1_5755 Bool.false Bool.false (ec53842_526_1_8824 s B b inst ec53842_526_1_5214 Bool.false (nat_lit 19660799) (ec53842_526_1_8819 s B b inst (ec53842_526_1_6674 s) (ec53842_526_1_6634 s) ec53842_526_1_4097 ec53842_526_1_3712 (ec53842_526_1_8823 s B b inst (ec53842_526_1_6523 s) ec53842_526_1_4049 (nat_lit 10000) (ec53842_526_1_8812 s B b inst ec53842_526_1_1664 (ec53842_526_1_6523 s) (ec53842_526_1_8225 s b inst) (ec53842_526_1_9575 s B b inst))) (ec53842_526_1_8808 s B b inst ec53842_526_1_1154 (ec53842_526_1_6634 s) (ec53842_526_1_7681 s) (ec53842_526_1_9623 s B b inst)) (ec53842_526_1_6958 s))) (ec53842_526_1_10031 s B b inst)

private theorem ec53842_526_1_10552 :
    ∀ (s : Nat) (B : Real), @LT.lt Real Real.instLT ec53842_526_1_543 (ec53842_526_1_6726 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) (Nat.add ec53842_526_1_3881 ec53842_526_1_4099) Bool.true :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_10019 s B (ec53842_526_1_9799 s B)

private theorem ec53842_526_1_10555 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) (Nat.add ec53842_526_1_4944 ec53842_526_1_6053) (Bool.or Bool.true Bool.false) :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10104 s B b inst (ec53842_526_1_9770 s B b inst)

private theorem ec53842_526_1_10557 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8941 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6523 s) ec53842_526_1_512) (Nat.add ec53842_526_1_4045 ec53842_526_1_3898) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_9867 s B (ec53842_526_1_9982 s B)

private theorem ec53842_526_1_10565 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (B : Real) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) (Nat.add ec53842_526_1_4560 ec53842_526_1_4430) Bool.true :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8817 s B b inst (ec53842_526_1_6924 s) (ec53842_526_1_6537 s) ec53842_526_1_4560 ec53842_526_1_4430 (ec53842_526_1_8823 s B b inst (ec53842_526_1_6772 s) ec53842_526_1_4495 (nat_lit 32) (ec53842_526_1_8812 s B b inst ec53842_526_1_2786 (ec53842_526_1_6772 s) (ec53842_526_1_8705 s B b inst) (ec53842_526_1_9272 s B b inst))) (ec53842_526_1_9431 s B b inst) (ec53842_526_1_10445 s genericMarker)

private theorem ec53842_526_1_10571 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (B : Real) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) (Nat.mul (Nat.succ (nat_lit 24)) ec53842_526_1_5550) Bool.true :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8824 s B b inst ec53842_526_1_5550 Bool.true (nat_lit 24) (ec53842_526_1_10565 s genericMarker B b inst)

private theorem ec53842_526_1_10572 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) (Nat.add ec53842_526_1_6000 ec53842_526_1_6089) (Bool.or Bool.true Bool.false) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (B : Real) ↦ ec53842_526_1_10397 s B (ec53842_526_1_8945 s B ec53842_526_1_6082 Bool.false (nat_lit 157286399) (ec53842_526_1_8946 s B (ec53842_526_1_6756 s) (ec53842_526_1_6790 s) ec53842_526_1_5822 ec53842_526_1_5076 (ec53842_526_1_8951 s B ec53842_526_1_1804 (ec53842_526_1_6634 s) ec53842_526_1_4992 ec53842_526_1_5036 (ec53842_526_1_8942 s B ec53842_526_1_3483 ec53842_526_1_1804 (ec53842_526_1_8918 s B) (ec53842_526_1_9359 s B)) (ec53842_526_1_8942 s B ec53842_526_1_3588 (ec53842_526_1_6634 s) (ec53842_526_1_8920 s B) (ec53842_526_1_9215 s B))) (ec53842_526_1_8943 s B ec53842_526_1_3620 (ec53842_526_1_6790 s) (ec53842_526_1_8932 s B) (ec53842_526_1_8944 s B)) (ec53842_526_1_7847 s genericMarker)))

private theorem ec53842_526_1_10580 :
    ∀ (s : Nat) (B : Real), @LT.lt Real Real.instLT ec53842_526_1_1818 ec53842_526_1_569 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) (Nat.add ec53842_526_1_4040 ec53842_526_1_3886) Bool.true :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_9945 s B (ec53842_526_1_9984 s B)

private theorem ec53842_526_1_10581 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) (Nat.add ec53842_526_1_4040 ec53842_526_1_3886) Bool.true :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_10580 s B OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2

private theorem ec53842_526_1_10585 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) (Nat.add ec53842_526_1_3881 ec53842_526_1_4099) Bool.true :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (B : Real) ↦ ec53842_526_1_10552 s B (ec53842_526_1_9257 s genericMarker)

private theorem ec53842_526_1_10587 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) ec53842_526_1_6121 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) (Nat.add ec53842_526_1_6265 ec53842_526_1_6121) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (B : Real) ↦ ec53842_526_1_8949 s B ec53842_526_1_6265 ec53842_526_1_6121 Bool.true Bool.true (ec53842_526_1_10572 s genericMarker B)

private theorem ec53842_526_1_10589 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) (Nat.mul (Nat.succ (nat_lit 1572863)) ec53842_526_1_5240) Bool.true :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8945 s B ec53842_526_1_5240 Bool.true (nat_lit 1572863) (ec53842_526_1_10581 s B)

private theorem ec53842_526_1_10597 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) (Nat.mul (Nat.succ (nat_lit 103079215103999999)) ec53842_526_1_5264) Bool.true :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (B : Real) ↦ ec53842_526_1_8945 s B ec53842_526_1_5264 Bool.true (nat_lit 103079215103999999) (ec53842_526_1_10585 s genericMarker B)

private theorem ec53842_526_1_10603 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) ec53842_526_1_5764 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) (Nat.add ec53842_526_1_5293 ec53842_526_1_5764) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (B : Real) ↦ ec53842_526_1_8949 s B ec53842_526_1_5293 ec53842_526_1_5764 Bool.true Bool.true (ec53842_526_1_10597 s genericMarker B)

private theorem ec53842_526_1_10628 :
    ∀ (s : Nat) (B : Real), @LT.lt Real Real.instLT ec53842_526_1_513 ec53842_526_1_3341 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) (Nat.add ec53842_526_1_3892 ec53842_526_1_5625) Bool.true :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_9944 s B (ec53842_526_1_10157 s B)

private theorem ec53842_526_1_10629 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) (Nat.add ec53842_526_1_3892 ec53842_526_1_5625) Bool.true :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_10628 s B ec53842_526_1_6360

private theorem ec53842_526_1_10637 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) (Nat.mul (Nat.succ (nat_lit 157286399)) ec53842_526_1_5892) Bool.true :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8945 s B ec53842_526_1_5892 Bool.true (nat_lit 157286399) (ec53842_526_1_10629 s B)

private theorem ec53842_526_1_10655 :
    ∀ (s : Nat) (B : Real), @Eq Real (ec53842_526_1_6930 s B) (ec53842_526_1_7070 s B) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) (Nat.add ec53842_526_1_5566 ec53842_526_1_4227) Bool.false :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_10311 s B (ec53842_526_1_8943 s B ec53842_526_1_1214 (ec53842_526_1_6930 s B) (ec53842_526_1_7712 s B) (ec53842_526_1_9736 s B))

private theorem ec53842_526_1_10656 :
    ∀ (s : Nat) (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) (Nat.add ec53842_526_1_5566 ec53842_526_1_4227) Bool.false :=
  fun (s : Nat) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ ec53842_526_1_10655 s B (ec53842_526_1_7669 s B hB)

private theorem ec53842_526_1_10660 :
    ∀ (s : Nat) (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) (Nat.mul (Nat.succ (nat_lit 99)) ec53842_526_1_5891) Bool.false :=
  fun (s : Nat) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ ec53842_526_1_8945 s B ec53842_526_1_5891 Bool.false (nat_lit 99) (ec53842_526_1_10656 s B hB)

private theorem ec53842_526_1_10663 :
    ∀ (s : Nat) (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) ec53842_526_1_5994 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) (Nat.add ec53842_526_1_5898 ec53842_526_1_5994) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ ec53842_526_1_8949 s B ec53842_526_1_5898 ec53842_526_1_5994 Bool.false Bool.false (ec53842_526_1_10660 s B hB)

private theorem ec53842_526_1_10668 :
    ∀ (s : Nat) (B : Real), @Eq Real (ec53842_526_1_7539 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6754 s) (ec53842_526_1_7352 s B)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) (Nat.add ec53842_526_1_4315 ec53842_526_1_5494) Bool.false :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8955 s B (ec53842_526_1_7539 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6754 s) (ec53842_526_1_7352 s B)) ec53842_526_1_4315 ec53842_526_1_5494 (ec53842_526_1_8942 s B ec53842_526_1_1422 (ec53842_526_1_7539 s B) (ec53842_526_1_8012 s B) (ec53842_526_1_9728 s B)) (ec53842_526_1_10360 s B)

private theorem ec53842_526_1_10696 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) (Nat.add ec53842_526_1_5346 ec53842_526_1_6078) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8814 s B b inst ec53842_526_1_5346 ec53842_526_1_6078 Bool.false Bool.false (ec53842_526_1_8824 s B b inst ec53842_526_1_5319 Bool.false (nat_lit 19660799) (ec53842_526_1_8822 s B b inst (ec53842_526_1_6952 s) (ec53842_526_1_6862 s) ec53842_526_1_4561 ec53842_526_1_3455 (ec53842_526_1_8812 s B b inst ec53842_526_1_2869 (ec53842_526_1_6952 s) (ec53842_526_1_8740 s B b inst) (ec53842_526_1_9152 s B b inst)) (ec53842_526_1_8808 s B b inst ec53842_526_1_494 (ec53842_526_1_6862 s) (ec53842_526_1_7211 s) (ec53842_526_1_9654 s B b inst)) (ec53842_526_1_6944 s (ec53842_526_1_6721 s) (ec53842_526_1_8141 s)))) (ec53842_526_1_10529 s B b inst)

private theorem ec53842_526_1_10700 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) (Nat.add ec53842_526_1_4801 ec53842_526_1_4959) Bool.true :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (B : Real) ↦ ec53842_526_1_8948 s B (ec53842_526_1_6496 s) (ec53842_526_1_6878 s) ec53842_526_1_4801 ec53842_526_1_4959 (ec53842_526_1_8942 s B ec53842_526_1_2712 (ec53842_526_1_6496 s) (ec53842_526_1_8747 s B) (ec53842_526_1_9625 s B)) (ec53842_526_1_9552 s B) (ec53842_526_1_10479 s genericMarker)

private theorem ec53842_526_1_10707 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) (Nat.mul (Nat.succ (nat_lit 99)) ec53842_526_1_5763) Bool.true :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (B : Real) ↦ ec53842_526_1_8945 s B ec53842_526_1_5763 Bool.true (nat_lit 99) (ec53842_526_1_10700 s genericMarker B)

private theorem ec53842_526_1_10714 :
    ∀ (s : Nat) (B : Real), @Eq Real (ec53842_526_1_7287 s B) (ec53842_526_1_7385 s B) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) (Nat.add ec53842_526_1_5389 ec53842_526_1_4133) Bool.false :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_10459 s B (ec53842_526_1_9763 s B)

private theorem ec53842_526_1_10715 :
    ∀ (s : Nat) (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) (Nat.add ec53842_526_1_5389 ec53842_526_1_4133) Bool.false :=
  fun (s : Nat) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ ec53842_526_1_10714 s B (ec53842_526_1_8112 s B hB)

private theorem ec53842_526_1_10719 :
    ∀ (s : Nat) (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) (Nat.mul (Nat.succ (nat_lit 99)) ec53842_526_1_5804) Bool.false :=
  fun (s : Nat) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ ec53842_526_1_8945 s B ec53842_526_1_5804 Bool.false (nat_lit 99) (ec53842_526_1_10715 s B hB)

private theorem ec53842_526_1_10721 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) (Nat.add ec53842_526_1_4951 ec53842_526_1_4767) Bool.true :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (B : Real) ↦ ec53842_526_1_8948 s B (ec53842_526_1_6894 s) (ec53842_526_1_6502 s) ec53842_526_1_4951 ec53842_526_1_4767 (ec53842_526_1_8954 s B (ec53842_526_1_6721 s) ec53842_526_1_4933 (nat_lit 4096) (ec53842_526_1_8942 s B ec53842_526_1_3310 (ec53842_526_1_6721 s) (ec53842_526_1_8902 s B) (ec53842_526_1_9510 s B))) (ec53842_526_1_9667 s B) (ec53842_526_1_10512 s genericMarker)

private theorem ec53842_526_1_10726 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) (Nat.mul (Nat.succ (nat_lit 74)) ec53842_526_1_5754) Bool.true :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (B : Real) ↦ ec53842_526_1_8945 s B ec53842_526_1_5754 Bool.true (nat_lit 74) (ec53842_526_1_10721 s genericMarker B)

private theorem ec53842_526_1_10728 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) (Nat.add ec53842_526_1_5587 ec53842_526_1_5645) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_10320 s B (ec53842_526_1_10211 s B)

private theorem ec53842_526_1_10731 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) (Nat.add ec53842_526_1_4647 ec53842_526_1_4959) Bool.true :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (B : Real) ↦ ec53842_526_1_9788 s B (ec53842_526_1_10477 s genericMarker)

private theorem ec53842_526_1_10734 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) (Nat.mul (Nat.succ (nat_lit 99)) ec53842_526_1_5725) Bool.true :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (B : Real) ↦ ec53842_526_1_8945 s B ec53842_526_1_5725 Bool.true (nat_lit 99) (ec53842_526_1_10731 s genericMarker B)

private theorem ec53842_526_1_10736 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) ec53842_526_1_5770 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) (Nat.add ec53842_526_1_5738 ec53842_526_1_5770) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (B : Real) ↦ ec53842_526_1_8949 s B ec53842_526_1_5738 ec53842_526_1_5770 Bool.true Bool.true (ec53842_526_1_10734 s genericMarker B)

private theorem ec53842_526_1_10745 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) (Nat.add ec53842_526_1_6161 ec53842_526_1_6154) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_10282 s B (ec53842_526_1_10328 s B)

private theorem ec53842_526_1_10762 :
    ∀ (s : Nat) (B : Real), @LT.lt Real Real.instLT (ec53842_526_1_6870 s) (ec53842_526_1_6686 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) (Nat.add ec53842_526_1_4135 ec53842_526_1_5242) Bool.true :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_9871 s B (ec53842_526_1_10557 s B)

private theorem ec53842_526_1_10763 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) (Nat.add ec53842_526_1_4135 ec53842_526_1_5242) Bool.true :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (B : Real) ↦ ec53842_526_1_10762 s B (ec53842_526_1_7729 s genericMarker)

private theorem ec53842_526_1_10764 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (B : Real) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) (Nat.add ec53842_526_1_5450 ec53842_526_1_5651) (Bool.or Bool.true Bool.false) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10422 s B b inst (ec53842_526_1_10235 s genericMarker B b inst)

private theorem ec53842_526_1_10766 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) (Nat.mul (Nat.succ (nat_lit 1572863999999)) ec53842_526_1_5733) Bool.true :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (B : Real) ↦ ec53842_526_1_8945 s B ec53842_526_1_5733 Bool.true (nat_lit 1572863999999) (ec53842_526_1_10763 s genericMarker B)

private theorem ec53842_526_1_10771 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) ec53842_526_1_6225 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) (Nat.add ec53842_526_1_5748 ec53842_526_1_6225) (Bool.or Bool.true Bool.false) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (B : Real) ↦ ec53842_526_1_8949 s B ec53842_526_1_5748 ec53842_526_1_6225 Bool.true Bool.false (ec53842_526_1_10766 s genericMarker B)

private theorem ec53842_526_1_10772 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) (Nat.add ec53842_526_1_5673 ec53842_526_1_6149) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_10156 s B (ec53842_526_1_10489 s B)

private theorem ec53842_526_1_10775 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) ec53842_526_1_6309 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) (Nat.add ec53842_526_1_6252 ec53842_526_1_6309) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8949 s B ec53842_526_1_6252 ec53842_526_1_6309 Bool.false Bool.false (ec53842_526_1_10772 s B)

private theorem ec53842_526_1_10778 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (B : Real) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) (Nat.add ec53842_526_1_5130 ec53842_526_1_5575) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9996 s genericMarker B b inst (ec53842_526_1_10571 s genericMarker B b inst)

private theorem ec53842_526_1_10781 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) (Nat.add ec53842_526_1_4061 ec53842_526_1_5267) (Bool.or Bool.false Bool.true) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_10083 s B (ec53842_526_1_10589 s B)

private theorem ec53842_526_1_10784 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) (Nat.add ec53842_526_1_4921 ec53842_526_1_6162) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10175 s B b inst (ec53842_526_1_10555 s B b inst)

private theorem ec53842_526_1_10788 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) ec53842_526_1_6298 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) (Nat.add ec53842_526_1_6229 ec53842_526_1_6298) (Bool.or Bool.true Bool.false) :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8814 s B b inst ec53842_526_1_6229 ec53842_526_1_6298 Bool.true Bool.false (ec53842_526_1_10784 s B b inst)

private theorem ec53842_526_1_10794 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → Not (ec53842_526_1_6778 s (ec53842_526_1_6453 s)) → False :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (h : Not (ec53842_526_1_6778 s (ec53842_526_1_6453 s))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 3147138140822320538567311360) ec53842_526_1_1888 (ec53842_526_1_8321 s) (Nat.add ec53842_526_1_6184 ec53842_526_1_6289) (ec53842_526_1_10202 s genericMarker (ec53842_526_1_8381 s ec53842_526_1_5806 ec53842_526_1_6217 Bool.true Bool.true (ec53842_526_1_8381 s ec53842_526_1_4245 ec53842_526_1_5380 Bool.false Bool.true (ec53842_526_1_8376 s ec53842_526_1_4169 Bool.false (nat_lit 1048575) (ec53842_526_1_8384 s (ec53842_526_1_6952 s) (ec53842_526_1_6790 s) ec53842_526_1_2017 ec53842_526_1_3033 (ec53842_526_1_8364 s (nat_lit 1) (ec53842_526_1_6952 s) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3147138140822320538567311360)) (ec53842_526_1_9425 s)) (ec53842_526_1_8363 s ec53842_526_1_1290 (ec53842_526_1_6790 s) (ec53842_526_1_7907 s) (ec53842_526_1_9198 s)) (ec53842_526_1_8956 s))) (ec53842_526_1_8381 s ec53842_526_1_4535 ec53842_526_1_3875 Bool.false Bool.true (ec53842_526_1_8376 s ec53842_526_1_4450 Bool.false (nat_lit 250111908905647865854) (ec53842_526_1_8378 s ec53842_526_1_1644 ec53842_526_1_3673 ec53842_526_1_2667 ec53842_526_1_3091 (ec53842_526_1_8375 s ec53842_526_1_1576 ec53842_526_1_2504 (nat_lit 1048576) (ec53842_526_1_8364 s ec53842_526_1_441 ec53842_526_1_1576 (ec53842_526_1_7602 s) (ec53842_526_1_9352 s))) (ec53842_526_1_9199 s) ec53842_526_1_6101)) (ec53842_526_1_8376 s ec53842_526_1_3771 Bool.true (nat_lit 1048575) (ec53842_526_1_8387 s (ec53842_526_1_6611 s) (ec53842_526_1_6952 s) ec53842_526_1_2228 ec53842_526_1_2032 (ec53842_526_1_8364 s ec53842_526_1_46 (ec53842_526_1_6611 s) (ec53842_526_1_7202 s) (ec53842_526_1_9408 s)) (ec53842_526_1_8363 s (nat_lit 1) (ec53842_526_1_6952 s) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3147138140822320538567311360)) (ec53842_526_1_9425 s)) (ec53842_526_1_6579 s (ec53842_526_1_6772 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec53842_526_1_6655 s) (ec53842_526_1_6453 s) h) (ec53842_526_1_6463 s)))))) (ec53842_526_1_10173 s genericMarker))) (@Eq.refl Bool Bool.true)

private theorem ec53842_526_1_10795 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ec53842_526_1_6778 s (ec53842_526_1_6453 s) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ @Classical.byContradiction (ec53842_526_1_6778 s (ec53842_526_1_6453 s)) (ec53842_526_1_10794 s genericMarker)

private theorem ec53842_526_1_10796 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ec53842_526_1_6615 s (ec53842_526_1_6453 s) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ @Eq.mpr (ec53842_526_1_6615 s (ec53842_526_1_6453 s)) (ec53842_526_1_6778 s (ec53842_526_1_6453 s)) (@id (@Eq Prop (ec53842_526_1_6615 s (ec53842_526_1_6453 s)) (ec53842_526_1_6778 s (ec53842_526_1_6453 s))) (@ec53842_526_1_9 (ec53842_526_1_6615 s) (ec53842_526_1_6778 s) (@ec53842_526_1_178 (ec53842_526_1_6467 s) (ec53842_526_1_6655 s) ec53842_526_1_16 (@ec53842_526_1_91 (ec53842_526_1_6457 s) (ec53842_526_1_6602 s) Real.log (ec53842_526_1_7000 s))) (ec53842_526_1_6453 s))) (ec53842_526_1_10795 s genericMarker)

private theorem ec53842_526_1_10810 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) (Nat.add ec53842_526_1_6045 ec53842_526_1_6198) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8814 s B b inst ec53842_526_1_6045 ec53842_526_1_6198 Bool.false Bool.false (ec53842_526_1_8814 s B b inst ec53842_526_1_5598 ec53842_526_1_5328 Bool.false Bool.false (ec53842_526_1_8824 s B b inst ec53842_526_1_5584 Bool.false (nat_lit 299) (ec53842_526_1_8819 s B b inst (ec53842_526_1_6728 s) (ec53842_526_1_6772 s) ec53842_526_1_4620 ec53842_526_1_4496 (ec53842_526_1_8812 s B b inst ec53842_526_1_3015 (ec53842_526_1_6728 s) (ec53842_526_1_8761 s B b inst) (ec53842_526_1_8813 s B b inst)) (ec53842_526_1_9362 s B b inst) (ec53842_526_1_7234 s))) (ec53842_526_1_8824 s B b inst ec53842_526_1_5303 Bool.false (nat_lit 299) (ec53842_526_1_8819 s B b inst (ec53842_526_1_6721 s) (ec53842_526_1_6728 s) ec53842_526_1_3335 ec53842_526_1_4594 (ec53842_526_1_8812 s B b inst ec53842_526_1_90 (ec53842_526_1_6721 s) ec53842_526_1_901 (ec53842_526_1_9672 s B b inst)) (ec53842_526_1_8808 s B b inst ec53842_526_1_3015 (ec53842_526_1_6728 s) (ec53842_526_1_8761 s B b inst) (ec53842_526_1_8813 s B b inst)) (ec53842_526_1_6617 s)))) (ec53842_526_1_10696 s B b inst)

private theorem ec53842_526_1_10846 :
    ∀ (s : Nat) (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) (Nat.add ec53842_526_1_5898 ec53842_526_1_5994) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ ec53842_526_1_10663 s B hB (ec53842_526_1_10421 s B hB)

private theorem ec53842_526_1_10857 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) (Nat.add ec53842_526_1_4004 ec53842_526_1_5730) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_10109 s B (ec53842_526_1_10781 s B)

private theorem ec53842_526_1_10864 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) ec53842_526_1_6215 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) (Nat.add ec53842_526_1_5952 ec53842_526_1_6215) (Bool.or Bool.true Bool.false) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8949 s B ec53842_526_1_5952 ec53842_526_1_6215 Bool.true Bool.false (ec53842_526_1_10857 s B)

private theorem ec53842_526_1_10865 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (B : Real) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) (Nat.add ec53842_526_1_5682 ec53842_526_1_6080) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10241 s genericMarker B b inst (ec53842_526_1_10764 s genericMarker B b inst)

private theorem ec53842_526_1_10867 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) (Nat.add ec53842_526_1_5542 ec53842_526_1_6098) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_10375 s B (ec53842_526_1_10728 s B)

private theorem ec53842_526_1_10868 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (B : Real) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) ec53842_526_1_6188 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) (Nat.add ec53842_526_1_6227 ec53842_526_1_6188) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8814 s B b inst ec53842_526_1_6227 ec53842_526_1_6188 Bool.true Bool.true (ec53842_526_1_10865 s genericMarker B b inst)

private theorem ec53842_526_1_10904 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (B : Real) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) (Nat.add ec53842_526_1_5557 ec53842_526_1_6011) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10343 s B b inst (ec53842_526_1_10778 s genericMarker B b inst)

private theorem ec53842_526_1_10920 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) (Nat.add ec53842_526_1_5293 ec53842_526_1_5764) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (B : Real) ↦ ec53842_526_1_10603 s genericMarker B (ec53842_526_1_10726 s genericMarker B)

private theorem ec53842_526_1_10921 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) ec53842_526_1_6153 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) (Nat.add ec53842_526_1_6086 ec53842_526_1_6153) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (B : Real) ↦ ec53842_526_1_8949 s B ec53842_526_1_6086 ec53842_526_1_6153 Bool.true Bool.true (ec53842_526_1_10920 s genericMarker B)

private theorem ec53842_526_1_10938 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) (Nat.add ec53842_526_1_5738 ec53842_526_1_5770) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (B : Real) ↦ ec53842_526_1_10736 s genericMarker B (ec53842_526_1_10707 s genericMarker B)

private theorem ec53842_526_1_10971 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) (Nat.add ec53842_526_1_6252 ec53842_526_1_6309) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_10775 s B (ec53842_526_1_10745 s B)

private theorem ec53842_526_1_10987 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) (Nat.add ec53842_526_1_6229 ec53842_526_1_6298) (Bool.or Bool.true Bool.false) :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10788 s B b inst (ec53842_526_1_10810 s B b inst)

private theorem ec53842_526_1_10988 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) ec53842_526_1_6367 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) (Nat.add ec53842_526_1_6346 ec53842_526_1_6367) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8814 s B b inst ec53842_526_1_6346 ec53842_526_1_6367 Bool.true Bool.true (ec53842_526_1_10987 s B b inst)

private theorem ec53842_526_1_10994 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) (Nat.add ec53842_526_1_5748 ec53842_526_1_6225) (Bool.or Bool.true Bool.false) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ ec53842_526_1_10771 s genericMarker B (ec53842_526_1_10846 s B hB)

private theorem ec53842_526_1_10995 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) ec53842_526_1_6321 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) (Nat.add ec53842_526_1_6285 ec53842_526_1_6321) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ ec53842_526_1_8949 s B ec53842_526_1_6285 ec53842_526_1_6321 Bool.true Bool.true (ec53842_526_1_10994 s genericMarker B hB)

private theorem ec53842_526_1_11008 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) (Nat.add ec53842_526_1_5952 ec53842_526_1_6215) (Bool.or Bool.true Bool.false) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_10864 s B (ec53842_526_1_10867 s B)

private theorem ec53842_526_1_11009 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) ec53842_526_1_6351 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) (Nat.add ec53842_526_1_6296 ec53842_526_1_6351) (Bool.or Bool.true Bool.false) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8949 s B ec53842_526_1_6296 ec53842_526_1_6351 Bool.true Bool.false (ec53842_526_1_11008 s B)

private theorem ec53842_526_1_11012 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (B : Real) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) (Nat.add ec53842_526_1_6227 ec53842_526_1_6188) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10868 s genericMarker B b inst (ec53842_526_1_10904 s genericMarker B b inst)

private theorem ec53842_526_1_11014 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) (Nat.add ec53842_526_1_6086 ec53842_526_1_6153) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (B : Real) ↦ ec53842_526_1_10921 s genericMarker B (ec53842_526_1_10938 s genericMarker B)

private theorem ec53842_526_1_11096 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) (Nat.add ec53842_526_1_6296 ec53842_526_1_6351) (Bool.or Bool.true Bool.false) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_11009 s B (ec53842_526_1_10971 s B)

private theorem ec53842_526_1_11097 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) ec53842_526_1_6384 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) (Nat.add ec53842_526_1_6376 ec53842_526_1_6384) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8949 s B ec53842_526_1_6376 ec53842_526_1_6384 Bool.true Bool.true (ec53842_526_1_11096 s B)

private theorem ec53842_526_1_11196 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_464 (ec53842_526_1_7562 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_464 (ec53842_526_1_7562 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_464 d) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_7568 s B

private theorem ec53842_526_1_11197 :
    ∀ (s : Nat) (B y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7578 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7578 s B) y l → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7578 s B) (Nat.add k l) Bool.false :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_7607 s B

private theorem ec53842_526_1_11198 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_464 (ec53842_526_1_7562 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_464 (ec53842_526_1_7562 s B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_464 d) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_7576 s B

private theorem ec53842_526_1_11199 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_464 (ec53842_526_1_7562 s B) ec53842_526_1_464 (ec53842_526_1_7562 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_7579 s B

private theorem ec53842_526_1_11200 :
    ∀ (s : Nat) (B : Real) (k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7578 s B) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7578 s B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7578 s B) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_7586 s B

private theorem ec53842_526_1_11201 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7578 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_7597 s B

private theorem ec53842_526_1_11203 :
    ∀ (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_335) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B) :=
  fun (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ ec53842_526_1_6517 B hB

private theorem ec53842_526_1_11204 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_464 (ec53842_526_1_7562 s B) ec53842_526_1_94 (ec53842_526_1_7099 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8591 s B

private theorem ec53842_526_1_11205 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_464 (ec53842_526_1_7562 s B) ec53842_526_1_186 (ec53842_526_1_7460 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8182 s B

private theorem ec53842_526_1_11209 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6772 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6519 b inst) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6772 s) (ec53842_526_1_6519 b inst))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6772 s) → @LT.lt Real Real.instLT (ec53842_526_1_6519 b inst) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6772 s) (ec53842_526_1_6519 b inst)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_526_1_6772 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6519 b inst) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6772 s) (ec53842_526_1_6519 b inst)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_526_1_6772 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec53842_526_1_6519 b inst) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6772 s) (ec53842_526_1_6519 b inst))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6772 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6519 b inst) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6772 s) (ec53842_526_1_6519 b inst))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6772 s) → @LE.le Real Real.instLE (ec53842_526_1_6519 b inst) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6772 s) (ec53842_526_1_6519 b inst)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_526_1_6772 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6519 b inst) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6772 s) (ec53842_526_1_6519 b inst)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_526_1_6772 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec53842_526_1_6519 b inst) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6772 s) (ec53842_526_1_6519 b inst))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6772 s) → @LE.le Real Real.instLE (ec53842_526_1_6772 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6772 s) (ec53842_526_1_6519 b inst)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6519 b inst) → @LE.le Real Real.instLE (ec53842_526_1_6519 b inst) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6772 s) (ec53842_526_1_6519 b inst)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6772 s) (ec53842_526_1_6519 b inst)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6772 s) (ec53842_526_1_6519 b inst))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6772 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6519 b inst)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6772 s) (ec53842_526_1_6519 b inst)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6772 s) (ec53842_526_1_6519 b inst))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6772 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6519 b inst)))))))))))))) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_7149 s b inst

private theorem ec53842_526_1_11210 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 475337283820580319851995025794662800) ec53842_526_1_1766 (ec53842_526_1_8254 s b inst) ec53842_526_1_952 (ec53842_526_1_7610 s b inst) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9271 s b inst

private theorem ec53842_526_1_11211 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 475337283820580319851995025794662800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 475337283820580319851995025794662800) ec53842_526_1_1766 (ec53842_526_1_8254 s b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 475337283820580319851995025794662800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 475337283820580319851995025794662800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 475337283820580319851995025794662800) ec53842_526_1_1766 (ec53842_526_1_8254 s b inst)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_1766 d) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8266 s b inst

private theorem ec53842_526_1_11212 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b) (k : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8267 s b inst) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8267 s b inst) (Nat.mul (Nat.succ n) k) s_1 :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8299 s b inst

private theorem ec53842_526_1_11213 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b) (k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8267 s b inst) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8267 s b inst) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8267 s b inst) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8308 s b inst

private theorem ec53842_526_1_11214 :
    ∀ (s : Nat) (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6563 s) B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6563 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B)) :=
  fun (s : Nat) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ ec53842_526_1_7667 s B hB

private theorem ec53842_526_1_11215 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 475337283820580319851995025794662800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 475337283820580319851995025794662800) ec53842_526_1_1766 (ec53842_526_1_8254 s b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 475337283820580319851995025794662800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 475337283820580319851995025794662800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 475337283820580319851995025794662800) ec53842_526_1_1766 (ec53842_526_1_8254 s b inst)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_1766 d) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8277 s b inst

private theorem ec53842_526_1_11216 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8267 s b inst) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8267 s b inst) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8267 s b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8305 s b inst

private theorem ec53842_526_1_11220 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 950737950171172051174067798566509800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 950737950171172051174067798566509800) ec53842_526_1_3103 (ec53842_526_1_8786 s B b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 950737950171172051174067798566509800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 950737950171172051174067798566509800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 950737950171172051174067798566509800) ec53842_526_1_3103 (ec53842_526_1_8786 s B b inst)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_3103 d) :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8808 s B b inst

private theorem ec53842_526_1_11221 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 950737950171172051174067798566509800) ec53842_526_1_3103 (ec53842_526_1_8786 s B b inst) ec53842_526_1_2336 (ec53842_526_1_8616 s B b inst) :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9512 s B b inst

private theorem ec53842_526_1_11222 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b) (k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8814 s B b inst

private theorem ec53842_526_1_11223 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 950737950171172051174067798566509800) ec53842_526_1_3103 (ec53842_526_1_8786 s B b inst) ec53842_526_1_2042 (ec53842_526_1_8551 s B b inst) :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9546 s B b inst

private theorem ec53842_526_1_11224 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b) (k : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) (Nat.mul (Nat.succ n) k) s_1 :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8824 s B b inst

private theorem ec53842_526_1_11225 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 950737950171172051174067798566509800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 950737950171172051174067798566509800) ec53842_526_1_3103 (ec53842_526_1_8786 s B b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 950737950171172051174067798566509800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 950737950171172051174067798566509800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 950737950171172051174067798566509800) ec53842_526_1_3103 (ec53842_526_1_8786 s B b inst)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_3103 d) :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8812 s B b inst

private theorem ec53842_526_1_11227 :
    ∀ (s : Nat) (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → ∀ (b : Type) (inst : Fintype b), Not (ec53842_526_1_7112 s b inst (ec53842_526_1_6802 s B)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6802 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_11217 s b inst)) :=
  fun (s : Nat) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) (b : Type) (inst : Fintype b) (h : Not (ec53842_526_1_7112 s b inst (ec53842_526_1_6802 s B))) ↦ ec53842_526_1_6925 s B (ec53842_526_1_11217 s b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec53842_526_1_11217 s b inst) (ec53842_526_1_6802 s B) h) (ec53842_526_1_7375 s B hB)

private theorem ec53842_526_1_11228 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → ∀ (b : Type) (inst : Fintype b), Nonempty b → ec53842_526_1_45 (@Fintype.card b inst) s → Not (ec53842_526_1_7112 s b inst (ec53842_526_1_6802 s B)) → False :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) (b : Type) (inst : Fintype b) (inst_1 : Nonempty b) (hb : ec53842_526_1_45 (@Fintype.card b inst) s) (h : Not (ec53842_526_1_7112 s b inst (ec53842_526_1_6802 s B))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 475337283820580319851995025794662800) ec53842_526_1_1766 (ec53842_526_1_8254 s b inst) (Nat.add ec53842_526_1_6168 ec53842_526_1_6262) (ec53842_526_1_10038 s b inst inst_1 hb (ec53842_526_1_9890 s genericMarker b inst (ec53842_526_1_11213 s b inst ec53842_526_1_5030 ec53842_526_1_5687 Bool.false Bool.true (ec53842_526_1_11212 s b inst ec53842_526_1_4956 Bool.false (nat_lit 6553599) (ec53842_526_1_8295 s b inst (ec53842_526_1_11218 s b inst) (ec53842_526_1_7023 s (ec53842_526_1_11202 b inst)) ec53842_526_1_2502 ec53842_526_1_4286 (ec53842_526_1_11211 s b inst ec53842_526_1_672 (ec53842_526_1_11218 s b inst) (ec53842_526_1_6974 s) (ec53842_526_1_11210 s b inst)) (ec53842_526_1_11216 s b inst (ec53842_526_1_6952 s) (ec53842_526_1_11202 b inst) ec53842_526_1_2790 ec53842_526_1_2652 (ec53842_526_1_11215 s b inst ec53842_526_1_1127 (ec53842_526_1_6952 s) (ec53842_526_1_7715 s b inst) (ec53842_526_1_9185 s b inst)) (ec53842_526_1_11215 s b inst ec53842_526_1_952 (ec53842_526_1_11202 b inst) (ec53842_526_1_7610 s b inst) (ec53842_526_1_9228 s b inst))) ((ec53842_526_1_11209 s b inst).2.2.2.2.2.2.2.2.2.2.1 ((ec53842_526_1_11209 s b inst).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec53842_526_1_6772 s) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_526_1_6772 s) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec53842_526_1_11206 s b inst) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec53842_526_1_6699 b inst) (ec53842_526_1_6772 s)).2.2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec53842_526_1_6573 b inst)).1) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_11208 s b inst) (ec53842_526_1_11206 s b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_11191 s B) (ec53842_526_1_11208 s b inst) (ec53842_526_1_656 (ec53842_526_1_7562 s B) ec53842_526_1_4027 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_11191 s B) (nat_lit 0) ec53842_526_1_726 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec53842_526_1_11194 s B)) (ec53842_526_1_11196 s B (nat_lit 1) (ec53842_526_1_11191 s B) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec53842_526_1_11204 s B)) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (ec53842_526_1_11200 s B ec53842_526_1_1094 ec53842_526_1_3452 Bool.false Bool.false (ec53842_526_1_11197 s B (ec53842_526_1_6760 s) (nat_lit 0) ec53842_526_1_953 (ec53842_526_1_11201 s B) (ec53842_526_1_11198 s B ec53842_526_1_94 (ec53842_526_1_6760 s) (ec53842_526_1_11192 s B) (ec53842_526_1_11205 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6537 s) (ec53842_526_1_6760 s) (ec53842_526_1_6746 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec53842_526_1_6760 s) (ec53842_526_1_6537 s) (ec53842_526_1_6623 s)))) (ec53842_526_1_11200 s B ec53842_526_1_1298 ec53842_526_1_2590 Bool.false Bool.false (ec53842_526_1_11197 s B (ec53842_526_1_6445 B) (nat_lit 0) ec53842_526_1_1202 (ec53842_526_1_11201 s B) (ec53842_526_1_11198 s B ec53842_526_1_186 (ec53842_526_1_6445 B) (ec53842_526_1_11195 s B) (ec53842_526_1_11199 s B)) (ec53842_526_1_758 (ec53842_526_1_6445 B) ec53842_526_1_1037 (ec53842_526_1_11203 B hB))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec53842_526_1_11194 s B) (ec53842_526_1_11193 s B) (ec53842_526_1_11191 s B) ec53842_526_1_1870 ec53842_526_1_689 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec53842_526_1_11194 s B) (ec53842_526_1_6760 s) (ec53842_526_1_6445 B) ec53842_526_1_877 ec53842_526_1_1200 (ec53842_526_1_11196 s B ec53842_526_1_94 (ec53842_526_1_6760 s) (ec53842_526_1_11192 s B) (ec53842_526_1_11205 s B)) (ec53842_526_1_11196 s B ec53842_526_1_186 (ec53842_526_1_6445 B) (ec53842_526_1_11195 s B) (ec53842_526_1_11199 s B))) (ec53842_526_1_11198 s B (nat_lit 1) (ec53842_526_1_11191 s B) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec53842_526_1_11204 s B)) (ec53842_526_1_11214 s B hB))))) (ec53842_526_1_11227 s B hB b inst h)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe (ec53842_526_1_11208 s b inst) (ec53842_526_1_11206 s b inst) (ec53842_526_1_7177 s b inst))))) (ec53842_526_1_7604 b inst inst_1))))) (ec53842_526_1_11213 s b inst ec53842_526_1_4301 ec53842_526_1_5052 Bool.true Bool.false (ec53842_526_1_11212 s b inst ec53842_526_1_4198 Bool.true (nat_lit 6442021447270399) (ec53842_526_1_8315 s b inst ec53842_526_1_543 (ec53842_526_1_6726 s) ec53842_526_1_2102 ec53842_526_1_3074 (ec53842_526_1_8310 s b inst ec53842_526_1_335 ec53842_526_1_1937 (nat_lit 18446744073709551616) (ec53842_526_1_11211 s b inst (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 475337283820580319851995025794662800)) (ec53842_526_1_9364 s b inst))) (ec53842_526_1_11215 s b inst ec53842_526_1_1542 (ec53842_526_1_6726 s) (ec53842_526_1_8082 s b inst) (ec53842_526_1_8927 s b inst)) (ec53842_526_1_9341 s genericMarker))) (ec53842_526_1_11212 s b inst ec53842_526_1_4998 Bool.false (nat_lit 6553599) (ec53842_526_1_8314 s b inst (ec53842_526_1_6717 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_11218 s b inst) ec53842_526_1_1796) ec53842_526_1_3170 ec53842_526_1_3973 (ec53842_526_1_11211 s b inst ec53842_526_1_1683 (ec53842_526_1_6717 s) (ec53842_526_1_8184 s b inst) (ec53842_526_1_8276 s b inst)) (ec53842_526_1_11216 s b inst (ec53842_526_1_11218 s b inst) ec53842_526_1_1796 ec53842_526_1_2485 ec53842_526_1_2241 (ec53842_526_1_11215 s b inst ec53842_526_1_672 (ec53842_526_1_11218 s b inst) (ec53842_526_1_6974 s) (ec53842_526_1_11210 s b inst)) (ec53842_526_1_8302 s b inst ec53842_526_1_1638 ec53842_526_1_2112 (nat_lit 1) (ec53842_526_1_9365 s b inst))) (ec53842_526_1_6552 s (ec53842_526_1_11219 s b inst) (ec53842_526_1_7642 s genericMarker) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 950737950171172051174067798566509800) ec53842_526_1_3103 (ec53842_526_1_8786 s B b inst) (Nat.add ec53842_526_1_6346 ec53842_526_1_6367) (ec53842_526_1_6537 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec53842_526_1_11219 s b inst)) ec53842_526_1_4430 (Nat.mul (nat_lit 2) ec53842_526_1_3809) (ec53842_526_1_9431 s B b inst) (ec53842_526_1_8823 s B b inst (ec53842_526_1_11219 s b inst) ec53842_526_1_3809 (nat_lit 2) (ec53842_526_1_11225 s B b inst ec53842_526_1_1292 (ec53842_526_1_11219 s b inst) (ec53842_526_1_7819 s) (ec53842_526_1_9612 s B b inst))) (nat_lit 24) (@Eq.refl Bool Bool.true) Bool.true (ec53842_526_1_10988 s B b inst (ec53842_526_1_11222 s B b inst ec53842_526_1_6304 ec53842_526_1_6319 Bool.true Bool.true (ec53842_526_1_10122 s B b inst (ec53842_526_1_11222 s B b inst ec53842_526_1_5230 ec53842_526_1_6122 Bool.false Bool.true (ec53842_526_1_11224 s B b inst ec53842_526_1_5202 Bool.false (nat_lit 49) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53842_526_1_8809 s B b inst) ec53842_526_1_513 (ec53842_526_1_6445 B) ec53842_526_1_3410 ec53842_526_1_4256 (ec53842_526_1_9673 s B b inst) (ec53842_526_1_11220 s B b inst ec53842_526_1_2203 (ec53842_526_1_6445 B) (ec53842_526_1_11226 s B b inst) (ec53842_526_1_11221 s B b inst)) (ec53842_526_1_11203 B hB))) (ec53842_526_1_11222 s B b inst ec53842_526_1_5413 ec53842_526_1_5814 Bool.true Bool.false (ec53842_526_1_11224 s B b inst ec53842_526_1_5393 Bool.true (nat_lit 49) (ec53842_526_1_8817 s B b inst (ec53842_526_1_11191 s B) (ec53842_526_1_11208 s b inst) ec53842_526_1_4150 ec53842_526_1_4318 (ec53842_526_1_11225 s B b inst ec53842_526_1_1940 (ec53842_526_1_11191 s B) (ec53842_526_1_11207 s b inst) (ec53842_526_1_11223 s B b inst)) (ec53842_526_1_11220 s B b inst ec53842_526_1_2336 (ec53842_526_1_11208 s b inst) (ec53842_526_1_8616 s B b inst) (ec53842_526_1_9480 s B b inst)) (ec53842_526_1_11227 s B hB b inst h))) (ec53842_526_1_11224 s B b inst ec53842_526_1_5801 Bool.false (nat_lit 49) (ec53842_526_1_8819 s B b inst (ec53842_526_1_11193 s B) (ec53842_526_1_11191 s B) ec53842_526_1_5395 ec53842_526_1_4160 (ec53842_526_1_8815 s B b inst (ec53842_526_1_6760 s) (ec53842_526_1_6445 B) ec53842_526_1_4208 ec53842_526_1_4278 (ec53842_526_1_11225 s B b inst ec53842_526_1_2042 (ec53842_526_1_6760 s) (ec53842_526_1_8551 s B b inst) (ec53842_526_1_9531 s B b inst)) (ec53842_526_1_11225 s B b inst ec53842_526_1_2203 (ec53842_526_1_6445 B) (ec53842_526_1_11226 s B b inst) (ec53842_526_1_11221 s B b inst))) (ec53842_526_1_11220 s B b inst ec53842_526_1_1940 (ec53842_526_1_11191 s B) (ec53842_526_1_11207 s b inst) (ec53842_526_1_11223 s B b inst)) (ec53842_526_1_11214 s B hB)))))) (ec53842_526_1_11012 s genericMarker B b inst))))))))))) (@Eq.refl Bool Bool.true)

private theorem ec53842_526_1_11229 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → ∀ (b : Type) (inst : Fintype b), Nonempty b → ec53842_526_1_45 (@Fintype.card b inst) s → ec53842_526_1_7112 s b inst (ec53842_526_1_6802 s B) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) (b : Type) (inst : Fintype b) (inst_1 : Nonempty b) (hb : ec53842_526_1_45 (@Fintype.card b inst) s) ↦ @Classical.byContradiction (ec53842_526_1_7112 s b inst (ec53842_526_1_6802 s B)) (ec53842_526_1_11228 s genericMarker B hB b inst inst_1 hb)

private theorem ec53842_526_1_11230 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes) (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → ∀ (b : Type) (inst : Fintype b), Nonempty b → ec53842_526_1_45 (@Fintype.card b inst) s → ec53842_526_1_7162 s p B b inst (ec53842_526_1_6550 s p B) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) (b : Type) (inst : Fintype b) (inst_1 : Nonempty b) (hb : ec53842_526_1_45 (@Fintype.card b inst) s) ↦ @Eq.mpr (ec53842_526_1_7162 s p B b inst (ec53842_526_1_6550 s p B)) (ec53842_526_1_7112 s b inst (ec53842_526_1_6802 s B)) (@id (@Eq Prop (ec53842_526_1_7162 s p B b inst (ec53842_526_1_6550 s p B)) (ec53842_526_1_7112 s b inst (ec53842_526_1_6802 s B))) (@ec53842_526_1_117 (ec53842_526_1_7162 s p B b inst) (ec53842_526_1_7112 s b inst) (ec53842_526_1_6550 s p B) (ec53842_526_1_6802 s B) (@ec53842_526_1_178 (ec53842_526_1_7131 s p B b inst) (ec53842_526_1_7060 s b inst) ec53842_526_1_16 (ec53842_526_1_7786 s p B (ec53842_526_1_6573 b inst))) (ec53842_526_1_6441 s B))) (ec53842_526_1_11229 s genericMarker B hB b inst inst_1 hb)

private theorem ec53842_526_1_11307 :
    ∀ (s : Nat) (B : Real) (k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8949 s B

private theorem ec53842_526_1_11309 :
    ∀ (s : Nat) (B : Real), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6575 s) → @LE.le Real Real.instLE (ec53842_526_1_7249 s B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6575 s) (ec53842_526_1_7249 s B)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_526_1_6575 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_7249 s B) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6575 s) (ec53842_526_1_7249 s B)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_526_1_6575 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec53842_526_1_7249 s B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6575 s) (ec53842_526_1_7249 s B))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6575 s) → @LE.le Real Real.instLE (ec53842_526_1_6575 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6575 s) (ec53842_526_1_7249 s B)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_7249 s B) → @LE.le Real Real.instLE (ec53842_526_1_7249 s B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6575 s) (ec53842_526_1_7249 s B)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6575 s) (ec53842_526_1_7249 s B)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6575 s) (ec53842_526_1_7249 s B))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6575 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_7249 s B)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6575 s) (ec53842_526_1_7249 s B)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6575 s) (ec53842_526_1_7249 s B))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6575 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_7249 s B))))))))) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_7565 s B

private theorem ec53842_526_1_11312 :
    ∀ (s : Nat) (B : Real) (k : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8941 s B) (Nat.mul (Nat.succ n) k) s_1 :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8945 s B

private theorem ec53842_526_1_11313 :
    ∀ (s : Nat) (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6750 s B) (ec53842_526_1_6695 s)) :=
  fun (s : Nat) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ ec53842_526_1_7892 s B hB

private theorem ec53842_526_1_11314 :
    ∀ (s : Nat) (B : Real), Not (ec53842_526_1_7506 s B (ec53842_526_1_7148 s B)) → @LT.lt Real Real.instLT (ec53842_526_1_7148 s B) (ec53842_526_1_11308 s B) :=
  fun (s : Nat) (B : Real) (h : Not (ec53842_526_1_7506 s B (ec53842_526_1_7148 s B))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec53842_526_1_11308 s B) (ec53842_526_1_7148 s B) h

private theorem ec53842_526_1_11315 :
    ∀ (s : Nat) (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → Not (ec53842_526_1_7506 s B (ec53842_526_1_7148 s B)) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_11308 s B) :=
  fun (s : Nat) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) (h : Not (ec53842_526_1_7506 s B (ec53842_526_1_7148 s B))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_11310 s B) (ec53842_526_1_11308 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_11310 s B) (ec53842_526_1_11313 s B hB)) (ec53842_526_1_11314 s B h)

private theorem ec53842_526_1_11316 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → Not (ec53842_526_1_7506 s B (ec53842_526_1_7148 s B)) → False :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) (h : Not (ec53842_526_1_7506 s B (ec53842_526_1_7148 s B))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 1208925819614629174771718000800) ec53842_526_1_1103 (ec53842_526_1_7755 s) (Nat.add ec53842_526_1_5219 ec53842_526_1_5808) (ec53842_526_1_7841 s ec53842_526_1_5219 ec53842_526_1_5808 Bool.true Bool.true (ec53842_526_1_7841 s ec53842_526_1_4006 ec53842_526_1_3876 Bool.false Bool.true (ec53842_526_1_7837 s ec53842_526_1_3932 Bool.false (nat_lit 49) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53842_526_1_7815 s) (ec53842_526_1_6650 s) (ec53842_526_1_6766 s ec53842_526_1_1778) ec53842_526_1_1631 ec53842_526_1_2884 (ec53842_526_1_7823 s ec53842_526_1_446 (ec53842_526_1_6650 s) (ec53842_526_1_7210 s) (ec53842_526_1_8781 s)) (ec53842_526_1_7844 s (ec53842_526_1_6717 s) ec53842_526_1_1778 ec53842_526_1_1445 ec53842_526_1_1649 (ec53842_526_1_7817 s ec53842_526_1_7 (ec53842_526_1_6717 s) ec53842_526_1_933 (ec53842_526_1_9022 s)) (ec53842_526_1_7836 s ec53842_526_1_1638 ec53842_526_1_1566 (nat_lit 2) (ec53842_526_1_7817 s ec53842_526_1_191 ec53842_526_1_1638 (ec53842_526_1_7009 s) (ec53842_526_1_8929 s)))) (ec53842_526_1_353 (ec53842_526_1_6502 s) (ec53842_526_1_6537 s) (ec53842_526_1_7603 s genericMarker) (ec53842_526_1_9745 s B (ec53842_526_1_11097 s B (ec53842_526_1_11307 s B ec53842_526_1_6365 ec53842_526_1_6356 Bool.true Bool.true (ec53842_526_1_10995 s genericMarker B hB (ec53842_526_1_10587 s genericMarker B (ec53842_526_1_11307 s B ec53842_526_1_5412 ec53842_526_1_5816 Bool.true Bool.false (ec53842_526_1_11312 s B ec53842_526_1_5391 Bool.true (nat_lit 99) (ec53842_526_1_10448 s B (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec53842_526_1_11310 s B) (ec53842_526_1_11308 s B) (ec53842_526_1_11314 s B h) (ec53842_526_1_11313 s B hB)))) (ec53842_526_1_10719 s B hB)))) (ec53842_526_1_11307 s B ec53842_526_1_6290 ec53842_526_1_6291 Bool.true Bool.true (ec53842_526_1_11307 s B ec53842_526_1_5887 ec53842_526_1_6213 Bool.false Bool.true (ec53842_526_1_11312 s B ec53842_526_1_5875 Bool.false (nat_lit 99) (ec53842_526_1_10668 s B ((ec53842_526_1_11309 s B).2.2.2.2.2.1 (ec53842_526_1_11315 s B hB h)))) (ec53842_526_1_11307 s B ec53842_526_1_5958 ec53842_526_1_5899 Bool.false Bool.true (ec53842_526_1_11312 s B ec53842_526_1_5950 Bool.false (nat_lit 99) (ec53842_526_1_10521 s B (ec53842_526_1_7498 s B (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec53842_526_1_11311 s B) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_526_1_11311 s B) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec53842_526_1_11308 s B) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ((ec53842_526_1_11309 s B).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6575 s) (ec53842_526_1_6585 s).1)) (ec53842_526_1_11315 s B hB h)))))) (ec53842_526_1_10637 s B))) (ec53842_526_1_11014 s genericMarker B)))))))) (ec53842_526_1_7841 s ec53842_526_1_1598 ec53842_526_1_2840 Bool.true Bool.true (ec53842_526_1_7837 s ec53842_526_1_1428 Bool.true (nat_lit 302231454903657293414399999929) (ec53842_526_1_7829 s OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 (nat_lit 0) ec53842_526_1_1244 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53842_526_1_7815 s)) (ec53842_526_1_9071 s) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec53842_526_1_7829 s ec53842_526_1_1818 ec53842_526_1_569 ec53842_526_1_1702 ec53842_526_1_1498 (ec53842_526_1_7843 s ec53842_526_1_1638 ec53842_526_1_1555 (nat_lit 100) (ec53842_526_1_7823 s ec53842_526_1_191 ec53842_526_1_1638 (ec53842_526_1_7009 s) (ec53842_526_1_8929 s))) (ec53842_526_1_7862 s (nat_lit 70) (ec53842_526_1_9071 s)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2))) (ec53842_526_1_7841 s ec53842_526_1_4815 ec53842_526_1_5135 Bool.false Bool.true (ec53842_526_1_7841 s ec53842_526_1_3438 ec53842_526_1_3263 Bool.false Bool.false (ec53842_526_1_7837 s ec53842_526_1_3340 Bool.false (nat_lit 49) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec53842_526_1_7815 s) (ec53842_526_1_6669 s) (ec53842_526_1_6650 s) ec53842_526_1_1898 ec53842_526_1_1699 (ec53842_526_1_7843 s (ec53842_526_1_6523 s) ec53842_526_1_1787 (nat_lit 30000) (ec53842_526_1_7823 s ec53842_526_1_657 (ec53842_526_1_6523 s) (ec53842_526_1_7538 s) (ec53842_526_1_8600 s))) (ec53842_526_1_7817 s ec53842_526_1_446 (ec53842_526_1_6650 s) (ec53842_526_1_7210 s) (ec53842_526_1_8781 s)) (ec53842_526_1_6959 s))) (ec53842_526_1_7837 s ec53842_526_1_3121 Bool.false (nat_lit 49) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec53842_526_1_7815 s) (ec53842_526_1_6717 s) (ec53842_526_1_6724 s) ec53842_526_1_1474 ec53842_526_1_1941 (ec53842_526_1_7823 s ec53842_526_1_7 (ec53842_526_1_6717 s) ec53842_526_1_933 (ec53842_526_1_9022 s)) (ec53842_526_1_7836 s (ec53842_526_1_6523 s) ec53842_526_1_1749 (nat_lit 25000) (ec53842_526_1_8780 s)) (ec53842_526_1_6968 s)))) (ec53842_526_1_7841 s ec53842_526_1_4248 ec53842_526_1_3270 Bool.true Bool.true (ec53842_526_1_7837 s ec53842_526_1_4172 Bool.true (nat_lit 249999) (ec53842_526_1_7829 s (ec53842_526_1_6870 s) (ec53842_526_1_6686 s) ec53842_526_1_2016 ec53842_526_1_3025 (ec53842_526_1_7843 s (ec53842_526_1_6726 s) ec53842_526_1_1915 (nat_lit 65536) (ec53842_526_1_7823 s ec53842_526_1_834 (ec53842_526_1_6726 s) (ec53842_526_1_7654 s) (ec53842_526_1_7814 s))) (ec53842_526_1_7844 s (ec53842_526_1_6523 s) ec53842_526_1_512 ec53842_526_1_1749 ec53842_526_1_1473 (ec53842_526_1_8780 s) (ec53842_526_1_7862 s (nat_lit 1048576) (ec53842_526_1_9071 s))) (ec53842_526_1_7729 s genericMarker))) (ec53842_526_1_7837 s ec53842_526_1_3117 Bool.true (nat_lit 16383999999) (ec53842_526_1_7829 s ec53842_526_1_543 (ec53842_526_1_6726 s) ec53842_526_1_1457 ec53842_526_1_1921 (ec53842_526_1_7843 s ec53842_526_1_335 ec53842_526_1_1242 (nat_lit 18446744073709551616) (ec53842_526_1_7823 s (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1208925819614629174771718000800)) (ec53842_526_1_9051 s))) (ec53842_526_1_7817 s ec53842_526_1_834 (ec53842_526_1_6726 s) (ec53842_526_1_7654 s) (ec53842_526_1_7814 s)) (ec53842_526_1_9257 s genericMarker)))))) (@Eq.refl Bool Bool.true)

private theorem ec53842_526_1_11317 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → ec53842_526_1_7506 s B (ec53842_526_1_7148 s B) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ @Classical.byContradiction (ec53842_526_1_7506 s B (ec53842_526_1_7148 s B)) (ec53842_526_1_11316 s genericMarker B hB)

private theorem ec53842_526_1_11318 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes) (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → ec53842_526_1_7082 s p B (ec53842_526_1_6429 s B) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ @Eq.mpr (ec53842_526_1_7082 s p B (ec53842_526_1_6429 s B)) (ec53842_526_1_7506 s B (ec53842_526_1_7148 s B)) (@id (@Eq Prop (ec53842_526_1_7082 s p B (ec53842_526_1_6429 s B)) (ec53842_526_1_7506 s B (ec53842_526_1_7148 s B))) (@ec53842_526_1_117 (ec53842_526_1_7082 s p B) (ec53842_526_1_7506 s B) (ec53842_526_1_6429 s B) (ec53842_526_1_7148 s B) (@ec53842_526_1_178 (ec53842_526_1_7039 s p B) (ec53842_526_1_7483 s B) ec53842_526_1_16 (@ec53842_526_1_91 (ec53842_526_1_6599 s p B) (ec53842_526_1_7249 s B) (ec53842_526_1_6702 s) (ec53842_526_1_8346 s p B))) (ec53842_526_1_8263 s B))) (ec53842_526_1_11317 s genericMarker B hB)

private theorem ec53842_526_1_11395 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), ec53842_526_1_45 (ec53842_526_1_251 p) s → ∀ (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → ∀ (b : Type) (inst : Fintype b), Nonempty b → ec53842_526_1_45 (@Fintype.card b inst) s → @OAI.NumberTheory.Transcendence.Mobile.Config.Valid (ec53842_526_1_6534 s p B) b inst :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) (hp : ec53842_526_1_45 (ec53842_526_1_251 p) s) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) (b : Type) (inst : Fintype b) (inst_1 : Nonempty b) (hb : ec53842_526_1_45 (@Fintype.card b inst) s) ↦ ec53842_526_1_11322 s genericMarker p hp B hB b inst inst_1 hb (ec53842_526_1_11230 s genericMarker p B hB b inst inst_1 hb)

private theorem ec53842_526_1_11396 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), ec53842_526_1_45 (ec53842_526_1_251 p) s → ∀ (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → ∀ (b : Type) (inst : Fintype b), Nonempty b → ec53842_526_1_45 (@Fintype.card b inst) s → OAI.NumberTheory.Transcendence.Mobile.Config.ValidAmp (OAI.NumberTheory.Transcendence.LoopD.cfg s p B) (OAI.NumberTheory.Transcendence.LoopD.ampFrame s) (OAI.NumberTheory.Transcendence.LoopD.ampU s B) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast s) (@OfNat.ofNat Nat (nat_lit 40) (instOfNatNat (nat_lit 40))))) (OAI.NumberTheory.Transcendence.Mobile.Config.goodPrec (OAI.NumberTheory.Transcendence.LoopD.cfg s p B))) (OAI.NumberTheory.Transcendence.LoopD.hcap s B) → @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.MixedTate.Kalman.alphabet s))) (Real.exp (@Nat.cast Real Real.instNatCast s)) → @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.MixedTate.Kalman.level s p))) (Real.exp (@Nat.cast Real Real.instNatCast s)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) s) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.MixedTate.Kalman.alphabet s)) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.MixedTate.Kalman.level s p)) → @LE.le Real Real.instLE (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (OAI.NumberTheory.Transcendence.LoopD.bits s B)) (Real.log (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.MixedTate.Kalman.level s p)))) (OAI.NumberTheory.Transcendence.LoopD.overhead s B) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.LoopD.overhead s B) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (OAI.NumberTheory.Transcendence.MixedTate.Kalman.precision s) B) → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.MixedTate.Kalman.lastWidth s)) (OAI.NumberTheory.Transcendence.Mobile.Config.planeCount (OAI.NumberTheory.Transcendence.LoopD.cfg s p B)) → @LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.MixedTate.Kalman.primary s p)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) s)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.MixedTate.Kalman.level s p))) (OAI.NumberTheory.Transcendence.Mobile.Config.tiny (OAI.NumberTheory.Transcendence.LoopD.cfg s p B)) → @LE.le Real Real.instLE (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (OAI.NumberTheory.Transcendence.Mobile.Config.stepPrec (OAI.NumberTheory.Transcendence.LoopD.cfg s p B) (OAI.NumberTheory.Transcendence.LoopD.hcap s B)) (OAI.NumberTheory.Transcendence.LoopD.bits s B)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (OAI.NumberTheory.Transcendence.MixedTate.Kalman.precision s) B) → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (@OAI.NumberTheory.Transcendence.Mobile.Config.D (OAI.NumberTheory.Transcendence.LoopD.cfg s p B) b inst)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.MixedTate.Kalman.alphabet s)) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) → @LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@OAI.NumberTheory.Transcendence.Mobile.Config.D (OAI.NumberTheory.Transcendence.LoopD.cfg s p B) b inst)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) s)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.MixedTate.Kalman.level s p))) (Real.exp (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Neg.neg Real Real.instNeg (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (OAI.NumberTheory.Transcendence.LoopD.ampFrame s))) → @OAI.NumberTheory.Transcendence.LoopD.WorldBounds s p B b inst :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) (hp : ec53842_526_1_45 (ec53842_526_1_251 p) s) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) (b : Type) (inst : Fintype b) (inst_1 : Nonempty b) (hb : ec53842_526_1_45 (@Fintype.card b inst) s) ↦ @OAI.NumberTheory.Transcendence.LoopD.WorldBounds.mk s p B b inst (ec53842_526_1_11395 s genericMarker p hp B hB b inst inst_1 hb)

private theorem ec53842_526_1_11397 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), ec53842_526_1_45 (ec53842_526_1_251 p) s → ∀ (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → ∀ (b : Type) (inst : Fintype b), Nonempty b → ec53842_526_1_45 (@Fintype.card b inst) s → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast s) (@OfNat.ofNat Nat (nat_lit 40) (instOfNatNat (nat_lit 40))))) (OAI.NumberTheory.Transcendence.Mobile.Config.goodPrec (OAI.NumberTheory.Transcendence.LoopD.cfg s p B))) (OAI.NumberTheory.Transcendence.LoopD.hcap s B) → @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.MixedTate.Kalman.alphabet s))) (Real.exp (@Nat.cast Real Real.instNatCast s)) → @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.MixedTate.Kalman.level s p))) (Real.exp (@Nat.cast Real Real.instNatCast s)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) s) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.MixedTate.Kalman.alphabet s)) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.MixedTate.Kalman.level s p)) → @LE.le Real Real.instLE (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (OAI.NumberTheory.Transcendence.LoopD.bits s B)) (Real.log (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.MixedTate.Kalman.level s p)))) (OAI.NumberTheory.Transcendence.LoopD.overhead s B) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.LoopD.overhead s B) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (OAI.NumberTheory.Transcendence.MixedTate.Kalman.precision s) B) → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.MixedTate.Kalman.lastWidth s)) (OAI.NumberTheory.Transcendence.Mobile.Config.planeCount (OAI.NumberTheory.Transcendence.LoopD.cfg s p B)) → @LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.MixedTate.Kalman.primary s p)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) s)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.MixedTate.Kalman.level s p))) (OAI.NumberTheory.Transcendence.Mobile.Config.tiny (OAI.NumberTheory.Transcendence.LoopD.cfg s p B)) → @LE.le Real Real.instLE (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (OAI.NumberTheory.Transcendence.Mobile.Config.stepPrec (OAI.NumberTheory.Transcendence.LoopD.cfg s p B) (OAI.NumberTheory.Transcendence.LoopD.hcap s B)) (OAI.NumberTheory.Transcendence.LoopD.bits s B)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (OAI.NumberTheory.Transcendence.MixedTate.Kalman.precision s) B) → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (@OAI.NumberTheory.Transcendence.Mobile.Config.D (OAI.NumberTheory.Transcendence.LoopD.cfg s p B) b inst)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.MixedTate.Kalman.alphabet s)) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) → @LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@OAI.NumberTheory.Transcendence.Mobile.Config.D (OAI.NumberTheory.Transcendence.LoopD.cfg s p B) b inst)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) s)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.MixedTate.Kalman.level s p))) (Real.exp (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Neg.neg Real Real.instNeg (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (OAI.NumberTheory.Transcendence.LoopD.ampFrame s))) → @OAI.NumberTheory.Transcendence.LoopD.WorldBounds s p B b inst :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) (hp : ec53842_526_1_45 (ec53842_526_1_251 p) s) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) (b : Type) (inst : Fintype b) (inst_1 : Nonempty b) (hb : ec53842_526_1_45 (@Fintype.card b inst) s) ↦ ec53842_526_1_11396 s genericMarker p hp B hB b inst inst_1 hb (ec53842_526_1_11319 s genericMarker p B hB)

private theorem ec53842_526_1_11417 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), ec53842_526_1_45 (ec53842_526_1_251 p) s → ∀ (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → ∀ (b : Type) (inst : Fintype b), Nonempty b → ec53842_526_1_45 (@Fintype.card b inst) s → @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.MixedTate.Kalman.alphabet s))) (Real.exp (@Nat.cast Real Real.instNatCast s)) → @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.MixedTate.Kalman.level s p))) (Real.exp (@Nat.cast Real Real.instNatCast s)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) s) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.MixedTate.Kalman.alphabet s)) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.MixedTate.Kalman.level s p)) → @LE.le Real Real.instLE (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (OAI.NumberTheory.Transcendence.LoopD.bits s B)) (Real.log (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.MixedTate.Kalman.level s p)))) (OAI.NumberTheory.Transcendence.LoopD.overhead s B) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.LoopD.overhead s B) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (OAI.NumberTheory.Transcendence.MixedTate.Kalman.precision s) B) → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.MixedTate.Kalman.lastWidth s)) (OAI.NumberTheory.Transcendence.Mobile.Config.planeCount (OAI.NumberTheory.Transcendence.LoopD.cfg s p B)) → @LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.MixedTate.Kalman.primary s p)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) s)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.MixedTate.Kalman.level s p))) (OAI.NumberTheory.Transcendence.Mobile.Config.tiny (OAI.NumberTheory.Transcendence.LoopD.cfg s p B)) → @LE.le Real Real.instLE (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (OAI.NumberTheory.Transcendence.Mobile.Config.stepPrec (OAI.NumberTheory.Transcendence.LoopD.cfg s p B) (OAI.NumberTheory.Transcendence.LoopD.hcap s B)) (OAI.NumberTheory.Transcendence.LoopD.bits s B)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (OAI.NumberTheory.Transcendence.MixedTate.Kalman.precision s) B) → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (@OAI.NumberTheory.Transcendence.Mobile.Config.D (OAI.NumberTheory.Transcendence.LoopD.cfg s p B) b inst)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.MixedTate.Kalman.alphabet s)) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) → @LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@OAI.NumberTheory.Transcendence.Mobile.Config.D (OAI.NumberTheory.Transcendence.LoopD.cfg s p B) b inst)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) s)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.MixedTate.Kalman.level s p))) (Real.exp (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Neg.neg Real Real.instNeg (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (OAI.NumberTheory.Transcendence.LoopD.ampFrame s))) → @OAI.NumberTheory.Transcendence.LoopD.WorldBounds s p B b inst :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) (hp : ec53842_526_1_45 (ec53842_526_1_251 p) s) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) (b : Type) (inst : Fintype b) (inst_1 : Nonempty b) (hb : ec53842_526_1_45 (@Fintype.card b inst) s) ↦ ec53842_526_1_11397 s genericMarker p hp B hB b inst inst_1 hb (ec53842_526_1_11318 s genericMarker p B hB)

private theorem ec53842_526_1_11418_oai :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), ec53842_526_1_45 (ec53842_526_1_251 p) s → ∀ (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → ∀ (b : Type) (inst : Fintype b), Nonempty b → ec53842_526_1_45 (@Fintype.card b inst) s → @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.MixedTate.Kalman.level s p))) (Real.exp (@Nat.cast Real Real.instNatCast s)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) s) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.MixedTate.Kalman.alphabet s)) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.MixedTate.Kalman.level s p)) → @LE.le Real Real.instLE (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (OAI.NumberTheory.Transcendence.LoopD.bits s B)) (Real.log (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.MixedTate.Kalman.level s p)))) (OAI.NumberTheory.Transcendence.LoopD.overhead s B) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.LoopD.overhead s B) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (OAI.NumberTheory.Transcendence.MixedTate.Kalman.precision s) B) → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.MixedTate.Kalman.lastWidth s)) (OAI.NumberTheory.Transcendence.Mobile.Config.planeCount (OAI.NumberTheory.Transcendence.LoopD.cfg s p B)) → @LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.MixedTate.Kalman.primary s p)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) s)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.MixedTate.Kalman.level s p))) (OAI.NumberTheory.Transcendence.Mobile.Config.tiny (OAI.NumberTheory.Transcendence.LoopD.cfg s p B)) → @LE.le Real Real.instLE (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (OAI.NumberTheory.Transcendence.Mobile.Config.stepPrec (OAI.NumberTheory.Transcendence.LoopD.cfg s p B) (OAI.NumberTheory.Transcendence.LoopD.hcap s B)) (OAI.NumberTheory.Transcendence.LoopD.bits s B)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (OAI.NumberTheory.Transcendence.MixedTate.Kalman.precision s) B) → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (@OAI.NumberTheory.Transcendence.Mobile.Config.D (OAI.NumberTheory.Transcendence.LoopD.cfg s p B) b inst)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.MixedTate.Kalman.alphabet s)) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) → @LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@OAI.NumberTheory.Transcendence.Mobile.Config.D (OAI.NumberTheory.Transcendence.LoopD.cfg s p B) b inst)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) s)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.MixedTate.Kalman.level s p))) (Real.exp (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Neg.neg Real Real.instNeg (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (OAI.NumberTheory.Transcendence.LoopD.ampFrame s))) → @OAI.NumberTheory.Transcendence.LoopD.WorldBounds s p B b inst :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) (hp : ec53842_526_1_45 (ec53842_526_1_251 p) s) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) (b : Type) (inst : Fintype b) (inst_1 : Nonempty b) (hb : ec53842_526_1_45 (@Fintype.card b inst) s) ↦ ec53842_526_1_11417 s genericMarker p hp B hB b inst inst_1 hb (ec53842_526_1_10796 s genericMarker)

end OAI.NumberTheory.Transcendence.LoopD
end

theorem solution : type_of% @OAI.NumberTheory.Transcendence.LoopD.ec53842_526_1_11418_oai := @OAI.NumberTheory.Transcendence.LoopD.ec53842_526_1_11418_oai
