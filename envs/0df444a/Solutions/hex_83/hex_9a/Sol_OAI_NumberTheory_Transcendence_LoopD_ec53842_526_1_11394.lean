-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.LoopD.ec53842_526_1_11394
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-15T14:45:01.822818+00:00
-- url     : https://prove2.me/submissions/5c281c2d-4944-440e-8a97-954db1e001b7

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
import Theorems.hex_98.hex_1e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_Kproduct
import Theorems.hex_fc.hex_88.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_enclose
import Theorems.hex_dd.hex_3e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_left
import Theorems.hex_57.hex_98.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_linear
import Theorems.hex_ef.hex_57.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_nat
import Theorems.hex_ce.hex_47.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_add_rule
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
import Theorems.hex_7d.hex_26.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainWW
import Theorems.hex_7c.hex_c5.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLe
import Theorems.hex_6f.hex_c7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLt
import Theorems.hex_e4.hex_c8.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_revLe
import Theorems.hex_1b.hex_15.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_splitGuard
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
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat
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

private theorem ec53842_526_1_71 :
    ∀ {a₁ a₂ : Nat} (f : Nat → Nat), @Eq Nat a₁ a₂ → @Eq Nat (f a₁) (f a₂) :=
  @congrArg Nat Nat

private theorem ec53842_526_1_80 :
    ∀ {a₁ a₂ : Nat} (f : Nat → Real), @Eq Nat a₁ a₂ → @Eq Real (f a₁) (f a₂) :=
  @congrArg Nat Real

private theorem ec53842_526_1_91 :
    ∀ {a₁ a₂ : Real} (f : Real → Real), @Eq Real a₁ a₂ → @Eq Real (f a₁) (f a₂) :=
  @congrArg Real Real

private theorem ec53842_526_1_117 :
    ∀ {f₁ f₂ : Real → Prop} {a₁ a₂ : Real}, @Eq (Real → Prop) f₁ f₂ → @Eq Real a₁ a₂ → @Eq Prop (f₁ a₁) (f₂ a₂) :=
  @congr Real Prop

private theorem ec53842_526_1_172 :
    ∀ (m n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false m x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLt Bool.false Bool.false Bool.false

private theorem ec53842_526_1_176 :
    ∀ (m n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false m x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false

private theorem ec53842_526_1_178 :
    ∀ {a₁ a₂ : Real} (f : Real → Real → Prop), @Eq Real a₁ a₂ → @Eq (Real → Prop) (f a₁) (f a₂) :=
  @congrArg Real (Real → Prop)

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

private theorem ec53842_526_1_353 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 2) y) :=
  ec53842_526_1_202 (nat_lit 2)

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

private theorem ec53842_526_1_533 :
    ∀ (c : Real), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 → @LE.le Real Real.instLE ec53842_526_1_335 c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335

private theorem ec53842_526_1_545 :
    ∀ (y : Real), @LE.le Real Real.instLE ec53842_526_1_335 y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_335 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_335) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec53842_526_1_335

private theorem ec53842_526_1_597 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec53842_526_1_379), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53842_526_1_379 s ec53842_526_1_379 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 16) ec53842_526_1_379

private theorem ec53842_526_1_621 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec53842_526_1_379) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53842_526_1_379 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec53842_526_1_379 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_379 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 16) ec53842_526_1_379

private theorem ec53842_526_1_626 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) ec53842_526_1_433), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec53842_526_1_433 s ec53842_526_1_433 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1076) ec53842_526_1_433

private theorem ec53842_526_1_631 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_526_1_464), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_464 s ec53842_526_1_464 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec53842_526_1_464

private theorem ec53842_526_1_638 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) ec53842_526_1_433) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec53842_526_1_433 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec53842_526_1_433 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1076) ec53842_526_1_433

private theorem ec53842_526_1_656 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_526_1_464) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_464 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_464 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec53842_526_1_464 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_464 slots) k s → @LE.le Real Real.instLE x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 12) ec53842_526_1_464

private theorem ec53842_526_1_664 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) ec53842_526_1_433) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec53842_526_1_433 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec53842_526_1_433 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_433 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1076) ec53842_526_1_433

private theorem ec53842_526_1_667 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec53842_526_1_379) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec53842_526_1_379 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec53842_526_1_379 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 16) ec53842_526_1_379 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec53842_526_1_379 slots) k s → @LE.le Real Real.instLE x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 16) ec53842_526_1_379

private theorem ec53842_526_1_676 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) ec53842_526_1_433) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec53842_526_1_433 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec53842_526_1_433 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 1076) ec53842_526_1_433 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec53842_526_1_433 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1076) ec53842_526_1_433

private theorem ec53842_526_1_685 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_526_1_464) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_464 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_464 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_464 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec53842_526_1_464

private theorem ec53842_526_1_723 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec53842_526_1_379) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53842_526_1_379 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec53842_526_1_379 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_379 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 16) ec53842_526_1_379

private theorem ec53842_526_1_741 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec53842_526_1_379) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53842_526_1_379 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53842_526_1_379 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 16) ec53842_526_1_379

private theorem ec53842_526_1_750 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) ec53842_526_1_433) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec53842_526_1_433 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec53842_526_1_433 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_433 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1076) ec53842_526_1_433

private theorem ec53842_526_1_753 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_526_1_464) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_464 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_464 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec53842_526_1_464 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_464 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec53842_526_1_464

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

private theorem ec53842_526_1_1035 :
    And (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true)

private theorem ec53842_526_1_1037 :
    @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_513 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec53842_526_1_513 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)

private theorem ec53842_526_1_1048 :
    @LE.le Real Real.instLE ec53842_526_1_513 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec53842_526_1_513 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)

private theorem ec53842_526_1_1053 :
    @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  ec53842_526_1_1035.1

private theorem ec53842_526_1_1323 :
    ∀ (c : Real), @LE.le Real Real.instLE ec53842_526_1_563 ec53842_526_1_335 → @LE.le Real Real.instLE ec53842_526_1_335 c → @LE.le Real Real.instLE ec53842_526_1_563 c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWW ec53842_526_1_563 ec53842_526_1_335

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

private theorem ec53842_526_1_2354 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec53842_526_1_1576) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 2) ec53842_526_1_335)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec53842_526_1_1576 ec53842_526_1_335 Bool.false (nat_lit 2) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2))

private theorem ec53842_526_1_2453 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_2335) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12980583690011919650772781861921947648100) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_2335 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12980583690011919650772781861921947648100) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12980583690011919650772781861921947648100) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_2335 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_2335 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_2335

private theorem ec53842_526_1_2520 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_2335), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_2335 s ec53842_526_1_2335 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_2335

private theorem ec53842_526_1_2534 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_2335) (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_2335 slots) k Bool.true → @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_2335 k) Bool.true → False :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_2335

private theorem ec53842_526_1_2535 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_2335) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12980583690011919650772781861921947648100) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_2335 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12980583690011919650772781861921947648100) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12980583690011919650772781861921947648100) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_2335 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_2335

private theorem ec53842_526_1_2550 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_2335) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12980583690011919650772781861921947648100) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_2335 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12980583690011919650772781861921947648100) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12980583690011919650772781861921947648100) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_2335 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_2335 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_2335

private theorem ec53842_526_1_2854 :
    @LE.le Real Real.instLE ec53842_526_1_563 ec53842_526_1_335 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec53842_526_1_563 ec53842_526_1_335 ec53842_526_1_1820

private theorem ec53842_526_1_2912 :
    @LE.le Real Real.instLE ec53842_526_1_335 ec53842_526_1_563 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec53842_526_1_563 ec53842_526_1_335 ec53842_526_1_1820

private theorem ec53842_526_1_3041 :
    ∀ (x y : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope x y) ec53842_526_1_2938 → @LE.le Real Real.instLE y ec53842_526_1_2938 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeRight ec53842_526_1_2938

private theorem ec53842_526_1_3045 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_186 ec53842_526_1_2687 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_186 ec53842_526_1_2687) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_186 d) :=
  ec53842_526_1_375 ec53842_526_1_2687

private theorem ec53842_526_1_3046 :
    @LE.le Real Real.instLE ec53842_526_1_2938 ec53842_526_1_2938 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.reflex ec53842_526_1_2938

private theorem ec53842_526_1_3048 :
    ∀ (x y : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope x y) ec53842_526_1_2938 → @LE.le Real Real.instLE x ec53842_526_1_2938 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeLeft ec53842_526_1_2938

private theorem ec53842_526_1_3055 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_186 ec53842_526_1_2687 ec53842_526_1_186 ec53842_526_1_2687 :=
  ec53842_526_1_440 ec53842_526_1_2687

private theorem ec53842_526_1_3056 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_186 ec53842_526_1_2687 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_186 ec53842_526_1_2687) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_186 d) :=
  ec53842_526_1_454 ec53842_526_1_2687

private theorem ec53842_526_1_3080 :
    ∀ (x : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) x) ec53842_526_1_2938 → And (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) x) ec53842_526_1_2938) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) ec53842_526_1_2938) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costSpecs ec53842_526_1_2938 (nat_lit 1048576)

private theorem ec53842_526_1_3081 :
    ∀ (c : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_2938 → @LT.lt Real Real.instLT ec53842_526_1_2938 c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_2938

private theorem ec53842_526_1_3114 :
    ∀ (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_2938 (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) x → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_2938 n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false x) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideTail Bool.false ec53842_526_1_2938

private theorem ec53842_526_1_3127 :
    ∀ (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_2938 n x → @LT.lt Real Real.instLT ec53842_526_1_2938 x :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideHead Bool.false ec53842_526_1_2938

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

private theorem ec53842_526_1_3614 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27090000) ec53842_526_1_673 ec53842_526_1_3158 ec53842_526_1_673 ec53842_526_1_3158 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 27090000) ec53842_526_1_673 ec53842_526_1_3158

private theorem ec53842_526_1_3638 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 27090000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27090000) ec53842_526_1_673 ec53842_526_1_3158 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27090000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 27090000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 27090000) ec53842_526_1_673 ec53842_526_1_3158) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_673 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 27090000) ec53842_526_1_673 ec53842_526_1_3158

private theorem ec53842_526_1_3650 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 27090000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27090000) ec53842_526_1_673 ec53842_526_1_3158 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27090000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 27090000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 27090000) ec53842_526_1_673 ec53842_526_1_3158) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_673 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 27090000) ec53842_526_1_673 ec53842_526_1_3158

private theorem ec53842_526_1_3666 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 27090000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27090000) ec53842_526_1_673 ec53842_526_1_3158 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27090000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 27090000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27090000) ec53842_526_1_673 ec53842_526_1_3158 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 27090000) ec53842_526_1_673 ec53842_526_1_3158

private theorem ec53842_526_1_3672 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_563 :=
  ec53842_526_1_533 ec53842_526_1_563 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule ec53842_526_1_2912

private theorem ec53842_526_1_3678 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3651 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3651 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53842_526_1_3651

private theorem ec53842_526_1_3683 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_3651 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_3651 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_3651 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec53842_526_1_3651

private theorem ec53842_526_1_3686 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3651 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3651 y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_3651 (Nat.add k l) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53842_526_1_3651

private theorem ec53842_526_1_3690 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3651 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3651 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec53842_526_1_3651

private theorem ec53842_526_1_3695 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_3651 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_3651 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec53842_526_1_3651

private theorem ec53842_526_1_3706 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec53842_526_1_444 ec53842_526_1_3360 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec53842_526_1_444 ec53842_526_1_3360) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_444 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 503944) ec53842_526_1_444 ec53842_526_1_3360

private theorem ec53842_526_1_3714 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec53842_526_1_433 ec53842_526_1_3354 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec53842_526_1_433 ec53842_526_1_3354 d t :=
  ec53842_526_1_638 ec53842_526_1_3354

private theorem ec53842_526_1_3721 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec53842_526_1_433 ec53842_526_1_3354 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec53842_526_1_433 ec53842_526_1_3354) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_433 d) :=
  ec53842_526_1_750 ec53842_526_1_3354

private theorem ec53842_526_1_3726 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec53842_526_1_444 ec53842_526_1_3360 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec53842_526_1_444 ec53842_526_1_3360) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_444 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 503944) ec53842_526_1_444 ec53842_526_1_3360

private theorem ec53842_526_1_3733 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec53842_526_1_433 ec53842_526_1_3354 ec53842_526_1_433 ec53842_526_1_3354 :=
  ec53842_526_1_626 ec53842_526_1_3354

private theorem ec53842_526_1_3741 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec53842_526_1_433 ec53842_526_1_3354 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec53842_526_1_433 ec53842_526_1_3354) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_433 d) :=
  ec53842_526_1_664 ec53842_526_1_3354

private theorem ec53842_526_1_3746 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec53842_526_1_444 ec53842_526_1_3360 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec53842_526_1_444 ec53842_526_1_3360 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 503944) ec53842_526_1_444 ec53842_526_1_3360

private theorem ec53842_526_1_3755 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec53842_526_1_444 ec53842_526_1_3360 ec53842_526_1_444 ec53842_526_1_3360 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 503944) ec53842_526_1_444 ec53842_526_1_3360

private theorem ec53842_526_1_3780 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_3722 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_3722 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec53842_526_1_3722

private theorem ec53842_526_1_3789 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3722 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3722 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec53842_526_1_3722

private theorem ec53842_526_1_3796 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3722 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3722 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53842_526_1_3722

private theorem ec53842_526_1_3800 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3731 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3731 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec53842_526_1_3731

private theorem ec53842_526_1_3803 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3731 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3731 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53842_526_1_3731

private theorem ec53842_526_1_3995 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_526_1_222 ec53842_526_1_3764 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_526_1_222 ec53842_526_1_3764) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_222 d) :=
  ec53842_526_1_370 ec53842_526_1_3764

private theorem ec53842_526_1_4000 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_526_1_222 ec53842_526_1_3764 ec53842_526_1_222 ec53842_526_1_3764 :=
  ec53842_526_1_412 ec53842_526_1_3764

private theorem ec53842_526_1_4001 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_526_1_222 ec53842_526_1_3764 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_526_1_222 ec53842_526_1_3764) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_222 d) :=
  ec53842_526_1_381 ec53842_526_1_3764

private theorem ec53842_526_1_4275 :
    ∀ (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3651 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53842_526_1_335) ec53842_526_1_892 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3651 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53842_526_1_335)) (Nat.mul n ec53842_526_1_892) :=
  ec53842_526_1_3678 ec53842_526_1_335 ec53842_526_1_892

private theorem ec53842_526_1_4362 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7067404288) ec53842_526_1_435 ec53842_526_1_4125 ec53842_526_1_435 ec53842_526_1_4125 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 7067404288) ec53842_526_1_435 ec53842_526_1_4125

private theorem ec53842_526_1_4365 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7067404288) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7067404288) ec53842_526_1_435 ec53842_526_1_4125 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7067404288) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7067404288) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7067404288) ec53842_526_1_435 ec53842_526_1_4125) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_435 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 7067404288) ec53842_526_1_435 ec53842_526_1_4125

private theorem ec53842_526_1_4367 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7067404288) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7067404288) ec53842_526_1_435 ec53842_526_1_4125 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7067404288) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7067404288) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7067404288) ec53842_526_1_435 ec53842_526_1_4125) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_435 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 7067404288) ec53842_526_1_435 ec53842_526_1_4125

private theorem ec53842_526_1_4380 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7067404288) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7067404288) ec53842_526_1_435 ec53842_526_1_4125 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7067404288) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7067404288) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7067404288) ec53842_526_1_435 ec53842_526_1_4125 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 7067404288) ec53842_526_1_435 ec53842_526_1_4125

private theorem ec53842_526_1_4416 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_4376 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_4376 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec53842_526_1_4376

private theorem ec53842_526_1_4419 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_4376 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_4376 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec53842_526_1_4376

private theorem ec53842_526_1_4423 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_4376 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_4376 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53842_526_1_4376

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

private theorem ec53842_526_1_5205 :
    @LE.le Real Real.instLE ec53842_526_1_2440 ec53842_526_1_2938 :=
  ec53842_526_1_3041 ec53842_526_1_539 ec53842_526_1_2440 ec53842_526_1_3046

private theorem ec53842_526_1_5458 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27090000) ec53842_526_1_673 ec53842_526_1_3158 ec53842_526_1_401 ec53842_526_1_2324 :=
  ec53842_526_1_3666 ec53842_526_1_401 ec53842_526_1_179 ec53842_526_1_2324 ec53842_526_1_3614

private theorem ec53842_526_1_5520 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec53842_526_1_444 ec53842_526_1_3360 ec53842_526_1_221 ec53842_526_1_2757 :=
  ec53842_526_1_3746 ec53842_526_1_221 ec53842_526_1_179 ec53842_526_1_2757 ec53842_526_1_3755

private theorem ec53842_526_1_5527 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec53842_526_1_433 ec53842_526_1_3354 ec53842_526_1_216 ec53842_526_1_2776 :=
  ec53842_526_1_3714 ec53842_526_1_216 ec53842_526_1_180 ec53842_526_1_2776 ec53842_526_1_3733

private theorem ec53842_526_1_5631 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1352) ec53842_526_1_218 ec53842_526_1_2745) ec53842_526_1_335 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_218 (nat_lit 1)) :=
  ec53842_526_1_3156 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1352)) ec53842_526_1_5191

private theorem ec53842_526_1_5659 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_526_1_222 ec53842_526_1_3764 ec53842_526_1_130 ec53842_526_1_1009 :=
  ec53842_526_1_477 ec53842_526_1_3764 ec53842_526_1_130 ec53842_526_1_2938 ec53842_526_1_1009 ec53842_526_1_4000

private theorem ec53842_526_1_5821 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7067404288) ec53842_526_1_435 ec53842_526_1_4125 ec53842_526_1_200 ec53842_526_1_3747 :=
  ec53842_526_1_4380 ec53842_526_1_200 ec53842_526_1_181 ec53842_526_1_3747 ec53842_526_1_4362

private theorem ec53842_526_1_5884 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27090000) ec53842_526_1_673 ec53842_526_1_3158 ec53842_526_1_247 ec53842_526_1_1605 :=
  ec53842_526_1_3666 ec53842_526_1_247 ec53842_526_1_180 ec53842_526_1_1605 ec53842_526_1_5458

private theorem ec53842_526_1_5927 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec53842_526_1_433 ec53842_526_1_3354 ec53842_526_1_109 ec53842_526_1_928 :=
  ec53842_526_1_3714 ec53842_526_1_109 ec53842_526_1_1638 ec53842_526_1_928 ec53842_526_1_5527

private theorem ec53842_526_1_5929 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec53842_526_1_444 ec53842_526_1_3360 ec53842_526_1_141 ec53842_526_1_887 :=
  ec53842_526_1_3746 ec53842_526_1_141 ec53842_526_1_1638 ec53842_526_1_887 ec53842_526_1_5520

private theorem ec53842_526_1_6051 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27090000) ec53842_526_1_673 ec53842_526_1_3158 ec53842_526_1_79 ec53842_526_1_874 :=
  ec53842_526_1_3666 ec53842_526_1_79 ec53842_526_1_181 ec53842_526_1_874 ec53842_526_1_5884

private theorem ec53842_526_1_6108 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7067404288) ec53842_526_1_435 ec53842_526_1_4125 ec53842_526_1_62 ec53842_526_1_826 :=
  ec53842_526_1_4380 ec53842_526_1_62 ec53842_526_1_2938 ec53842_526_1_826 ec53842_526_1_5821

private theorem ec53842_526_1_6132 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 27090000) ec53842_526_1_673 ec53842_526_1_3158) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53842_526_1_335) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_673 (nat_lit 1)) :=
  ec53842_526_1_3650 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 27090000)) ec53842_526_1_6051

private theorem ec53842_526_1_6331 :
    @LT.lt Real Real.instLT ec53842_526_1_1786 ec53842_526_1_505 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 680) ec53842_526_1_306 ec53842_526_1_2741 (Nat.add ec53842_526_1_925 ec53842_526_1_728) ec53842_526_1_1786 ec53842_526_1_505 (Nat.mul (nat_lit 10) ec53842_526_1_670) (Nat.mul (nat_lit 7) ec53842_526_1_482) (ec53842_526_1_3209 ec53842_526_1_1638 ec53842_526_1_670 (nat_lit 10) (ec53842_526_1_3142 ec53842_526_1_1 ec53842_526_1_1638 ec53842_526_1_908 ec53842_526_1_3155)) (ec53842_526_1_3254 ec53842_526_1_335 ec53842_526_1_482 (nat_lit 7) (ec53842_526_1_3154 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec53842_526_1_5185)) (nat_lit 9) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53842_526_1_3152 ec53842_526_1_1818 ec53842_526_1_569 ec53842_526_1_925 ec53842_526_1_728 (ec53842_526_1_3254 ec53842_526_1_1638 ec53842_526_1_651 (nat_lit 100) (ec53842_526_1_3154 ec53842_526_1_1 ec53842_526_1_1638 ec53842_526_1_908 ec53842_526_1_3155)) (ec53842_526_1_3209 ec53842_526_1_335 ec53842_526_1_385 (nat_lit 70) (ec53842_526_1_3142 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec53842_526_1_5185)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2)

private theorem ec53842_526_1_6338 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_1576 :=
  ec53842_526_1_420 ec53842_526_1_2687 (Nat.add ec53842_526_1_1044 ec53842_526_1_1525) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_1576 (nat_lit 0) ec53842_526_1_730 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec53842_526_1_3044) (ec53842_526_1_3045 ec53842_526_1_94 ec53842_526_1_1576 ec53842_526_1_926 ec53842_526_1_3055) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec53842_526_1_3044 ec53842_526_1_1044 ec53842_526_1_1525 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec53842_526_1_3044 ec53842_526_1_653 Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53842_526_1_3044 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 (nat_lit 0) ec53842_526_1_457 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec53842_526_1_3044) (ec53842_526_1_3056 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) ec53842_526_1_5108) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec53842_526_1_3044 ec53842_526_1_515 ec53842_526_1_1576 ec53842_526_1_661 ec53842_526_1_752 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53842_526_1_3044 ec53842_526_1_335 ec53842_526_1_418 (nat_lit 2) (ec53842_526_1_3045 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) ec53842_526_1_5108)) (ec53842_526_1_3056 ec53842_526_1_94 ec53842_526_1_1576 ec53842_526_1_926 ec53842_526_1_3055) ec53842_526_1_2354))

private theorem ec53842_526_1_6342 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_1638 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 676) ec53842_526_1_214 ec53842_526_1_2717 (Nat.add ec53842_526_1_1028 ec53842_526_1_1618) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_1638 (nat_lit 0) (ec53842_526_1_362 ec53842_526_1_149) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec53842_526_1_3150) (ec53842_526_1_3148 ec53842_526_1_149 ec53842_526_1_1638 ec53842_526_1_898 ec53842_526_1_3165) (nat_lit 99) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec53842_526_1_3150 ec53842_526_1_1028 ec53842_526_1_1618 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec53842_526_1_3150 ec53842_526_1_693 Bool.false (nat_lit 68) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec53842_526_1_3150 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 (nat_lit 0) ec53842_526_1_368 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec53842_526_1_3150) (ec53842_526_1_3162 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676)) ec53842_526_1_5193) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53842_526_1_3150 ec53842_526_1_561 ec53842_526_1_1818 ec53842_526_1_743 ec53842_526_1_843 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53842_526_1_3150 ec53842_526_1_335 ec53842_526_1_417 (nat_lit 69) (ec53842_526_1_3148 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676)) ec53842_526_1_5193)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec53842_526_1_3150 ec53842_526_1_1638 ec53842_526_1_748 (nat_lit 100) (ec53842_526_1_3162 ec53842_526_1_149 ec53842_526_1_1638 ec53842_526_1_898 ec53842_526_1_3165)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1))

private theorem ec53842_526_1_6344 :
    @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_1638 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_1638 ec53842_526_1_6342

private theorem ec53842_526_1_6360 :
    @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) ec53842_526_1_335) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) ec53842_526_1_1638) :=
  ec53842_526_1_318 ec53842_526_1_335 ec53842_526_1_1638 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1352) ec53842_526_1_218 ec53842_526_1_2745 (Nat.add ec53842_526_1_1861 ec53842_526_1_1039) ec53842_526_1_335 ec53842_526_1_1778 ec53842_526_1_466 (Nat.mul (nat_lit 2) ec53842_526_1_708) ec53842_526_1_5631 (ec53842_526_1_3190 ec53842_526_1_1638 ec53842_526_1_708 (nat_lit 2) (ec53842_526_1_3153 ec53842_526_1_15 ec53842_526_1_1638 ec53842_526_1_969 ec53842_526_1_3145)) (nat_lit 99) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec53842_526_1_3141 ec53842_526_1_1861 ec53842_526_1_1039 Bool.true Bool.true (ec53842_526_1_3196 ec53842_526_1_1648 Bool.true (nat_lit 1) (ec53842_526_1_3244 ec53842_526_1_561 ec53842_526_1_1818 ec53842_526_1_629 ec53842_526_1_1003 (ec53842_526_1_3190 ec53842_526_1_335 ec53842_526_1_437 (nat_lit 69) (ec53842_526_1_3153 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1352)) ec53842_526_1_5191)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec53842_526_1_3141 ec53842_526_1_1638 ec53842_526_1_600 (nat_lit 100) (ec53842_526_1_3156 ec53842_526_1_15 ec53842_526_1_1638 ec53842_526_1_969 ec53842_526_1_3145)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1)) (ec53842_526_1_3196 ec53842_526_1_674 Bool.true (nat_lit 37) (ec53842_526_1_3244 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 (nat_lit 0) ec53842_526_1_466 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec53842_526_1_3141) ec53842_526_1_5631 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))))

private theorem ec53842_526_1_6369 :
    @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_2938 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_2938 (ec53842_526_1_367 ec53842_526_1_3764 ec53842_526_1_2437 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_2938 (nat_lit 0) ec53842_526_1_604 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec53842_526_1_4003) (ec53842_526_1_4001 ec53842_526_1_130 ec53842_526_1_2938 ec53842_526_1_1009 ec53842_526_1_4000) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec53842_526_1_4003 ec53842_526_1_1032 ec53842_526_1_1550 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec53842_526_1_4003 ec53842_526_1_589 Bool.true (nat_lit 1048575) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53842_526_1_4003 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 (nat_lit 0) ec53842_526_1_438 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec53842_526_1_4003) (ec53842_526_1_3995 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) ec53842_526_1_5659) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec53842_526_1_4003 ec53842_526_1_512 ec53842_526_1_2938 ec53842_526_1_598 ec53842_526_1_592 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53842_526_1_4003 ec53842_526_1_335 ec53842_526_1_492 (nat_lit 1048576) (ec53842_526_1_4001 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) ec53842_526_1_5659)) (ec53842_526_1_3995 ec53842_526_1_130 ec53842_526_1_2938 ec53842_526_1_1009 ec53842_526_1_4000) (ec53842_526_1_3080 ec53842_526_1_335 (ec53842_526_1_3048 ec53842_526_1_539 ec53842_526_1_2440 ec53842_526_1_3046)).1)))

private theorem ec53842_526_1_6381 :
    @LT.lt Real Real.instLT ec53842_526_1_542 ec53842_526_1_344 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 503944) ec53842_526_1_444 ec53842_526_1_3360 (Nat.add ec53842_526_1_2140 ec53842_526_1_2429) ec53842_526_1_542 ec53842_526_1_344 (Nat.mul (nat_lit 20493) ec53842_526_1_719) (Nat.mul (nat_lit 12800) ec53842_526_1_1212) (ec53842_526_1_3789 ec53842_526_1_335 ec53842_526_1_719 (nat_lit 20493) (ec53842_526_1_3726 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec53842_526_1_5929)) (ec53842_526_1_3796 ec53842_526_1_179 ec53842_526_1_1212 (nat_lit 12800) (ec53842_526_1_3706 ec53842_526_1_221 ec53842_526_1_179 ec53842_526_1_2757 ec53842_526_1_3755)) (nat_lit 1) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec53842_526_1_3722 ec53842_526_1_2140 ec53842_526_1_2429 Bool.true Bool.false (ec53842_526_1_3780 ec53842_526_1_1891 Bool.true (nat_lit 593) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53842_526_1_3722 ec53842_526_1_561 ec53842_526_1_1818 ec53842_526_1_929 ec53842_526_1_1123 (ec53842_526_1_3796 ec53842_526_1_335 ec53842_526_1_582 (nat_lit 69) (ec53842_526_1_3706 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec53842_526_1_5929)) (ec53842_526_1_3789 ec53842_526_1_1638 ec53842_526_1_828 (nat_lit 100) (ec53842_526_1_3726 ec53842_526_1_141 ec53842_526_1_1638 ec53842_526_1_887 ec53842_526_1_5520)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1)) (ec53842_526_1_3780 ec53842_526_1_2254 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec53842_526_1_3722 ec53842_526_1_1808 ec53842_526_1_333 ec53842_526_1_1100 ec53842_526_1_1271 (ec53842_526_1_3796 ec53842_526_1_1638 ec53842_526_1_943 (nat_lit 594) (ec53842_526_1_3706 ec53842_526_1_141 ec53842_526_1_1638 ec53842_526_1_887 ec53842_526_1_5520)) (ec53842_526_1_3789 ec53842_526_1_179 ec53842_526_1_1064 (nat_lit 256) (ec53842_526_1_3726 ec53842_526_1_221 ec53842_526_1_179 ec53842_526_1_2757 ec53842_526_1_3755)) ec53842_526_1_1053)))

private theorem ec53842_526_1_6393 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_4376 (Nat.add ec53842_526_1_1001 ec53842_526_1_1269) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53842_526_1_4376 ec53842_526_1_564 ec53842_526_1_332 ec53842_526_1_1001 ec53842_526_1_1269 (ec53842_526_1_4423 ec53842_526_1_335 ec53842_526_1_721 (nat_lit 1173) (ec53842_526_1_4367 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7067404288)) ec53842_526_1_6108)) (ec53842_526_1_4416 ec53842_526_1_181 ec53842_526_1_1113 (nat_lit 512) (ec53842_526_1_4365 ec53842_526_1_200 ec53842_526_1_181 ec53842_526_1_3747 ec53842_526_1_4362)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 27090000) ec53842_526_1_673 ec53842_526_1_3158 (Nat.add ec53842_526_1_2564 ec53842_526_1_4691) ec53842_526_1_564 ec53842_526_1_332 (Nat.mul (nat_lit 1173) ec53842_526_1_922) (Nat.mul (nat_lit 512) ec53842_526_1_1101) (ec53842_526_1_3690 ec53842_526_1_335 ec53842_526_1_922 (nat_lit 1173) (ec53842_526_1_3638 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 27090000)) ec53842_526_1_6051)) (ec53842_526_1_3678 ec53842_526_1_181 ec53842_526_1_1101 (nat_lit 512) (ec53842_526_1_3650 ec53842_526_1_79 ec53842_526_1_181 ec53842_526_1_874 ec53842_526_1_5884)) (nat_lit 2499) (@Eq.refl Bool Bool.true) (ec53842_526_1_3683 ec53842_526_1_2564 ec53842_526_1_4691 Bool.true Bool.true (ec53842_526_1_3695 ec53842_526_1_2391 Bool.true (nat_lit 12799) (ec53842_526_1_3686 ec53842_526_1_561 ec53842_526_1_361 ec53842_526_1_1137 ec53842_526_1_1483 (ec53842_526_1_4275 (nat_lit 69) ec53842_526_1_6132) (ec53842_526_1_3690 ec53842_526_1_180 ec53842_526_1_1306 (nat_lit 100) (ec53842_526_1_3638 ec53842_526_1_247 ec53842_526_1_180 ec53842_526_1_1605 ec53842_526_1_5458)) (ec53842_526_1_676 ec53842_526_1_3354 (Nat.add ec53842_526_1_1874 ec53842_526_1_2143) ec53842_526_1_561 ec53842_526_1_361 ec53842_526_1_942 (Nat.mul (nat_lit 100) ec53842_526_1_1162) (ec53842_526_1_3800 ec53842_526_1_335 ec53842_526_1_616 (nat_lit 69) (ec53842_526_1_3721 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec53842_526_1_5927)) (ec53842_526_1_3803 ec53842_526_1_180 ec53842_526_1_1162 (nat_lit 100) (ec53842_526_1_3741 ec53842_526_1_216 ec53842_526_1_180 ec53842_526_1_2776 ec53842_526_1_3733)) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec53842_526_1_3731 ec53842_526_1_1874 ec53842_526_1_2143 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53842_526_1_3731 ec53842_526_1_561 ec53842_526_1_1818 ec53842_526_1_959 ec53842_526_1_1178 (ec53842_526_1_3803 ec53842_526_1_335 ec53842_526_1_734 (nat_lit 69) (ec53842_526_1_3741 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec53842_526_1_5927)) (ec53842_526_1_3800 ec53842_526_1_1638 ec53842_526_1_991 (nat_lit 100) (ec53842_526_1_3721 ec53842_526_1_109 ec53842_526_1_1638 ec53842_526_1_928 ec53842_526_1_5527)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec53842_526_1_3731 ec53842_526_1_1967 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec53842_526_1_3731 ec53842_526_1_1638 ec53842_526_1_180 ec53842_526_1_821 ec53842_526_1_1058 (ec53842_526_1_3741 ec53842_526_1_109 ec53842_526_1_1638 ec53842_526_1_928 ec53842_526_1_5527) (ec53842_526_1_3721 ec53842_526_1_216 ec53842_526_1_180 ec53842_526_1_2776 ec53842_526_1_3733) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false))))))) (ec53842_526_1_3683 ec53842_526_1_2693 ec53842_526_1_3521 Bool.true Bool.false (ec53842_526_1_3695 ec53842_526_1_2554 Bool.true (nat_lit 99) (ec53842_526_1_3686 ec53842_526_1_542 ec53842_526_1_344 ec53842_526_1_1173 ec53842_526_1_1589 (ec53842_526_1_4275 (nat_lit 20493) ec53842_526_1_6132) (ec53842_526_1_3690 ec53842_526_1_179 ec53842_526_1_1448 (nat_lit 12800) (ec53842_526_1_3638 ec53842_526_1_401 ec53842_526_1_179 ec53842_526_1_2324 ec53842_526_1_3614)) ec53842_526_1_6381)) (ec53842_526_1_3695 ec53842_526_1_3415 Bool.false (nat_lit 1279999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec53842_526_1_3651 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec53842_526_1_347 ec53842_526_1_179) ec53842_526_1_181 ec53842_526_1_2620 ec53842_526_1_1073 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM ec53842_526_1_3651 ec53842_526_1_347 ec53842_526_1_179 ec53842_526_1_1487 ec53842_526_1_1382 (ec53842_526_1_3678 ec53842_526_1_180 ec53842_526_1_1264 (nat_lit 1) (ec53842_526_1_3650 ec53842_526_1_247 ec53842_526_1_180 ec53842_526_1_1605 ec53842_526_1_5458)) (ec53842_526_1_3650 ec53842_526_1_401 ec53842_526_1_179 ec53842_526_1_2324 ec53842_526_1_3614)) (ec53842_526_1_3638 ec53842_526_1_79 ec53842_526_1_181 ec53842_526_1_874 ec53842_526_1_5884) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 10) (nat_lit 1) (nat_lit 2) (nat_lit 5) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true)))))))

private theorem ec53842_526_1_6394 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_4376 (Nat.mul (Nat.succ (nat_lit 1048575)) ec53842_526_1_2062) Bool.true :=
  ec53842_526_1_4419 ec53842_526_1_2062 Bool.true (nat_lit 1048575) ec53842_526_1_6393

private theorem ec53842_526_1_6396 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_4376 ec53842_526_1_2281 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_4376 (Nat.add ec53842_526_1_2265 ec53842_526_1_2281) (Bool.or Bool.true Bool.false) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec53842_526_1_4376 ec53842_526_1_2265 ec53842_526_1_2281 Bool.true Bool.false ec53842_526_1_6394

private theorem ec53842_526_1_6402 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_4376 (Nat.add ec53842_526_1_2265 ec53842_526_1_2281) (Bool.or Bool.true Bool.false) :=
  ec53842_526_1_6396 (ec53842_526_1_4419 ec53842_526_1_2079 Bool.false (nat_lit 511) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec53842_526_1_4376 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec53842_526_1_181) ec53842_526_1_2938 ec53842_526_1_1308 ec53842_526_1_817 (ec53842_526_1_4423 ec53842_526_1_181 ec53842_526_1_1109 (nat_lit 1048576) (ec53842_526_1_4367 ec53842_526_1_200 ec53842_526_1_181 ec53842_526_1_3747 ec53842_526_1_4362)) (ec53842_526_1_4365 ec53842_526_1_62 ec53842_526_1_2938 ec53842_526_1_826 ec53842_526_1_5821) (ec53842_526_1_3080 ec53842_526_1_181 (ec53842_526_1_3041 ec53842_526_1_1989 ec53842_526_1_314 ec53842_526_1_5205)).1))

private theorem ec53842_526_1_6414 :
    @LT.lt Real Real.instLT ec53842_526_1_509 ec53842_526_1_2938 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 7067404288) ec53842_526_1_435 ec53842_526_1_4125 (Nat.add ec53842_526_1_2265 ec53842_526_1_2281) ec53842_526_1_509 ec53842_526_1_2938 (Nat.mul (nat_lit 2402304) ec53842_526_1_606) (ec53842_526_1_531 ec53842_526_1_62) (ec53842_526_1_4416 ec53842_526_1_335 ec53842_526_1_606 (nat_lit 2402304) (ec53842_526_1_4365 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7067404288)) ec53842_526_1_6108)) (ec53842_526_1_4367 ec53842_526_1_62 ec53842_526_1_2938 ec53842_526_1_826 ec53842_526_1_5821) (nat_lit 511) (@Eq.refl Bool Bool.true) ec53842_526_1_6402

private theorem ec53842_526_1_6435 :
    ∀ (s n : Nat), @Even Nat instAddNat n → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) n)) (@LT.lt Real Real.instLT (ec53842_526_1_140 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) n)) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec53842_526_1_140 s)

private theorem ec53842_526_1_6438 :
    ∀ (s : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) s ec53842_526_1_272)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast s) ec53842_526_1_272) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow s ec53842_526_1_272

private theorem ec53842_526_1_6441 :
    ∀ (s : Nat) (B : Real), @Eq Real (OAI.NumberTheory.Transcendence.LoopD.overhead s B) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast s) (@OfNat.ofNat Nat (nat_lit 25000) (instOfNatNat (nat_lit 25000))))) B) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.LoopD.overhead_def s B

private theorem ec53842_526_1_6454 :
    ∀ (s : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) s ec53842_526_1_260)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast s) ec53842_526_1_260) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow s ec53842_526_1_260

private theorem ec53842_526_1_6458 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec53842_526_1_64 (ec53842_526_1_233 (ec53842_526_1_233 ec53842_526_1_6006 (ec53842_526_1_4754 (ec53842_526_1_271 ec53842_526_1_3372 ec53842_526_1_3655))) (ec53842_526_1_233 (ec53842_526_1_4751 ec53842_526_1_4657) (ec53842_526_1_4751 ec53842_526_1_5352))) s :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ genericMarker.1.2.1.2

private theorem ec53842_526_1_6462 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec53842_526_1_64 (ec53842_526_1_233 ec53842_526_1_6006 (ec53842_526_1_4754 (ec53842_526_1_271 ec53842_526_1_3372 ec53842_526_1_3655))) s :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ (ec53842_526_1_6458 s genericMarker).1

private theorem ec53842_526_1_6499 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec53842_526_1_64 (ec53842_526_1_4754 (ec53842_526_1_271 ec53842_526_1_3372 ec53842_526_1_3655)) s :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ (ec53842_526_1_6462 s genericMarker).2

private theorem ec53842_526_1_6506 :
    ∀ (s : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) ec53842_526_1_234 (ec53842_526_1_6436 s))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast ec53842_526_1_234) (ec53842_526_1_6436 s)) :=
  fun (s : Nat) ↦ ec53842_526_1_312 (ec53842_526_1_6436 s)

private theorem ec53842_526_1_6517 :
    ∀ (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_335) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B) :=
  fun (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ ec53842_526_1_545 B hB OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

private theorem ec53842_526_1_6539 :
    ∀ (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero B :=
  fun (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ ec53842_526_1_533 B OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule hB

private theorem ec53842_526_1_6543 :
    ∀ (s n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_140 s)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LE.le Real Real.instLE (ec53842_526_1_140 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec53842_526_1_140 s)

private theorem ec53842_526_1_6548 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_520 → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_520 (ec53842_526_1_6436 s))) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_520 (ec53842_526_1_6436 s))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec53842_526_1_6436 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_520))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (ec53842_526_1_6436 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_520 (ec53842_526_1_6436 s)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_520 → @LE.le Real Real.instLE ec53842_526_1_520 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec53842_526_1_6436 s)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_520 (ec53842_526_1_6436 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (s : Nat) ↦ (ec53842_526_1_765 (ec53842_526_1_6436 s)).2

private theorem ec53842_526_1_6549 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_506 → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_506 s)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_506 s)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast s) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_506))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_506 s) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_506 → @LE.le Real Real.instLE ec53842_526_1_506 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast s) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_506 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (s : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.pow_rules Bool.false ec53842_526_1_506 s).2

private theorem ec53842_526_1_6552 :
    ∀ (s : Nat) (y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_526_1_6537 s)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_526_1_6537 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec53842_526_1_6537 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) y) :=
  fun (s : Nat) ↦ ec53842_526_1_316 (ec53842_526_1_6537 s)

private theorem ec53842_526_1_6555 :
    ∀ (s : Nat) (B : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_1604 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_1604 s) B)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_1604 s) → @LT.lt Real Real.instLT B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_1604 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_526_1_1604 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_1604 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_526_1_1604 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_1604 s) B)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_1604 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_1604 s) B)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_1604 s) → @LE.le Real Real.instLE B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_1604 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_526_1_1604 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_1604 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_526_1_1604 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_1604 s) B)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_1604 s) → @LE.le Real Real.instLE (ec53842_526_1_1604 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_1604 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LE.le Real Real.instLE B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_1604 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_1604 s) B) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_1604 s) B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_1604 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_1604 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_1604 s) B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_1604 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B))))))))))))) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec53842_526_1_1604 s) B

private theorem ec53842_526_1_6556 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec53842_526_1_6537 s))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec53842_526_1_6537 s))) (ec53842_526_1_6537 s)) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec53842_526_1_6537 s)

private theorem ec53842_526_1_6559 :
    ∀ (s : Nat) (y a b c : Real), @Eq Real (ec53842_526_1_6528 s) a → @Eq Real y b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6528 s) y) c :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec53842_526_1_6528 s)

private theorem ec53842_526_1_6560 :
    ∀ (s : Nat), @Eq Real (ec53842_526_1_6473 s) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6473 s) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec53842_526_1_6473 s)

private theorem ec53842_526_1_6570 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_1638 → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6472 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6472 s))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_1638 → @LT.lt Real Real.instLT (ec53842_526_1_6472 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6472 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT ec53842_526_1_1638 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6472 s) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6472 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT ec53842_526_1_1638 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec53842_526_1_6472 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6472 s))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_1638 → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6472 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6472 s))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_1638 → @LE.le Real Real.instLE (ec53842_526_1_6472 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6472 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE ec53842_526_1_1638 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6472 s) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6472 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE ec53842_526_1_1638 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec53842_526_1_6472 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6472 s))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_1638 → @LE.le Real Real.instLE ec53842_526_1_1638 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6472 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6472 s) → @LE.le Real Real.instLE (ec53842_526_1_6472 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6472 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6472 s)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6472 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_1638) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6472 s)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6472 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6472 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_1638) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6472 s)))))))))))))) :=
  fun (s : Nat) ↦ ec53842_526_1_1781 (ec53842_526_1_6472 s)

private theorem ec53842_526_1_6582 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_786 → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) ec53842_526_1_786)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LT.lt Real Real.instLT ec53842_526_1_786 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) ec53842_526_1_786) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_526_1_140 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_786 → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) ec53842_526_1_786) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_526_1_140 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT ec53842_526_1_786 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) ec53842_526_1_786)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_786 → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) ec53842_526_1_786)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LE.le Real Real.instLE ec53842_526_1_786 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) ec53842_526_1_786) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_526_1_140 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_786 → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) ec53842_526_1_786) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_526_1_140 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE ec53842_526_1_786 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) ec53842_526_1_786)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LE.le Real Real.instLE (ec53842_526_1_140 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) ec53842_526_1_786) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_786 → @LE.le Real Real.instLE ec53842_526_1_786 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) ec53842_526_1_786) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) ec53842_526_1_786) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) ec53842_526_1_786)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_140 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_786))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) ec53842_526_1_786) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) ec53842_526_1_786)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_140 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_786))))))))))))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec53842_526_1_140 s) ec53842_526_1_786

private theorem ec53842_526_1_6587 :
    ∀ (s : Nat), @Eq Real (ec53842_526_1_6528 s) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6528 s) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec53842_526_1_6528 s)

private theorem ec53842_526_1_6591 :
    ∀ (s : Nat) (p : Nat.Primes), ec53842_526_1_45 (ec53842_526_1_251 p) s → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (ec53842_526_1_251 p)) (@Nat.cast Real Real.instNatCast s) :=
  fun (s : Nat) (p : Nat.Primes) (hp : ec53842_526_1_45 (ec53842_526_1_251 p) s) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (ec53842_526_1_251 p) s hp

private theorem ec53842_526_1_6595 :
    ∀ (s : Nat), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec53842_526_1_6535 s))) (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec53842_526_1_6535 s)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@Nat.cast Real Real.instNatCast (ec53842_526_1_6535 s))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec53842_526_1_6535 s)

private theorem ec53842_526_1_6612 :
    ∀ (s : Nat) (a b c : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6528 s) b)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6528 s) c) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec53842_526_1_6528 s)

private theorem ec53842_526_1_6620 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_506 s)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast s) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_506)) :=
  fun (s : Nat) ↦ (ec53842_526_1_6549 s).2.1

private theorem ec53842_526_1_6623 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec53842_526_1_6537 s))) (ec53842_526_1_6537 s) :=
  fun (s : Nat) ↦ (ec53842_526_1_6556 s).2

private theorem ec53842_526_1_6624 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_786 → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) ec53842_526_1_786) :=
  fun (s : Nat) ↦ (ec53842_526_1_6582 s).1

private theorem ec53842_526_1_6625 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_520 (ec53842_526_1_6436 s))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec53842_526_1_6436 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_520)) :=
  fun (s : Nat) ↦ (ec53842_526_1_6548 s).2.1

private theorem ec53842_526_1_6626 :
    ∀ (s : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec53842_526_1_6535 s)) :=
  fun (s : Nat) ↦ (ec53842_526_1_6595 s).1

private theorem ec53842_526_1_6640 :
    ∀ (s : Nat) (b c : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_335 b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6528 s) ec53842_526_1_335) b) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6528 s) c) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec53842_526_1_6528 s) ec53842_526_1_335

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

private theorem ec53842_526_1_6745 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6472 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6472 s)) :=
  fun (s : Nat) ↦ (ec53842_526_1_6570 s).1 ec53842_526_1_6342

private theorem ec53842_526_1_6746 :
    ∀ (s : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_253) :=
  fun (s : Nat) ↦ (ec53842_526_1_6435 s ec53842_526_1_253 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 12500))).1

private theorem ec53842_526_1_6785 :
    ∀ (s : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6523 s) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6523 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6523 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (s : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec53842_526_1_6523 s)).2.1

private theorem ec53842_526_1_6800 :
    ∀ (s : Nat), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_786 → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) ec53842_526_1_786)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LE.le Real Real.instLE ec53842_526_1_786 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) ec53842_526_1_786) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_526_1_140 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_786 → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) ec53842_526_1_786) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_526_1_140 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE ec53842_526_1_786 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) ec53842_526_1_786)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LE.le Real Real.instLE (ec53842_526_1_140 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) ec53842_526_1_786) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_786 → @LE.le Real Real.instLE ec53842_526_1_786 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) ec53842_526_1_786) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) ec53842_526_1_786) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) ec53842_526_1_786)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_140 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_786))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) ec53842_526_1_786) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) ec53842_526_1_786)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_140 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_786))))))))) :=
  fun (s : Nat) ↦ (ec53842_526_1_6582 s).2.2.2.2

private theorem ec53842_526_1_6818 :
    ∀ (s : Nat) (p : Nat.Primes) (a b c : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) b)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) c) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec53842_526_1_6764 s p)

private theorem ec53842_526_1_6834 :
    ∀ (s : Nat) (B y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_526_1_6802 s B)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_526_1_6802 s B))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec53842_526_1_6802 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 2) y) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_353 (ec53842_526_1_6802 s B)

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

private theorem ec53842_526_1_6867 :
    ∀ (s : Nat) (B : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6563 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6563 s) B)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6563 s) → @LT.lt Real Real.instLT B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6563 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_526_1_6563 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6563 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_526_1_6563 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6563 s) B)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6563 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6563 s) B)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6563 s) → @LE.le Real Real.instLE B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6563 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_526_1_6563 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6563 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_526_1_6563 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6563 s) B)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6563 s) → @LE.le Real Real.instLE (ec53842_526_1_6563 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6563 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LE.le Real Real.instLE B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6563 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6563 s) B) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6563 s) B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6563 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6563 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6563 s) B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6563 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B))))))))))))) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec53842_526_1_6563 s) B

private theorem ec53842_526_1_6872 :
    ∀ (p : Nat.Primes), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast ec53842_526_1_234) (@Nat.cast Real Real.instNatCast (ec53842_526_1_251 p)) :=
  fun (p : Nat.Primes) ↦ ec53842_526_1_320 (ec53842_526_1_251 p) (@Nat.Prime.two_le (ec53842_526_1_251 p) (ec53842_526_1_273 p))

private theorem ec53842_526_1_6901 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_272)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_272)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53842_526_1_272 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_140 s)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LE.le Real Real.instLE (ec53842_526_1_140 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_272) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (s : Nat) ↦ (ec53842_526_1_6543 s ec53842_526_1_272 (@Eq.refl Bool Bool.true)).2

private theorem ec53842_526_1_6903 :
    ∀ (s : Nat) (p : Nat.Primes), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6444 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_6444 p) (ec53842_526_1_6449 s))) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_6444 p) (ec53842_526_1_6449 s))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec53842_526_1_6449 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6444 p)))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (ec53842_526_1_6449 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_6444 p) (ec53842_526_1_6449 s)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6444 p) → @LE.le Real Real.instLE (ec53842_526_1_6444 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec53842_526_1_6449 s)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_6444 p) (ec53842_526_1_6449 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (s : Nat) (p : Nat.Primes) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.pow_rules Bool.false (ec53842_526_1_6444 p) (ec53842_526_1_6449 s)).2

private theorem ec53842_526_1_6905 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_253)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_253)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53842_526_1_253 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_140 s)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LE.le Real Real.instLE (ec53842_526_1_140 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_253) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (s : Nat) ↦ (ec53842_526_1_6543 s ec53842_526_1_253 (@Eq.refl Bool Bool.true)).2

private theorem ec53842_526_1_6909 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_260)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_260)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53842_526_1_260 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_140 s)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LE.le Real Real.instLE (ec53842_526_1_140 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_260) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (s : Nat) ↦ (ec53842_526_1_6543 s ec53842_526_1_260 (@Eq.refl Bool Bool.true)).2

private theorem ec53842_526_1_6925 :
    ∀ (s : Nat) (B y : Real), @LT.lt Real Real.instLT (ec53842_526_1_6802 s B) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6802 s B) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6802 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec53842_526_1_6802 s B)

private theorem ec53842_526_1_6926 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_260) :=
  fun (s : Nat) ↦ (ec53842_526_1_6909 s).1

private theorem ec53842_526_1_6934 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_272) :=
  fun (s : Nat) ↦ (ec53842_526_1_6901 s).1

private theorem ec53842_526_1_6948 :
    ∀ (s : Nat) (p : Nat.Primes) (y : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6764 s p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) y)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6764 s p) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_526_1_6764 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_526_1_6764 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6764 s p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6764 s p) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_526_1_6764 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_526_1_6764 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6764 s p) → @LE.le Real Real.instLE (ec53842_526_1_6764 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) y) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6764 s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6764 s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))))))))))))) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec53842_526_1_6764 s p)

private theorem ec53842_526_1_6951 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_253) :=
  fun (s : Nat) ↦ (ec53842_526_1_6905 s).1

private theorem ec53842_526_1_6954 :
    ∀ (s : Nat) (p : Nat.Primes) (b c : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_335 b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) ec53842_526_1_335) b) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) c) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec53842_526_1_6764 s p) ec53842_526_1_335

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

private theorem ec53842_526_1_7028 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) ec53842_526_1_786) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) ec53842_526_1_786)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_140 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_786)) :=
  fun (s : Nat) ↦ (ec53842_526_1_6800 s).2.2.2.2.2.2.1

private theorem ec53842_526_1_7035 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6472 s)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6472 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_1638) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6472 s))) :=
  fun (s : Nat) ↦ (ec53842_526_1_6570 s).2.2.2.2.2.2.2.2.2.2.1

private theorem ec53842_526_1_7040 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Nat (ec53842_526_1_6447 p (OAI.NumberTheory.Transcendence.MixedTate.Kalman.digits s)) (ec53842_526_1_6447 p (ec53842_526_1_6449 s)) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @ec53842_526_1_71 (OAI.NumberTheory.Transcendence.MixedTate.Kalman.digits s) (ec53842_526_1_6449 s) (ec53842_526_1_6447 p) (OAI.NumberTheory.Transcendence.MixedTate.Kalman.digits_def s)

private theorem ec53842_526_1_7076 :
    ∀ (s : Nat) (p : Nat.Primes), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6554 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6516 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6554 p) (ec53842_526_1_6516 s))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6554 p) → @LT.lt Real Real.instLT (ec53842_526_1_6516 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6554 p) (ec53842_526_1_6516 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_526_1_6554 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6516 s) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6554 p) (ec53842_526_1_6516 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_526_1_6554 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec53842_526_1_6516 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6554 p) (ec53842_526_1_6516 s))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6554 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6516 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6554 p) (ec53842_526_1_6516 s))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6554 p) → @LE.le Real Real.instLE (ec53842_526_1_6516 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6554 p) (ec53842_526_1_6516 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_526_1_6554 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6516 s) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6554 p) (ec53842_526_1_6516 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_526_1_6554 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec53842_526_1_6516 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6554 p) (ec53842_526_1_6516 s))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6554 p) → @LE.le Real Real.instLE (ec53842_526_1_6554 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6554 p) (ec53842_526_1_6516 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6516 s) → @LE.le Real Real.instLE (ec53842_526_1_6516 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6554 p) (ec53842_526_1_6516 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6554 p) (ec53842_526_1_6516 s)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6554 p) (ec53842_526_1_6516 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6554 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6516 s)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6554 p) (ec53842_526_1_6516 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6554 p) (ec53842_526_1_6516 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6554 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6516 s)))))))))))))) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec53842_526_1_6554 p) (ec53842_526_1_6516 s)

private theorem ec53842_526_1_7145 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ec53842_526_1_3146 (ec53842_526_1_140 s) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ @id (ec53842_526_1_3146 (ec53842_526_1_140 s)) (@ec53842_526_1_262 ec53842_526_1_3372 ec53842_526_1_3655 s (ec53842_526_1_6499 s genericMarker).2)

private theorem ec53842_526_1_7150 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (ec53842_526_1_6719 s p) (ec53842_526_1_6725 s))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec53842_526_1_6719 s p)) (@Nat.cast Real Real.instNatCast (ec53842_526_1_6725 s))) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul (ec53842_526_1_6719 s p) (ec53842_526_1_6725 s)

private theorem ec53842_526_1_7151 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_526_1_6747 s)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_526_1_6747 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_526_1_6607 s))) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec53842_526_1_6747 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) (ec53842_526_1_6607 s)) :=
  fun (s : Nat) ↦ ec53842_526_1_316 (ec53842_526_1_6747 s) (ec53842_526_1_6607 s)

private theorem ec53842_526_1_7160 :
    ∀ (p : Nat.Primes), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6444 p) :=
  fun (p : Nat.Primes) ↦ ec53842_526_1_1679 (ec53842_526_1_6444 p) ec53842_526_1_6338 (ec53842_526_1_6872 p)

private theorem ec53842_526_1_7171 :
    ∀ (p : Nat.Primes), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_1576) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6444 p)) :=
  fun (p : Nat.Primes) ↦ ec53842_526_1_1678 (ec53842_526_1_6444 p) (ec53842_526_1_6872 p) ec53842_526_1_6338

private theorem ec53842_526_1_7181 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6537 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6537 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (s : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec53842_526_1_6537 s)).2.1 (ec53842_526_1_6746 s)

private theorem ec53842_526_1_7217 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 96094800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 96094800) ec53842_526_1_642 (ec53842_526_1_7120 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 96094800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 96094800) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 96094800) ec53842_526_1_642 (ec53842_526_1_7120 s) d t :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 96094800) ec53842_526_1_642 (ec53842_526_1_7120 s)

private theorem ec53842_526_1_7222 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6607 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6526 s)) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec53842_526_1_6607 s) (ec53842_526_1_6526 s) (ec53842_526_1_6506 s)

private theorem ec53842_526_1_7226 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 96094800) ec53842_526_1_642 (ec53842_526_1_7120 s) ec53842_526_1_642 (ec53842_526_1_7120 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 96094800) ec53842_526_1_642 (ec53842_526_1_7120 s)

private theorem ec53842_526_1_7236 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 96094800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 96094800) ec53842_526_1_642 (ec53842_526_1_7120 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 96094800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 96094800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 96094800) ec53842_526_1_642 (ec53842_526_1_7120 s)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_642 d) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 96094800) ec53842_526_1_642 (ec53842_526_1_7120 s)

private theorem ec53842_526_1_7263 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 96094800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 96094800) ec53842_526_1_642 (ec53842_526_1_7120 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 96094800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 96094800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 96094800) ec53842_526_1_642 (ec53842_526_1_7120 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_642 d) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 96094800) ec53842_526_1_642 (ec53842_526_1_7120 s)

private theorem ec53842_526_1_7264 :
    ∀ (s : Nat) (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_1604 s) B) :=
  fun (s : Nat) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ (ec53842_526_1_6555 s B).1 ((ec53842_526_1_6549 s).1 ec53842_526_1_6338) (ec53842_526_1_6539 B hB)

private theorem ec53842_526_1_7273 :
    ∀ (s : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7248 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7248 s) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7248 s) (Nat.add k l) Bool.true :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53842_526_1_7248 s)

private theorem ec53842_526_1_7279 :
    ∀ (s : Nat) (p : Nat.Primes), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6764 s p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6747 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) (ec53842_526_1_6747 s))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6764 s p) → @LT.lt Real Real.instLT (ec53842_526_1_6747 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) (ec53842_526_1_6747 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_526_1_6764 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6747 s) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) (ec53842_526_1_6747 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_526_1_6764 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec53842_526_1_6747 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) (ec53842_526_1_6747 s))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6764 s p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6747 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) (ec53842_526_1_6747 s))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6764 s p) → @LE.le Real Real.instLE (ec53842_526_1_6747 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) (ec53842_526_1_6747 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_526_1_6764 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6747 s) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) (ec53842_526_1_6747 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_526_1_6764 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec53842_526_1_6747 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) (ec53842_526_1_6747 s))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6764 s p) → @LE.le Real Real.instLE (ec53842_526_1_6764 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) (ec53842_526_1_6747 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6747 s) → @LE.le Real Real.instLE (ec53842_526_1_6747 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) (ec53842_526_1_6747 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) (ec53842_526_1_6747 s)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) (ec53842_526_1_6747 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6764 s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6747 s)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) (ec53842_526_1_6747 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) (ec53842_526_1_6747 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6764 s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6747 s)))))))))))))) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_6948 s p (ec53842_526_1_6747 s)

private theorem ec53842_526_1_7283 :
    ∀ (s : Nat) (p : Nat.Primes), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6747 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6761 s p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6747 s) (ec53842_526_1_6761 s p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6747 s) → @LT.lt Real Real.instLT (ec53842_526_1_6761 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6747 s) (ec53842_526_1_6761 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_526_1_6747 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6761 s p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6747 s) (ec53842_526_1_6761 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_526_1_6747 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec53842_526_1_6761 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6747 s) (ec53842_526_1_6761 s p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6747 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6761 s p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6747 s) (ec53842_526_1_6761 s p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6747 s) → @LE.le Real Real.instLE (ec53842_526_1_6761 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6747 s) (ec53842_526_1_6761 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_526_1_6747 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6761 s p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6747 s) (ec53842_526_1_6761 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_526_1_6747 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec53842_526_1_6761 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6747 s) (ec53842_526_1_6761 s p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6747 s) → @LE.le Real Real.instLE (ec53842_526_1_6747 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6747 s) (ec53842_526_1_6761 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6761 s p) → @LE.le Real Real.instLE (ec53842_526_1_6761 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6747 s) (ec53842_526_1_6761 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6747 s) (ec53842_526_1_6761 s p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6747 s) (ec53842_526_1_6761 s p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6747 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6761 s p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6747 s) (ec53842_526_1_6761 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6747 s) (ec53842_526_1_6761 s p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6747 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6761 s p)))))))))))))) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec53842_526_1_6747 s) (ec53842_526_1_6761 s p)

private theorem ec53842_526_1_7291 :
    ∀ (s k : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7248 s) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7248 s) (Nat.mul (Nat.succ n) k) s_1 :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53842_526_1_7248 s)

private theorem ec53842_526_1_7297 :
    ∀ (s : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7248 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7248 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53842_526_1_7248 s)

private theorem ec53842_526_1_7299 :
    ∀ (s : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7248 s) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7248 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53842_526_1_7248 s)

private theorem ec53842_526_1_7316 :
    ∀ (s k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7248 s) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7248 s) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7248 s) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53842_526_1_7248 s)

private theorem ec53842_526_1_7325 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_2938 (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_140 s)) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_3114 (nat_lit 2) (ec53842_526_1_140 s) (ec53842_526_1_7145 s genericMarker)

private theorem ec53842_526_1_7328 :
    ∀ (s : Nat) (p : Nat.Primes), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6554 p) (ec53842_526_1_6516 s)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6554 p) (ec53842_526_1_6516 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6554 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6516 s))) :=
  fun (s : Nat) (p : Nat.Primes) ↦ (ec53842_526_1_7076 s p).2.2.2.2.2.2.2.2.2.2.1

private theorem ec53842_526_1_7332 :
    ∀ (s : Nat) (p : Nat.Primes), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6747 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6761 s p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6747 s) (ec53842_526_1_6761 s p)) :=
  fun (s : Nat) (p : Nat.Primes) ↦ (ec53842_526_1_7283 s p).1

private theorem ec53842_526_1_7369 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_464 (ec53842_526_1_7337 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_464 (ec53842_526_1_7337 s) d t :=
  fun (s : Nat) ↦ ec53842_526_1_755 (ec53842_526_1_7337 s)

private theorem ec53842_526_1_7373 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_464 (ec53842_526_1_7337 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_464 (ec53842_526_1_7337 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_464 d) :=
  fun (s : Nat) ↦ ec53842_526_1_754 (ec53842_526_1_7337 s)

private theorem ec53842_526_1_7375 :
    ∀ (s : Nat) (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6563 s) B) :=
  fun (s : Nat) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ (ec53842_526_1_6867 s B).1 (ec53842_526_1_6556 s).1 (ec53842_526_1_6539 B hB)

private theorem ec53842_526_1_7376 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_464 (ec53842_526_1_7337 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_464 (ec53842_526_1_7337 s)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_464 d) :=
  fun (s : Nat) ↦ ec53842_526_1_685 (ec53842_526_1_7337 s)

private theorem ec53842_526_1_7384 :
    ∀ (s : Nat), (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_526_1_6726 s) ec53842_526_1_543 → @LE.le Real Real.instLE (ec53842_526_1_6814 s) ec53842_526_1_2433) → @LT.lt Real Real.instLT ec53842_526_1_2433 (ec53842_526_1_6814 s) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_526_1_6726 s) ec53842_526_1_543 → False :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_526_1_6726 s) ec53842_526_1_543) (ec53842_526_1_6814 s) ec53842_526_1_2433

private theorem ec53842_526_1_7387 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_464 (ec53842_526_1_7337 s) ec53842_526_1_464 (ec53842_526_1_7337 s) :=
  fun (s : Nat) ↦ ec53842_526_1_631 (ec53842_526_1_7337 s)

private theorem ec53842_526_1_7400 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53842_526_1_379 (ec53842_526_1_7380 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec53842_526_1_379 (ec53842_526_1_7380 s)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_379 d) :=
  fun (s : Nat) ↦ ec53842_526_1_723 (ec53842_526_1_7380 s)

private theorem ec53842_526_1_7408 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53842_526_1_379 (ec53842_526_1_7380 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53842_526_1_379 (ec53842_526_1_7380 s) d t :=
  fun (s : Nat) ↦ ec53842_526_1_741 (ec53842_526_1_7380 s)

private theorem ec53842_526_1_7411 :
    ∀ (s : Nat) (p : Nat.Primes), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_7266 s p) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_7266 s p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_7266 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (s : Nat) (p : Nat.Primes) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec53842_526_1_7266 s p)).2.1

private theorem ec53842_526_1_7414 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7367 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53842_526_1_7367 s)

private theorem ec53842_526_1_7415 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53842_526_1_379 (ec53842_526_1_7380 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec53842_526_1_379 (ec53842_526_1_7380 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_379 d) :=
  fun (s : Nat) ↦ ec53842_526_1_621 (ec53842_526_1_7380 s)

private theorem ec53842_526_1_7424 :
    ∀ (s : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7367 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7367 s) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7367 s) (Nat.add k l) Bool.false :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53842_526_1_7367 s)

private theorem ec53842_526_1_7427 :
    ∀ (s k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7367 s) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7367 s) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7367 s) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53842_526_1_7367 s)

private theorem ec53842_526_1_7431 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53842_526_1_379 (ec53842_526_1_7380 s) ec53842_526_1_379 (ec53842_526_1_7380 s) :=
  fun (s : Nat) ↦ ec53842_526_1_597 (ec53842_526_1_7380 s)

private theorem ec53842_526_1_7433 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7367 s) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec53842_526_1_7367 s)

private theorem ec53842_526_1_7452 :
    ∀ (p : Nat.Primes), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6554 p) :=
  fun (p : Nat.Primes) ↦ ec53842_526_1_1763 (ec53842_526_1_6554 p) ec53842_526_1_6342 (ec53842_526_1_7171 p)

private theorem ec53842_526_1_7480 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_140 s) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_3081 (ec53842_526_1_140 s) ec53842_526_1_6369 (ec53842_526_1_3127 (nat_lit 3) (ec53842_526_1_140 s) (ec53842_526_1_7145 s genericMarker))

private theorem ec53842_526_1_7496 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec53842_526_1_6608 s B) (ec53842_526_1_7241 s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6608 s B) (ec53842_526_1_7241 s p)) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec53842_526_1_6608 s B) (ec53842_526_1_7241 s p)

private theorem ec53842_526_1_7499 :
    ∀ (s : Nat) (p : Nat.Primes), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) (ec53842_526_1_6747 s)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) (ec53842_526_1_6747 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6764 s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6747 s))) :=
  fun (s : Nat) (p : Nat.Primes) ↦ (ec53842_526_1_7279 s p).2.2.2.2.2.2.2.2.2.2.1

private theorem ec53842_526_1_7500 :
    ∀ (s : Nat) (p : Nat.Primes), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6747 s) (ec53842_526_1_6761 s p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6747 s) (ec53842_526_1_6761 s p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6747 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6761 s p))) :=
  fun (s : Nat) (p : Nat.Primes) ↦ (ec53842_526_1_7283 s p).2.2.2.2.2.2.2.2.2.2.1

private theorem ec53842_526_1_7509 :
    ∀ (s : Nat) (p : Nat.Primes), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_6444 p) (ec53842_526_1_6449 s)) :=
  fun (s : Nat) (p : Nat.Primes) ↦ (ec53842_526_1_6903 s p).1 (ec53842_526_1_7160 p)

private theorem ec53842_526_1_7512 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6764 s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6761 s p)) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec53842_526_1_6764 s p) (ec53842_526_1_6761 s p) (ec53842_526_1_6645 s p)

private theorem ec53842_526_1_7521 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @LT.lt Real Real.instLT ec53842_526_1_2938 (ec53842_526_1_6523 s) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_3127 (nat_lit 2) (ec53842_526_1_6523 s) (ec53842_526_1_7325 s genericMarker)

private theorem ec53842_526_1_7527 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_2938 (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6523 s)) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_3114 (nat_lit 1) (ec53842_526_1_6523 s) (ec53842_526_1_7325 s genericMarker)

private theorem ec53842_526_1_7564 :
    ∀ (s : Nat) (B : Real), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec53842_526_1_6608 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 10) (ec53842_526_1_6486 s B))) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec53842_526_1_6608 s B) (ec53842_526_1_6486 s B) Bool.false (nat_lit 10) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec53842_526_1_1559 (ec53842_526_1_6486 s B) Bool.false (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10)))

private theorem ec53842_526_1_7569 :
    ∀ (s : Nat) (p : Nat.Primes), ec53842_526_1_45 (ec53842_526_1_251 p) s → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6444 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_140 s)) :=
  fun (s : Nat) (p : Nat.Primes) (hp : ec53842_526_1_45 (ec53842_526_1_251 p) s) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec53842_526_1_6444 p) (ec53842_526_1_140 s) (ec53842_526_1_6591 s p hp) (ec53842_526_1_7160 p)

private theorem ec53842_526_1_7598 :
    ∀ (s : Nat) (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_1604 s) B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_1604 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B)) :=
  fun (s : Nat) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ (ec53842_526_1_6555 s B).2.2.2.2.2.2.2.2.2.2.1 (ec53842_526_1_7264 s B hB)

private theorem ec53842_526_1_7613 :
    ∀ (p : Nat.Primes), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6554 p) :=
  fun (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6554 p) (ec53842_526_1_7452 p)

private theorem ec53842_526_1_7616 :
    ∀ (s : Nat) (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6802 s B) :=
  fun (s : Nat) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6802 s B) (ec53842_526_1_7375 s B hB)

private theorem ec53842_526_1_7660 :
    ∀ (s : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6607 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6526 s) (ec53842_526_1_6607 s) ((ec53842_526_1_6548 s).1 ec53842_526_1_6338) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec53842_526_1_6607 s) (ec53842_526_1_6526 s) (ec53842_526_1_6506 s))

private theorem ec53842_526_1_7667 :
    ∀ (s : Nat) (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6563 s) B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6563 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B)) :=
  fun (s : Nat) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ (ec53842_526_1_6867 s B).2.2.2.2.2.2.2.2.2.2.1 (ec53842_526_1_7375 s B hB)

private theorem ec53842_526_1_7668 :
    ∀ (s : Nat) (p : Nat.Primes), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6516 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6554 p) (ec53842_526_1_6516 s)) :=
  fun (s : Nat) (p : Nat.Primes) ↦ (ec53842_526_1_7076 s p).1 (ec53842_526_1_7452 p)

private theorem ec53842_526_1_7676 :
    ∀ (s : Nat) (p : Nat.Primes), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_7247 s p) → @LE.le Real Real.instLE (ec53842_526_1_7247 s p) (ec53842_526_1_7219 s p) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_7219 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_7247 s p) (ec53842_526_1_7219 s p)

private theorem ec53842_526_1_7705 :
    ∀ (p : Nat.Primes), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6554 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6554 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (p : Nat.Primes) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec53842_526_1_6554 p)).2.1 (ec53842_526_1_7613 p)

private theorem ec53842_526_1_7717 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_526_1_6802 s B))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_526_1_6987 s p))) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec53842_526_1_6802 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 2) (ec53842_526_1_6987 s p)) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ ec53842_526_1_6834 s B (ec53842_526_1_6987 s p) (ec53842_526_1_7375 s B hB)

private theorem ec53842_526_1_7725 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) ec53842_526_1_786)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_140 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_786)) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_7028 s (ec53842_526_1_6624 s (ec53842_526_1_7480 s genericMarker) ec53842_526_1_6342)

private theorem ec53842_526_1_7783 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 96094800) ec53842_526_1_642 (ec53842_526_1_7120 s) ec53842_526_1_400 ec53842_526_1_3510 :=
  fun (s : Nat) ↦ ec53842_526_1_7217 s ec53842_526_1_400 (ec53842_526_1_6814 s) ec53842_526_1_3510 (ec53842_526_1_7226 s)

private theorem ec53842_526_1_7789 :
    ∀ (s : Nat) (p : Nat.Primes) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_464 (ec53842_526_1_7778 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_464 (ec53842_526_1_7778 s p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_464 d) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_685 (ec53842_526_1_7778 s p)

private theorem ec53842_526_1_7790 :
    ∀ (s : Nat) (p : Nat.Primes) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_464 (ec53842_526_1_7778 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_464 (ec53842_526_1_7778 s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_464 d) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_754 (ec53842_526_1_7778 s p)

private theorem ec53842_526_1_7797 :
    ∀ (s : Nat) (p : Nat.Primes) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_464 (ec53842_526_1_7778 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_464 (ec53842_526_1_7778 s p) d t :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_755 (ec53842_526_1_7778 s p)

private theorem ec53842_526_1_7799 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_464 (ec53842_526_1_7778 s p) ec53842_526_1_464 (ec53842_526_1_7778 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_631 (ec53842_526_1_7778 s p)

private theorem ec53842_526_1_7801 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6523 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6523 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_6785 s (ec53842_526_1_6651 s (ec53842_526_1_3081 (ec53842_526_1_6523 s) ec53842_526_1_6369 (ec53842_526_1_7521 s genericMarker)))

private theorem ec53842_526_1_7810 :
    ∀ (s : Nat) (p : Nat.Primes) (k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7791 s p) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7791 s p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7791 s p) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53842_526_1_7791 s p)

private theorem ec53842_526_1_7821 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7791 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53842_526_1_7791 s p)

private theorem ec53842_526_1_7828 :
    ∀ (s : Nat) (p : Nat.Primes) (y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7791 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7791 s p) y l → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7791 s p) (Nat.add k l) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53842_526_1_7791 s p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero

private theorem ec53842_526_1_7850 :
    ∀ (s : Nat), @LE.le Real Real.instLE ec53842_526_1_563 (ec53842_526_1_6607 s) :=
  fun (s : Nat) ↦ ec53842_526_1_1323 (ec53842_526_1_6607 s) ec53842_526_1_2854 ((ec53842_526_1_6595 s).2 (ec53842_526_1_7660 s))

private theorem ec53842_526_1_7851 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_7187 s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_7219 s p)) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec53842_526_1_7187 s p) (ec53842_526_1_7219 s p) (ec53842_526_1_7150 s p)

private theorem ec53842_526_1_7867 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3168999735389658099011939867394048100) ec53842_526_1_1492 (ec53842_526_1_7833 s) ec53842_526_1_1492 (ec53842_526_1_7833 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 3168999735389658099011939867394048100) ec53842_526_1_1492 (ec53842_526_1_7833 s)

private theorem ec53842_526_1_7870 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3168999735389658099011939867394048100) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3168999735389658099011939867394048100) ec53842_526_1_1492 (ec53842_526_1_7833 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3168999735389658099011939867394048100) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3168999735389658099011939867394048100) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3168999735389658099011939867394048100) ec53842_526_1_1492 (ec53842_526_1_7833 s)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_1492 d) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 3168999735389658099011939867394048100) ec53842_526_1_1492 (ec53842_526_1_7833 s)

private theorem ec53842_526_1_7876 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3168999735389658099011939867394048100) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3168999735389658099011939867394048100) ec53842_526_1_1492 (ec53842_526_1_7833 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3168999735389658099011939867394048100) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3168999735389658099011939867394048100) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3168999735389658099011939867394048100) ec53842_526_1_1492 (ec53842_526_1_7833 s) d t :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 3168999735389658099011939867394048100) ec53842_526_1_1492 (ec53842_526_1_7833 s)

private theorem ec53842_526_1_7877 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3168999735389658099011939867394048100) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3168999735389658099011939867394048100) ec53842_526_1_1492 (ec53842_526_1_7833 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3168999735389658099011939867394048100) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3168999735389658099011939867394048100) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3168999735389658099011939867394048100) ec53842_526_1_1492 (ec53842_526_1_7833 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_1492 d) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 3168999735389658099011939867394048100) ec53842_526_1_1492 (ec53842_526_1_7833 s)

private theorem ec53842_526_1_7882 :
    ∀ (s : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7868 s) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7868 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53842_526_1_7868 s)

private theorem ec53842_526_1_7883 :
    ∀ (s : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7868 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7868 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53842_526_1_7868 s)

private theorem ec53842_526_1_7886 :
    ∀ (s k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7868 s) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7868 s) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7868 s) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53842_526_1_7868 s)

private theorem ec53842_526_1_7890 :
    ∀ (s : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7868 s) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7868 s) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7868 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec53842_526_1_7868 s)

private theorem ec53842_526_1_7894 :
    ∀ (s k : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7868 s) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7868 s) (Nat.mul (Nat.succ n) k) s_1 :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53842_526_1_7868 s)

private theorem ec53842_526_1_7895 :
    ∀ (s : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7868 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7868 s) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7868 s) (Nat.add k l) Bool.true :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53842_526_1_7868 s)

private theorem ec53842_526_1_7899 :
    ∀ (s : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7868 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7868 s) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7868 s) (Nat.add k l) Bool.false :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53842_526_1_7868 s)

private theorem ec53842_526_1_7919 :
    ∀ (s n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7868 s) ec53842_526_1_335 ec53842_526_1_1546 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7868 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53842_526_1_335) (Nat.mul n ec53842_526_1_1546) :=
  fun (s : Nat) ↦ ec53842_526_1_7882 s ec53842_526_1_335 ec53842_526_1_1546

private theorem ec53842_526_1_7921 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Nat (ec53842_526_1_422 (ec53842_526_1_6440 s p) (OAI.NumberTheory.Transcendence.MixedTate.Kalman.extra s)) (ec53842_526_1_6759 s p (ec53842_526_1_6725 s)) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @congr Nat Nat (ec53842_526_1_422 (ec53842_526_1_6440 s p)) (ec53842_526_1_6759 s p) (OAI.NumberTheory.Transcendence.MixedTate.Kalman.extra s) (ec53842_526_1_6725 s) (@congrArg Nat (Nat → Nat) (ec53842_526_1_6440 s p) (ec53842_526_1_6719 s p) ec53842_526_1_422 (ec53842_526_1_7040 s p)) (OAI.NumberTheory.Transcendence.MixedTate.Kalman.extra_def s)

private theorem ec53842_526_1_7940 :
    ∀ (s : Nat) (y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7868 s) (ec53842_526_1_6523 s) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7868 s) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7868 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6523 s) y) (Nat.add k l) :=
  fun (s : Nat) ↦ ec53842_526_1_7890 s (ec53842_526_1_6523 s)

private theorem ec53842_526_1_7946 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_464 (ec53842_526_1_7337 s) ec53842_526_1_186 (ec53842_526_1_6921 s) :=
  fun (s : Nat) ↦ ec53842_526_1_7369 s ec53842_526_1_186 (ec53842_526_1_6747 s) (ec53842_526_1_6921 s) (ec53842_526_1_7387 s)

private theorem ec53842_526_1_7948 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_464 (ec53842_526_1_7337 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53842_526_1_6747 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_464 ec53842_526_1_186) :=
  fun (s : Nat) ↦ ec53842_526_1_7373 s ec53842_526_1_186 (ec53842_526_1_6747 s) (ec53842_526_1_6921 s) (ec53842_526_1_7387 s)

private theorem ec53842_526_1_7964 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53842_526_1_379 (ec53842_526_1_7380 s) ec53842_526_1_290 (ec53842_526_1_7019 s) :=
  fun (s : Nat) ↦ ec53842_526_1_7408 s ec53842_526_1_290 (ec53842_526_1_6747 s) (ec53842_526_1_7019 s) (ec53842_526_1_7431 s)

private theorem ec53842_526_1_7987 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 96094800) ec53842_526_1_642 (ec53842_526_1_7120 s) ec53842_526_1_250 ec53842_526_1_1824 :=
  fun (s : Nat) ↦ ec53842_526_1_7217 s ec53842_526_1_250 ec53842_526_1_1638 ec53842_526_1_1824 (ec53842_526_1_7783 s)

private theorem ec53842_526_1_8103 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (ec53842_526_1_140 (ec53842_526_1_6425 s p)) (ec53842_526_1_140 (ec53842_526_1_7153 s p)) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @ec53842_526_1_80 (ec53842_526_1_6425 s p) (ec53842_526_1_7153 s p) ec53842_526_1_140 (ec53842_526_1_7921 s p)

private theorem ec53842_526_1_8197 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 96094800) ec53842_526_1_642 (ec53842_526_1_7120 s) ec53842_526_1_24 ec53842_526_1_997 :=
  fun (s : Nat) ↦ ec53842_526_1_7217 s ec53842_526_1_24 ec53842_526_1_513 ec53842_526_1_997 (ec53842_526_1_7987 s)

private theorem ec53842_526_1_8236 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_464 (ec53842_526_1_7337 s)) ec53842_526_1_563 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_464 ec53842_526_1_94) :=
  fun (s : Nat) ↦ ec53842_526_1_7376 s ec53842_526_1_94 ec53842_526_1_563 (ec53842_526_1_6864 s) (ec53842_526_1_7946 s)

private theorem ec53842_526_1_8238 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_464 (ec53842_526_1_7337 s) ec53842_526_1_94 (ec53842_526_1_6864 s) :=
  fun (s : Nat) ↦ ec53842_526_1_7369 s ec53842_526_1_94 ec53842_526_1_563 (ec53842_526_1_6864 s) (ec53842_526_1_7946 s)

private theorem ec53842_526_1_8262 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53842_526_1_379 (ec53842_526_1_7380 s) ec53842_526_1_105 (ec53842_526_1_6893 s) :=
  fun (s : Nat) ↦ ec53842_526_1_7408 s ec53842_526_1_105 ec53842_526_1_563 (ec53842_526_1_6893 s) (ec53842_526_1_7964 s)

private theorem ec53842_526_1_8311 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (Real.log (ec53842_526_1_6530 s p)) (Real.log (ec53842_526_1_7187 s p)) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @ec53842_526_1_91 (ec53842_526_1_6530 s p) (ec53842_526_1_7187 s p) Real.log (ec53842_526_1_8103 s p)

private theorem ec53842_526_1_8412 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 96094800) ec53842_526_1_642 (ec53842_526_1_7120 s)) ec53842_526_1_335 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_642 (nat_lit 1)) :=
  fun (s : Nat) ↦ ec53842_526_1_7236 s (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 96094800)) (ec53842_526_1_8197 s)

private theorem ec53842_526_1_8417 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 198070406285660843994597457926556200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 198070406285660843994597457926556200) ec53842_526_1_1912 (ec53842_526_1_8379 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198070406285660843994597457926556200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 198070406285660843994597457926556200) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 198070406285660843994597457926556200) ec53842_526_1_1912 (ec53842_526_1_8379 s B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_1912 d) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 198070406285660843994597457926556200) ec53842_526_1_1912 (ec53842_526_1_8379 s B)

private theorem ec53842_526_1_8420 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29273413366476476689592274127200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29273413366476476689592274127200) ec53842_526_1_2191 (ec53842_526_1_8370 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29273413366476476689592274127200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29273413366476476689592274127200) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29273413366476476689592274127200) ec53842_526_1_2191 (ec53842_526_1_8370 s B) d t :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 29273413366476476689592274127200) ec53842_526_1_2191 (ec53842_526_1_8370 s B)

private theorem ec53842_526_1_8423 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 198070406285660843994597457926556200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 198070406285660843994597457926556200) ec53842_526_1_1912 (ec53842_526_1_8379 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198070406285660843994597457926556200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 198070406285660843994597457926556200) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 198070406285660843994597457926556200) ec53842_526_1_1912 (ec53842_526_1_8379 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_1912 d) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 198070406285660843994597457926556200) ec53842_526_1_1912 (ec53842_526_1_8379 s B)

private theorem ec53842_526_1_8427 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29273413366476476689592274127200) ec53842_526_1_2191 (ec53842_526_1_8370 s B) ec53842_526_1_2191 (ec53842_526_1_8370 s B) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 29273413366476476689592274127200) ec53842_526_1_2191 (ec53842_526_1_8370 s B)

private theorem ec53842_526_1_8433 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29273413366476476689592274127200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29273413366476476689592274127200) ec53842_526_1_2191 (ec53842_526_1_8370 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29273413366476476689592274127200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29273413366476476689592274127200) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29273413366476476689592274127200) ec53842_526_1_2191 (ec53842_526_1_8370 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_2191 d) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 29273413366476476689592274127200) ec53842_526_1_2191 (ec53842_526_1_8370 s B)

private theorem ec53842_526_1_8434 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 198070406285660843994597457926556200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 198070406285660843994597457926556200) ec53842_526_1_1912 (ec53842_526_1_8379 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198070406285660843994597457926556200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 198070406285660843994597457926556200) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 198070406285660843994597457926556200) ec53842_526_1_1912 (ec53842_526_1_8379 s B) d t :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 198070406285660843994597457926556200) ec53842_526_1_1912 (ec53842_526_1_8379 s B)

private theorem ec53842_526_1_8435 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29273413366476476689592274127200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29273413366476476689592274127200) ec53842_526_1_2191 (ec53842_526_1_8370 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29273413366476476689592274127200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29273413366476476689592274127200) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29273413366476476689592274127200) ec53842_526_1_2191 (ec53842_526_1_8370 s B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_2191 d) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 29273413366476476689592274127200) ec53842_526_1_2191 (ec53842_526_1_8370 s B)

private theorem ec53842_526_1_8437 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 198070406285660843994597457926556200) ec53842_526_1_1912 (ec53842_526_1_8379 s B) ec53842_526_1_1912 (ec53842_526_1_8379 s B) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 198070406285660843994597457926556200) ec53842_526_1_1912 (ec53842_526_1_8379 s B)

private theorem ec53842_526_1_8438 :
    ∀ (s : Nat) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8428 s B) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8428 s B) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8428 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec53842_526_1_8428 s B)

private theorem ec53842_526_1_8439 :
    ∀ (s : Nat) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8421 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8421 s B) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8421 s B) (Nat.add k l) Bool.false :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec53842_526_1_8421 s B)

private theorem ec53842_526_1_8440 :
    ∀ (s : Nat) (B : Real) (k : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8421 s B) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8421 s B) (Nat.mul (Nat.succ n) k) s_1 :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53842_526_1_8421 s B)

private theorem ec53842_526_1_8441 :
    ∀ (s : Nat) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8421 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8421 s B) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8421 s B) (Nat.add k l) Bool.false :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec53842_526_1_8421 s B)

private theorem ec53842_526_1_8442 :
    ∀ (s : Nat) (B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8428 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8428 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53842_526_1_8428 s B)

private theorem ec53842_526_1_8444 :
    ∀ (s : Nat) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8428 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8428 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8428 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec53842_526_1_8428 s B)

private theorem ec53842_526_1_8445 :
    ∀ (s : Nat) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8421 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8421 s B) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8421 s B) (Nat.add k l) Bool.true :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53842_526_1_8421 s B)

private theorem ec53842_526_1_8446 :
    ∀ (s : Nat) (B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8428 s B) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8428 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53842_526_1_8428 s B)

private theorem ec53842_526_1_8447 :
    ∀ (s : Nat) (B : Real) (k : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8428 s B) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8428 s B) (Nat.mul (Nat.succ n) k) s_1 :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53842_526_1_8428 s B)

private theorem ec53842_526_1_8449 :
    ∀ (s : Nat) (B : Real) (k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8428 s B) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8428 s B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8428 s B) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53842_526_1_8428 s B)

private theorem ec53842_526_1_8450 :
    ∀ (s : Nat) (B : Real) (k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8421 s B) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8421 s B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8421 s B) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53842_526_1_8421 s B)

private theorem ec53842_526_1_8451 :
    ∀ (s : Nat) (B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8421 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8421 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53842_526_1_8421 s B)

private theorem ec53842_526_1_8452 :
    ∀ (s : Nat) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8421 s B) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8421 s B) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8421 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec53842_526_1_8421 s B)

private theorem ec53842_526_1_8453 :
    ∀ (s : Nat) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8428 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8428 s B) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8428 s B) (Nat.add k l) Bool.true :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53842_526_1_8428 s B)

private theorem ec53842_526_1_8454 :
    ∀ (s : Nat) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8428 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8428 s B) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8428 s B) (Nat.add k l) Bool.false :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec53842_526_1_8428 s B)

private theorem ec53842_526_1_8455 :
    ∀ (s : Nat) (B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8421 s B) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8421 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53842_526_1_8421 s B)

private theorem ec53842_526_1_8456 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8428 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53842_526_1_8428 s B)

private theorem ec53842_526_1_8457 :
    ∀ (s : Nat) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8428 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8428 s B) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8428 s B) (Nat.add k l) Bool.false :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec53842_526_1_8428 s B)

private theorem ec53842_526_1_8463 :
    ∀ (s : Nat) (B y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8428 s B) ec53842_526_1_1804 k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8428 s B) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8428 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec53842_526_1_1804 y) (Nat.add k l) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8438 s B ec53842_526_1_1804

private theorem ec53842_526_1_8471 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_2335 (ec53842_526_1_8466 s p B) ec53842_526_1_2335 (ec53842_526_1_8466 s p B) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_2520 (ec53842_526_1_8466 s p B)

private theorem ec53842_526_1_8477 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12980583690011919650772781861921947648100) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_2335 (ec53842_526_1_8466 s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12980583690011919650772781861921947648100) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12980583690011919650772781861921947648100) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_2335 (ec53842_526_1_8466 s p B) d t :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_2535 (ec53842_526_1_8466 s p B)

private theorem ec53842_526_1_8481 :
    ∀ (s : Nat) (B : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8428 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53842_526_1_1638) ec53842_526_1_2852 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8428 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53842_526_1_1638)) (Nat.mul n ec53842_526_1_2852) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8442 s B ec53842_526_1_1638 ec53842_526_1_2852

private theorem ec53842_526_1_8482 :
    ∀ (s : Nat) (B : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8421 s B) ec53842_526_1_335 ec53842_526_1_2187 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8421 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53842_526_1_335) (Nat.mul n ec53842_526_1_2187) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8455 s B ec53842_526_1_335 ec53842_526_1_2187

private theorem ec53842_526_1_8483 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12980583690011919650772781861921947648100) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_2335 (ec53842_526_1_8466 s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12980583690011919650772781861921947648100) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12980583690011919650772781861921947648100) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_2335 (ec53842_526_1_8466 s p B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_2335 d) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_2453 (ec53842_526_1_8466 s p B)

private theorem ec53842_526_1_8485 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12980583690011919650772781861921947648100) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_2335 (ec53842_526_1_8466 s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12980583690011919650772781861921947648100) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12980583690011919650772781861921947648100) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_2335 (ec53842_526_1_8466 s p B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_2335 d) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_2550 (ec53842_526_1_8466 s p B)

private theorem ec53842_526_1_8486 :
    ∀ (s : Nat) (B : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8428 s B) ec53842_526_1_335 ec53842_526_1_2338 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8428 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53842_526_1_335) (Nat.mul n ec53842_526_1_2338) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8446 s B ec53842_526_1_335 ec53842_526_1_2338

private theorem ec53842_526_1_8491 :
    ∀ (s : Nat) (p : Nat.Primes) (B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8470 s p B) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8470 s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53842_526_1_8470 s p B)

private theorem ec53842_526_1_8494 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real) (k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8470 s p B) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8470 s p B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8470 s p B) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53842_526_1_8470 s p B)

private theorem ec53842_526_1_8495 :
    ∀ (s : Nat) (p : Nat.Primes) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8470 s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8470 s p B) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8470 s p B) (Nat.add k l) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec53842_526_1_8470 s p B)

private theorem ec53842_526_1_8496 :
    ∀ (s : Nat) (p : Nat.Primes) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8470 s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8470 s p B) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8470 s p B) (Nat.add k l) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec53842_526_1_8470 s p B)

private theorem ec53842_526_1_8497 :
    ∀ (s : Nat) (p : Nat.Primes) (B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8470 s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8470 s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53842_526_1_8470 s p B)

private theorem ec53842_526_1_8500 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real) (k : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8470 s p B) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8470 s p B) (Nat.mul (Nat.succ n) k) s_1 :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53842_526_1_8470 s p B)

private theorem ec53842_526_1_8501 :
    ∀ (s : Nat) (p : Nat.Primes) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8470 s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8470 s p B) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8470 s p B) (Nat.add k l) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53842_526_1_8470 s p B)

private theorem ec53842_526_1_8506 :
    ∀ (s : Nat) (p : Nat.Primes) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8470 s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8470 s p B) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8470 s p B) (Nat.add k l) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53842_526_1_8470 s p B)

private theorem ec53842_526_1_8508 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8470 s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53842_526_1_8470 s p B)

private theorem ec53842_526_1_8509 :
    ∀ (s : Nat) (p : Nat.Primes) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8470 s p B) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8470 s p B) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8470 s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec53842_526_1_8470 s p B)

private theorem ec53842_526_1_8538 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8470 s p B) ec53842_526_1_335 ec53842_526_1_2516 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8470 s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53842_526_1_335) (Nat.mul n ec53842_526_1_2516) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8491 s p B ec53842_526_1_335 ec53842_526_1_2516

private theorem ec53842_526_1_8553 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_464 (ec53842_526_1_7337 s)) (ec53842_526_1_6607 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_464 (nat_lit 1)) :=
  fun (s : Nat) ↦ ec53842_526_1_7376 s (nat_lit 1) (ec53842_526_1_6607 s) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec53842_526_1_8238 s)

private theorem ec53842_526_1_8566 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec53842_526_1_379 (ec53842_526_1_7380 s)) (ec53842_526_1_6607 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_379 (nat_lit 1)) :=
  fun (s : Nat) ↦ ec53842_526_1_7400 s (nat_lit 1) (ec53842_526_1_6607 s) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec53842_526_1_8262 s)

private theorem ec53842_526_1_8611 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_464 (ec53842_526_1_7778 s p) ec53842_526_1_186 (ec53842_526_1_7514 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_7797 s p ec53842_526_1_186 (ec53842_526_1_7346 s p) (ec53842_526_1_7514 s p) (ec53842_526_1_7799 s p)

private theorem ec53842_526_1_8635 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3168999735389658099011939867394048100) ec53842_526_1_1492 (ec53842_526_1_7833 s) ec53842_526_1_1257 (ec53842_526_1_7691 s) :=
  fun (s : Nat) ↦ ec53842_526_1_7876 s ec53842_526_1_1257 (ec53842_526_1_6726 s) (ec53842_526_1_7691 s) (ec53842_526_1_7867 s)

private theorem ec53842_526_1_8657 :
    ∀ (s : Nat), @Eq Real (ec53842_526_1_6678 s) (ec53842_526_1_6597 s) :=
  fun (s : Nat) ↦ ec53842_526_1_1706 (ec53842_526_1_6473 s) (ec53842_526_1_6472 s) (ec53842_526_1_6678 s) (ec53842_526_1_6597 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec53842_526_1_2155 (ec53842_526_1_6473 s)) (ec53842_526_1_6678 s) (ec53842_526_1_6798 s) (ec53842_526_1_1719 (ec53842_526_1_6473 s) ec53842_526_1_2556 (ec53842_526_1_6701 s) (ec53842_526_1_6798 s) ec53842_526_1_1711 (ec53842_526_1_6560 s) (ec53842_526_1_2134 (ec53842_526_1_6701 s) (ec53842_526_1_6701 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec53842_526_1_6701 s)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec53842_526_1_6473 s) ec53842_526_1_1638 (ec53842_526_1_6701 s) ec53842_526_1_2556 (ec53842_526_1_6798 s) (ec53842_526_1_6560 s) ec53842_526_1_1711 (ec53842_526_1_1715 (ec53842_526_1_6701 s) ec53842_526_1_335 (ec53842_526_1_6701 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec53842_526_1_6701 s))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec53842_526_1_6597 s)) (ec53842_526_1_6438 s)

private theorem ec53842_526_1_8680 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6678 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6597 s)) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec53842_526_1_6678 s) (ec53842_526_1_6597 s) (ec53842_526_1_8657 s)

private theorem ec53842_526_1_8687 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5711526544388310391693173161176848664212) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5711526544388310391693173161176848664212) ec53842_526_1_2343 (ec53842_526_1_8681 s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5711526544388310391693173161176848664212) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5711526544388310391693173161176848664212) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5711526544388310391693173161176848664212) ec53842_526_1_2343 (ec53842_526_1_8681 s p B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_2343 d) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 5711526544388310391693173161176848664212) ec53842_526_1_2343 (ec53842_526_1_8681 s p B)

private theorem ec53842_526_1_8689 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5711526544388310391693173161176848664212) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5711526544388310391693173161176848664212) ec53842_526_1_2343 (ec53842_526_1_8681 s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5711526544388310391693173161176848664212) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5711526544388310391693173161176848664212) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5711526544388310391693173161176848664212) ec53842_526_1_2343 (ec53842_526_1_8681 s p B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_2343 d) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 5711526544388310391693173161176848664212) ec53842_526_1_2343 (ec53842_526_1_8681 s p B)

private theorem ec53842_526_1_8690 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5711526544388310391693173161176848664212) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5711526544388310391693173161176848664212) ec53842_526_1_2343 (ec53842_526_1_8681 s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5711526544388310391693173161176848664212) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5711526544388310391693173161176848664212) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5711526544388310391693173161176848664212) ec53842_526_1_2343 (ec53842_526_1_8681 s p B) d t :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 5711526544388310391693173161176848664212) ec53842_526_1_2343 (ec53842_526_1_8681 s p B)

private theorem ec53842_526_1_8691 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5711526544388310391693173161176848664212) ec53842_526_1_2343 (ec53842_526_1_8681 s p B) ec53842_526_1_2343 (ec53842_526_1_8681 s p B) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 5711526544388310391693173161176848664212) ec53842_526_1_2343 (ec53842_526_1_8681 s p B)

private theorem ec53842_526_1_8692 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8686 s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53842_526_1_8686 s p B)

private theorem ec53842_526_1_8693 :
    ∀ (s : Nat) (p : Nat.Primes) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8686 s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8686 s p B) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8686 s p B) (Nat.add k l) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec53842_526_1_8686 s p B)

private theorem ec53842_526_1_8694 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real) (k : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8686 s p B) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8686 s p B) (Nat.mul (Nat.succ n) k) s_1 :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53842_526_1_8686 s p B)

private theorem ec53842_526_1_8695 :
    ∀ (s : Nat) (p : Nat.Primes) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8686 s p B) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8686 s p B) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8686 s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec53842_526_1_8686 s p B)

private theorem ec53842_526_1_8696 :
    ∀ (s : Nat) (p : Nat.Primes) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8686 s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8686 s p B) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8686 s p B) (Nat.add k l) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec53842_526_1_8686 s p B)

private theorem ec53842_526_1_8697 :
    ∀ (s : Nat) (p : Nat.Primes) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8686 s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8686 s p B) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8686 s p B) (Nat.add k l) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53842_526_1_8686 s p B)

private theorem ec53842_526_1_8698 :
    ∀ (s : Nat) (p : Nat.Primes) (B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8686 s p B) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8686 s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53842_526_1_8686 s p B)

private theorem ec53842_526_1_8699 :
    ∀ (s : Nat) (p : Nat.Primes) (B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8686 s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8686 s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53842_526_1_8686 s p B)

private theorem ec53842_526_1_8700 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real) (k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8686 s p B) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8686 s p B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8686 s p B) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53842_526_1_8686 s p B)

private theorem ec53842_526_1_8760 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_464 (ec53842_526_1_7778 s p) ec53842_526_1_94 (ec53842_526_1_7083 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_7797 s p ec53842_526_1_94 (ec53842_526_1_6932 s) (ec53842_526_1_7083 s p) (ec53842_526_1_8611 s p)

private theorem ec53842_526_1_8867 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3168999735389658099011939867394048100) ec53842_526_1_1492 (ec53842_526_1_7833 s) ec53842_526_1_1172 (ec53842_526_1_7608 s) :=
  fun (s : Nat) ↦ ec53842_526_1_7876 s ec53842_526_1_1172 (ec53842_526_1_6523 s) (ec53842_526_1_7608 s) (ec53842_526_1_8635 s)

private theorem ec53842_526_1_8868 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3168999735389658099011939867394048100) ec53842_526_1_1492 (ec53842_526_1_7833 s)) (ec53842_526_1_6523 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_1492 ec53842_526_1_1172) :=
  fun (s : Nat) ↦ ec53842_526_1_7870 s ec53842_526_1_1172 (ec53842_526_1_6523 s) (ec53842_526_1_7608 s) (ec53842_526_1_8635 s)

private theorem ec53842_526_1_8909 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (ec53842_526_1_6987 s p) (ec53842_526_1_6998 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec53842_526_1_6554 p) (ec53842_526_1_6528 s) (ec53842_526_1_6516 s) (ec53842_526_1_6987 s p) (ec53842_526_1_6998 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec53842_526_1_6713 p (ec53842_526_1_6528 s)) (ec53842_526_1_6987 s p) (ec53842_526_1_7089 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec53842_526_1_6554 p) (ec53842_526_1_6528 s) (ec53842_526_1_6781 p) (ec53842_526_1_6671 s) (ec53842_526_1_7089 s p) (ec53842_526_1_6652 p) (ec53842_526_1_6587 s) (ec53842_526_1_6612 s (ec53842_526_1_6781 p) ec53842_526_1_335 (ec53842_526_1_6781 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec53842_526_1_6781 p)))) (ec53842_526_1_6559 s (ec53842_526_1_6554 p) (ec53842_526_1_6671 s) (ec53842_526_1_6781 p) (ec53842_526_1_7089 s p) (ec53842_526_1_6587 s) (ec53842_526_1_6652 p) (ec53842_526_1_6640 s (ec53842_526_1_6781 p) (ec53842_526_1_6781 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec53842_526_1_6781 p))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec53842_526_1_6998 s p)) (ec53842_526_1_6454 s)

private theorem ec53842_526_1_8924 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6987 s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6998 s p)) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec53842_526_1_6987 s p) (ec53842_526_1_6998 s p) (ec53842_526_1_8909 s p)

private theorem ec53842_526_1_8972 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3168999735389658099011939867394048100) ec53842_526_1_1492 (ec53842_526_1_7833 s) ec53842_526_1_1018 (ec53842_526_1_7546 s) :=
  fun (s : Nat) ↦ ec53842_526_1_7876 s ec53842_526_1_1018 ec53842_526_1_2938 (ec53842_526_1_7546 s) (ec53842_526_1_8867 s)

private theorem ec53842_526_1_8974 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29273413366476476689592274127200) ec53842_526_1_2191 (ec53842_526_1_8370 s B) ec53842_526_1_2118 (ec53842_526_1_8284 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8420 s B ec53842_526_1_2118 (ec53842_526_1_6510 s) (ec53842_526_1_8284 s B) (ec53842_526_1_8427 s B)

private theorem ec53842_526_1_8975 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 198070406285660843994597457926556200) ec53842_526_1_1912 (ec53842_526_1_8379 s B) ec53842_526_1_1783 (ec53842_526_1_8255 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8434 s B ec53842_526_1_1783 (ec53842_526_1_6726 s) (ec53842_526_1_8255 s B) (ec53842_526_1_8437 s B)

private theorem ec53842_526_1_8980 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 571152654438831039169317316117685443333600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_3477 (ec53842_526_1_8971 s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 571152654438831039169317316117685443333600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 571152654438831039169317316117685443333600) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_3477 (ec53842_526_1_8971 s p B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_3477 d) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_3477 (ec53842_526_1_8971 s p B)

private theorem ec53842_526_1_8984 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 571152654438831039169317316117685443333600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_3477 (ec53842_526_1_8971 s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 571152654438831039169317316117685443333600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 571152654438831039169317316117685443333600) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_3477 (ec53842_526_1_8971 s p B) d t :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_3477 (ec53842_526_1_8971 s p B)

private theorem ec53842_526_1_8994 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 571152654438831039169317316117685443333600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_3477 (ec53842_526_1_8971 s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 571152654438831039169317316117685443333600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 571152654438831039169317316117685443333600) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_3477 (ec53842_526_1_8971 s p B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_3477 d) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_3477 (ec53842_526_1_8971 s p B)

private theorem ec53842_526_1_8996 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_3477 (ec53842_526_1_8971 s p B) ec53842_526_1_3477 (ec53842_526_1_8971 s p B) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_3477 (ec53842_526_1_8971 s p B)

private theorem ec53842_526_1_8997 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real) (k : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8995 s p B) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8995 s p B) (Nat.mul (Nat.succ n) k) s_1 :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53842_526_1_8995 s p B)

private theorem ec53842_526_1_8998 :
    ∀ (s : Nat) (p : Nat.Primes) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8995 s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8995 s p B) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8995 s p B) (Nat.add k l) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec53842_526_1_8995 s p B)

private theorem ec53842_526_1_8999 :
    ∀ (s : Nat) (p : Nat.Primes) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8995 s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8995 s p B) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8995 s p B) (Nat.add k l) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53842_526_1_8995 s p B)

private theorem ec53842_526_1_9000 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8995 s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53842_526_1_8995 s p B)

private theorem ec53842_526_1_9001 :
    ∀ (s : Nat) (p : Nat.Primes) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8995 s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8995 s p B) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8995 s p B) (Nat.add k l) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec53842_526_1_8995 s p B)

private theorem ec53842_526_1_9002 :
    ∀ (s : Nat) (p : Nat.Primes) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8995 s p B) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8995 s p B) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8995 s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec53842_526_1_8995 s p B)

private theorem ec53842_526_1_9003 :
    ∀ (s : Nat) (p : Nat.Primes) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8995 s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8995 s p B) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8995 s p B) (Nat.add k l) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53842_526_1_8995 s p B)

private theorem ec53842_526_1_9004 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real) (k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8995 s p B) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8995 s p B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8995 s p B) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53842_526_1_8995 s p B)

private theorem ec53842_526_1_9005 :
    ∀ (s : Nat) (p : Nat.Primes) (B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8995 s p B) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8995 s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53842_526_1_8995 s p B)

private theorem ec53842_526_1_9006 :
    ∀ (s : Nat) (p : Nat.Primes) (B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8995 s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8995 s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53842_526_1_8995 s p B)

private theorem ec53842_526_1_9008 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8995 s p B) ec53842_526_1_335 ec53842_526_1_3559 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8995 s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53842_526_1_335) (Nat.mul n ec53842_526_1_3559) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_9005 s p B ec53842_526_1_335 ec53842_526_1_3559

private theorem ec53842_526_1_9011 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8995 s p B) (ec53842_526_1_6486 s B) ec53842_526_1_4604 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8995 s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (ec53842_526_1_6486 s B)) (Nat.mul n ec53842_526_1_4604) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_9005 s p B (ec53842_526_1_6486 s B) ec53842_526_1_4604

private theorem ec53842_526_1_9016 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_2335 (ec53842_526_1_8466 s p B) ec53842_526_1_2175 (ec53842_526_1_8351 s p B) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8477 s p B ec53842_526_1_2175 (ec53842_526_1_6717 s) (ec53842_526_1_8351 s p B) (ec53842_526_1_8471 s p B)

private theorem ec53842_526_1_9024 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7367 s) (Nat.add ec53842_526_1_1703 ec53842_526_1_1202) Bool.false :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec53842_526_1_7367 s) (ec53842_526_1_6796 s) (ec53842_526_1_6747 s) ec53842_526_1_1703 ec53842_526_1_1202 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec53842_526_1_7367 s) (ec53842_526_1_6607 s) ec53842_526_1_563 ec53842_526_1_726 ec53842_526_1_877 (ec53842_526_1_7373 s (nat_lit 1) (ec53842_526_1_6607 s) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec53842_526_1_8238 s)) (ec53842_526_1_7373 s ec53842_526_1_94 ec53842_526_1_563 (ec53842_526_1_6864 s) (ec53842_526_1_7946 s))) (ec53842_526_1_7376 s ec53842_526_1_186 (ec53842_526_1_6747 s) (ec53842_526_1_6921 s) (ec53842_526_1_7387 s)) (ec53842_526_1_6684 s)

private theorem ec53842_526_1_9036 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (ec53842_526_1_7219 s p) (ec53842_526_1_7247 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec53842_526_1_6747 s) (ec53842_526_1_6764 s p) (ec53842_526_1_6761 s p) (ec53842_526_1_7219 s p) (ec53842_526_1_7247 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec53842_526_1_6825 s (ec53842_526_1_6764 s p)) (ec53842_526_1_7219 s p) (ec53842_526_1_7344 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec53842_526_1_6747 s) (ec53842_526_1_6764 s p) (ec53842_526_1_6914 s) (ec53842_526_1_6936 s p) (ec53842_526_1_7344 s p) (ec53842_526_1_6858 s) (ec53842_526_1_6846 s p) (ec53842_526_1_6818 s p (ec53842_526_1_6914 s) ec53842_526_1_335 (ec53842_526_1_6914 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec53842_526_1_6914 s)))) (ec53842_526_1_6839 s p (ec53842_526_1_6747 s) (ec53842_526_1_6936 s p) (ec53842_526_1_6914 s) (ec53842_526_1_7344 s p) (ec53842_526_1_6846 s p) (ec53842_526_1_6858 s) (ec53842_526_1_6954 s p (ec53842_526_1_6914 s) (ec53842_526_1_6914 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec53842_526_1_6914 s))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec53842_526_1_7247 s p)) (ec53842_526_1_6645 s p)

private theorem ec53842_526_1_9044 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3168999735389658099011939867394048100) ec53842_526_1_1492 (ec53842_526_1_7833 s) ec53842_526_1_747 (ec53842_526_1_7197 s) :=
  fun (s : Nat) ↦ ec53842_526_1_7876 s ec53842_526_1_747 (ec53842_526_1_6717 s) (ec53842_526_1_7197 s) (ec53842_526_1_8972 s)

private theorem ec53842_526_1_9052 :
    ∀ (s : Nat) (p : Nat.Primes), @LE.le Real Real.instLE (ec53842_526_1_7247 s p) (ec53842_526_1_7219 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec53842_526_1_7219 s p) (ec53842_526_1_7247 s p) (ec53842_526_1_9036 s p)

private theorem ec53842_526_1_9053 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_7219 s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_7247 s p)) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec53842_526_1_7219 s p) (ec53842_526_1_7247 s p) (ec53842_526_1_9036 s p)

private theorem ec53842_526_1_9076 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3168999735389658099011939867394048100) ec53842_526_1_1492 (ec53842_526_1_7833 s) ec53842_526_1_426 (ec53842_526_1_6993 s) :=
  fun (s : Nat) ↦ ec53842_526_1_7876 s ec53842_526_1_426 ec53842_526_1_1804 (ec53842_526_1_6993 s) (ec53842_526_1_9044 s)

private theorem ec53842_526_1_9113 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3168999735389658099011939867394048100) ec53842_526_1_1492 (ec53842_526_1_7833 s) ec53842_526_1_240 ec53842_526_1_2778 :=
  fun (s : Nat) ↦ ec53842_526_1_7876 s ec53842_526_1_240 (ec53842_526_1_6723 s) ec53842_526_1_2778 (ec53842_526_1_9076 s)

private theorem ec53842_526_1_9114 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 198070406285660843994597457926556200) ec53842_526_1_1912 (ec53842_526_1_8379 s B) ec53842_526_1_1617 (ec53842_526_1_8214 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8434 s B ec53842_526_1_1617 (ec53842_526_1_6523 s) (ec53842_526_1_8214 s B) (ec53842_526_1_8975 s B)

private theorem ec53842_526_1_9116 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29273413366476476689592274127200) ec53842_526_1_2191 (ec53842_526_1_8370 s B) ec53842_526_1_1914 (ec53842_526_1_8209 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8420 s B ec53842_526_1_1914 (ec53842_526_1_6680 s B) (ec53842_526_1_8209 s B) (ec53842_526_1_8974 s B)

private theorem ec53842_526_1_9118 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5711526544388310391693173161176848664212) ec53842_526_1_2343 (ec53842_526_1_8681 s p B) ec53842_526_1_2177 (ec53842_526_1_8665 s p B) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8690 s p B ec53842_526_1_2177 (ec53842_526_1_6717 s) (ec53842_526_1_8665 s p B) (ec53842_526_1_8691 s p B)

private theorem ec53842_526_1_9122 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_2335 (ec53842_526_1_8466 s p B) ec53842_526_1_2090 (ec53842_526_1_8282 s p B) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8477 s p B ec53842_526_1_2090 (ec53842_526_1_6537 s) (ec53842_526_1_8282 s p B) (ec53842_526_1_9016 s p B)

private theorem ec53842_526_1_9131 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3168999735389658099011939867394048100) ec53842_526_1_1492 (ec53842_526_1_7833 s) ec53842_526_1_148 ec53842_526_1_793 :=
  fun (s : Nat) ↦ ec53842_526_1_7876 s ec53842_526_1_148 ec53842_526_1_1638 ec53842_526_1_793 (ec53842_526_1_9113 s)

private theorem ec53842_526_1_9142 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3168999735389658099011939867394048100) ec53842_526_1_1492 (ec53842_526_1_7833 s)) ec53842_526_1_335 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_1492 (nat_lit 1)) :=
  fun (s : Nat) ↦ ec53842_526_1_7870 s (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3168999735389658099011939867394048100)) (ec53842_526_1_9131 s)

private theorem ec53842_526_1_9164 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 198070406285660843994597457926556200) ec53842_526_1_1912 (ec53842_526_1_8379 s B) ec53842_526_1_1594 (ec53842_526_1_8154 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8434 s B ec53842_526_1_1594 (ec53842_526_1_6510 s) (ec53842_526_1_8154 s B) (ec53842_526_1_9114 s B)

private theorem ec53842_526_1_9165 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29273413366476476689592274127200) ec53842_526_1_2191 (ec53842_526_1_8370 s B) ec53842_526_1_1798 (ec53842_526_1_8114 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8420 s B ec53842_526_1_1798 (ec53842_526_1_6687 s) (ec53842_526_1_8114 s B) (ec53842_526_1_9116 s B)

private theorem ec53842_526_1_9179 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_2335 (ec53842_526_1_8466 s p B) ec53842_526_1_1907 (ec53842_526_1_8228 s p B) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8477 s p B ec53842_526_1_1907 (ec53842_526_1_6649 s) (ec53842_526_1_8228 s p B) (ec53842_526_1_9122 s p B)

private theorem ec53842_526_1_9196 :
    ∀ (s : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6747 s) :=
  fun (s : Nat) ↦ ec53842_526_1_753 (ec53842_526_1_7337 s) ec53842_526_1_3885 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6747 s) (nat_lit 0) ec53842_526_1_1200 (ec53842_526_1_7433 s) (ec53842_526_1_7948 s) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec53842_526_1_7427 s ec53842_526_1_865 ec53842_526_1_3411 Bool.false Bool.true (ec53842_526_1_7424 s OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6607 s) (nat_lit 0) ec53842_526_1_689 (ec53842_526_1_7414 s) (ec53842_526_1_8553 s) (ec53842_526_1_6626 s)) (ec53842_526_1_7427 s ec53842_526_1_1094 ec53842_526_1_2665 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53842_526_1_7367 s) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_563 (nat_lit 0) ec53842_526_1_953 (ec53842_526_1_7414 s) (ec53842_526_1_8236 s) ec53842_526_1_3672) (ec53842_526_1_9024 s)))

private theorem ec53842_526_1_9202 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5711526544388310391693173161176848664212) ec53842_526_1_2343 (ec53842_526_1_8681 s p B) ec53842_526_1_2026 (ec53842_526_1_8656 s p B) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8690 s p B ec53842_526_1_2026 (ec53842_526_1_6486 s B) (ec53842_526_1_8656 s p B) (ec53842_526_1_9118 s p B)

private theorem ec53842_526_1_9206 :
    ∀ (s : Nat) (p : Nat.Primes), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6747 s) (ec53842_526_1_6761 s p)) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_7332 s p (ec53842_526_1_9196 s) (ec53842_526_1_7509 s p)

private theorem ec53842_526_1_9212 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29273413366476476689592274127200) ec53842_526_1_2191 (ec53842_526_1_8370 s B) ec53842_526_1_1655 (ec53842_526_1_7975 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8420 s B ec53842_526_1_1655 (ec53842_526_1_6868 s) (ec53842_526_1_7975 s B) (ec53842_526_1_9165 s B)

private theorem ec53842_526_1_9214 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 198070406285660843994597457926556200) ec53842_526_1_1912 (ec53842_526_1_8379 s B) ec53842_526_1_1494 (ec53842_526_1_8039 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8434 s B ec53842_526_1_1494 (ec53842_526_1_6680 s B) (ec53842_526_1_8039 s B) (ec53842_526_1_9164 s B)

private theorem ec53842_526_1_9219 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6747 s) (ec53842_526_1_6761 s p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6747 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6761 s p))) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_7500 s p (ec53842_526_1_9206 s p)

private theorem ec53842_526_1_9234 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_3477 (ec53842_526_1_8971 s p B) ec53842_526_1_3414 (ec53842_526_1_8934 s p B) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8984 s p B ec53842_526_1_3414 (ec53842_526_1_7347 s p) (ec53842_526_1_8934 s p B) (ec53842_526_1_8996 s p B)

private theorem ec53842_526_1_9235 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_2335 (ec53842_526_1_8466 s p B) ec53842_526_1_1761 (ec53842_526_1_8190 s p B) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8477 s p B ec53842_526_1_1761 (ec53842_526_1_6445 B) (ec53842_526_1_8190 s p B) (ec53842_526_1_9179 s p B)

private theorem ec53842_526_1_9266 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29273413366476476689592274127200) ec53842_526_1_2191 (ec53842_526_1_8370 s B) ec53842_526_1_1577 (ec53842_526_1_7938 s) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8420 s B ec53842_526_1_1577 (ec53842_526_1_6445 B) (ec53842_526_1_7938 s) (ec53842_526_1_9212 s B)

private theorem ec53842_526_1_9268 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 198070406285660843994597457926556200) ec53842_526_1_1912 (ec53842_526_1_8379 s B) ec53842_526_1_1300 (ec53842_526_1_7943 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8434 s B ec53842_526_1_1300 (ec53842_526_1_6717 s) (ec53842_526_1_7943 s B) (ec53842_526_1_9214 s B)

private theorem ec53842_526_1_9291 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_2335 (ec53842_526_1_8466 s p B) ec53842_526_1_1661 (ec53842_526_1_8101 s p B) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8477 s p B ec53842_526_1_1661 (ec53842_526_1_6760 s) (ec53842_526_1_8101 s p B) (ec53842_526_1_9235 s p B)

private theorem ec53842_526_1_9301 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5711526544388310391693173161176848664212) ec53842_526_1_2343 (ec53842_526_1_8681 s p B) ec53842_526_1_1976 (ec53842_526_1_8631 s p B) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8690 s p B ec53842_526_1_1976 (ec53842_526_1_6537 s) (ec53842_526_1_8631 s p B) (ec53842_526_1_9202 s p B)

private theorem ec53842_526_1_9305 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29273413366476476689592274127200) ec53842_526_1_2191 (ec53842_526_1_8370 s B) ec53842_526_1_1436 (ec53842_526_1_7811 s) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8420 s B ec53842_526_1_1436 (ec53842_526_1_6726 s) (ec53842_526_1_7811 s) (ec53842_526_1_9266 s B)

private theorem ec53842_526_1_9306 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 198070406285660843994597457926556200) ec53842_526_1_1912 (ec53842_526_1_8379 s B)) (ec53842_526_1_6537 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_1912 ec53842_526_1_1225) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8417 s B ec53842_526_1_1225 (ec53842_526_1_6537 s) (ec53842_526_1_7864 s B) (ec53842_526_1_9268 s B)

private theorem ec53842_526_1_9307 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 198070406285660843994597457926556200) ec53842_526_1_1912 (ec53842_526_1_8379 s B) ec53842_526_1_1225 (ec53842_526_1_7864 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8434 s B ec53842_526_1_1225 (ec53842_526_1_6537 s) (ec53842_526_1_7864 s B) (ec53842_526_1_9268 s B)

private theorem ec53842_526_1_9324 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @LT.lt Real Real.instLT ec53842_526_1_543 (ec53842_526_1_6726 s) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_6859 s (ec53842_526_1_7384 s (ec53842_526_1_6850 s (ec53842_526_1_3081 (ec53842_526_1_6726 s) ec53842_526_1_6369 (ec53842_526_1_3127 (nat_lit 1) (ec53842_526_1_6726 s) (ec53842_526_1_7527 s genericMarker)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 96094800) ec53842_526_1_642 (ec53842_526_1_7120 s) (Nat.add ec53842_526_1_3540 ec53842_526_1_3493) ec53842_526_1_2433 (ec53842_526_1_6814 s) (Nat.add ec53842_526_1_1148 ec53842_526_1_1389) (ec53842_526_1_775 ec53842_526_1_400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec53842_526_1_7248 s) ec53842_526_1_513 ec53842_526_1_1774 ec53842_526_1_1148 ec53842_526_1_1389 (ec53842_526_1_7236 s ec53842_526_1_24 ec53842_526_1_513 ec53842_526_1_997 (ec53842_526_1_7987 s)) (ec53842_526_1_7299 s ec53842_526_1_1638 ec53842_526_1_1299 (nat_lit 64) (ec53842_526_1_7236 s ec53842_526_1_250 ec53842_526_1_1638 ec53842_526_1_1824 (ec53842_526_1_7783 s)))) (ec53842_526_1_7263 s ec53842_526_1_400 (ec53842_526_1_6814 s) ec53842_526_1_3510 (ec53842_526_1_7226 s)) (nat_lit 9) (@Eq.refl Bool Bool.true) (ec53842_526_1_7316 s ec53842_526_1_3540 ec53842_526_1_3493 Bool.true Bool.true (ec53842_526_1_7316 s ec53842_526_1_1515 ec53842_526_1_2577 Bool.false Bool.true (ec53842_526_1_7291 s ec53842_526_1_1322 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53842_526_1_7248 s) ec53842_526_1_513 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_1089 (nat_lit 0) (ec53842_526_1_7263 s ec53842_526_1_24 ec53842_526_1_513 ec53842_526_1_997 (ec53842_526_1_7987 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec53842_526_1_7248 s)) ec53842_526_1_1048)) (ec53842_526_1_7291 s ec53842_526_1_2307 Bool.true (nat_lit 63) (ec53842_526_1_7273 s ec53842_526_1_1786 ec53842_526_1_505 ec53842_526_1_1489 ec53842_526_1_1082 (ec53842_526_1_7297 s ec53842_526_1_1638 ec53842_526_1_1360 (nat_lit 10) (ec53842_526_1_7263 s ec53842_526_1_250 ec53842_526_1_1638 ec53842_526_1_1824 (ec53842_526_1_7783 s))) (ec53842_526_1_7299 s ec53842_526_1_335 ec53842_526_1_1015 (nat_lit 7) (ec53842_526_1_8412 s)) ec53842_526_1_6331))) (ec53842_526_1_7316 s ec53842_526_1_2573 ec53842_526_1_1369 Bool.true Bool.true (ec53842_526_1_7291 s ec53842_526_1_2316 Bool.true (nat_lit 9) (ec53842_526_1_7273 s ec53842_526_1_509 (ec53842_526_1_6814 s) ec53842_526_1_1146 ec53842_526_1_1465 (ec53842_526_1_7297 s ec53842_526_1_335 ec53842_526_1_975 (nat_lit 2402304) (ec53842_526_1_7263 s (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 96094800)) (ec53842_526_1_8197 s))) (ec53842_526_1_7236 s ec53842_526_1_400 (ec53842_526_1_6814 s) ec53842_526_1_3510 (ec53842_526_1_7226 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW ec53842_526_1_509 ec53842_526_1_2938 (ec53842_526_1_6814 s) ec53842_526_1_6414 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken ec53842_526_1_2938 (ec53842_526_1_6814 s) (ec53842_526_1_3127 (nat_lit 0) (ec53842_526_1_6814 s) (ec53842_526_1_3114 (nat_lit 0) (ec53842_526_1_6726 s) (ec53842_526_1_7527 s genericMarker))))))) (ec53842_526_1_7291 s ec53842_526_1_1079 Bool.true (nat_lit 24022591) (ec53842_526_1_7273 s OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 (nat_lit 0) ec53842_526_1_1015 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53842_526_1_7248 s)) (ec53842_526_1_8412 s) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))))))

private theorem ec53842_526_1_9330 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_2335 (ec53842_526_1_8466 s p B) ec53842_526_1_1564 (ec53842_526_1_7969 s p) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8477 s p B ec53842_526_1_1564 (ec53842_526_1_6946 s B) (ec53842_526_1_7969 s p) (ec53842_526_1_9291 s p B)

private theorem ec53842_526_1_9337 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29273413366476476689592274127200) ec53842_526_1_2191 (ec53842_526_1_8370 s B)) (ec53842_526_1_6523 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_2191 ec53842_526_1_1267) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8435 s B ec53842_526_1_1267 (ec53842_526_1_6523 s) (ec53842_526_1_7704 s) (ec53842_526_1_9305 s B)

private theorem ec53842_526_1_9338 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29273413366476476689592274127200) ec53842_526_1_2191 (ec53842_526_1_8370 s B) ec53842_526_1_1267 (ec53842_526_1_7704 s) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8420 s B ec53842_526_1_1267 (ec53842_526_1_6523 s) (ec53842_526_1_7704 s) (ec53842_526_1_9305 s B)

private theorem ec53842_526_1_9340 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 198070406285660843994597457926556200) ec53842_526_1_1912 (ec53842_526_1_8379 s B) ec53842_526_1_861 (ec53842_526_1_7793 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8434 s B ec53842_526_1_861 ec53842_526_1_1638 (ec53842_526_1_7793 s B) (ec53842_526_1_9307 s B)

private theorem ec53842_526_1_9366 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_2335 (ec53842_526_1_8466 s p B) ec53842_526_1_1388 (ec53842_526_1_7926 s p) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8477 s p B ec53842_526_1_1388 (ec53842_526_1_6762 p) (ec53842_526_1_7926 s p) (ec53842_526_1_9330 s p B)

private theorem ec53842_526_1_9368 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5711526544388310391693173161176848664212) ec53842_526_1_2343 (ec53842_526_1_8681 s p B) ec53842_526_1_1759 (ec53842_526_1_8581 s p B) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8690 s p B ec53842_526_1_1759 (ec53842_526_1_7266 s p) (ec53842_526_1_8581 s p B) (ec53842_526_1_9301 s p B)

private theorem ec53842_526_1_9369 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29273413366476476689592274127200) ec53842_526_1_2191 (ec53842_526_1_8370 s B)) ec53842_526_1_1804 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_2191 ec53842_526_1_1181) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8435 s B ec53842_526_1_1181 ec53842_526_1_1804 (ec53842_526_1_7664 s) (ec53842_526_1_9338 s B)

private theorem ec53842_526_1_9371 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29273413366476476689592274127200) ec53842_526_1_2191 (ec53842_526_1_8370 s B) ec53842_526_1_1181 (ec53842_526_1_7664 s) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8420 s B ec53842_526_1_1181 ec53842_526_1_1804 (ec53842_526_1_7664 s) (ec53842_526_1_9338 s B)

private theorem ec53842_526_1_9373 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 198070406285660843994597457926556200) ec53842_526_1_1912 (ec53842_526_1_8379 s B) ec53842_526_1_715 (ec53842_526_1_7698 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8434 s B ec53842_526_1_715 (ec53842_526_1_6500 s) (ec53842_526_1_7698 s B) (ec53842_526_1_9340 s B)

private theorem ec53842_526_1_9379 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_3477 (ec53842_526_1_8971 s p B) ec53842_526_1_3321 (ec53842_526_1_8926 s p B) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8984 s p B ec53842_526_1_3321 (ec53842_526_1_6678 s) (ec53842_526_1_8926 s p B) (ec53842_526_1_9234 s p B)

private theorem ec53842_526_1_9396 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29273413366476476689592274127200) ec53842_526_1_2191 (ec53842_526_1_8370 s B) ec53842_526_1_946 (ec53842_526_1_7508 s) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8420 s B ec53842_526_1_946 (ec53842_526_1_6723 s) (ec53842_526_1_7508 s) (ec53842_526_1_9371 s B)

private theorem ec53842_526_1_9398 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_2335 (ec53842_526_1_8466 s p B) ec53842_526_1_1241 (ec53842_526_1_7716 s p) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8477 s p B ec53842_526_1_1241 (ec53842_526_1_7103 s p) (ec53842_526_1_7716 s p) (ec53842_526_1_9366 s p B)

private theorem ec53842_526_1_9400 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 198070406285660843994597457926556200) ec53842_526_1_1912 (ec53842_526_1_8379 s B) ec53842_526_1_471 (ec53842_526_1_7623 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8434 s B ec53842_526_1_471 (ec53842_526_1_6445 B) (ec53842_526_1_7623 s B) (ec53842_526_1_9373 s B)

private theorem ec53842_526_1_9416 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29273413366476476689592274127200) ec53842_526_1_2191 (ec53842_526_1_8370 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53842_526_1_1638) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_2191 ec53842_526_1_580) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8433 s B ec53842_526_1_580 ec53842_526_1_1638 (ec53842_526_1_7368 s) (ec53842_526_1_9396 s B)

private theorem ec53842_526_1_9417 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29273413366476476689592274127200) ec53842_526_1_2191 (ec53842_526_1_8370 s B) ec53842_526_1_580 (ec53842_526_1_7368 s) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8420 s B ec53842_526_1_580 ec53842_526_1_1638 (ec53842_526_1_7368 s) (ec53842_526_1_9396 s B)

private theorem ec53842_526_1_9418 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 198070406285660843994597457926556200) ec53842_526_1_1912 (ec53842_526_1_8379 s B) ec53842_526_1_284 (ec53842_526_1_7374 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8434 s B ec53842_526_1_284 (ec53842_526_1_6760 s) (ec53842_526_1_7374 s B) (ec53842_526_1_9400 s B)

private theorem ec53842_526_1_9421 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5711526544388310391693173161176848664212) ec53842_526_1_2343 (ec53842_526_1_8681 s p B) ec53842_526_1_1628 (ec53842_526_1_8549 s p B) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8690 s p B ec53842_526_1_1628 (ec53842_526_1_6608 s B) (ec53842_526_1_8549 s p B) (ec53842_526_1_9368 s p B)

private theorem ec53842_526_1_9424 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_2335 (ec53842_526_1_8466 s p B) ec53842_526_1_1150 (ec53842_526_1_7638 s p) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8477 s p B ec53842_526_1_1150 (ec53842_526_1_6726 s) (ec53842_526_1_7638 s p) (ec53842_526_1_9398 s p B)

private theorem ec53842_526_1_9432 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29273413366476476689592274127200) ec53842_526_1_2191 (ec53842_526_1_8370 s B) ec53842_526_1_431 (ec53842_526_1_7038 s) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8420 s B ec53842_526_1_431 (ec53842_526_1_6500 s) (ec53842_526_1_7038 s) (ec53842_526_1_9417 s B)

private theorem ec53842_526_1_9439 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 198070406285660843994597457926556200) ec53842_526_1_1912 (ec53842_526_1_8379 s B) ec53842_526_1_40 (ec53842_526_1_7184 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8434 s B ec53842_526_1_40 ec53842_526_1_335 (ec53842_526_1_7184 s B) (ec53842_526_1_9418 s B)

private theorem ec53842_526_1_9440 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 198070406285660843994597457926556200) ec53842_526_1_1912 (ec53842_526_1_8379 s B)) ec53842_526_1_335 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_1912 ec53842_526_1_40) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8417 s B ec53842_526_1_40 ec53842_526_1_335 (ec53842_526_1_7184 s B) (ec53842_526_1_9418 s B)

private theorem ec53842_526_1_9443 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_2335 (ec53842_526_1_8466 s p B) ec53842_526_1_799 (ec53842_526_1_7533 s p) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8477 s p B ec53842_526_1_799 (ec53842_526_1_6554 p) (ec53842_526_1_7533 s p) (ec53842_526_1_9424 s p B)

private theorem ec53842_526_1_9449 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29273413366476476689592274127200) ec53842_526_1_2191 (ec53842_526_1_8370 s B) ec53842_526_1_190 ec53842_526_1_1856 :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8420 s B ec53842_526_1_190 (ec53842_526_1_6753 s) ec53842_526_1_1856 (ec53842_526_1_9432 s B)

private theorem ec53842_526_1_9452 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8421 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec53842_526_1_335) (Nat.mul (nat_lit 1048576) ec53842_526_1_2187) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8482 s B (nat_lit 1048576) (ec53842_526_1_9440 s B)

private theorem ec53842_526_1_9459 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_2335 (ec53842_526_1_8466 s p B) ec53842_526_1_746 (ec53842_526_1_7378 s p) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8477 s p B ec53842_526_1_746 (ec53842_526_1_6523 s) (ec53842_526_1_7378 s p) (ec53842_526_1_9443 s p B)

private theorem ec53842_526_1_9460 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_2335 (ec53842_526_1_8466 s p B)) (ec53842_526_1_6523 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_2335 ec53842_526_1_746) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8483 s p B ec53842_526_1_746 (ec53842_526_1_6523 s) (ec53842_526_1_7378 s p) (ec53842_526_1_9443 s p B)

private theorem ec53842_526_1_9461 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5711526544388310391693173161176848664212) ec53842_526_1_2343 (ec53842_526_1_8681 s p B) ec53842_526_1_1543 (ec53842_526_1_8473 s p B) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8690 s p B ec53842_526_1_1543 (ec53842_526_1_6445 B) (ec53842_526_1_8473 s p B) (ec53842_526_1_9421 s p B)

private theorem ec53842_526_1_9462 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29273413366476476689592274127200) ec53842_526_1_2191 (ec53842_526_1_8370 s B) ec53842_526_1_66 ec53842_526_1_907 :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8420 s B ec53842_526_1_66 ec53842_526_1_513 ec53842_526_1_907 (ec53842_526_1_9449 s B)

private theorem ec53842_526_1_9463 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29273413366476476689592274127200) ec53842_526_1_2191 (ec53842_526_1_8370 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53842_526_1_513) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_2191 ec53842_526_1_66) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8433 s B ec53842_526_1_66 ec53842_526_1_513 ec53842_526_1_907 (ec53842_526_1_9449 s B)

private theorem ec53842_526_1_9464 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_3477 (ec53842_526_1_8971 s p B) ec53842_526_1_3167 (ec53842_526_1_8919 s p B) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8984 s p B ec53842_526_1_3167 (ec53842_526_1_6659 s) (ec53842_526_1_8919 s p B) (ec53842_526_1_9379 s p B)

private theorem ec53842_526_1_9476 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_2335 (ec53842_526_1_8466 s p B) ec53842_526_1_399 (ec53842_526_1_7321 s p) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8477 s p B ec53842_526_1_399 ec53842_526_1_1638 (ec53842_526_1_7321 s p) (ec53842_526_1_9459 s p B)

private theorem ec53842_526_1_9477 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29273413366476476689592274127200) ec53842_526_1_2191 (ec53842_526_1_8370 s B)) ec53842_526_1_335 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_2191 (nat_lit 1)) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8435 s B (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 29273413366476476689592274127200)) (ec53842_526_1_9462 s B)

private theorem ec53842_526_1_9487 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_2335 (ec53842_526_1_8466 s p B) ec53842_526_1_278 (ec53842_526_1_7196 s p) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8477 s p B ec53842_526_1_278 ec53842_526_1_513 (ec53842_526_1_7196 s p) (ec53842_526_1_9476 s p B)

private theorem ec53842_526_1_9488 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8428 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec53842_526_1_335) (Nat.mul (nat_lit 1048576) ec53842_526_1_2338) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8486 s B (nat_lit 1048576) (ec53842_526_1_9477 s B)

private theorem ec53842_526_1_9492 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5711526544388310391693173161176848664212) ec53842_526_1_2343 (ec53842_526_1_8681 s p B) ec53842_526_1_1449 (ec53842_526_1_8322 s p B) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8690 s p B ec53842_526_1_1449 (ec53842_526_1_6760 s) (ec53842_526_1_8322 s p B) (ec53842_526_1_9461 s p B)

private theorem ec53842_526_1_9500 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_2335 (ec53842_526_1_8466 s p B) ec53842_526_1_154 ec53842_526_1_1004 :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8477 s p B ec53842_526_1_154 (ec53842_526_1_7130 s p) ec53842_526_1_1004 (ec53842_526_1_9487 s p B)

private theorem ec53842_526_1_9506 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_2335 (ec53842_526_1_8466 s p B)) ec53842_526_1_335 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_2335 (nat_lit 1)) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8483 s p B (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12980583690011919650772781861921947648100)) (ec53842_526_1_9500 s p B)

private theorem ec53842_526_1_9513 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5711526544388310391693173161176848664212) ec53842_526_1_2343 (ec53842_526_1_8681 s p B) ec53842_526_1_1353 (ec53842_526_1_8208 s p B) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8690 s p B ec53842_526_1_1353 (ec53842_526_1_6946 s B) (ec53842_526_1_8208 s p B) (ec53842_526_1_9492 s p B)

private theorem ec53842_526_1_9515 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8470 s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec53842_526_1_335) (Nat.mul (nat_lit 1048576) ec53842_526_1_2516) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8538 s p B (nat_lit 1048576) (ec53842_526_1_9506 s p B)

private theorem ec53842_526_1_9518 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_3477 (ec53842_526_1_8971 s p B) ec53842_526_1_3062 (ec53842_526_1_8911 s p B) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8984 s p B ec53842_526_1_3062 (ec53842_526_1_6987 s p) (ec53842_526_1_8911 s p B) (ec53842_526_1_9464 s p B)

private theorem ec53842_526_1_9529 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5711526544388310391693173161176848664212) ec53842_526_1_2343 (ec53842_526_1_8681 s p B) ec53842_526_1_1186 (ec53842_526_1_8135 s p B) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8690 s p B ec53842_526_1_1186 (ec53842_526_1_6726 s) (ec53842_526_1_8135 s p B) (ec53842_526_1_9513 s p B)

private theorem ec53842_526_1_9538 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5711526544388310391693173161176848664212) ec53842_526_1_2343 (ec53842_526_1_8681 s p B) ec53842_526_1_837 (ec53842_526_1_8029 s p B) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8690 s p B ec53842_526_1_837 (ec53842_526_1_6523 s) (ec53842_526_1_8029 s p B) (ec53842_526_1_9529 s p B)

private theorem ec53842_526_1_9544 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_3477 (ec53842_526_1_8971 s p B) ec53842_526_1_2942 (ec53842_526_1_8900 s p B) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8984 s p B ec53842_526_1_2942 (ec53842_526_1_6922 s p) (ec53842_526_1_8900 s p B) (ec53842_526_1_9518 s p B)

private theorem ec53842_526_1_9547 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5711526544388310391693173161176848664212) ec53842_526_1_2343 (ec53842_526_1_8681 s p B) ec53842_526_1_697 (ec53842_526_1_7722 s p B) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8690 s p B ec53842_526_1_697 (ec53842_526_1_7494 s p B) (ec53842_526_1_7722 s p B) (ec53842_526_1_9538 s p B)

private theorem ec53842_526_1_9548 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5711526544388310391693173161176848664212) ec53842_526_1_2343 (ec53842_526_1_8681 s p B)) (ec53842_526_1_7494 s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_2343 ec53842_526_1_697) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8689 s p B ec53842_526_1_697 (ec53842_526_1_7494 s p B) (ec53842_526_1_7722 s p B) (ec53842_526_1_9538 s p B)

private theorem ec53842_526_1_9557 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5711526544388310391693173161176848664212) ec53842_526_1_2343 (ec53842_526_1_8681 s p B) ec53842_526_1_429 (ec53842_526_1_7611 s p B) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8690 s p B ec53842_526_1_429 (ec53842_526_1_6802 s B) (ec53842_526_1_7611 s p B) (ec53842_526_1_9547 s p B)

private theorem ec53842_526_1_9568 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5711526544388310391693173161176848664212) ec53842_526_1_2343 (ec53842_526_1_8681 s p B) ec53842_526_1_243 ec53842_526_1_1858 :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8690 s p B ec53842_526_1_243 (ec53842_526_1_7542 s p B) ec53842_526_1_1858 (ec53842_526_1_9557 s p B)

private theorem ec53842_526_1_9569 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_3477 (ec53842_526_1_8971 s p B) ec53842_526_1_2837 (ec53842_526_1_8859 s p B) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8984 s p B ec53842_526_1_2837 (ec53842_526_1_6932 s) (ec53842_526_1_8859 s p B) (ec53842_526_1_9544 s p B)

private theorem ec53842_526_1_9574 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5711526544388310391693173161176848664212) ec53842_526_1_2343 (ec53842_526_1_8681 s p B) ec53842_526_1_88 ec53842_526_1_810 :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8690 s p B ec53842_526_1_88 ec53842_526_1_513 ec53842_526_1_810 (ec53842_526_1_9568 s p B)

private theorem ec53842_526_1_9581 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5711526544388310391693173161176848664212) ec53842_526_1_2343 (ec53842_526_1_8681 s p B)) ec53842_526_1_335 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_2343 (nat_lit 1)) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8689 s p B (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5711526544388310391693173161176848664212)) (ec53842_526_1_9574 s p B)

private theorem ec53842_526_1_9589 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8686 s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec53842_526_1_335) (Nat.mul (nat_lit 1048576) ec53842_526_1_2488) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8698 s p B ec53842_526_1_335 ec53842_526_1_2488 (nat_lit 1048576) (ec53842_526_1_9581 s p B)

private theorem ec53842_526_1_9591 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_3477 (ec53842_526_1_8971 s p B) ec53842_526_1_2763 (ec53842_526_1_8769 s p B) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8984 s p B ec53842_526_1_2763 (ec53842_526_1_7346 s p) (ec53842_526_1_8769 s p B) (ec53842_526_1_9569 s p B)

private theorem ec53842_526_1_9611 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_3477 (ec53842_526_1_8971 s p B) ec53842_526_1_2644 (ec53842_526_1_8742 s p B) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8984 s p B ec53842_526_1_2644 (ec53842_526_1_6717 s) (ec53842_526_1_8742 s p B) (ec53842_526_1_9591 s p B)

private theorem ec53842_526_1_9633 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_3477 (ec53842_526_1_8971 s p B)) (ec53842_526_1_6486 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_3477 ec53842_526_1_2517) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8980 s p B ec53842_526_1_2517 (ec53842_526_1_6486 s B) (ec53842_526_1_8715 s p B) (ec53842_526_1_9611 s p B)

private theorem ec53842_526_1_9634 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_3477 (ec53842_526_1_8971 s p B) ec53842_526_1_2517 (ec53842_526_1_8715 s p B) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8984 s p B ec53842_526_1_2517 (ec53842_526_1_6486 s B) (ec53842_526_1_8715 s p B) (ec53842_526_1_9611 s p B)

private theorem ec53842_526_1_9652 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_3477 (ec53842_526_1_8971 s p B) ec53842_526_1_2342 (ec53842_526_1_8707 s p B) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8984 s p B ec53842_526_1_2342 (ec53842_526_1_6537 s) (ec53842_526_1_8707 s p B) (ec53842_526_1_9634 s p B)

private theorem ec53842_526_1_9670 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_3477 (ec53842_526_1_8971 s p B)) (ec53842_526_1_7266 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_3477 ec53842_526_1_2167) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8980 s p B ec53842_526_1_2167 (ec53842_526_1_7266 s p) (ec53842_526_1_8663 s p B) (ec53842_526_1_9652 s p B)

private theorem ec53842_526_1_9671 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_3477 (ec53842_526_1_8971 s p B) ec53842_526_1_2167 (ec53842_526_1_8663 s p B) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8984 s p B ec53842_526_1_2167 (ec53842_526_1_7266 s p) (ec53842_526_1_8663 s p B) (ec53842_526_1_9652 s p B)

private theorem ec53842_526_1_9689 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_3477 (ec53842_526_1_8971 s p B) ec53842_526_1_2083 (ec53842_526_1_8650 s p B) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8984 s p B ec53842_526_1_2083 (ec53842_526_1_6608 s B) (ec53842_526_1_8650 s p B) (ec53842_526_1_9671 s p B)

private theorem ec53842_526_1_9701 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_3477 (ec53842_526_1_8971 s p B) ec53842_526_1_1901 (ec53842_526_1_8626 s p B) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8984 s p B ec53842_526_1_1901 (ec53842_526_1_6445 B) (ec53842_526_1_8626 s p B) (ec53842_526_1_9689 s p B)

private theorem ec53842_526_1_9710 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_3477 (ec53842_526_1_8971 s p B) ec53842_526_1_1742 (ec53842_526_1_8592 s p B) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8984 s p B ec53842_526_1_1742 (ec53842_526_1_6760 s) (ec53842_526_1_8592 s p B) (ec53842_526_1_9701 s p B)

private theorem ec53842_526_1_9715 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_3477 (ec53842_526_1_8971 s p B) ec53842_526_1_1667 (ec53842_526_1_8554 s p B) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8984 s p B ec53842_526_1_1667 (ec53842_526_1_6946 s B) (ec53842_526_1_8554 s p B) (ec53842_526_1_9710 s p B)

private theorem ec53842_526_1_9719 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_3477 (ec53842_526_1_8971 s p B) ec53842_526_1_1595 (ec53842_526_1_8488 s p B) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8984 s p B ec53842_526_1_1595 (ec53842_526_1_6726 s) (ec53842_526_1_8488 s p B) (ec53842_526_1_9715 s p B)

private theorem ec53842_526_1_9722 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_3477 (ec53842_526_1_8971 s p B) ec53842_526_1_1491 (ec53842_526_1_8369 s p B) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8984 s p B ec53842_526_1_1491 (ec53842_526_1_6523 s) (ec53842_526_1_8369 s p B) (ec53842_526_1_9719 s p B)

private theorem ec53842_526_1_9726 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_3477 (ec53842_526_1_8971 s p B) ec53842_526_1_1309 (ec53842_526_1_8127 s p B) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8984 s p B ec53842_526_1_1309 (ec53842_526_1_7494 s p B) (ec53842_526_1_8127 s p B) (ec53842_526_1_9722 s p B)

private theorem ec53842_526_1_9729 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_3477 (ec53842_526_1_8971 s p B) ec53842_526_1_1201 (ec53842_526_1_7903 s p B) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8984 s p B ec53842_526_1_1201 (ec53842_526_1_7372 s p) (ec53842_526_1_7903 s p B) (ec53842_526_1_9726 s p B)

private theorem ec53842_526_1_9733 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_3477 (ec53842_526_1_8971 s p B)) (ec53842_526_1_6802 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_3477 ec53842_526_1_911) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8980 s p B ec53842_526_1_911 (ec53842_526_1_6802 s B) (ec53842_526_1_7724 s p B) (ec53842_526_1_9729 s p B)

private theorem ec53842_526_1_9734 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_3477 (ec53842_526_1_8971 s p B) ec53842_526_1_911 (ec53842_526_1_7724 s p B) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8984 s p B ec53842_526_1_911 (ec53842_526_1_6802 s B) (ec53842_526_1_7724 s p B) (ec53842_526_1_9729 s p B)

private theorem ec53842_526_1_9737 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_3477 (ec53842_526_1_8971 s p B) ec53842_526_1_736 (ec53842_526_1_7074 s) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8984 s p B ec53842_526_1_736 (ec53842_526_1_7542 s p B) (ec53842_526_1_7074 s) (ec53842_526_1_9734 s p B)

private theorem ec53842_526_1_9740 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_3477 (ec53842_526_1_8971 s p B) ec53842_526_1_495 ec53842_526_1_3512 :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8984 s p B ec53842_526_1_495 (ec53842_526_1_6789 s) ec53842_526_1_3512 (ec53842_526_1_9737 s p B)

private theorem ec53842_526_1_9746 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8428 s B) (Nat.add ec53842_526_1_5125 ec53842_526_1_5329) (Bool.or Bool.true Bool.false) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (B : Real) ↦ ec53842_526_1_8449 s B ec53842_526_1_5125 ec53842_526_1_5329 Bool.true Bool.false (ec53842_526_1_8447 s B ec53842_526_1_5099 Bool.true (nat_lit 99) (ec53842_526_1_8453 s B (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec53842_526_1_6723 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6500 s) ec53842_526_1_512) ec53842_526_1_3111 ec53842_526_1_4204 (ec53842_526_1_8442 s B (ec53842_526_1_6723 s) ec53842_526_1_3032 (nat_lit 65536) (ec53842_526_1_8433 s B ec53842_526_1_946 (ec53842_526_1_6723 s) (ec53842_526_1_7508 s) (ec53842_526_1_9371 s B))) (ec53842_526_1_8438 s B (ec53842_526_1_6500 s) ec53842_526_1_512 ec53842_526_1_2723 ec53842_526_1_2470 (ec53842_526_1_8435 s B ec53842_526_1_431 (ec53842_526_1_6500 s) (ec53842_526_1_7038 s) (ec53842_526_1_9417 s B)) (ec53842_526_1_9488 s B)) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec53842_526_1_6500 s)).2.1 ((ec53842_526_1_6800 s).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules s).1 ec53842_526_1_6344)))) (ec53842_526_1_8447 s B ec53842_526_1_5295 Bool.false (nat_lit 99) (ec53842_526_1_8457 s B (ec53842_526_1_6753 s) (ec53842_526_1_6795 s) ec53842_526_1_2608 ec53842_526_1_4825 (ec53842_526_1_8433 s B ec53842_526_1_190 (ec53842_526_1_6753 s) ec53842_526_1_1856 (ec53842_526_1_9432 s B)) (ec53842_526_1_8463 s B (ec53842_526_1_6687 s) ec53842_526_1_3083 ec53842_526_1_3582 (ec53842_526_1_9369 s B) (ec53842_526_1_8435 s B ec53842_526_1_1798 (ec53842_526_1_6687 s) (ec53842_526_1_8114 s B) (ec53842_526_1_9116 s B))) (ec53842_526_1_7035 s (ec53842_526_1_6745 s (ec53842_526_1_6934 s (ec53842_526_1_7480 s genericMarker))))))

private theorem ec53842_526_1_9748 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @Eq Real (ec53842_526_1_7266 s p) (ec53842_526_1_7346 s p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8995 s p B) (Nat.add ec53842_526_1_4533 ec53842_526_1_4702) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_9001 s p B (ec53842_526_1_7266 s p) (ec53842_526_1_7346 s p) ec53842_526_1_4533 ec53842_526_1_4702 (ec53842_526_1_8994 s p B ec53842_526_1_2167 (ec53842_526_1_7266 s p) (ec53842_526_1_8663 s p B) (ec53842_526_1_9652 s p B)) (ec53842_526_1_8980 s p B ec53842_526_1_2763 (ec53842_526_1_7346 s p) (ec53842_526_1_8769 s p B) (ec53842_526_1_9569 s p B))

private theorem ec53842_526_1_9754 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8995 s p B) (Nat.add ec53842_526_1_4533 ec53842_526_1_4702) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_9748 s p B (ec53842_526_1_7851 s p)

private theorem ec53842_526_1_9757 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8686 s p B) (Nat.mul (Nat.succ (nat_lit 1181116006399999)) ec53842_526_1_5241) Bool.true :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8694 s p B ec53842_526_1_5241 Bool.true (nat_lit 1181116006399999) (ec53842_526_1_8697 s p B (ec53842_526_1_6870 s) (ec53842_526_1_6686 s) ec53842_526_1_3306 ec53842_526_1_4439 (ec53842_526_1_8699 s p B (ec53842_526_1_6726 s) ec53842_526_1_3239 (nat_lit 65536) (ec53842_526_1_8687 s p B ec53842_526_1_1186 (ec53842_526_1_6726 s) (ec53842_526_1_8135 s p B) (ec53842_526_1_9513 s p B))) (ec53842_526_1_8695 s p B (ec53842_526_1_6523 s) ec53842_526_1_512 ec53842_526_1_3070 ec53842_526_1_2579 (ec53842_526_1_8689 s p B ec53842_526_1_837 (ec53842_526_1_6523 s) (ec53842_526_1_8029 s p B) (ec53842_526_1_9529 s p B)) (ec53842_526_1_9589 s p B)) (ec53842_526_1_7801 s genericMarker))

private theorem ec53842_526_1_9758 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8428 s B) ec53842_526_1_5774 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8428 s B) (Nat.add ec53842_526_1_5936 ec53842_526_1_5774) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (B : Real) ↦ ec53842_526_1_8449 s B ec53842_526_1_5936 ec53842_526_1_5774 Bool.true Bool.true (ec53842_526_1_9746 s genericMarker B)

private theorem ec53842_526_1_9764 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_3477 (ec53842_526_1_8971 s p B) ec53842_526_1_235 ec53842_526_1_1853 :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8984 s p B ec53842_526_1_235 ec53842_526_1_1638 ec53842_526_1_1853 (ec53842_526_1_9740 s p B)

private theorem ec53842_526_1_9765 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_3477 (ec53842_526_1_8971 s p B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53842_526_1_1638) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_3477 ec53842_526_1_235) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8994 s p B ec53842_526_1_235 ec53842_526_1_1638 ec53842_526_1_1853 (ec53842_526_1_9740 s p B)

private theorem ec53842_526_1_9766 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_3477 (ec53842_526_1_8971 s p B)) ec53842_526_1_1638 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_3477 ec53842_526_1_235) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8980 s p B ec53842_526_1_235 ec53842_526_1_1638 ec53842_526_1_1853 (ec53842_526_1_9740 s p B)

private theorem ec53842_526_1_9767 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8995 s p B) ec53842_526_1_1796 ec53842_526_1_3808 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8995 s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6789 s) ec53842_526_1_1796) (Nat.add ec53842_526_1_3854 ec53842_526_1_3808) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_9002 s p B (ec53842_526_1_6789 s) ec53842_526_1_1796 ec53842_526_1_3854 ec53842_526_1_3808 (ec53842_526_1_8980 s p B ec53842_526_1_495 (ec53842_526_1_6789 s) ec53842_526_1_3512 (ec53842_526_1_9737 s p B))

private theorem ec53842_526_1_9768 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8995 s p B) (ec53842_526_1_6659 s) ec53842_526_1_4816 → @Eq Real (ec53842_526_1_6789 s) (ec53842_526_1_6659 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8995 s p B) (Nat.add ec53842_526_1_3822 ec53842_526_1_4816) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_9001 s p B (ec53842_526_1_6789 s) (ec53842_526_1_6659 s) ec53842_526_1_3822 ec53842_526_1_4816 (ec53842_526_1_8994 s p B ec53842_526_1_495 (ec53842_526_1_6789 s) ec53842_526_1_3512 (ec53842_526_1_9737 s p B))

private theorem ec53842_526_1_9772 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8470 s p B) (Nat.add ec53842_526_1_5396 ec53842_526_1_4593) (Bool.or Bool.false Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8494 s p B ec53842_526_1_5396 ec53842_526_1_4593 Bool.false Bool.true (ec53842_526_1_8500 s p B ec53842_526_1_5378 Bool.false (nat_lit 1638399) (ec53842_526_1_8496 s p B (ec53842_526_1_7130 s p) (ec53842_526_1_7189 s p) ec53842_526_1_2627 ec53842_526_1_4974 (ec53842_526_1_8485 s p B ec53842_526_1_154 (ec53842_526_1_7130 s p) ec53842_526_1_1004 (ec53842_526_1_9487 s p B)) (ec53842_526_1_8509 s p B (ec53842_526_1_6762 p) (ec53842_526_1_6649 s) ec53842_526_1_3423 ec53842_526_1_3727 (ec53842_526_1_8483 s p B ec53842_526_1_1388 (ec53842_526_1_6762 p) (ec53842_526_1_7926 s p) (ec53842_526_1_9330 s p B)) (ec53842_526_1_8483 s p B ec53842_526_1_1907 (ec53842_526_1_6649 s) (ec53842_526_1_8228 s p B) (ec53842_526_1_9122 s p B))) (ec53842_526_1_7328 s p (ec53842_526_1_7668 s p (ec53842_526_1_6926 s (ec53842_526_1_7480 s genericMarker)))))) (ec53842_526_1_8500 s p B ec53842_526_1_4517 Bool.true (nat_lit 175919712960510361599) (ec53842_526_1_8501 s p B ec53842_526_1_543 (ec53842_526_1_6726 s) ec53842_526_1_2601 ec53842_526_1_3213 (ec53842_526_1_8497 s p B ec53842_526_1_335 ec53842_526_1_2548 (nat_lit 18446744073709551616) (ec53842_526_1_8485 s p B (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12980583690011919650772781861921947648100)) (ec53842_526_1_9500 s p B))) (ec53842_526_1_8483 s p B ec53842_526_1_1150 (ec53842_526_1_6726 s) (ec53842_526_1_7638 s p) (ec53842_526_1_9398 s p B)) (ec53842_526_1_9324 s genericMarker)))

private theorem ec53842_526_1_9777 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8686 s p B) ec53842_526_1_5160 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8686 s p B) (Nat.add ec53842_526_1_5268 ec53842_526_1_5160) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8700 s p B ec53842_526_1_5268 ec53842_526_1_5160 Bool.true Bool.true (ec53842_526_1_9757 s genericMarker p B)

private theorem ec53842_526_1_9789 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8686 s p B) (Nat.add ec53842_526_1_5477 ec53842_526_1_5019) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8700 s p B ec53842_526_1_5477 ec53842_526_1_5019 Bool.false Bool.false (ec53842_526_1_8694 s p B ec53842_526_1_5443 Bool.false (nat_lit 31) (ec53842_526_1_8693 s p B (ec53842_526_1_7494 s p B) (ec53842_526_1_7507 s p B) ec53842_526_1_2991 ec53842_526_1_4988 (ec53842_526_1_8687 s p B ec53842_526_1_697 (ec53842_526_1_7494 s p B) (ec53842_526_1_7722 s p B) (ec53842_526_1_9538 s p B)) (ec53842_526_1_8695 s p B (ec53842_526_1_6608 s B) (ec53842_526_1_7266 s p) ec53842_526_1_3577 ec53842_526_1_3659 (ec53842_526_1_8689 s p B ec53842_526_1_1628 (ec53842_526_1_6608 s B) (ec53842_526_1_8549 s p B) (ec53842_526_1_9368 s p B)) (ec53842_526_1_8689 s p B ec53842_526_1_1759 (ec53842_526_1_7266 s p) (ec53842_526_1_8581 s p B) (ec53842_526_1_9301 s p B))) (ec53842_526_1_7496 s p B))) (ec53842_526_1_8694 s p B ec53842_526_1_4957 Bool.false (nat_lit 720895) (ec53842_526_1_8696 s p B (ec53842_526_1_6537 s) (ec53842_526_1_6760 s) ec53842_526_1_3736 ec53842_526_1_3371 (ec53842_526_1_8687 s p B ec53842_526_1_1976 (ec53842_526_1_6537 s) (ec53842_526_1_8631 s p B) (ec53842_526_1_9202 s p B)) (ec53842_526_1_8689 s p B ec53842_526_1_1449 (ec53842_526_1_6760 s) (ec53842_526_1_8322 s p B) (ec53842_526_1_9461 s p B)) (ec53842_526_1_6623 s)))

private theorem ec53842_526_1_9794 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8995 s p B) (Nat.mul (Nat.succ (nat_lit 2699)) ec53842_526_1_5601) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8997 s p B ec53842_526_1_5601 Bool.false (nat_lit 2699) (ec53842_526_1_9754 s p B)

private theorem ec53842_526_1_9803 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_3477 (ec53842_526_1_8971 s p B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53842_526_1_513) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_3477 ec53842_526_1_56) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8994 s p B ec53842_526_1_56 ec53842_526_1_513 ec53842_526_1_905 (ec53842_526_1_9764 s p B)

private theorem ec53842_526_1_9804 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_3477 (ec53842_526_1_8971 s p B) ec53842_526_1_56 ec53842_526_1_905 :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8984 s p B ec53842_526_1_56 ec53842_526_1_513 ec53842_526_1_905 (ec53842_526_1_9764 s p B)

private theorem ec53842_526_1_9805 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_3477 (ec53842_526_1_8971 s p B)) ec53842_526_1_513 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_3477 ec53842_526_1_56) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8980 s p B ec53842_526_1_56 ec53842_526_1_513 ec53842_526_1_905 (ec53842_526_1_9764 s p B)

private theorem ec53842_526_1_9806 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8995 s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec53842_526_1_1638)) (Nat.mul (nat_lit 100) ec53842_526_1_3742) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_9006 s p B ec53842_526_1_1638 ec53842_526_1_3742 (nat_lit 100) (ec53842_526_1_9765 s p B)

private theorem ec53842_526_1_9807 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8995 s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec53842_526_1_1638) (Nat.mul (nat_lit 1) ec53842_526_1_3710) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_9005 s p B ec53842_526_1_1638 ec53842_526_1_3710 (nat_lit 1) (ec53842_526_1_9766 s p B)

private theorem ec53842_526_1_9814 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8686 s p B) ec53842_526_1_5857 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8686 s p B) (Nat.add ec53842_526_1_5960 ec53842_526_1_5857) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8700 s p B ec53842_526_1_5960 ec53842_526_1_5857 Bool.false Bool.false (ec53842_526_1_9789 s p B)

private theorem ec53842_526_1_9838 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_3477 (ec53842_526_1_8971 s p B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53842_526_1_335) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_3477 (nat_lit 1)) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8994 s p B (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 571152654438831039169317316117685443333600)) (ec53842_526_1_9804 s p B)

private theorem ec53842_526_1_9839 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_3477 (ec53842_526_1_8971 s p B)) ec53842_526_1_335 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_3477 (nat_lit 1)) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8980 s p B (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 571152654438831039169317316117685443333600)) (ec53842_526_1_9804 s p B)

private theorem ec53842_526_1_9840 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8995 s p B) ec53842_526_1_569 ec53842_526_1_3605 → @LT.lt Real Real.instLT ec53842_526_1_1818 ec53842_526_1_569 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8995 s p B) (Nat.add ec53842_526_1_3837 ec53842_526_1_3605) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8999 s p B ec53842_526_1_1818 ec53842_526_1_569 ec53842_526_1_3837 ec53842_526_1_3605 (ec53842_526_1_9806 s p B)

private theorem ec53842_526_1_9841 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8995 s p B) (ec53842_526_1_6445 B) ec53842_526_1_4395 → @LE.le Real Real.instLE ec53842_526_1_513 (ec53842_526_1_6445 B) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8995 s p B) (Nat.add ec53842_526_1_3609 ec53842_526_1_4395) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_9003 s p B ec53842_526_1_513 (ec53842_526_1_6445 B) ec53842_526_1_3609 ec53842_526_1_4395 (ec53842_526_1_9803 s p B)

private theorem ec53842_526_1_9843 :
    ∀ (s : Nat) (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8428 s B) (Nat.add ec53842_526_1_5762 ec53842_526_1_5637) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ ec53842_526_1_8449 s B ec53842_526_1_5762 ec53842_526_1_5637 Bool.false Bool.false (ec53842_526_1_8449 s B ec53842_526_1_4827 ec53842_526_1_4910 Bool.false Bool.false (ec53842_526_1_8447 s B ec53842_526_1_4786 Bool.false (nat_lit 99) (ec53842_526_1_8454 s B (ec53842_526_1_6500 s) (ec53842_526_1_6510 s) ec53842_526_1_2769 ec53842_526_1_3738 (ec53842_526_1_8433 s B ec53842_526_1_431 (ec53842_526_1_6500 s) (ec53842_526_1_7038 s) (ec53842_526_1_9417 s B)) (ec53842_526_1_8435 s B ec53842_526_1_2118 (ec53842_526_1_6510 s) (ec53842_526_1_8284 s B) (ec53842_526_1_8427 s B)) (ec53842_526_1_6620 s))) (ec53842_526_1_8447 s B ec53842_526_1_4873 Bool.false (nat_lit 99) (ec53842_526_1_8457 s B (ec53842_526_1_6687 s) (ec53842_526_1_6738 s) ec53842_526_1_3585 ec53842_526_1_3345 (ec53842_526_1_8433 s B ec53842_526_1_1798 (ec53842_526_1_6687 s) (ec53842_526_1_8114 s B) (ec53842_526_1_9116 s B)) (ec53842_526_1_8446 s B (ec53842_526_1_6523 s) ec53842_526_1_3192 (nat_lit 5000) (ec53842_526_1_9337 s B)) (ec53842_526_1_6961 s)))) (ec53842_526_1_8449 s B ec53842_526_1_4725 ec53842_526_1_4644 Bool.false Bool.false (ec53842_526_1_8447 s B ec53842_526_1_4673 Bool.false (nat_lit 99) (ec53842_526_1_8457 s B (ec53842_526_1_6868 s) (ec53842_526_1_6753 s) ec53842_526_1_3479 ec53842_526_1_2677 (ec53842_526_1_8433 s B ec53842_526_1_1655 (ec53842_526_1_6868 s) (ec53842_526_1_7975 s B) (ec53842_526_1_9165 s B)) (ec53842_526_1_8435 s B ec53842_526_1_190 (ec53842_526_1_6753 s) ec53842_526_1_1856 (ec53842_526_1_9432 s B)) (ec53842_526_1_8680 s))) (ec53842_526_1_8447 s B ec53842_526_1_4574 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53842_526_1_8428 s B) ec53842_526_1_513 (ec53842_526_1_6445 B) ec53842_526_1_2541 ec53842_526_1_3390 (ec53842_526_1_9463 s B) (ec53842_526_1_8435 s B ec53842_526_1_1577 (ec53842_526_1_6445 B) (ec53842_526_1_7938 s) (ec53842_526_1_9212 s B)) (ec53842_526_1_6517 B hB))))

private theorem ec53842_526_1_9870 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec53842_526_1_7542 s p B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_7494 s p B) ec53842_526_1_512) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8686 s p B) (Nat.add ec53842_526_1_2902 ec53842_526_1_4398) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8697 s p B (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec53842_526_1_7542 s p B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_7494 s p B) ec53842_526_1_512) ec53842_526_1_2902 ec53842_526_1_4398 (ec53842_526_1_8699 s p B (ec53842_526_1_7542 s p B) ec53842_526_1_2755 (nat_lit 65536) (ec53842_526_1_8687 s p B ec53842_526_1_243 (ec53842_526_1_7542 s p B) ec53842_526_1_1858 (ec53842_526_1_9557 s p B))) (ec53842_526_1_8695 s p B (ec53842_526_1_7494 s p B) ec53842_526_1_512 ec53842_526_1_2972 ec53842_526_1_2579 (ec53842_526_1_9548 s p B) (ec53842_526_1_9589 s p B))

private theorem ec53842_526_1_9876 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @Eq Real ec53842_526_1_513 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8995 s p B) (Nat.add (nat_lit 0) ec53842_526_1_3663) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8998 s p B OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_513 (nat_lit 0) ec53842_526_1_3663 (ec53842_526_1_9000 s p B) (ec53842_526_1_9805 s p B)

private theorem ec53842_526_1_9877 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8995 s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec53842_526_1_335) (Nat.mul (nat_lit 70) ec53842_526_1_3559) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_9008 s p B (nat_lit 70) (ec53842_526_1_9839 s p B)

private theorem ec53842_526_1_9878 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8995 s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec53842_526_1_335) (Nat.mul (nat_lit 1048576) ec53842_526_1_3559) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_9008 s p B (nat_lit 1048576) (ec53842_526_1_9839 s p B)

private theorem ec53842_526_1_9879 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8995 s p B) (Nat.add (nat_lit 0) ec53842_526_1_3663) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_9876 s p B (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)

private theorem ec53842_526_1_9880 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8995 s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec53842_526_1_335)) (Nat.mul (nat_lit 18446744073709551616) ec53842_526_1_3574) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_9006 s p B ec53842_526_1_335 ec53842_526_1_3574 (nat_lit 18446744073709551616) (ec53842_526_1_9838 s p B)

private theorem ec53842_526_1_9912 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8995 s p B) (Nat.add (nat_lit 0) ec53842_526_1_3559) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8999 s p B OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 (nat_lit 0) ec53842_526_1_3559 (ec53842_526_1_9000 s p B) (ec53842_526_1_9839 s p B)

private theorem ec53842_526_1_9913 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8995 s p B) (Nat.add (nat_lit 0) ec53842_526_1_3559) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_9912 s p B OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

private theorem ec53842_526_1_9914 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8995 s p B) (Nat.mul (Nat.succ (nat_lit 72089599)) ec53842_526_1_3725) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8997 s p B ec53842_526_1_3725 Bool.false (nat_lit 72089599) (ec53842_526_1_9879 s p B)

private theorem ec53842_526_1_9915 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8995 s p B) (ec53842_526_1_6726 s) ec53842_526_1_4221 → @LT.lt Real Real.instLT ec53842_526_1_543 (ec53842_526_1_6726 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8995 s p B) (Nat.add ec53842_526_1_3662 ec53842_526_1_4221) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8999 s p B ec53842_526_1_543 (ec53842_526_1_6726 s) ec53842_526_1_3662 ec53842_526_1_4221 (ec53842_526_1_9880 s p B)

private theorem ec53842_526_1_9949 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8428 s B) (Nat.add ec53842_526_1_5287 ec53842_526_1_6038) (Bool.or Bool.true Bool.false) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ ec53842_526_1_8449 s B ec53842_526_1_5287 ec53842_526_1_6038 Bool.true Bool.false (ec53842_526_1_8447 s B ec53842_526_1_5257 Bool.true (nat_lit 6053599) (ec53842_526_1_8453 s B (ec53842_526_1_6870 s) (ec53842_526_1_6686 s) ec53842_526_1_3374 ec53842_526_1_4426 (ec53842_526_1_8442 s B (ec53842_526_1_6726 s) ec53842_526_1_3304 (nat_lit 65536) (ec53842_526_1_8433 s B ec53842_526_1_1436 (ec53842_526_1_6726 s) (ec53842_526_1_7811 s) (ec53842_526_1_9266 s B))) (ec53842_526_1_8438 s B (ec53842_526_1_6523 s) ec53842_526_1_512 ec53842_526_1_3192 ec53842_526_1_2470 (ec53842_526_1_9337 s B) (ec53842_526_1_9488 s B)) (ec53842_526_1_7801 s genericMarker))) (ec53842_526_1_8449 s B ec53842_526_1_5574 ec53842_526_1_5312 Bool.false Bool.false (ec53842_526_1_8447 s B ec53842_526_1_5549 Bool.false (nat_lit 99) (ec53842_526_1_8454 s B (ec53842_526_1_6840 s B) (ec53842_526_1_6680 s B) ec53842_526_1_4962 ec53842_526_1_3634 (ec53842_526_1_8444 s B (ec53842_526_1_6510 s) (ec53842_526_1_6445 B) ec53842_526_1_3730 ec53842_526_1_3407 (ec53842_526_1_8433 s B ec53842_526_1_2118 (ec53842_526_1_6510 s) (ec53842_526_1_8284 s B) (ec53842_526_1_8427 s B)) (ec53842_526_1_8433 s B ec53842_526_1_1577 (ec53842_526_1_6445 B) (ec53842_526_1_7938 s) (ec53842_526_1_9212 s B))) (ec53842_526_1_8435 s B ec53842_526_1_1914 (ec53842_526_1_6680 s B) (ec53842_526_1_8209 s B) (ec53842_526_1_8974 s B)) (ec53842_526_1_7598 s B hB))) (ec53842_526_1_8447 s B ec53842_526_1_5280 Bool.false (nat_lit 6553599) (ec53842_526_1_8454 s B (ec53842_526_1_6631 s) (ec53842_526_1_6723 s) ec53842_526_1_4695 ec53842_526_1_3026 (ec53842_526_1_8444 s B (ec53842_526_1_6523 s) ec53842_526_1_1804 ec53842_526_1_3243 ec53842_526_1_3106 (ec53842_526_1_8433 s B ec53842_526_1_1267 (ec53842_526_1_6523 s) (ec53842_526_1_7704 s) (ec53842_526_1_9305 s B)) (ec53842_526_1_8433 s B ec53842_526_1_1181 ec53842_526_1_1804 (ec53842_526_1_7664 s) (ec53842_526_1_9338 s B))) (ec53842_526_1_8435 s B ec53842_526_1_946 (ec53842_526_1_6723 s) (ec53842_526_1_7508 s) (ec53842_526_1_9371 s B)) (ec53842_526_1_7725 s genericMarker))))

private theorem ec53842_526_1_9952 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8995 s p B) (Nat.mul (Nat.succ (nat_lit 142788163609707759660739659225271371692189)) ec53842_526_1_3639) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8997 s p B ec53842_526_1_3639 Bool.true (nat_lit 142788163609707759660739659225271371692189) (ec53842_526_1_9913 s p B)

private theorem ec53842_526_1_9959 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8470 s p B) (Nat.add ec53842_526_1_5839 ec53842_526_1_5710) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8494 s p B ec53842_526_1_5839 ec53842_526_1_5710 Bool.false Bool.false (ec53842_526_1_8494 s p B ec53842_526_1_5104 ec53842_526_1_4982 Bool.false Bool.false (ec53842_526_1_8500 s p B ec53842_526_1_5070 Bool.false (nat_lit 1638399) (ec53842_526_1_8495 s p B (ec53842_526_1_6537 s) (ec53842_526_1_6760 s) ec53842_526_1_3860 ec53842_526_1_3571 (ec53842_526_1_8485 s p B ec53842_526_1_2090 (ec53842_526_1_6537 s) (ec53842_526_1_8282 s p B) (ec53842_526_1_9016 s p B)) (ec53842_526_1_8483 s p B ec53842_526_1_1661 (ec53842_526_1_6760 s) (ec53842_526_1_8101 s p B) (ec53842_526_1_9235 s p B)) (ec53842_526_1_6623 s))) (ec53842_526_1_8500 s p B ec53842_526_1_4937 Bool.false (nat_lit 107374182399) (ec53842_526_1_8495 s p B (ec53842_526_1_6724 s) (ec53842_526_1_6717 s) ec53842_526_1_3095 ec53842_526_1_3937 (ec53842_526_1_8497 s p B (ec53842_526_1_6523 s) ec53842_526_1_3016 (nat_lit 25000) (ec53842_526_1_8485 s p B ec53842_526_1_746 (ec53842_526_1_6523 s) (ec53842_526_1_7378 s p) (ec53842_526_1_9443 s p B))) (ec53842_526_1_8483 s p B ec53842_526_1_2175 (ec53842_526_1_6717 s) (ec53842_526_1_8351 s p B) (ec53842_526_1_8471 s p B)) (ec53842_526_1_6968 s)))) (ec53842_526_1_8494 s p B ec53842_526_1_4909 ec53842_526_1_4635 Bool.false Bool.false (ec53842_526_1_8500 s p B ec53842_526_1_4867 Bool.false (nat_lit 1638399) (ec53842_526_1_8496 s p B (ec53842_526_1_6649 s) (ec53842_526_1_6732 s) ec53842_526_1_3732 ec53842_526_1_3071 (ec53842_526_1_8485 s p B ec53842_526_1_1907 (ec53842_526_1_6649 s) (ec53842_526_1_8228 s p B) (ec53842_526_1_9122 s p B)) (ec53842_526_1_8491 s p B (ec53842_526_1_6523 s) ec53842_526_1_2960 (nat_lit 20000) (ec53842_526_1_9460 s p B)) (ec53842_526_1_6962 s))) (ec53842_526_1_8500 s p B ec53842_526_1_4568 Bool.false (nat_lit 1638399) (ec53842_526_1_8496 s p B (ec53842_526_1_7103 s p) (ec53842_526_1_7130 s p) ec53842_526_1_3307 ec53842_526_1_2686 (ec53842_526_1_8485 s p B ec53842_526_1_1241 (ec53842_526_1_7103 s p) (ec53842_526_1_7716 s p) (ec53842_526_1_9366 s p B)) (ec53842_526_1_8483 s p B ec53842_526_1_154 (ec53842_526_1_7130 s p) ec53842_526_1_1004 (ec53842_526_1_9487 s p B)) (ec53842_526_1_8924 s p))))

private theorem ec53842_526_1_9962 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8428 s B) ec53842_526_1_6194 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8428 s B) (Nat.add ec53842_526_1_6175 ec53842_526_1_6194) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ ec53842_526_1_8449 s B ec53842_526_1_6175 ec53842_526_1_6194 Bool.true Bool.true (ec53842_526_1_9949 s genericMarker B hB)

private theorem ec53842_526_1_9965 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @Eq Real (ec53842_526_1_6608 s B) (ec53842_526_1_6729 s B) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8995 s p B) (Nat.add ec53842_526_1_4446 ec53842_526_1_4668) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_9001 s p B (ec53842_526_1_6608 s B) (ec53842_526_1_6729 s B) ec53842_526_1_4446 ec53842_526_1_4668 (ec53842_526_1_8994 s p B ec53842_526_1_2083 (ec53842_526_1_6608 s B) (ec53842_526_1_8650 s p B) (ec53842_526_1_9671 s p B)) (ec53842_526_1_9011 s p B (nat_lit 10) (ec53842_526_1_9633 s p B))

private theorem ec53842_526_1_9969 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8995 s p B) (Nat.add ec53842_526_1_4446 ec53842_526_1_4668) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_9965 s p B (ec53842_526_1_7564 s B)

private theorem ec53842_526_1_9998 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8995 s p B) ec53842_526_1_3871 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8995 s p B) (Nat.add ec53842_526_1_3782 ec53842_526_1_3871) (Bool.or Bool.true Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_9004 s p B ec53842_526_1_3782 ec53842_526_1_3871 Bool.true Bool.false (ec53842_526_1_9952 s p B)

private theorem ec53842_526_1_10002 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8995 s p B) (Nat.mul (Nat.succ (nat_lit 1599)) ec53842_526_1_5582) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8997 s p B ec53842_526_1_5582 Bool.false (nat_lit 1599) (ec53842_526_1_9969 s p B)

private theorem ec53842_526_1_10023 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @Eq Real (ec53842_526_1_6789 s) (ec53842_526_1_6659 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8995 s p B) (Nat.add ec53842_526_1_3822 ec53842_526_1_4816) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_9768 s p B (ec53842_526_1_8980 s p B ec53842_526_1_3167 (ec53842_526_1_6659 s) (ec53842_526_1_8919 s p B) (ec53842_526_1_9379 s p B))

private theorem ec53842_526_1_10028 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8995 s p B) (Nat.add ec53842_526_1_3822 ec53842_526_1_4816) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_10023 s p B (ec53842_526_1_7222 s)

private theorem ec53842_526_1_10029 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8686 s p B) (Nat.add ec53842_526_1_4721 ec53842_526_1_5525) (Bool.or Bool.false Bool.true) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ ec53842_526_1_8700 s p B ec53842_526_1_4721 ec53842_526_1_5525 Bool.false Bool.true (ec53842_526_1_8694 s p B ec53842_526_1_4655 Bool.false (nat_lit 720895) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53842_526_1_8686 s p B) ec53842_526_1_513 (ec53842_526_1_6445 B) ec53842_526_1_2646 ec53842_526_1_3443 (ec53842_526_1_8687 s p B ec53842_526_1_88 ec53842_526_1_513 ec53842_526_1_810 (ec53842_526_1_9568 s p B)) (ec53842_526_1_8689 s p B ec53842_526_1_1543 (ec53842_526_1_6445 B) (ec53842_526_1_8473 s p B) (ec53842_526_1_9421 s p B)) (ec53842_526_1_6517 B hB))) (ec53842_526_1_8694 s p B ec53842_526_1_5500 Bool.true (nat_lit 720895) (ec53842_526_1_8697 s p B (ec53842_526_1_6877 s) (ec53842_526_1_6668 s) ec53842_526_1_3993 ec53842_526_1_4765 (ec53842_526_1_8699 s p B (ec53842_526_1_6717 s) ec53842_526_1_3897 (nat_lit 65536) (ec53842_526_1_8687 s p B ec53842_526_1_2177 (ec53842_526_1_6717 s) (ec53842_526_1_8665 s p B) (ec53842_526_1_8691 s p B))) (ec53842_526_1_8695 s p B (ec53842_526_1_6537 s) ec53842_526_1_512 ec53842_526_1_3752 ec53842_526_1_2579 (ec53842_526_1_8689 s p B ec53842_526_1_1976 (ec53842_526_1_6537 s) (ec53842_526_1_8631 s p B) (ec53842_526_1_9202 s p B)) (ec53842_526_1_9589 s p B)) (ec53842_526_1_7181 s)))

private theorem ec53842_526_1_10040 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8995 s p B) ec53842_526_1_5617 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8995 s p B) (Nat.add ec53842_526_1_5599 ec53842_526_1_5617) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_9004 s p B ec53842_526_1_5599 ec53842_526_1_5617 Bool.false Bool.false (ec53842_526_1_10002 s p B)

private theorem ec53842_526_1_10043 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8686 s p B) ec53842_526_1_5901 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8686 s p B) (Nat.add ec53842_526_1_5923 ec53842_526_1_5901) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ ec53842_526_1_8700 s p B ec53842_526_1_5923 ec53842_526_1_5901 Bool.true Bool.true (ec53842_526_1_10029 s p B hB)

private theorem ec53842_526_1_10046 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8995 s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6608 s B) (ec53842_526_1_7266 s p)) (Nat.add ec53842_526_1_4464 ec53842_526_1_4488) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_9002 s p B (ec53842_526_1_6608 s B) (ec53842_526_1_7266 s p) ec53842_526_1_4464 ec53842_526_1_4488 (ec53842_526_1_8980 s p B ec53842_526_1_2083 (ec53842_526_1_6608 s B) (ec53842_526_1_8650 s p B) (ec53842_526_1_9671 s p B)) (ec53842_526_1_9670 s p B)

private theorem ec53842_526_1_10048 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real) (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_3477 (Nat.add (Nat.add ec53842_526_1_6370 ec53842_526_1_6379) (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 4) ec53842_526_1_4794) ec53842_526_1_3978)))) Bool.true → ∀ (s_1 : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_3477 (ec53842_526_1_8971 s p B)) (Nat.add ec53842_526_1_6370 ec53842_526_1_6379) s_1 → @LE.le Real Real.instLE (ec53842_526_1_6802 s B) (ec53842_526_1_7118 s p) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_3477 (ec53842_526_1_8971 s p B) (Nat.add ec53842_526_1_6370 ec53842_526_1_6379) (ec53842_526_1_6802 s B) (ec53842_526_1_7118 s p) ec53842_526_1_3978 (Nat.mul (nat_lit 4) ec53842_526_1_4794) (ec53842_526_1_9733 s p B) (ec53842_526_1_9006 s p B (ec53842_526_1_6987 s p) ec53842_526_1_4794 (nat_lit 4) (ec53842_526_1_8994 s p B ec53842_526_1_3062 (ec53842_526_1_6987 s p) (ec53842_526_1_8911 s p B) (ec53842_526_1_9464 s p B)))

private theorem ec53842_526_1_10049 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_3477 (Nat.add (Nat.add ec53842_526_1_6370 ec53842_526_1_6379) (Nat.mul (Nat.succ (nat_lit 674)) (Nat.add (Nat.mul (nat_lit 4) ec53842_526_1_4794) ec53842_526_1_3978)))) Bool.true → ∀ (s_1 : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_3477 (ec53842_526_1_8971 s p B)) (Nat.add ec53842_526_1_6370 ec53842_526_1_6379) s_1 → @LE.le Real Real.instLE (ec53842_526_1_6802 s B) (ec53842_526_1_7118 s p) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_10048 s p B (nat_lit 674)

private theorem ec53842_526_1_10075 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real) (s_1 : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_3477 (ec53842_526_1_8971 s p B)) (Nat.add ec53842_526_1_6370 ec53842_526_1_6379) s_1 → @LE.le Real Real.instLE (ec53842_526_1_6802 s B) (ec53842_526_1_7118 s p) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_10049 s p B (@Eq.refl Bool Bool.true)

private theorem ec53842_526_1_10077 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_3477 (ec53842_526_1_8971 s p B)) (Nat.add ec53842_526_1_6370 ec53842_526_1_6379) Bool.true → @LE.le Real Real.instLE (ec53842_526_1_6802 s B) (ec53842_526_1_7118 s p) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_10075 s p B Bool.true

private theorem ec53842_526_1_10087 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8995 s p B) (Nat.mul (Nat.succ (nat_lit 2699)) ec53842_526_1_5493) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8997 s p B ec53842_526_1_5493 Bool.false (nat_lit 2699) (ec53842_526_1_10028 s p B)

private theorem ec53842_526_1_10099 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8470 s p B) (Nat.add ec53842_526_1_5253 ec53842_526_1_5316) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8494 s p B ec53842_526_1_5253 ec53842_526_1_5316 Bool.true Bool.true (ec53842_526_1_8500 s p B ec53842_526_1_5225 Bool.true (nat_lit 2684321791999974) (ec53842_526_1_8501 s p B (ec53842_526_1_6870 s) (ec53842_526_1_6686 s) ec53842_526_1_3348 ec53842_526_1_4357 (ec53842_526_1_8497 s p B (ec53842_526_1_6726 s) ec53842_526_1_3216 (nat_lit 65536) (ec53842_526_1_8485 s p B ec53842_526_1_1150 (ec53842_526_1_6726 s) (ec53842_526_1_7638 s p) (ec53842_526_1_9398 s p B))) (ec53842_526_1_8509 s p B (ec53842_526_1_6523 s) ec53842_526_1_512 ec53842_526_1_2960 ec53842_526_1_2659 (ec53842_526_1_9460 s p B) (ec53842_526_1_9515 s p B)) (ec53842_526_1_7801 s genericMarker))) (ec53842_526_1_8500 s p B ec53842_526_1_5277 Bool.true (nat_lit 24) (ec53842_526_1_8501 s p B (ec53842_526_1_6935 p) (ec53842_526_1_6799 p) ec53842_526_1_3454 ec53842_526_1_4455 (ec53842_526_1_8497 s p B (ec53842_526_1_6762 p) ec53842_526_1_3420 (nat_lit 65536) (ec53842_526_1_8485 s p B ec53842_526_1_1388 (ec53842_526_1_6762 p) (ec53842_526_1_7926 s p) (ec53842_526_1_9330 s p B))) (ec53842_526_1_8509 s p B (ec53842_526_1_6554 p) ec53842_526_1_512 ec53842_526_1_3084 ec53842_526_1_2659 (ec53842_526_1_8483 s p B ec53842_526_1_799 (ec53842_526_1_6554 p) (ec53842_526_1_7533 s p) (ec53842_526_1_9424 s p B)) (ec53842_526_1_9515 s p B)) (ec53842_526_1_7705 p)))

private theorem ec53842_526_1_10110 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8470 s p B) ec53842_526_1_5867 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8470 s p B) (Nat.add ec53842_526_1_5956 ec53842_526_1_5867) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8494 s p B ec53842_526_1_5956 ec53842_526_1_5867 Bool.true Bool.true (ec53842_526_1_10099 s genericMarker p B)

private theorem ec53842_526_1_10113 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @Eq Real (ec53842_526_1_6760 s) (ec53842_526_1_6537 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8995 s p B) (Nat.add ec53842_526_1_4572 ec53842_526_1_4324) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8998 s p B (ec53842_526_1_6537 s) (ec53842_526_1_6760 s) ec53842_526_1_4572 ec53842_526_1_4324 (ec53842_526_1_8994 s p B ec53842_526_1_2342 (ec53842_526_1_6537 s) (ec53842_526_1_8707 s p B) (ec53842_526_1_9634 s p B)) (ec53842_526_1_8980 s p B ec53842_526_1_1742 (ec53842_526_1_6760 s) (ec53842_526_1_8592 s p B) (ec53842_526_1_9701 s p B))

private theorem ec53842_526_1_10114 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8995 s p B) (Nat.add ec53842_526_1_4572 ec53842_526_1_4324) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_10113 s p B (ec53842_526_1_6623 s)

private theorem ec53842_526_1_10115 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8421 s B) (Nat.add ec53842_526_1_5009 ec53842_526_1_5933) (Bool.or Bool.true Bool.false) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8450 s B ec53842_526_1_5009 ec53842_526_1_5933 Bool.true Bool.false (ec53842_526_1_8450 s B ec53842_526_1_2575 ec53842_526_1_4298 Bool.true Bool.true (ec53842_526_1_8440 s B ec53842_526_1_2288 Bool.true (nat_lit 49517601571415210953015295973785389) (ec53842_526_1_8445 s B OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 (nat_lit 0) ec53842_526_1_2187 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53842_526_1_8421 s B)) (ec53842_526_1_9440 s B) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec53842_526_1_8440 s B ec53842_526_1_4213 Bool.true (nat_lit 2) (ec53842_526_1_8445 s B ec53842_526_1_1818 ec53842_526_1_569 ec53842_526_1_2903 ec53842_526_1_2379 (ec53842_526_1_8451 s B ec53842_526_1_1638 ec53842_526_1_2770 (nat_lit 100) (ec53842_526_1_8423 s B ec53842_526_1_861 ec53842_526_1_1638 (ec53842_526_1_7793 s B) (ec53842_526_1_9307 s B))) (ec53842_526_1_8482 s B (nat_lit 70) (ec53842_526_1_9440 s B)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2))) (ec53842_526_1_8450 s B ec53842_526_1_4297 ec53842_526_1_5648 Bool.false Bool.false (ec53842_526_1_8440 s B ec53842_526_1_4216 Bool.false (nat_lit 49) (ec53842_526_1_8441 s B (ec53842_526_1_6537 s) (ec53842_526_1_6760 s) ec53842_526_1_2860 ec53842_526_1_2374 (ec53842_526_1_8423 s B ec53842_526_1_1225 (ec53842_526_1_6537 s) (ec53842_526_1_7864 s B) (ec53842_526_1_9268 s B)) (ec53842_526_1_8417 s B ec53842_526_1_284 (ec53842_526_1_6760 s) (ec53842_526_1_7374 s B) (ec53842_526_1_9400 s B)) (ec53842_526_1_6623 s))) (ec53842_526_1_8450 s B ec53842_526_1_4780 ec53842_526_1_4582 Bool.false Bool.false (ec53842_526_1_8440 s B ec53842_526_1_4747 Bool.false (nat_lit 1638399) (ec53842_526_1_8441 s B (ec53842_526_1_6724 s) (ec53842_526_1_6717 s) ec53842_526_1_3384 ec53842_526_1_2980 (ec53842_526_1_8451 s B (ec53842_526_1_6523 s) ec53842_526_1_3312 (nat_lit 25000) (ec53842_526_1_8423 s B ec53842_526_1_1617 (ec53842_526_1_6523 s) (ec53842_526_1_8214 s B) (ec53842_526_1_8975 s B))) (ec53842_526_1_8417 s B ec53842_526_1_1300 (ec53842_526_1_6717 s) (ec53842_526_1_7943 s B) (ec53842_526_1_9214 s B)) (ec53842_526_1_6968 s))) (ec53842_526_1_8440 s B ec53842_526_1_4491 Bool.false (nat_lit 49) (ec53842_526_1_8439 s B (ec53842_526_1_6510 s) (ec53842_526_1_6500 s) ec53842_526_1_3171 ec53842_526_1_2607 (ec53842_526_1_8423 s B ec53842_526_1_1594 (ec53842_526_1_6510 s) (ec53842_526_1_8154 s B) (ec53842_526_1_9114 s B)) (ec53842_526_1_8417 s B ec53842_526_1_715 (ec53842_526_1_6500 s) (ec53842_526_1_7698 s B) (ec53842_526_1_9340 s B)) (ec53842_526_1_6620 s)))))

private theorem ec53842_526_1_10125 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8421 s B) ec53842_526_1_6276 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8421 s B) (Nat.add ec53842_526_1_6117 ec53842_526_1_6276) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8450 s B ec53842_526_1_6117 ec53842_526_1_6276 Bool.true Bool.true (ec53842_526_1_10115 s B)

private theorem ec53842_526_1_10132 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8421 s B) (Nat.add ec53842_526_1_5131 ec53842_526_1_5869) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ ec53842_526_1_8450 s B ec53842_526_1_5131 ec53842_526_1_5869 Bool.true Bool.true (ec53842_526_1_8440 s B ec53842_526_1_5097 Bool.true (nat_lit 24) (ec53842_526_1_8445 s B (ec53842_526_1_6877 s) (ec53842_526_1_6668 s) ec53842_526_1_3135 ec53842_526_1_4206 (ec53842_526_1_8451 s B (ec53842_526_1_6717 s) ec53842_526_1_3021 (nat_lit 65536) (ec53842_526_1_8423 s B ec53842_526_1_1300 (ec53842_526_1_6717 s) (ec53842_526_1_7943 s B) (ec53842_526_1_9214 s B))) (ec53842_526_1_8452 s B (ec53842_526_1_6537 s) ec53842_526_1_512 ec53842_526_1_2834 ec53842_526_1_2347 (ec53842_526_1_9306 s B) (ec53842_526_1_9452 s B)) (ec53842_526_1_7181 s))) (ec53842_526_1_8450 s B ec53842_526_1_4808 ec53842_526_1_5309 Bool.false Bool.true (ec53842_526_1_8440 s B ec53842_526_1_4768 Bool.false (nat_lit 49) (ec53842_526_1_8441 s B (ec53842_526_1_7044 s B) (ec53842_526_1_6946 s B) ec53842_526_1_4011 ec53842_526_1_2078 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec53842_526_1_8421 s B) (ec53842_526_1_6760 s) (ec53842_526_1_6445 B) ec53842_526_1_2341 ec53842_526_1_2491 (ec53842_526_1_8423 s B ec53842_526_1_284 (ec53842_526_1_6760 s) (ec53842_526_1_7374 s B) (ec53842_526_1_9400 s B)) (ec53842_526_1_8423 s B ec53842_526_1_471 (ec53842_526_1_6445 B) (ec53842_526_1_7623 s B) (ec53842_526_1_9373 s B))) (ec53842_526_1_8417 s B (nat_lit 1) (ec53842_526_1_6946 s B) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 198070406285660843994597457926556200)) (ec53842_526_1_9439 s B)) (ec53842_526_1_7667 s B hB))) (ec53842_526_1_8440 s B ec53842_526_1_5273 Bool.true (nat_lit 40959999999) (ec53842_526_1_8445 s B (ec53842_526_1_6870 s) (ec53842_526_1_6686 s) ec53842_526_1_3469 ec53842_526_1_4461 (ec53842_526_1_8451 s B (ec53842_526_1_6726 s) ec53842_526_1_3422 (nat_lit 65536) (ec53842_526_1_8423 s B ec53842_526_1_1783 (ec53842_526_1_6726 s) (ec53842_526_1_8255 s B) (ec53842_526_1_8437 s B))) (ec53842_526_1_8452 s B (ec53842_526_1_6523 s) ec53842_526_1_512 ec53842_526_1_3320 ec53842_526_1_2347 (ec53842_526_1_8417 s B ec53842_526_1_1617 (ec53842_526_1_6523 s) (ec53842_526_1_8214 s B) (ec53842_526_1_8975 s B)) (ec53842_526_1_9452 s B)) (ec53842_526_1_7801 s genericMarker))))

private theorem ec53842_526_1_10141 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8995 s p B) (Nat.mul (Nat.succ (nat_lit 72089599)) ec53842_526_1_5510) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8997 s p B ec53842_526_1_5510 Bool.false (nat_lit 72089599) (ec53842_526_1_10114 s p B)

private theorem ec53842_526_1_10143 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8421 s B) ec53842_526_1_6071 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8421 s B) (Nat.add ec53842_526_1_6102 ec53842_526_1_6071) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ ec53842_526_1_8450 s B ec53842_526_1_6102 ec53842_526_1_6071 Bool.true Bool.true (ec53842_526_1_10132 s genericMarker B hB)

private theorem ec53842_526_1_10152 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @Eq Real (ec53842_526_1_6717 s) (ec53842_526_1_6724 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8995 s p B) (Nat.add ec53842_526_1_4202 ec53842_526_1_4669) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8998 s p B (ec53842_526_1_6724 s) (ec53842_526_1_6717 s) ec53842_526_1_4202 ec53842_526_1_4669 (ec53842_526_1_9006 s p B (ec53842_526_1_6523 s) ec53842_526_1_4167 (nat_lit 25000) (ec53842_526_1_8994 s p B ec53842_526_1_1491 (ec53842_526_1_6523 s) (ec53842_526_1_8369 s p B) (ec53842_526_1_9719 s p B))) (ec53842_526_1_8980 s p B ec53842_526_1_2644 (ec53842_526_1_6717 s) (ec53842_526_1_8742 s p B) (ec53842_526_1_9591 s p B))

private theorem ec53842_526_1_10154 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8995 s p B) (Nat.add ec53842_526_1_4202 ec53842_526_1_4669) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_10152 s p B (ec53842_526_1_6968 s)

private theorem ec53842_526_1_10155 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8995 s p B) ec53842_526_1_6094 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8995 s p B) (Nat.add ec53842_526_1_5539 ec53842_526_1_6094) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_9004 s p B ec53842_526_1_5539 ec53842_526_1_6094 Bool.false Bool.false (ec53842_526_1_10141 s p B)

private theorem ec53842_526_1_10168 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8995 s p B) (Nat.mul (Nat.succ (nat_lit 4724464025599)) ec53842_526_1_5509) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8997 s p B ec53842_526_1_5509 Bool.false (nat_lit 4724464025599) (ec53842_526_1_10154 s p B)

private theorem ec53842_526_1_10184 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8995 s p B) ec53842_526_1_6109 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8995 s p B) (Nat.add ec53842_526_1_5546 ec53842_526_1_6109) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_9004 s p B ec53842_526_1_5546 ec53842_526_1_6109 Bool.false Bool.false (ec53842_526_1_10168 s p B)

private theorem ec53842_526_1_10193 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8995 s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6760 s) (ec53842_526_1_6445 B))) (Nat.add ec53842_526_1_4342 ec53842_526_1_4371) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec53842_526_1_8995 s p B) (ec53842_526_1_6760 s) (ec53842_526_1_6445 B) ec53842_526_1_4342 ec53842_526_1_4371 (ec53842_526_1_8994 s p B ec53842_526_1_1742 (ec53842_526_1_6760 s) (ec53842_526_1_8592 s p B) (ec53842_526_1_9701 s p B)) (ec53842_526_1_8994 s p B ec53842_526_1_1901 (ec53842_526_1_6445 B) (ec53842_526_1_8626 s p B) (ec53842_526_1_9689 s p B))

private theorem ec53842_526_1_10208 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8995 s p B) (ec53842_526_1_6946 s B) ec53842_526_1_4269 → @Eq Real (ec53842_526_1_6946 s B) (ec53842_526_1_7044 s B) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8995 s p B) (Nat.add ec53842_526_1_5463 ec53842_526_1_4269) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8998 s p B (ec53842_526_1_7044 s B) (ec53842_526_1_6946 s B) ec53842_526_1_5463 ec53842_526_1_4269 (ec53842_526_1_10193 s p B)

private theorem ec53842_526_1_10216 :
    ∀ (s : Nat) (p : Nat.Primes), ec53842_526_1_45 (ec53842_526_1_251 p) s → ∀ (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8470 s p B) (Nat.add ec53842_526_1_5947 ec53842_526_1_5930) (Bool.or Bool.true Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) (hp : ec53842_526_1_45 (ec53842_526_1_251 p) s) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ ec53842_526_1_8494 s p B ec53842_526_1_5947 ec53842_526_1_5930 Bool.true Bool.false (ec53842_526_1_8494 s p B ec53842_526_1_4802 ec53842_526_1_5541 Bool.false Bool.true (ec53842_526_1_8500 s p B ec53842_526_1_4770 Bool.false (nat_lit 1638399) (ec53842_526_1_8506 s p B ec53842_526_1_513 (ec53842_526_1_6445 B) ec53842_526_1_2749 ec53842_526_1_3649 (ec53842_526_1_8485 s p B ec53842_526_1_278 ec53842_526_1_513 (ec53842_526_1_7196 s p) (ec53842_526_1_9476 s p B)) (ec53842_526_1_8483 s p B ec53842_526_1_1761 (ec53842_526_1_6445 B) (ec53842_526_1_8190 s p B) (ec53842_526_1_9179 s p B)) (ec53842_526_1_6517 B hB))) (ec53842_526_1_8500 s p B ec53842_526_1_5514 Bool.true (nat_lit 1638399) (ec53842_526_1_8501 s p B (ec53842_526_1_6877 s) (ec53842_526_1_6668 s) ec53842_526_1_3987 ec53842_526_1_4790 (ec53842_526_1_8497 s p B (ec53842_526_1_6717 s) ec53842_526_1_3882 (nat_lit 65536) (ec53842_526_1_8485 s p B ec53842_526_1_2175 (ec53842_526_1_6717 s) (ec53842_526_1_8351 s p B) (ec53842_526_1_8471 s p B))) (ec53842_526_1_8509 s p B (ec53842_526_1_6537 s) ec53842_526_1_512 ec53842_526_1_3825 ec53842_526_1_2659 (ec53842_526_1_8483 s p B ec53842_526_1_2090 (ec53842_526_1_6537 s) (ec53842_526_1_8282 s p B) (ec53842_526_1_9016 s p B)) (ec53842_526_1_9515 s p B)) (ec53842_526_1_7181 s)))) (ec53842_526_1_8494 s p B ec53842_526_1_4682 ec53842_526_1_5561 Bool.false Bool.false (ec53842_526_1_8500 s p B ec53842_526_1_4630 Bool.false (nat_lit 24) (ec53842_526_1_8506 s p B (ec53842_526_1_6554 p) (ec53842_526_1_6523 s) ec53842_526_1_3099 ec53842_526_1_2960 (ec53842_526_1_8485 s p B ec53842_526_1_799 (ec53842_526_1_6554 p) (ec53842_526_1_7533 s p) (ec53842_526_1_9424 s p B)) (ec53842_526_1_9460 s p B) (ec53842_526_1_7569 s p hp))) (ec53842_526_1_8500 s p B ec53842_526_1_5532 Bool.false (nat_lit 1638399) (ec53842_526_1_8495 s p B (ec53842_526_1_7044 s B) (ec53842_526_1_6946 s B) ec53842_526_1_4997 ec53842_526_1_3464 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec53842_526_1_8470 s p B) (ec53842_526_1_6760 s) (ec53842_526_1_6445 B) ec53842_526_1_3590 ec53842_526_1_3642 (ec53842_526_1_8485 s p B ec53842_526_1_1661 (ec53842_526_1_6760 s) (ec53842_526_1_8101 s p B) (ec53842_526_1_9235 s p B)) (ec53842_526_1_8485 s p B ec53842_526_1_1761 (ec53842_526_1_6445 B) (ec53842_526_1_8190 s p B) (ec53842_526_1_9179 s p B))) (ec53842_526_1_8483 s p B ec53842_526_1_1564 (ec53842_526_1_6946 s B) (ec53842_526_1_7969 s p) (ec53842_526_1_9291 s p B)) (ec53842_526_1_7667 s B hB))))

private theorem ec53842_526_1_10223 :
    ∀ (s : Nat) (p : Nat.Primes), ec53842_526_1_45 (ec53842_526_1_251 p) s → ∀ (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8470 s p B) ec53842_526_1_6209 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8470 s p B) (Nat.add ec53842_526_1_6218 ec53842_526_1_6209) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (p : Nat.Primes) (hp : ec53842_526_1_45 (ec53842_526_1_251 p) s) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ ec53842_526_1_8494 s p B ec53842_526_1_6218 ec53842_526_1_6209 Bool.true Bool.true (ec53842_526_1_10216 s p hp B hB)

private theorem ec53842_526_1_10231 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @LT.lt Real Real.instLT (ec53842_526_1_6644 s B) (ec53842_526_1_6802 s B) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8995 s p B) (Nat.add ec53842_526_1_4674 ec53842_526_1_3978) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8999 s p B (ec53842_526_1_6644 s B) (ec53842_526_1_6802 s B) ec53842_526_1_4674 ec53842_526_1_3978 (ec53842_526_1_9006 s p B (ec53842_526_1_6486 s B) ec53842_526_1_4605 (nat_lit 64) (ec53842_526_1_8994 s p B ec53842_526_1_2517 (ec53842_526_1_6486 s B) (ec53842_526_1_8715 s p B) (ec53842_526_1_9611 s p B))) (ec53842_526_1_9733 s p B)

private theorem ec53842_526_1_10321 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8995 s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6537 s) ec53842_526_1_512) (Nat.add ec53842_526_1_4566 ec53842_526_1_3669) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_9002 s p B (ec53842_526_1_6537 s) ec53842_526_1_512 ec53842_526_1_4566 ec53842_526_1_3669 (ec53842_526_1_8980 s p B ec53842_526_1_2342 (ec53842_526_1_6537 s) (ec53842_526_1_8707 s p B) (ec53842_526_1_9634 s p B)) (ec53842_526_1_9878 s p B)

private theorem ec53842_526_1_10334 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8995 s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_7266 s p) ec53842_526_1_512) (Nat.add ec53842_526_1_4488 ec53842_526_1_3669) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_9002 s p B (ec53842_526_1_7266 s p) ec53842_526_1_512 ec53842_526_1_4488 ec53842_526_1_3669 (ec53842_526_1_9670 s p B) (ec53842_526_1_9878 s p B)

private theorem ec53842_526_1_10344 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @LT.lt Real Real.instLT (ec53842_526_1_6946 s B) (ec53842_526_1_7542 s p B) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8995 s p B) (Nat.add ec53842_526_1_4266 ec53842_526_1_3921) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8999 s p B (ec53842_526_1_6946 s B) (ec53842_526_1_7542 s p B) ec53842_526_1_4266 ec53842_526_1_3921 (ec53842_526_1_8994 s p B ec53842_526_1_1667 (ec53842_526_1_6946 s B) (ec53842_526_1_8554 s p B) (ec53842_526_1_9710 s p B)) (ec53842_526_1_8980 s p B ec53842_526_1_736 (ec53842_526_1_7542 s p B) (ec53842_526_1_7074 s) (ec53842_526_1_9734 s p B))

private theorem ec53842_526_1_10346 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @LE.le Real Real.instLE ec53842_526_1_513 (ec53842_526_1_6445 B) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8995 s p B) (Nat.add ec53842_526_1_3609 ec53842_526_1_4395) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_9841 s p B (ec53842_526_1_8980 s p B ec53842_526_1_1901 (ec53842_526_1_6445 B) (ec53842_526_1_8626 s p B) (ec53842_526_1_9689 s p B))

private theorem ec53842_526_1_10347 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8995 s p B) (Nat.add ec53842_526_1_3609 ec53842_526_1_4395) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ ec53842_526_1_10346 s p B (ec53842_526_1_6517 B hB)

private theorem ec53842_526_1_10348 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8686 s p B) (Nat.add ec53842_526_1_5960 ec53842_526_1_5857) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_9814 s p B (ec53842_526_1_8700 s p B ec53842_526_1_5128 ec53842_526_1_5034 Bool.false Bool.false (ec53842_526_1_8694 s p B ec53842_526_1_5086 Bool.false (nat_lit 31) (ec53842_526_1_8693 s p B (ec53842_526_1_6608 s B) (ec53842_526_1_6729 s B) ec53842_526_1_3543 ec53842_526_1_3891 (ec53842_526_1_8687 s p B ec53842_526_1_1628 (ec53842_526_1_6608 s B) (ec53842_526_1_8549 s p B) (ec53842_526_1_9368 s p B)) (ec53842_526_1_8698 s p B (ec53842_526_1_6486 s B) ec53842_526_1_3829 (nat_lit 10) (ec53842_526_1_8689 s p B ec53842_526_1_2026 (ec53842_526_1_6486 s B) (ec53842_526_1_8656 s p B) (ec53842_526_1_9118 s p B))) (ec53842_526_1_7564 s B))) (ec53842_526_1_8694 s p B ec53842_526_1_4953 Bool.false (nat_lit 47244640255) (ec53842_526_1_8696 s p B (ec53842_526_1_6724 s) (ec53842_526_1_6717 s) ec53842_526_1_3179 ec53842_526_1_3920 (ec53842_526_1_8699 s p B (ec53842_526_1_6523 s) ec53842_526_1_3059 (nat_lit 25000) (ec53842_526_1_8687 s p B ec53842_526_1_837 (ec53842_526_1_6523 s) (ec53842_526_1_8029 s p B) (ec53842_526_1_9529 s p B))) (ec53842_526_1_8689 s p B ec53842_526_1_2177 (ec53842_526_1_6717 s) (ec53842_526_1_8665 s p B) (ec53842_526_1_8691 s p B)) (ec53842_526_1_6968 s))))

private theorem ec53842_526_1_10361 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8995 s p B) (Nat.mul (Nat.succ (nat_lit 72089599)) ec53842_526_1_5298) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ ec53842_526_1_8997 s p B ec53842_526_1_5298 Bool.false (nat_lit 72089599) (ec53842_526_1_10347 s p B hB)

private theorem ec53842_526_1_10384 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @LT.lt Real Real.instLT (ec53842_526_1_6802 s B) (ec53842_526_1_7494 s p B) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8995 s p B) (Nat.add ec53842_526_1_3966 ec53842_526_1_4096) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8999 s p B (ec53842_526_1_6802 s B) (ec53842_526_1_7494 s p B) ec53842_526_1_3966 ec53842_526_1_4096 (ec53842_526_1_8994 s p B ec53842_526_1_911 (ec53842_526_1_6802 s B) (ec53842_526_1_7724 s p B) (ec53842_526_1_9729 s p B)) (ec53842_526_1_8980 s p B ec53842_526_1_1309 (ec53842_526_1_7494 s p B) (ec53842_526_1_8127 s p B) (ec53842_526_1_9722 s p B))

private theorem ec53842_526_1_10411 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8995 s p B) (Nat.add ec53842_526_1_5717 ec53842_526_1_5526) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_9004 s p B ec53842_526_1_5717 ec53842_526_1_5526 Bool.false Bool.false (ec53842_526_1_8997 s p B ec53842_526_1_5697 Bool.false (nat_lit 2699) (ec53842_526_1_9001 s p B (ec53842_526_1_6922 s p) (ec53842_526_1_6987 s p) ec53842_526_1_4777 ec53842_526_1_4784 (ec53842_526_1_8994 s p B ec53842_526_1_2942 (ec53842_526_1_6922 s p) (ec53842_526_1_8900 s p B) (ec53842_526_1_9518 s p B)) (ec53842_526_1_8980 s p B ec53842_526_1_3062 (ec53842_526_1_6987 s p) (ec53842_526_1_8911 s p B) (ec53842_526_1_9464 s p B)) (ec53842_526_1_6967 s p))) (ec53842_526_1_10087 s p B)

private theorem ec53842_526_1_10428 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @LT.lt Real Real.instLT ec53842_526_1_543 (ec53842_526_1_6726 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8995 s p B) (Nat.add ec53842_526_1_3662 ec53842_526_1_4221) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_9915 s p B (ec53842_526_1_8980 s p B ec53842_526_1_1595 (ec53842_526_1_6726 s) (ec53842_526_1_8488 s p B) (ec53842_526_1_9715 s p B))

private theorem ec53842_526_1_10443 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8995 s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6523 s) ec53842_526_1_512) (Nat.add ec53842_526_1_4178 ec53842_526_1_3669) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_9002 s p B (ec53842_526_1_6523 s) ec53842_526_1_512 ec53842_526_1_4178 ec53842_526_1_3669 (ec53842_526_1_8980 s p B ec53842_526_1_1491 (ec53842_526_1_6523 s) (ec53842_526_1_8369 s p B) (ec53842_526_1_9719 s p B)) (ec53842_526_1_9878 s p B)

private theorem ec53842_526_1_10447 :
    ∀ (s : Nat) (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8428 s B) (Nat.add ec53842_526_1_5479 ec53842_526_1_6138) (Bool.or Bool.true Bool.false) :=
  fun (s : Nat) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ ec53842_526_1_8449 s B ec53842_526_1_5479 ec53842_526_1_6138 Bool.true Bool.false (ec53842_526_1_8449 s B ec53842_526_1_2698 ec53842_526_1_5110 Bool.true Bool.true (ec53842_526_1_8447 s B ec53842_526_1_2466 Bool.true (nat_lit 7318353341619119165653537915229) (ec53842_526_1_8453 s B OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 (nat_lit 0) ec53842_526_1_2338 (ec53842_526_1_8456 s B) (ec53842_526_1_9477 s B) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec53842_526_1_8449 s B ec53842_526_1_2813 ec53842_526_1_4417 Bool.false Bool.true (ec53842_526_1_8447 s B ec53842_526_1_2613 Bool.false (nat_lit 6553599) (ec53842_526_1_8454 s B OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_513 (nat_lit 0) ec53842_526_1_2484 (ec53842_526_1_8456 s B) (ec53842_526_1_8435 s B ec53842_526_1_66 ec53842_526_1_513 ec53842_526_1_907 (ec53842_526_1_9449 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false))) (ec53842_526_1_8447 s B ec53842_526_1_4305 Bool.true (nat_lit 65530) (ec53842_526_1_8453 s B ec53842_526_1_1818 ec53842_526_1_569 ec53842_526_1_3027 ec53842_526_1_2538 (ec53842_526_1_8481 s B (nat_lit 100) (ec53842_526_1_9416 s B)) (ec53842_526_1_8486 s B (nat_lit 70) (ec53842_526_1_9477 s B)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2)))) (ec53842_526_1_9843 s B hB)

private theorem ec53842_526_1_10450 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8995 s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_7372 s p) ec53842_526_1_1796) (Nat.add ec53842_526_1_4021 ec53842_526_1_3808) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_9002 s p B (ec53842_526_1_7372 s p) ec53842_526_1_1796 ec53842_526_1_4021 ec53842_526_1_3808 (ec53842_526_1_8980 s p B ec53842_526_1_1201 (ec53842_526_1_7372 s p) (ec53842_526_1_7903 s p B) (ec53842_526_1_9726 s p B)) (ec53842_526_1_9807 s p B)

private theorem ec53842_526_1_10451 :
    ∀ (s : Nat) (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8428 s B) ec53842_526_1_6314 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8428 s B) (Nat.add ec53842_526_1_6235 ec53842_526_1_6314) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ ec53842_526_1_8449 s B ec53842_526_1_6235 ec53842_526_1_6314 Bool.true Bool.true (ec53842_526_1_10447 s B hB)

private theorem ec53842_526_1_10461 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8428 s B) (Nat.add ec53842_526_1_5936 ec53842_526_1_5774) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (B : Real) ↦ ec53842_526_1_9758 s genericMarker B (ec53842_526_1_8449 s B ec53842_526_1_5179 ec53842_526_1_4588 Bool.true Bool.true (ec53842_526_1_8447 s B ec53842_526_1_5149 Bool.true (nat_lit 6553499) (ec53842_526_1_8453 s B ec53842_526_1_513 ec53842_526_1_3341 ec53842_526_1_2541 ec53842_526_1_4606 (ec53842_526_1_9463 s B) (ec53842_526_1_8463 s B ec53842_526_1_1796 ec53842_526_1_3083 ec53842_526_1_3024 (ec53842_526_1_9369 s B) (ec53842_526_1_8446 s B ec53842_526_1_1638 ec53842_526_1_2835 (nat_lit 1) (ec53842_526_1_8435 s B ec53842_526_1_580 ec53842_526_1_1638 (ec53842_526_1_7368 s) (ec53842_526_1_9396 s B)))) ec53842_526_1_6360)) (ec53842_526_1_8447 s B ec53842_526_1_4519 Bool.true (nat_lit 396728729599) (ec53842_526_1_8453 s B ec53842_526_1_543 (ec53842_526_1_6726 s) ec53842_526_1_2539 ec53842_526_1_3324 (ec53842_526_1_8442 s B ec53842_526_1_335 ec53842_526_1_2293 (nat_lit 18446744073709551616) (ec53842_526_1_8433 s B (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 29273413366476476689592274127200)) (ec53842_526_1_9462 s B))) (ec53842_526_1_8435 s B ec53842_526_1_1436 (ec53842_526_1_6726 s) (ec53842_526_1_7811 s) (ec53842_526_1_9266 s B)) (ec53842_526_1_9324 s genericMarker))))

private theorem ec53842_526_1_10465 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8995 s p B) (Nat.add ec53842_526_1_3662 ec53842_526_1_4221) Bool.true :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_10428 s p B (ec53842_526_1_9324 s genericMarker)

private theorem ec53842_526_1_10474 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8995 s p B) (Nat.mul (Nat.succ (nat_lit 7740561859543039999999)) ec53842_526_1_5239) Bool.true :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8997 s p B ec53842_526_1_5239 Bool.true (nat_lit 7740561859543039999999) (ec53842_526_1_10465 s genericMarker p B)

private theorem ec53842_526_1_10475 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8995 s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6789 s) ec53842_526_1_1796) (Nat.add ec53842_526_1_3854 ec53842_526_1_3808) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_9767 s p B (ec53842_526_1_9807 s p B)

private theorem ec53842_526_1_10483 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8995 s p B) ec53842_526_1_5476 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8995 s p B) (Nat.add ec53842_526_1_5269 ec53842_526_1_5476) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_9004 s p B ec53842_526_1_5269 ec53842_526_1_5476 Bool.true Bool.true (ec53842_526_1_10474 s genericMarker p B)

private theorem ec53842_526_1_10493 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @Eq Real (ec53842_526_1_7494 s p B) (ec53842_526_1_7507 s p B) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8995 s p B) (Nat.add ec53842_526_1_4078 ec53842_526_1_5531) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_9001 s p B (ec53842_526_1_7494 s p B) (ec53842_526_1_7507 s p B) ec53842_526_1_4078 ec53842_526_1_5531 (ec53842_526_1_8994 s p B ec53842_526_1_1309 (ec53842_526_1_7494 s p B) (ec53842_526_1_8127 s p B) (ec53842_526_1_9722 s p B)) (ec53842_526_1_10046 s p B)

private theorem ec53842_526_1_10494 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8995 s p B) (Nat.add ec53842_526_1_4078 ec53842_526_1_5531) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_10493 s p B (ec53842_526_1_7496 s p B)

private theorem ec53842_526_1_10510 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8995 s p B) (Nat.mul (Nat.succ (nat_lit 1599)) ec53842_526_1_5855) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8997 s p B ec53842_526_1_5855 Bool.false (nat_lit 1599) (ec53842_526_1_10494 s p B)

private theorem ec53842_526_1_10520 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @LT.lt Real Real.instLT (ec53842_526_1_6877 s) (ec53842_526_1_6668 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8995 s p B) (Nat.add ec53842_526_1_4699 ec53842_526_1_5357) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8999 s p B (ec53842_526_1_6877 s) (ec53842_526_1_6668 s) ec53842_526_1_4699 ec53842_526_1_5357 (ec53842_526_1_9006 s p B (ec53842_526_1_6717 s) ec53842_526_1_4662 (nat_lit 65536) (ec53842_526_1_8994 s p B ec53842_526_1_2644 (ec53842_526_1_6717 s) (ec53842_526_1_8742 s p B) (ec53842_526_1_9591 s p B))) (ec53842_526_1_10321 s p B)

private theorem ec53842_526_1_10522 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8995 s p B) (Nat.add ec53842_526_1_4699 ec53842_526_1_5357) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_10520 s p B (ec53842_526_1_7181 s)

private theorem ec53842_526_1_10524 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @Eq Real (ec53842_526_1_6946 s B) (ec53842_526_1_7044 s B) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8995 s p B) (Nat.add ec53842_526_1_5463 ec53842_526_1_4269) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_10208 s p B (ec53842_526_1_8980 s p B ec53842_526_1_1667 (ec53842_526_1_6946 s B) (ec53842_526_1_8554 s p B) (ec53842_526_1_9710 s p B))

private theorem ec53842_526_1_10526 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8995 s p B) (Nat.add ec53842_526_1_5463 ec53842_526_1_4269) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ ec53842_526_1_10524 s p B (ec53842_526_1_7667 s B hB)

private theorem ec53842_526_1_10527 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @LT.lt Real Real.instLT ec53842_526_1_1818 ec53842_526_1_569 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8995 s p B) (Nat.add ec53842_526_1_3837 ec53842_526_1_3605) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_9840 s p B (ec53842_526_1_9877 s p B)

private theorem ec53842_526_1_10528 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8995 s p B) (Nat.add ec53842_526_1_3837 ec53842_526_1_3605) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_10527 s p B OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2

private theorem ec53842_526_1_10539 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8995 s p B) (Nat.mul (Nat.succ (nat_lit 72089599)) ec53842_526_1_5859) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8997 s p B ec53842_526_1_5859 Bool.true (nat_lit 72089599) (ec53842_526_1_10522 s p B)

private theorem ec53842_526_1_10540 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8995 s p B) (Nat.mul (Nat.succ (nat_lit 72089599)) ec53842_526_1_5848) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ ec53842_526_1_8997 s p B ec53842_526_1_5848 Bool.false (nat_lit 72089599) (ec53842_526_1_10526 s p B hB)

private theorem ec53842_526_1_10542 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8995 s p B) (Nat.mul (Nat.succ (nat_lit 720922)) ec53842_526_1_5098) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8997 s p B ec53842_526_1_5098 Bool.true (nat_lit 720922) (ec53842_526_1_10528 s p B)

private theorem ec53842_526_1_10545 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8995 s p B) ec53842_526_1_6126 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8995 s p B) (Nat.add ec53842_526_1_5870 ec53842_526_1_6126) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_9004 s p B ec53842_526_1_5870 ec53842_526_1_6126 Bool.true Bool.true (ec53842_526_1_10539 s p B)

private theorem ec53842_526_1_10548 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8995 s p B) ec53842_526_1_6123 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8995 s p B) (Nat.add ec53842_526_1_5129 ec53842_526_1_6123) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_9004 s p B ec53842_526_1_5129 ec53842_526_1_6123 Bool.true Bool.true (ec53842_526_1_10542 s p B)

private theorem ec53842_526_1_10554 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8995 s p B) (Nat.add ec53842_526_1_5599 ec53842_526_1_5617) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_10040 s p B (ec53842_526_1_9794 s p B)

private theorem ec53842_526_1_10563 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8470 s p B) (Nat.add ec53842_526_1_5956 ec53842_526_1_5867) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_10110 s genericMarker p B (ec53842_526_1_9772 s genericMarker p B)

private theorem ec53842_526_1_10570 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8995 s p B) (Nat.add ec53842_526_1_3782 ec53842_526_1_3871) (Bool.or Bool.true Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_9998 s p B (ec53842_526_1_9914 s p B)

private theorem ec53842_526_1_10599 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8995 s p B) (Nat.add ec53842_526_1_5720 ec53842_526_1_5330) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ ec53842_526_1_9004 s p B ec53842_526_1_5720 ec53842_526_1_5330 Bool.false Bool.false (ec53842_526_1_8997 s p B ec53842_526_1_5709 Bool.false (nat_lit 2699) (ec53842_526_1_9001 s p B (ec53842_526_1_7346 s p) (ec53842_526_1_7347 s p) ec53842_526_1_4715 ec53842_526_1_4859 (ec53842_526_1_8994 s p B ec53842_526_1_2763 (ec53842_526_1_7346 s p) (ec53842_526_1_8769 s p B) (ec53842_526_1_9569 s p B)) (ec53842_526_1_8980 s p B ec53842_526_1_3414 (ec53842_526_1_7347 s p) (ec53842_526_1_8934 s p B) (ec53842_526_1_8996 s p B)) (ec53842_526_1_9053 s p))) (ec53842_526_1_10361 s p B hB)

private theorem ec53842_526_1_10614 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @LE.le Real Real.instLE (ec53842_526_1_6932 s) (ec53842_526_1_6917 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8995 s p B) (Nat.add ec53842_526_1_4744 ec53842_526_1_5133) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_9003 s p B (ec53842_526_1_6932 s) (ec53842_526_1_6917 s) ec53842_526_1_4744 ec53842_526_1_5133 (ec53842_526_1_8994 s p B ec53842_526_1_2837 (ec53842_526_1_6932 s) (ec53842_526_1_8859 s p B) (ec53842_526_1_9544 s p B)) (ec53842_526_1_10475 s p B)

private theorem ec53842_526_1_10654 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8995 s p B) (Nat.add ec53842_526_1_4744 ec53842_526_1_5133) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_10614 s p B (ec53842_526_1_7151 s (ec53842_526_1_9196 s) (ec53842_526_1_667 (ec53842_526_1_7380 s) (Nat.add ec53842_526_1_2688 ec53842_526_1_1637) (ec53842_526_1_6747 s) (ec53842_526_1_6773 s) ec53842_526_1_1108 (Nat.mul (nat_lit 2) ec53842_526_1_632) (ec53842_526_1_7400 s ec53842_526_1_290 (ec53842_526_1_6747 s) (ec53842_526_1_7019 s) (ec53842_526_1_7431 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53842_526_1_7421 s) (ec53842_526_1_6607 s) ec53842_526_1_632 (nat_lit 2) (ec53842_526_1_7415 s (nat_lit 1) (ec53842_526_1_6607 s) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec53842_526_1_8262 s))) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53842_526_1_7421 s) ec53842_526_1_2688 ec53842_526_1_1637 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec53842_526_1_7421 s) (ec53842_526_1_6747 s) (ec53842_526_1_6796 s) ec53842_526_1_1179 ec53842_526_1_1669 (ec53842_526_1_7415 s ec53842_526_1_290 (ec53842_526_1_6747 s) (ec53842_526_1_7019 s) (ec53842_526_1_7431 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec53842_526_1_7421 s) (ec53842_526_1_6607 s) ec53842_526_1_563 ec53842_526_1_617 ec53842_526_1_863 (ec53842_526_1_8566 s) (ec53842_526_1_7400 s ec53842_526_1_105 ec53842_526_1_563 (ec53842_526_1_6893 s) (ec53842_526_1_7964 s))) (ec53842_526_1_6684 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53842_526_1_7421 s) ec53842_526_1_563 (ec53842_526_1_6607 s) ec53842_526_1_974 ec53842_526_1_617 (ec53842_526_1_7415 s ec53842_526_1_105 ec53842_526_1_563 (ec53842_526_1_6893 s) (ec53842_526_1_7964 s)) (ec53842_526_1_8566 s) (ec53842_526_1_7850 s)))))

private theorem ec53842_526_1_10657 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8995 s p B) (Nat.mul (Nat.succ (nat_lit 2699)) ec53842_526_1_5788) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8997 s p B ec53842_526_1_5788 Bool.false (nat_lit 2699) (ec53842_526_1_10654 s p B)

private theorem ec53842_526_1_10661 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8995 s p B) ec53842_526_1_5151 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8995 s p B) (Nat.add ec53842_526_1_5798 ec53842_526_1_5151) (Bool.or Bool.false Bool.true) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_9004 s p B ec53842_526_1_5798 ec53842_526_1_5151 Bool.false Bool.true (ec53842_526_1_10657 s p B)

private theorem ec53842_526_1_10662 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @LT.lt Real Real.instLT (ec53842_526_1_7464 s p) (ec53842_526_1_7389 s p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8995 s p B) (Nat.add ec53842_526_1_4104 ec53842_526_1_5340) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8999 s p B (ec53842_526_1_7464 s p) (ec53842_526_1_7389 s p) ec53842_526_1_4104 ec53842_526_1_5340 (ec53842_526_1_9006 s p B (ec53842_526_1_7372 s p) ec53842_526_1_4023 (nat_lit 65536) (ec53842_526_1_8994 s p B ec53842_526_1_1201 (ec53842_526_1_7372 s p) (ec53842_526_1_7903 s p B) (ec53842_526_1_9726 s p B))) (ec53842_526_1_10334 s p B)

private theorem ec53842_526_1_10679 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8995 s p B) (Nat.add ec53842_526_1_5746 ec53842_526_1_6077) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ ec53842_526_1_9004 s p B ec53842_526_1_5746 ec53842_526_1_6077 Bool.false Bool.false (ec53842_526_1_8997 s p B ec53842_526_1_5729 Bool.false (nat_lit 2699) (ec53842_526_1_9001 s p B (ec53842_526_1_6659 s) (ec53842_526_1_6678 s) ec53842_526_1_4818 ec53842_526_1_4835 (ec53842_526_1_8994 s p B ec53842_526_1_3167 (ec53842_526_1_6659 s) (ec53842_526_1_8919 s p B) (ec53842_526_1_9379 s p B)) (ec53842_526_1_8980 s p B ec53842_526_1_3321 (ec53842_526_1_6678 s) (ec53842_526_1_8926 s p B) (ec53842_526_1_9234 s p B)) (ec53842_526_1_6625 s))) (ec53842_526_1_10599 s p B hB)

private theorem ec53842_526_1_10680 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @LT.lt Real Real.instLT (ec53842_526_1_6870 s) (ec53842_526_1_6686 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8995 s p B) (Nat.add ec53842_526_1_4287 ec53842_526_1_5228) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8999 s p B (ec53842_526_1_6870 s) (ec53842_526_1_6686 s) ec53842_526_1_4287 ec53842_526_1_5228 (ec53842_526_1_9006 s p B (ec53842_526_1_6726 s) ec53842_526_1_4195 (nat_lit 65536) (ec53842_526_1_8994 s p B ec53842_526_1_1595 (ec53842_526_1_6726 s) (ec53842_526_1_8488 s p B) (ec53842_526_1_9715 s p B))) (ec53842_526_1_10443 s p B)

private theorem ec53842_526_1_10681 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8995 s p B) (Nat.add ec53842_526_1_4287 ec53842_526_1_5228) Bool.true :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_10680 s p B (ec53842_526_1_7801 s genericMarker)

private theorem ec53842_526_1_10687 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8995 s p B) ec53842_526_1_6258 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8995 s p B) (Nat.add ec53842_526_1_6232 ec53842_526_1_6258) (Bool.or Bool.false Bool.true) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ ec53842_526_1_9004 s p B ec53842_526_1_6232 ec53842_526_1_6258 Bool.false Bool.true (ec53842_526_1_10679 s p B hB)

private theorem ec53842_526_1_10688 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8995 s p B) (Nat.mul (Nat.succ (nat_lit 118111600639999999)) ec53842_526_1_5741) Bool.true :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8997 s p B ec53842_526_1_5741 Bool.true (nat_lit 118111600639999999) (ec53842_526_1_10681 s genericMarker p B)

private theorem ec53842_526_1_10691 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8995 s p B) ec53842_526_1_6210 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8995 s p B) (Nat.add ec53842_526_1_5757 ec53842_526_1_6210) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_9004 s p B ec53842_526_1_5757 ec53842_526_1_6210 Bool.true Bool.true (ec53842_526_1_10688 s genericMarker p B)

private theorem ec53842_526_1_10706 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @LE.le Real Real.instLE (ec53842_526_1_7542 s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_7372 s p) ec53842_526_1_1796) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8995 s p B) (Nat.add ec53842_526_1_3895 ec53842_526_1_5217) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_9003 s p B (ec53842_526_1_7542 s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_7372 s p) ec53842_526_1_1796) ec53842_526_1_3895 ec53842_526_1_5217 (ec53842_526_1_8994 s p B ec53842_526_1_736 (ec53842_526_1_7542 s p B) (ec53842_526_1_7074 s) (ec53842_526_1_9734 s p B)) (ec53842_526_1_10450 s p B)

private theorem ec53842_526_1_10720 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8995 s p B) (Nat.add ec53842_526_1_4104 ec53842_526_1_5340) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_10662 s p B (ec53842_526_1_7411 s p (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_7346 s p) (ec53842_526_1_7266 s p) (ec53842_526_1_656 (ec53842_526_1_7778 s p) ec53842_526_1_3885 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_7346 s p) (nat_lit 0) ec53842_526_1_1200 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec53842_526_1_7791 s p)) (ec53842_526_1_7790 s p ec53842_526_1_186 (ec53842_526_1_7346 s p) (ec53842_526_1_7514 s p) (ec53842_526_1_7799 s p)) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (ec53842_526_1_7810 s p ec53842_526_1_865 ec53842_526_1_3411 Bool.false Bool.false (ec53842_526_1_7828 s p (ec53842_526_1_6956 s p) (nat_lit 0) ec53842_526_1_689 (ec53842_526_1_7821 s p) (ec53842_526_1_7789 s p (nat_lit 1) (ec53842_526_1_6956 s p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec53842_526_1_8760 s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6922 s p) (ec53842_526_1_6956 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6987 s p) (ec53842_526_1_6922 s p) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec53842_526_1_6528 s) (ec53842_526_1_6554 p)).2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec53842_526_1_6449 s)).1 (ec53842_526_1_7613 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec53842_526_1_6922 s p) (ec53842_526_1_6987 s p) (ec53842_526_1_6967 s p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec53842_526_1_6956 s p) (ec53842_526_1_6922 s p) (ec53842_526_1_7512 s p)))) (ec53842_526_1_7810 s p ec53842_526_1_1094 ec53842_526_1_2665 Bool.false Bool.false (ec53842_526_1_7828 s p (ec53842_526_1_6932 s) (nat_lit 0) ec53842_526_1_953 (ec53842_526_1_7821 s p) (ec53842_526_1_7789 s p ec53842_526_1_94 (ec53842_526_1_6932 s) (ec53842_526_1_7083 s p) (ec53842_526_1_8611 s p)) (ec53842_526_1_758 (ec53842_526_1_6932 s) ec53842_526_1_1037 (ec53842_526_1_545 (ec53842_526_1_6747 s) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec53842_526_1_6725 s)).2 (ec53842_526_1_9196 s)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec53842_526_1_7791 s p) (ec53842_526_1_7430 s p) (ec53842_526_1_7346 s p) ec53842_526_1_1703 ec53842_526_1_1202 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec53842_526_1_7791 s p) (ec53842_526_1_6956 s p) (ec53842_526_1_6932 s) ec53842_526_1_726 ec53842_526_1_877 (ec53842_526_1_7790 s p (nat_lit 1) (ec53842_526_1_6956 s p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec53842_526_1_8760 s p)) (ec53842_526_1_7790 s p ec53842_526_1_94 (ec53842_526_1_6932 s) (ec53842_526_1_7083 s p) (ec53842_526_1_8611 s p))) (ec53842_526_1_7789 s p ec53842_526_1_186 (ec53842_526_1_7346 s p) (ec53842_526_1_7514 s p) (ec53842_526_1_7799 s p)) (ec53842_526_1_7499 s p (ec53842_526_1_7676 s p (ec53842_526_1_9206 s p) (ec53842_526_1_9052 s p))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec53842_526_1_7266 s p) (ec53842_526_1_7346 s p) (ec53842_526_1_7851 s p))))

private theorem ec53842_526_1_10725 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8995 s p B) (Nat.mul (Nat.succ (nat_lit 1099)) ec53842_526_1_5768) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8997 s p B ec53842_526_1_5768 Bool.true (nat_lit 1099) (ec53842_526_1_10720 s p B)

private theorem ec53842_526_1_10737 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8428 s B) (Nat.add ec53842_526_1_6175 ec53842_526_1_6194) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ ec53842_526_1_9962 s genericMarker B hB (ec53842_526_1_10461 s genericMarker B)

private theorem ec53842_526_1_10739 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8995 s p B) (Nat.add ec53842_526_1_5546 ec53842_526_1_6109) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_10184 s p B (ec53842_526_1_10411 s p B)

private theorem ec53842_526_1_10780 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8995 s p B) (Nat.add ec53842_526_1_5539 ec53842_526_1_6094) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_10155 s p B (ec53842_526_1_10554 s p B)

private theorem ec53842_526_1_10783 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8995 s p B) ec53842_526_1_6220 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8995 s p B) (Nat.add ec53842_526_1_6214 ec53842_526_1_6220) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_9004 s p B ec53842_526_1_6214 ec53842_526_1_6220 Bool.false Bool.false (ec53842_526_1_10780 s p B)

private theorem ec53842_526_1_10799 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), ec53842_526_1_45 (ec53842_526_1_251 p) s → ∀ (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8470 s p B) (Nat.add ec53842_526_1_6218 ec53842_526_1_6209) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) (hp : ec53842_526_1_45 (ec53842_526_1_251 p) s) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ ec53842_526_1_10223 s p hp B hB (ec53842_526_1_10563 s genericMarker p B)

private theorem ec53842_526_1_10819 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8995 s p B) (Nat.add ec53842_526_1_6020 ec53842_526_1_5776) (Bool.or Bool.false Bool.true) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_9004 s p B ec53842_526_1_6020 ec53842_526_1_5776 Bool.false Bool.true (ec53842_526_1_8997 s p B ec53842_526_1_6015 Bool.false (nat_lit 2699) (ec53842_526_1_9001 s p B (ec53842_526_1_7347 s p) (ec53842_526_1_7435 s p) ec53842_526_1_4870 ec53842_526_1_5677 (ec53842_526_1_8994 s p B ec53842_526_1_3414 (ec53842_526_1_7347 s p) (ec53842_526_1_8934 s p B) (ec53842_526_1_8996 s p B)) (ec53842_526_1_9002 s p B (ec53842_526_1_6932 s) (ec53842_526_1_6922 s p) ec53842_526_1_4748 ec53842_526_1_4775 (ec53842_526_1_8980 s p B ec53842_526_1_2837 (ec53842_526_1_6932 s) (ec53842_526_1_8859 s p B) (ec53842_526_1_9544 s p B)) (ec53842_526_1_8980 s p B ec53842_526_1_2942 (ec53842_526_1_6922 s p) (ec53842_526_1_8900 s p B) (ec53842_526_1_9518 s p B))) (ec53842_526_1_9219 s p))) (ec53842_526_1_10725 s p B)

private theorem ec53842_526_1_10877 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8995 s p B) (Nat.add ec53842_526_1_5798 ec53842_526_1_5151) (Bool.or Bool.false Bool.true) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_10661 s p B (ec53842_526_1_10570 s p B)

private theorem ec53842_526_1_10881 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8995 s p B) ec53842_526_1_6204 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8995 s p B) (Nat.add ec53842_526_1_6081 ec53842_526_1_6204) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_9004 s p B ec53842_526_1_6081 ec53842_526_1_6204 Bool.true Bool.true (ec53842_526_1_10877 s p B)

private theorem ec53842_526_1_10883 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 198070406285660843994597457926556200) ec53842_526_1_1912 (ec53842_526_1_8379 s B) ec53842_526_1_1594 (ec53842_526_1_8154 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_9164 s B

private theorem ec53842_526_1_10884 :
    ∀ (s : Nat) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8421 s B) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8421 s B) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8421 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8452 s B

private theorem ec53842_526_1_10885 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @LT.lt Real Real.instLT ec53842_526_1_543 (ec53842_526_1_6726 s) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_9324 s genericMarker

private theorem ec53842_526_1_10887 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 198070406285660843994597457926556200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 198070406285660843994597457926556200) ec53842_526_1_1912 (ec53842_526_1_8379 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198070406285660843994597457926556200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 198070406285660843994597457926556200) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 198070406285660843994597457926556200) ec53842_526_1_1912 (ec53842_526_1_8379 s B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_1912 d) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8417 s B

private theorem ec53842_526_1_10888 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 198070406285660843994597457926556200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 198070406285660843994597457926556200) ec53842_526_1_1912 (ec53842_526_1_8379 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198070406285660843994597457926556200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 198070406285660843994597457926556200) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 198070406285660843994597457926556200) ec53842_526_1_1912 (ec53842_526_1_8379 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_1912 d) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8423 s B

private theorem ec53842_526_1_10891 :
    ∀ (s : Nat) (B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8421 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8421 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8451 s B

private theorem ec53842_526_1_10892 :
    ∀ (s : Nat) (B : Real) (k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8421 s B) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8421 s B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8421 s B) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8450 s B

private theorem ec53842_526_1_10893 :
    ∀ (s : Nat) (B : Real) (k : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8421 s B) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8421 s B) (Nat.mul (Nat.succ n) k) s_1 :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8440 s B

private theorem ec53842_526_1_10894 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → ec53842_526_1_6827 s B (ec53842_526_1_6644 s B) → False :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) (h : ec53842_526_1_6827 s B (ec53842_526_1_6644 s B)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 3168999735389658099011939867394048100) ec53842_526_1_1492 (ec53842_526_1_7833 s) (Nat.add ec53842_526_1_5759 ec53842_526_1_6135) (ec53842_526_1_7886 s ec53842_526_1_5759 ec53842_526_1_6135 Bool.true Bool.true (ec53842_526_1_7886 s ec53842_526_1_4712 ec53842_526_1_5074 Bool.true Bool.true (ec53842_526_1_7886 s ec53842_526_1_4010 ec53842_526_1_1842 Bool.true Bool.true (ec53842_526_1_7894 s ec53842_526_1_3914 Bool.true (nat_lit 24) (ec53842_526_1_7895 s ec53842_526_1_2938 (ec53842_526_1_6523 s) ec53842_526_1_2213 ec53842_526_1_2310 (ec53842_526_1_7877 s ec53842_526_1_1018 ec53842_526_1_2938 (ec53842_526_1_7546 s) (ec53842_526_1_8867 s)) (ec53842_526_1_8868 s) (ec53842_526_1_7521 s genericMarker))) (ec53842_526_1_7894 s ec53842_526_1_1615 Bool.true (nat_lit 792249933847414524022869076850769919) (ec53842_526_1_7895 s OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 (nat_lit 0) ec53842_526_1_1546 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53842_526_1_7868 s)) (ec53842_526_1_9142 s) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (ec53842_526_1_7886 s ec53842_526_1_3353 ec53842_526_1_4009 Bool.true Bool.false (ec53842_526_1_7894 s ec53842_526_1_3232 Bool.true (nat_lit 262143) (ec53842_526_1_7895 s ec53842_526_1_1818 ec53842_526_1_569 ec53842_526_1_1743 ec53842_526_1_1635 (ec53842_526_1_7883 s ec53842_526_1_1638 ec53842_526_1_1705 (nat_lit 100) (ec53842_526_1_7877 s ec53842_526_1_148 ec53842_526_1_1638 ec53842_526_1_793 (ec53842_526_1_9113 s))) (ec53842_526_1_7919 s (nat_lit 70) (ec53842_526_1_9142 s)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2)) (ec53842_526_1_7894 s ec53842_526_1_3896 Bool.false (nat_lit 26214399) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec53842_526_1_7868 s) (ec53842_526_1_6724 s) (ec53842_526_1_6717 s) ec53842_526_1_2473 ec53842_526_1_2053 (ec53842_526_1_7883 s (ec53842_526_1_6523 s) ec53842_526_1_2404 (nat_lit 25000) (ec53842_526_1_7877 s ec53842_526_1_1172 (ec53842_526_1_6523 s) (ec53842_526_1_7608 s) (ec53842_526_1_8635 s))) (ec53842_526_1_7870 s ec53842_526_1_747 (ec53842_526_1_6717 s) (ec53842_526_1_7197 s) (ec53842_526_1_8972 s)) (ec53842_526_1_6968 s))))) (ec53842_526_1_7886 s ec53842_526_1_5464 ec53842_526_1_5830 Bool.true Bool.true (ec53842_526_1_7886 s ec53842_526_1_3868 ec53842_526_1_4757 Bool.false Bool.true (ec53842_526_1_7894 s ec53842_526_1_3711 Bool.false (nat_lit 24) (ec53842_526_1_7899 s ec53842_526_1_1905 ec53842_526_1_2938 ec53842_526_1_2056 ec53842_526_1_2259 (ec53842_526_1_7883 s ec53842_526_1_1804 ec53842_526_1_1948 (nat_lit 1048576) (ec53842_526_1_7877 s ec53842_526_1_426 ec53842_526_1_1804 (ec53842_526_1_6993 s) (ec53842_526_1_9044 s))) (ec53842_526_1_7870 s ec53842_526_1_1018 ec53842_526_1_2938 (ec53842_526_1_7546 s) (ec53842_526_1_8867 s)) (ec53842_526_1_3080 ec53842_526_1_1804 (ec53842_526_1_3048 ec53842_526_1_1989 ec53842_526_1_314 ec53842_526_1_5205)).1)) (ec53842_526_1_7894 s ec53842_526_1_4711 Bool.true (nat_lit 655333785574) (ec53842_526_1_7895 s (ec53842_526_1_6870 s) (ec53842_526_1_6686 s) ec53842_526_1_2653 ec53842_526_1_3572 (ec53842_526_1_7883 s (ec53842_526_1_6726 s) ec53842_526_1_2519 (nat_lit 65536) (ec53842_526_1_7877 s ec53842_526_1_1257 (ec53842_526_1_6726 s) (ec53842_526_1_7691 s) (ec53842_526_1_7867 s))) (ec53842_526_1_7940 s ec53842_526_1_512 ec53842_526_1_2310 ec53842_526_1_1674 (ec53842_526_1_8868 s) (ec53842_526_1_7919 s (nat_lit 1048576) (ec53842_526_1_9142 s))) (ec53842_526_1_7801 s genericMarker)))) (ec53842_526_1_7886 s ec53842_526_1_4589 ec53842_526_1_5342 Bool.false Bool.true (ec53842_526_1_7894 s ec53842_526_1_4500 Bool.false (nat_lit 26214399) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec53842_526_1_7868 s) (ec53842_526_1_6723 s) (ec53842_526_1_6631 s) ec53842_526_1_1815 ec53842_526_1_3754 (ec53842_526_1_7877 s ec53842_526_1_240 (ec53842_526_1_6723 s) ec53842_526_1_2778 (ec53842_526_1_9076 s)) (ec53842_526_1_7940 s ec53842_526_1_1804 ec53842_526_1_2310 ec53842_526_1_1867 (ec53842_526_1_8868 s) (ec53842_526_1_7870 s ec53842_526_1_426 ec53842_526_1_1804 (ec53842_526_1_6993 s) (ec53842_526_1_9044 s))) (ec53842_526_1_7725 s genericMarker))) (ec53842_526_1_7886 s ec53842_526_1_3797 ec53842_526_1_4413 Bool.true Bool.false (ec53842_526_1_7894 s ec53842_526_1_3644 Bool.true (nat_lit 42947954971443199) (ec53842_526_1_7895 s ec53842_526_1_543 (ec53842_526_1_6726 s) ec53842_526_1_1625 ec53842_526_1_2479 (ec53842_526_1_7883 s ec53842_526_1_335 ec53842_526_1_1587 (nat_lit 18446744073709551616) (ec53842_526_1_7877 s (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3168999735389658099011939867394048100)) (ec53842_526_1_9131 s))) (ec53842_526_1_7870 s ec53842_526_1_1257 (ec53842_526_1_6726 s) (ec53842_526_1_7691 s) (ec53842_526_1_7867 s)) (ec53842_526_1_10885 s genericMarker))) (ec53842_526_1_7894 s ec53842_526_1_4326 Bool.false (nat_lit 26214399) (ec53842_526_1_7899 s (ec53842_526_1_6717 s) (ec53842_526_1_6887 s) ec53842_526_1_2043 ec53842_526_1_3291 (ec53842_526_1_7877 s ec53842_526_1_747 (ec53842_526_1_6717 s) (ec53842_526_1_7197 s) (ec53842_526_1_8972 s)) (ec53842_526_1_7890 s (ec53842_526_1_6723 s) ec53842_526_1_1796 ec53842_526_1_1764 ec53842_526_1_1758 (ec53842_526_1_7870 s ec53842_526_1_240 (ec53842_526_1_6723 s) ec53842_526_1_2778 (ec53842_526_1_9076 s)) (ec53842_526_1_7882 s ec53842_526_1_1638 ec53842_526_1_1690 (nat_lit 1) (ec53842_526_1_7870 s ec53842_526_1_148 ec53842_526_1_1638 ec53842_526_1_793 (ec53842_526_1_9113 s)))) (ec53842_526_1_6552 s (ec53842_526_1_6500 s) (ec53842_526_1_6951 s (ec53842_526_1_7480 s genericMarker)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 198070406285660843994597457926556200) ec53842_526_1_1912 (ec53842_526_1_8379 s B) (Nat.add ec53842_526_1_6117 ec53842_526_1_6276) (ec53842_526_1_6537 s) (ec53842_526_1_6663 s) ec53842_526_1_2834 (Nat.mul (nat_lit 2) ec53842_526_1_2648) (ec53842_526_1_9306 s B) (ec53842_526_1_10891 s B (ec53842_526_1_6500 s) ec53842_526_1_2648 (nat_lit 2) (ec53842_526_1_10888 s B ec53842_526_1_715 (ec53842_526_1_6500 s) (ec53842_526_1_7698 s B) (ec53842_526_1_9340 s B))) (nat_lit 24) (@Eq.refl Bool Bool.true) Bool.true (ec53842_526_1_10125 s B (ec53842_526_1_10143 s genericMarker B hB (ec53842_526_1_10892 s B ec53842_526_1_5235 ec53842_526_1_5743 Bool.false Bool.true (ec53842_526_1_10893 s B ec53842_526_1_5189 Bool.false (nat_lit 49) (ec53842_526_1_8439 s B (ec53842_526_1_10889 s B) (ec53842_526_1_6840 s B) ec53842_526_1_3140 ec53842_526_1_4468 (ec53842_526_1_10888 s B ec53842_526_1_1494 (ec53842_526_1_10889 s B) (ec53842_526_1_10886 s B) (ec53842_526_1_10883 s B)) (ec53842_526_1_10884 s B (ec53842_526_1_6510 s) (ec53842_526_1_6445 B) ec53842_526_1_3230 ec53842_526_1_2546 (ec53842_526_1_10887 s B ec53842_526_1_1594 (ec53842_526_1_6510 s) (ec53842_526_1_8154 s B) (ec53842_526_1_9114 s B)) (ec53842_526_1_10887 s B ec53842_526_1_471 (ec53842_526_1_6445 B) (ec53842_526_1_7623 s B) (ec53842_526_1_9373 s B))) (ec53842_526_1_7598 s B hB))) (ec53842_526_1_10892 s B ec53842_526_1_4579 ec53842_526_1_5084 Bool.true Bool.false (ec53842_526_1_10893 s B ec53842_526_1_4521 Bool.true (nat_lit 2684354559999999) (ec53842_526_1_8445 s B ec53842_526_1_543 (ec53842_526_1_6726 s) ec53842_526_1_2401 ec53842_526_1_3397 (ec53842_526_1_10891 s B ec53842_526_1_335 ec53842_526_1_2206 (nat_lit 18446744073709551616) (ec53842_526_1_10888 s B ec53842_526_1_40 ec53842_526_1_335 (ec53842_526_1_7184 s B) (ec53842_526_1_9418 s B))) (ec53842_526_1_10887 s B ec53842_526_1_1783 (ec53842_526_1_6726 s) (ec53842_526_1_8255 s B) (ec53842_526_1_8437 s B)) (ec53842_526_1_10885 s genericMarker))) (ec53842_526_1_10893 s B ec53842_526_1_5043 Bool.false (nat_lit 49) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53842_526_1_8421 s B) (ec53842_526_1_10890 s B) (ec53842_526_1_6784 s B ec53842_526_1_1731) ec53842_526_1_2094 ec53842_526_1_4571 (ec53842_526_1_10888 s B (nat_lit 1) (ec53842_526_1_10890 s B) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 198070406285660843994597457926556200)) (ec53842_526_1_9439 s B)) (ec53842_526_1_10884 s B (ec53842_526_1_10889 s B) ec53842_526_1_1731 ec53842_526_1_3139 ec53842_526_1_2861 (ec53842_526_1_10887 s B ec53842_526_1_1494 (ec53842_526_1_10889 s B) (ec53842_526_1_10886 s B) (ec53842_526_1_10883 s B)) (ec53842_526_1_8455 s B ec53842_526_1_1638 ec53842_526_1_2771 (nat_lit 6) (ec53842_526_1_10887 s B ec53842_526_1_861 ec53842_526_1_1638 (ec53842_526_1_7793 s B) (ec53842_526_1_9307 s B)))) (ec53842_526_1_202 (nat_lit 6) (ec53842_526_1_6802 s B) (ec53842_526_1_6486 s B) (ec53842_526_1_7375 s B hB) h))))))))))))))) (@Eq.refl Bool Bool.true)

private theorem ec53842_526_1_10895 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → (@LT.lt Real Real.instLT (ec53842_526_1_6644 s B) (ec53842_526_1_6802 s B) → False) → False :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.splitGuard (ec53842_526_1_6802 s B) (ec53842_526_1_6644 s B) (ec53842_526_1_10894 s genericMarker B hB)

private theorem ec53842_526_1_10899 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8428 s B) (Nat.add ec53842_526_1_6235 ec53842_526_1_6314) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ ec53842_526_1_10451 s B hB (ec53842_526_1_10737 s genericMarker B hB)

private theorem ec53842_526_1_10917 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → @LT.lt Real Real.instLT (ec53842_526_1_6868 s) (ec53842_526_1_6848 s B) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 29273413366476476689592274127200) ec53842_526_1_2191 (ec53842_526_1_8370 s B) (Nat.add ec53842_526_1_6235 ec53842_526_1_6314) (ec53842_526_1_6868 s) (ec53842_526_1_6848 s B) (ec53842_526_1_2264 ec53842_526_1_1655) (Nat.add ec53842_526_1_3648 ec53842_526_1_3000) (ec53842_526_1_8435 s B ec53842_526_1_1655 (ec53842_526_1_6868 s) (ec53842_526_1_7975 s B) (ec53842_526_1_9165 s B)) (ec53842_526_1_8444 s B (ec53842_526_1_6680 s B) ec53842_526_1_1770 ec53842_526_1_3648 ec53842_526_1_3000 (ec53842_526_1_8433 s B ec53842_526_1_1914 (ec53842_526_1_6680 s B) (ec53842_526_1_8209 s B) (ec53842_526_1_8974 s B)) (ec53842_526_1_8481 s B (nat_lit 4) (ec53842_526_1_9416 s B))) (nat_lit 99) (@Eq.refl Bool Bool.true) (ec53842_526_1_10899 s genericMarker B hB)

private theorem ec53842_526_1_10918 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_526_1_6666 s B) (ec53842_526_1_6678 s) → False :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_526_1_6666 s B) (ec53842_526_1_6678 s)) (ec53842_526_1_6848 s B) (ec53842_526_1_6868 s) (ec53842_526_1_176 (nat_lit 4) (nat_lit 0) (ec53842_526_1_6486 s B) (ec53842_526_1_6678 s) (ec53842_526_1_7264 s B hB)) (ec53842_526_1_10917 s genericMarker B hB)

private theorem ec53842_526_1_10919 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → @LT.lt Real Real.instLT (ec53842_526_1_6678 s) (ec53842_526_1_6666 s B) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec53842_526_1_6666 s B) (ec53842_526_1_6678 s) (ec53842_526_1_10918 s genericMarker B hB)

private theorem ec53842_526_1_10939 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes) (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8995 s p B) (Nat.add ec53842_526_1_4839 ec53842_526_1_4646) Bool.true :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ ec53842_526_1_8999 s p B (ec53842_526_1_6678 s) (ec53842_526_1_6666 s B) ec53842_526_1_4839 ec53842_526_1_4646 (ec53842_526_1_8994 s p B ec53842_526_1_3321 (ec53842_526_1_6678 s) (ec53842_526_1_8926 s p B) (ec53842_526_1_9234 s p B)) (ec53842_526_1_9011 s p B (nat_lit 16) (ec53842_526_1_9633 s p B)) (ec53842_526_1_10919 s genericMarker B hB)

private theorem ec53842_526_1_10940 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes) (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8995 s p B) (Nat.mul (Nat.succ (nat_lit 2699)) ec53842_526_1_5693) Bool.true :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ ec53842_526_1_8997 s p B ec53842_526_1_5693 Bool.true (nat_lit 2699) (ec53842_526_1_10939 s genericMarker p B hB)

private theorem ec53842_526_1_10941 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes) (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8995 s p B) ec53842_526_1_5705 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8995 s p B) (Nat.add ec53842_526_1_5703 ec53842_526_1_5705) (Bool.or Bool.true Bool.false) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ ec53842_526_1_9004 s p B ec53842_526_1_5703 ec53842_526_1_5705 Bool.true Bool.false (ec53842_526_1_10940 s genericMarker p B hB)

private theorem ec53842_526_1_10975 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8995 s p B) (Nat.add ec53842_526_1_5757 ec53842_526_1_6210) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_10691 s genericMarker p B (ec53842_526_1_10819 s p B)

private theorem ec53842_526_1_10976 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8995 s p B) (Nat.add ec53842_526_1_6214 ec53842_526_1_6220) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_10783 s p B (ec53842_526_1_10739 s p B)

private theorem ec53842_526_1_10977 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8995 s p B) ec53842_526_1_6274 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8995 s p B) (Nat.add ec53842_526_1_6280 ec53842_526_1_6274) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_9004 s p B ec53842_526_1_6280 ec53842_526_1_6274 Bool.true Bool.true (ec53842_526_1_10975 s genericMarker p B)

private theorem ec53842_526_1_11330 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5711526544388310391693173161176848664212) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5711526544388310391693173161176848664212) ec53842_526_1_2343 (ec53842_526_1_8681 s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5711526544388310391693173161176848664212) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5711526544388310391693173161176848664212) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5711526544388310391693173161176848664212) ec53842_526_1_2343 (ec53842_526_1_8681 s p B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_2343 d) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8689 s p B

private theorem ec53842_526_1_11331 :
    ∀ (s : Nat) (p : Nat.Primes) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8686 s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8686 s p B) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8686 s p B) (Nat.add k l) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8696 s p B

private theorem ec53842_526_1_11332 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5711526544388310391693173161176848664212) ec53842_526_1_2343 (ec53842_526_1_8681 s p B) ec53842_526_1_1449 (ec53842_526_1_8322 s p B) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_9492 s p B

private theorem ec53842_526_1_11333 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real) (k : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8995 s p B) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8995 s p B) (Nat.mul (Nat.succ n) k) s_1 :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8997 s p B

private theorem ec53842_526_1_11334 :
    ∀ (s : Nat) (p : Nat.Primes) (B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8686 s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8686 s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8699 s p B

private theorem ec53842_526_1_11335 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real) (k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8995 s p B) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8995 s p B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8995 s p B) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_9004 s p B

private theorem ec53842_526_1_11336 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8686 s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8692 s p B

private theorem ec53842_526_1_11338 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real) (k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8470 s p B) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8470 s p B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8470 s p B) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8494 s p B

private theorem ec53842_526_1_11339 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real) (k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8686 s p B) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8686 s p B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8686 s p B) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8700 s p B

private theorem ec53842_526_1_11340 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_2335 (ec53842_526_1_8466 s p B)) ec53842_526_1_335 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_2335 (nat_lit 1)) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_9506 s p B

private theorem ec53842_526_1_11342 :
    ∀ (s : Nat) (p : Nat.Primes) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8470 s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8470 s p B) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8470 s p B) (Nat.add k l) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8501 s p B

private theorem ec53842_526_1_11343 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12980583690011919650772781861921947648100) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_2335 (ec53842_526_1_8466 s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12980583690011919650772781861921947648100) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12980583690011919650772781861921947648100) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_2335 (ec53842_526_1_8466 s p B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_2335 d) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8483 s p B

private theorem ec53842_526_1_11344 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5711526544388310391693173161176848664212) ec53842_526_1_2343 (ec53842_526_1_8681 s p B) ec53842_526_1_697 (ec53842_526_1_7722 s p B) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_9547 s p B

private theorem ec53842_526_1_11345 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real) (k : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8686 s p B) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8686 s p B) (Nat.mul (Nat.succ n) k) s_1 :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8694 s p B

private theorem ec53842_526_1_11346 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5711526544388310391693173161176848664212) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5711526544388310391693173161176848664212) ec53842_526_1_2343 (ec53842_526_1_8681 s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5711526544388310391693173161176848664212) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5711526544388310391693173161176848664212) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5711526544388310391693173161176848664212) ec53842_526_1_2343 (ec53842_526_1_8681 s p B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_2343 d) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8687 s p B

private theorem ec53842_526_1_11347 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real) (k : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8470 s p B) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8470 s p B) (Nat.mul (Nat.succ n) k) s_1 :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8500 s p B

private theorem ec53842_526_1_11348 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8470 s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8508 s p B

private theorem ec53842_526_1_11349 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12980583690011919650772781861921947648100) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_2335 (ec53842_526_1_8466 s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12980583690011919650772781861921947648100) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12980583690011919650772781861921947648100) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_2335 (ec53842_526_1_8466 s p B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_2335 d) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8485 s p B

private theorem ec53842_526_1_11351 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_2335 (ec53842_526_1_8466 s p B) ec53842_526_1_746 (ec53842_526_1_7378 s p) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_9459 s p B

private theorem ec53842_526_1_11353 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5711526544388310391693173161176848664212) ec53842_526_1_2343 (ec53842_526_1_8681 s p B)) (ec53842_526_1_7494 s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_2343 ec53842_526_1_697) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_9548 s p B

private theorem ec53842_526_1_11354 :
    ∀ (s : Nat) (p : Nat.Primes) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8686 s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8686 s p B) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8686 s p B) (Nat.add k l) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8697 s p B

private theorem ec53842_526_1_11355 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), Not (ec53842_526_1_7515 s p B (ec53842_526_1_6802 s B)) → @LT.lt Real Real.instLT (ec53842_526_1_11328 s B) (ec53842_526_1_11350 s p B) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) (h : Not (ec53842_526_1_7515 s p B (ec53842_526_1_6802 s B))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec53842_526_1_11350 s p B) (ec53842_526_1_11328 s B) h

private theorem ec53842_526_1_11356 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → Not (ec53842_526_1_7515 s p B (ec53842_526_1_6802 s B)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6802 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_11350 s p B)) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) (h : Not (ec53842_526_1_7515 s p B (ec53842_526_1_6802 s B))) ↦ ec53842_526_1_6925 s B (ec53842_526_1_11350 s p B) (ec53842_526_1_11355 s p B h) (ec53842_526_1_7375 s B hB)

private theorem ec53842_526_1_11357 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → Not (ec53842_526_1_7515 s p B (ec53842_526_1_6802 s B)) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_11350 s p B) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) (h : Not (ec53842_526_1_7515 s p B (ec53842_526_1_6802 s B))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_11328 s B) (ec53842_526_1_11350 s p B) (ec53842_526_1_7616 s B hB) (ec53842_526_1_11355 s p B h)

private theorem ec53842_526_1_11364 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real) (k : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8995 s p B) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8995 s p B) (Nat.mul (Nat.succ n) k) s_1 :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_11333 s p B

private theorem ec53842_526_1_11365 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8470 s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_11348 s p B

private theorem ec53842_526_1_11366 :
    ∀ (s : Nat) (p : Nat.Primes) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8470 s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8470 s p B) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8470 s p B) (Nat.add k l) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_11342 s p B

private theorem ec53842_526_1_11367 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5711526544388310391693173161176848664212) ec53842_526_1_2343 (ec53842_526_1_8681 s p B) ec53842_526_1_1449 (ec53842_526_1_8322 s p B) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_11332 s p B

private theorem ec53842_526_1_11368 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12980583690011919650772781861921947648100) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_2335 (ec53842_526_1_8466 s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12980583690011919650772781861921947648100) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12980583690011919650772781861921947648100) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_2335 (ec53842_526_1_8466 s p B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_2335 d) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_11349 s p B

private theorem ec53842_526_1_11369 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12980583690011919650772781861921947648100) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_2335 (ec53842_526_1_8466 s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12980583690011919650772781861921947648100) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12980583690011919650772781861921947648100) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_2335 (ec53842_526_1_8466 s p B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_2335 d) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_11343 s p B

private theorem ec53842_526_1_11370 :
    ∀ (s : Nat) (p : Nat.Primes) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8686 s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8686 s p B) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8686 s p B) (Nat.add k l) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_11354 s p B

private theorem ec53842_526_1_11371 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_2335 (ec53842_526_1_8466 s p B)) ec53842_526_1_335 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_2335 (nat_lit 1)) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_11340 s p B

private theorem ec53842_526_1_11374 :
    ∀ (s : Nat) (p : Nat.Primes) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8686 s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8686 s p B) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8686 s p B) (Nat.add k l) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_11331 s p B

private theorem ec53842_526_1_11376 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5711526544388310391693173161176848664212) ec53842_526_1_2343 (ec53842_526_1_8681 s p B)) (ec53842_526_1_7494 s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_2343 ec53842_526_1_697) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_11353 s p B

private theorem ec53842_526_1_11377 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real) (k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8470 s p B) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8470 s p B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8470 s p B) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_11338 s p B

private theorem ec53842_526_1_11378 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real) (k : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8686 s p B) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8686 s p B) (Nat.mul (Nat.succ n) k) s_1 :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_11345 s p B

private theorem ec53842_526_1_11379 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real) (k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8995 s p B) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8995 s p B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8995 s p B) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_11335 s p B

private theorem ec53842_526_1_11381 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_2335 (ec53842_526_1_8466 s p B) ec53842_526_1_746 (ec53842_526_1_7378 s p) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_11351 s p B

private theorem ec53842_526_1_11382 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5711526544388310391693173161176848664212) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5711526544388310391693173161176848664212) ec53842_526_1_2343 (ec53842_526_1_8681 s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5711526544388310391693173161176848664212) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5711526544388310391693173161176848664212) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5711526544388310391693173161176848664212) ec53842_526_1_2343 (ec53842_526_1_8681 s p B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_2343 d) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_11346 s p B

private theorem ec53842_526_1_11383 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5711526544388310391693173161176848664212) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5711526544388310391693173161176848664212) ec53842_526_1_2343 (ec53842_526_1_8681 s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5711526544388310391693173161176848664212) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5711526544388310391693173161176848664212) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5711526544388310391693173161176848664212) ec53842_526_1_2343 (ec53842_526_1_8681 s p B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_2343 d) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_11330 s p B

private theorem ec53842_526_1_11384 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real) (k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8686 s p B) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8686 s p B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8686 s p B) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_11339 s p B

private theorem ec53842_526_1_11385 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5711526544388310391693173161176848664212) ec53842_526_1_2343 (ec53842_526_1_8681 s p B) ec53842_526_1_697 (ec53842_526_1_7722 s p B) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_11344 s p B

private theorem ec53842_526_1_11386 :
    ∀ (s : Nat) (p : Nat.Primes) (B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8686 s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8686 s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_11334 s p B

private theorem ec53842_526_1_11387 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real) (k : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8470 s p B) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8470 s p B) (Nat.mul (Nat.succ n) k) s_1 :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_11347 s p B

private theorem ec53842_526_1_11388 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8686 s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_11336 s p B

private theorem ec53842_526_1_11389 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), Not (ec53842_526_1_7515 s p B (ec53842_526_1_6802 s B)) → @LT.lt Real Real.instLT (ec53842_526_1_11328 s B) (ec53842_526_1_11350 s p B) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) (h : Not (ec53842_526_1_7515 s p B (ec53842_526_1_6802 s B))) ↦ ec53842_526_1_11355 s p B h

private theorem ec53842_526_1_11390 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → Not (ec53842_526_1_7515 s p B (ec53842_526_1_6802 s B)) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_11350 s p B) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) (h : Not (ec53842_526_1_7515 s p B (ec53842_526_1_6802 s B))) ↦ ec53842_526_1_11357 s p B hB h

private theorem ec53842_526_1_11391 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → Not (ec53842_526_1_7515 s p B (ec53842_526_1_6802 s B)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6802 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_11350 s p B)) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) (h : Not (ec53842_526_1_7515 s p B (ec53842_526_1_6802 s B))) ↦ ec53842_526_1_11356 s p B hB h

private theorem ec53842_526_1_11392 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), ec53842_526_1_45 (ec53842_526_1_251 p) s → ∀ (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → Not (ec53842_526_1_7515 s p B (ec53842_526_1_6802 s B)) → False :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) (hp : ec53842_526_1_45 (ec53842_526_1_251 p) s) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) (h : Not (ec53842_526_1_7515 s p B (ec53842_526_1_6802 s B))) ↦ ec53842_526_1_10895 s genericMarker B hB fun (h_1 : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt (ec53842_526_1_11325 s B) (ec53842_526_1_11328 s B)) ↦ ec53842_526_1_2534 (ec53842_526_1_8466 s p B) (Nat.add ec53842_526_1_6286 ec53842_526_1_6325) (ec53842_526_1_11377 s p B ec53842_526_1_6286 ec53842_526_1_6325 Bool.true Bool.true (ec53842_526_1_11377 s p B ec53842_526_1_6044 ec53842_526_1_6160 Bool.true Bool.false (ec53842_526_1_11377 s p B ec53842_526_1_5667 ec53842_526_1_5196 Bool.true Bool.true (ec53842_526_1_11377 s p B ec53842_526_1_5385 ec53842_526_1_2803 Bool.false Bool.true (ec53842_526_1_11387 s p B ec53842_526_1_5363 Bool.false (nat_lit 1638399) (ec53842_526_1_8506 s p B (ec53842_526_1_11361 s B) (ec53842_526_1_7205 s p) ec53842_526_1_3492 ec53842_526_1_4689 (ec53842_526_1_11368 s p B ec53842_526_1_1564 (ec53842_526_1_11361 s B) (ec53842_526_1_7969 s p) (ec53842_526_1_9291 s p B)) (ec53842_526_1_8509 s p B (ec53842_526_1_11360 s p) ec53842_526_1_1778 ec53842_526_1_3278 ec53842_526_1_2935 (ec53842_526_1_11369 s p B ec53842_526_1_1241 (ec53842_526_1_11360 s p) (ec53842_526_1_7716 s p) (ec53842_526_1_9366 s p B)) (ec53842_526_1_8491 s p B ec53842_526_1_1638 ec53842_526_1_2845 (nat_lit 2) (ec53842_526_1_11369 s p B ec53842_526_1_399 ec53842_526_1_1638 (ec53842_526_1_11363 s p) (ec53842_526_1_11381 s p B)))) (ec53842_526_1_7717 s p B hB (ec53842_526_1_10077 s p B (ec53842_526_1_11379 s p B ec53842_526_1_6370 ec53842_526_1_6379 Bool.true Bool.true (ec53842_526_1_11379 s p B ec53842_526_1_6308 ec53842_526_1_6327 Bool.true Bool.false (ec53842_526_1_10881 s p B (ec53842_526_1_10548 s p B (ec53842_526_1_11379 s p B ec53842_526_1_5308 ec53842_526_1_5871 Bool.true Bool.false (ec53842_526_1_11364 s p B ec53842_526_1_5283 Bool.true (nat_lit 1599) (ec53842_526_1_10384 s p B (ec53842_526_1_11389 s p B h))) (ec53842_526_1_10510 s p B)))) (ec53842_526_1_10976 s p B)) (ec53842_526_1_11379 s p B ec53842_526_1_6339 ec53842_526_1_6350 Bool.true Bool.true (ec53842_526_1_10687 s p B hB (ec53842_526_1_10545 s p B (ec53842_526_1_11379 s p B ec53842_526_1_5345 ec53842_526_1_5864 Bool.true Bool.false (ec53842_526_1_11364 s p B ec53842_526_1_5326 Bool.true (nat_lit 72089599) (ec53842_526_1_10344 s p B (ec53842_526_1_11391 s p B hB h))) (ec53842_526_1_10540 s p B hB)))) (ec53842_526_1_10977 s genericMarker p B (ec53842_526_1_11379 s p B ec53842_526_1_6010 ec53842_526_1_6140 Bool.true Bool.true (ec53842_526_1_10483 s genericMarker p B (ec53842_526_1_11364 s p B ec53842_526_1_5440 Bool.true (nat_lit 924) (ec53842_526_1_10231 s p B h_1))) (ec53842_526_1_10941 s genericMarker p B hB (ec53842_526_1_11364 s p B ec53842_526_1_5691 Bool.false (nat_lit 72089599) (ec53842_526_1_10706 s p B (ec53842_526_1_316 (ec53842_526_1_11373 s p B) (ec53842_526_1_11359 s p) (ec53842_526_1_11390 s p B hB h) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 5711526544388310391693173161176848664212) ec53842_526_1_2343 (ec53842_526_1_8681 s p B) (Nat.add ec53842_526_1_6272 ec53842_526_1_6317) (ec53842_526_1_11373 s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec53842_526_1_11359 s p)) ec53842_526_1_2972 (Nat.mul (nat_lit 2) ec53842_526_1_3613) (ec53842_526_1_11376 s p B) (ec53842_526_1_11386 s p B (ec53842_526_1_11359 s p) ec53842_526_1_3613 (nat_lit 2) (ec53842_526_1_11382 s p B ec53842_526_1_1759 (ec53842_526_1_11359 s p) (ec53842_526_1_8581 s p B) (ec53842_526_1_9301 s p B))) (nat_lit 15) (@Eq.refl Bool Bool.true) Bool.true (ec53842_526_1_11384 s p B ec53842_526_1_6272 ec53842_526_1_6317 Bool.true Bool.true (ec53842_526_1_11384 s p B ec53842_526_1_5560 ec53842_526_1_6208 Bool.true Bool.false (ec53842_526_1_11384 s p B ec53842_526_1_2807 ec53842_526_1_5215 Bool.true Bool.true (ec53842_526_1_11378 s p B ec53842_526_1_2671 Bool.true (nat_lit 1427881636097077596607396592252714221567) (ec53842_526_1_11370 s p B OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 (nat_lit 0) ec53842_526_1_2488 (ec53842_526_1_11388 s p B) (ec53842_526_1_9581 s p B) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec53842_526_1_11384 s p B ec53842_526_1_2932 ec53842_526_1_4580 Bool.false Bool.true (ec53842_526_1_11378 s p B ec53842_526_1_2784 Bool.false (nat_lit 720895) (ec53842_526_1_11374 s p B OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_513 (nat_lit 0) ec53842_526_1_2619 (ec53842_526_1_11388 s p B) (ec53842_526_1_11383 s p B ec53842_526_1_88 ec53842_526_1_513 ec53842_526_1_810 (ec53842_526_1_9568 s p B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false))) (ec53842_526_1_11378 s p B ec53842_526_1_4525 Bool.true (nat_lit 4) (ec53842_526_1_11370 s p B (ec53842_526_1_11362 s B) (ec53842_526_1_11373 s p B) ec53842_526_1_2820 ec53842_526_1_2972 (ec53842_526_1_11382 s p B ec53842_526_1_429 (ec53842_526_1_11362 s B) (ec53842_526_1_11375 s p B) (ec53842_526_1_11385 s p B)) (ec53842_526_1_11376 s p B) (ec53842_526_1_11389 s p B h))))) (ec53842_526_1_10348 s p B)) (ec53842_526_1_11384 s p B ec53842_526_1_6206 ec53842_526_1_6178 Bool.true Bool.true (ec53842_526_1_10043 s p B hB (ec53842_526_1_11384 s p B ec53842_526_1_4684 ec53842_526_1_5455 Bool.true Bool.false (ec53842_526_1_11378 s p B ec53842_526_1_4631 Bool.true (nat_lit 720895) (ec53842_526_1_11370 s p B (ec53842_526_1_11361 s B) (ec53842_526_1_11372 s p B) ec53842_526_1_3314 ec53842_526_1_2702 (ec53842_526_1_11382 s p B ec53842_526_1_1353 (ec53842_526_1_11361 s B) (ec53842_526_1_11380 s p B) (ec53842_526_1_11367 s p B)) (ec53842_526_1_11383 s p B ec53842_526_1_243 (ec53842_526_1_11372 s p B) ec53842_526_1_1858 (ec53842_526_1_9557 s p B)) (ec53842_526_1_11391 s p B hB h))) (ec53842_526_1_11378 s p B ec53842_526_1_5421 Bool.false (nat_lit 720895) (ec53842_526_1_11374 s p B (ec53842_526_1_7044 s B) (ec53842_526_1_11361 s B) ec53842_526_1_4852 ec53842_526_1_3301 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec53842_526_1_8686 s p B) (ec53842_526_1_6760 s) (ec53842_526_1_6445 B) ec53842_526_1_3401 ec53842_526_1_3484 (ec53842_526_1_11382 s p B ec53842_526_1_1449 (ec53842_526_1_6760 s) (ec53842_526_1_8322 s p B) (ec53842_526_1_9461 s p B)) (ec53842_526_1_11382 s p B ec53842_526_1_1543 (ec53842_526_1_6445 B) (ec53842_526_1_8473 s p B) (ec53842_526_1_9421 s p B))) (ec53842_526_1_11383 s p B ec53842_526_1_1353 (ec53842_526_1_11361 s B) (ec53842_526_1_11380 s p B) (ec53842_526_1_11367 s p B)) (ec53842_526_1_7667 s B hB))))) (ec53842_526_1_11384 s p B ec53842_526_1_5921 ec53842_526_1_5701 Bool.true Bool.true (ec53842_526_1_9777 s genericMarker p B (ec53842_526_1_11378 s p B ec53842_526_1_5107 Bool.true (nat_lit 10) (ec53842_526_1_9870 s p B ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec53842_526_1_11373 s p B)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_11373 s p B) (ec53842_526_1_11390 s p B hB h)))))) (ec53842_526_1_11384 s p B ec53842_526_1_4585 ec53842_526_1_4912 Bool.true Bool.true (ec53842_526_1_11378 s p B ec53842_526_1_4516 Bool.true (nat_lit 77405618595430399999) (ec53842_526_1_11370 s p B ec53842_526_1_543 (ec53842_526_1_6726 s) ec53842_526_1_2587 ec53842_526_1_3180 (ec53842_526_1_11386 s p B ec53842_526_1_335 ec53842_526_1_2475 (nat_lit 18446744073709551616) (ec53842_526_1_11382 s p B (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5711526544388310391693173161176848664212)) (ec53842_526_1_9574 s p B))) (ec53842_526_1_11383 s p B ec53842_526_1_1186 (ec53842_526_1_6726 s) (ec53842_526_1_8135 s p B) (ec53842_526_1_9513 s p B)) (ec53842_526_1_9324 s genericMarker))) (ec53842_526_1_11378 s p B ec53842_526_1_4863 Bool.true (nat_lit 4) (ec53842_526_1_11370 s p B (ec53842_526_1_11325 s B) (ec53842_526_1_11362 s B) ec53842_526_1_3893 ec53842_526_1_2867 (ec53842_526_1_11386 s p B (ec53842_526_1_11358 s B) ec53842_526_1_3824 (nat_lit 64) (ec53842_526_1_11382 s p B ec53842_526_1_2026 (ec53842_526_1_11358 s B) (ec53842_526_1_8656 s p B) (ec53842_526_1_9118 s p B))) (ec53842_526_1_11383 s p B ec53842_526_1_429 (ec53842_526_1_11362 s B) (ec53842_526_1_11375 s p B) (ec53842_526_1_11385 s p B)) h_1))))))))))))))))))) (ec53842_526_1_11387 s p B ec53842_526_1_2615 Bool.true (nat_lit 3245145922502979909702557658971843133439) (ec53842_526_1_11366 s p B OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 (nat_lit 0) ec53842_526_1_2516 (ec53842_526_1_11365 s p B) (ec53842_526_1_11371 s p B) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (ec53842_526_1_11377 s p B ec53842_526_1_3051 ec53842_526_1_4483 Bool.false Bool.true (ec53842_526_1_11387 s p B ec53842_526_1_2892 Bool.false (nat_lit 1638399) (ec53842_526_1_8495 s p B OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_513 (nat_lit 0) ec53842_526_1_2766 (ec53842_526_1_11365 s p B) (ec53842_526_1_11369 s p B ec53842_526_1_278 ec53842_526_1_513 (ec53842_526_1_7196 s p) (ec53842_526_1_9476 s p B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false))) (ec53842_526_1_11387 s p B ec53842_526_1_4399 Bool.true (nat_lit 32767) (ec53842_526_1_11366 s p B ec53842_526_1_1818 ec53842_526_1_569 ec53842_526_1_3007 ec53842_526_1_2669 (ec53842_526_1_8497 s p B ec53842_526_1_1638 ec53842_526_1_2891 (nat_lit 100) (ec53842_526_1_11368 s p B ec53842_526_1_399 ec53842_526_1_1638 (ec53842_526_1_11363 s p) (ec53842_526_1_11381 s p B))) (ec53842_526_1_8538 s p B (nat_lit 70) (ec53842_526_1_11371 s p B)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2)))) (ec53842_526_1_9959 s p B)) (ec53842_526_1_10799 s genericMarker p hp B hB)) (@Eq.refl Bool Bool.true)

private theorem ec53842_526_1_11393 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), ec53842_526_1_45 (ec53842_526_1_251 p) s → ∀ (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → ec53842_526_1_7515 s p B (ec53842_526_1_6802 s B) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) (hp : ec53842_526_1_45 (ec53842_526_1_251 p) s) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ @Classical.byContradiction (ec53842_526_1_7515 s p B (ec53842_526_1_6802 s B)) (ec53842_526_1_11392 s genericMarker p hp B hB)

private theorem ec53842_526_1_11394_oai :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), ec53842_526_1_45 (ec53842_526_1_251 p) s → ∀ (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → ec53842_526_1_7065 s p B (ec53842_526_1_6442 s B) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) (hp : ec53842_526_1_45 (ec53842_526_1_251 p) s) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ @Eq.mpr (ec53842_526_1_7065 s p B (ec53842_526_1_6442 s B)) (ec53842_526_1_7515 s p B (ec53842_526_1_6802 s B)) (@id (@Eq Prop (ec53842_526_1_7065 s p B (ec53842_526_1_6442 s B)) (ec53842_526_1_7515 s p B (ec53842_526_1_6802 s B))) (@ec53842_526_1_117 (ec53842_526_1_7065 s p B) (ec53842_526_1_7515 s p B) (ec53842_526_1_6442 s B) (ec53842_526_1_6802 s B) (@ec53842_526_1_178 (ec53842_526_1_6997 s p B) (ec53842_526_1_7494 s p B) ec53842_526_1_16 (@ec53842_526_1_91 (ec53842_526_1_6568 s p) (ec53842_526_1_7241 s p) (ec53842_526_1_6736 s B) (ec53842_526_1_8311 s p))) (ec53842_526_1_6441 s B))) (ec53842_526_1_11393 s genericMarker p hp B hB)

end OAI.NumberTheory.Transcendence.LoopD
end

theorem solution : type_of% @OAI.NumberTheory.Transcendence.LoopD.ec53842_526_1_11394_oai := @OAI.NumberTheory.Transcendence.LoopD.ec53842_526_1_11394_oai
