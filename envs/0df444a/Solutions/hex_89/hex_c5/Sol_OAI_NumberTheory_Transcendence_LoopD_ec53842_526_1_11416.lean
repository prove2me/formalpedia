-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.LoopD.ec53842_526_1_11416
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-15T14:45:04.417315+00:00
-- url     : https://prove2.me/submissions/83e9615c-9c7f-4c6e-90d3-3daf7bb9abed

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
import Definitions.hex_d5.hex_7e.Def_OAIQ840LP012
import Definitions.hex_7d.hex_43.Def_OAIQ840LP014
import Theorems.hex_a4.hex_42.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_costSpecs
import Theorems.hex_43.hex_7b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_envelopeLeft
import Theorems.hex_e1.hex_3a.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_envelopeRight
import Theorems.hex_60.hex_8b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_natLe
import Theorems.hex_42.hex_fc.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_natLt
import Theorems.hex_37.hex_67.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_realNLe
import Theorems.hex_d3.hex_0a.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_wideHead
import Theorems.hex_b1.hex_f8.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_wideTail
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
import Theorems.hex_65.hex_3a.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Project_posLt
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
import Theorems.hex_57.hex_98.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_linear
import Theorems.hex_ef.hex_57.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_nat
import Theorems.hex_24.hex_3f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_negate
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
import Theorems.hex_ce.hex_cd.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_eqComp
import Theorems.hex_56.hex_2f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_eqFlip
import Theorems.hex_7c.hex_c5.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLe
import Theorems.hex_6f.hex_c7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLt
import Theorems.hex_e4.hex_c8.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_revLe
import Theorems.hex_ec.hex_55.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_skipGuard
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

private theorem ec53842_526_1_29 :
    ∀ {f g : Real → Real}, @Eq (Real → Real) f g → ∀ (a : Real), @Eq Real (f a) (g a) :=
  @congrFun' Real Real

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

private theorem ec53842_526_1_475 :
    @Eq Real ec53842_526_1_335 ec53842_526_1_335 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' ec53842_526_1_335

private theorem ec53842_526_1_477 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec53842_526_1_222) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_526_1_222 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_526_1_222 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4194308) ec53842_526_1_222

private theorem ec53842_526_1_518 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 25) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 25) (nat_lit 2) (nat_lit 5) (@Eq.refl Bool Bool.true)

private theorem ec53842_526_1_533 :
    ∀ (c : Real), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 → @LE.le Real Real.instLE ec53842_526_1_335 c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335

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

private theorem ec53842_526_1_676 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) ec53842_526_1_433) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec53842_526_1_433 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec53842_526_1_433 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 1076) ec53842_526_1_433 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec53842_526_1_433 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1076) ec53842_526_1_433

private theorem ec53842_526_1_685 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_526_1_464) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_464 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_464 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_464 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec53842_526_1_464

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

private theorem ec53842_526_1_765 :
    ∀ (n : Nat), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_520 → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_520 n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_520 → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_520 n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_520 n)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast n) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_520))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_520 n) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_520 → @LE.le Real Real.instLE ec53842_526_1_520 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast n) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_520 n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.pow_rules Bool.false ec53842_526_1_520

private theorem ec53842_526_1_1035 :
    And (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true)

private theorem ec53842_526_1_1045 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 200) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 25) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 200) (nat_lit 3) (nat_lit 2) (nat_lit 25) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true)

private theorem ec53842_526_1_1048 :
    @LE.le Real Real.instLE ec53842_526_1_513 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec53842_526_1_513 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)

private theorem ec53842_526_1_1053 :
    @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  ec53842_526_1_1035.1

private theorem ec53842_526_1_1372 :
    @LE.le Real Real.instLE ec53842_526_1_1318 ec53842_526_1_1318 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.reflex ec53842_526_1_1318

private theorem ec53842_526_1_1416 :
    ∀ (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_1318 n x → @LT.lt Real Real.instLT ec53842_526_1_1318 x :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideHead Bool.false ec53842_526_1_1318

private theorem ec53842_526_1_1434 :
    ∀ (x : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) x) ec53842_526_1_1318 → And (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) x) ec53842_526_1_1318) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) ec53842_526_1_1318) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costSpecs ec53842_526_1_1318 (nat_lit 1048576)

private theorem ec53842_526_1_1471 :
    ∀ (c : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_1318 → @LT.lt Real Real.instLT ec53842_526_1_1318 c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_1318

private theorem ec53842_526_1_1493 :
    ∀ (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_1318 (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) x → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_1318 n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false x) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideTail Bool.false ec53842_526_1_1318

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

private theorem ec53842_526_1_1904 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_186 ec53842_526_1_1508 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_186 ec53842_526_1_1508) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_186 d) :=
  ec53842_526_1_375 ec53842_526_1_1508

private theorem ec53842_526_1_1938 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_186 ec53842_526_1_1508 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_186 ec53842_526_1_1508) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_186 d) :=
  ec53842_526_1_454 ec53842_526_1_1508

private theorem ec53842_526_1_1984 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_186 ec53842_526_1_1508 ec53842_526_1_186 ec53842_526_1_1508 :=
  ec53842_526_1_440 ec53842_526_1_1508

private theorem ec53842_526_1_2061 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 160564) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 160564) ec53842_526_1_226 ec53842_526_1_1607 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 160564) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 160564) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 160564) ec53842_526_1_226 ec53842_526_1_1607) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_226 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 160564) ec53842_526_1_226 ec53842_526_1_1607

private theorem ec53842_526_1_2101 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 160564) ec53842_526_1_226 ec53842_526_1_1607 ec53842_526_1_226 ec53842_526_1_1607 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 160564) ec53842_526_1_226 ec53842_526_1_1607

private theorem ec53842_526_1_2105 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 160564) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 160564) ec53842_526_1_226 ec53842_526_1_1607 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 160564) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 160564) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 160564) ec53842_526_1_226 ec53842_526_1_1607) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_226 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 160564) ec53842_526_1_226 ec53842_526_1_1607

private theorem ec53842_526_1_2134 :
    ∀ (b c : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_335 b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 ec53842_526_1_335) b) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 c) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL ec53842_526_1_1638 ec53842_526_1_335

private theorem ec53842_526_1_2135 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_2045 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_2045 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec53842_526_1_2045

private theorem ec53842_526_1_2142 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_2045 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_2045 y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_2045 (Nat.add k l) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53842_526_1_2045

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

private theorem ec53842_526_1_2426 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_2306 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec53842_526_1_2306

private theorem ec53842_526_1_2797 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec53842_526_1_487 ec53842_526_1_2260 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec53842_526_1_487 ec53842_526_1_2260) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_487 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 20) ec53842_526_1_487 ec53842_526_1_2260

private theorem ec53842_526_1_2798 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec53842_526_1_487 ec53842_526_1_2260 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec53842_526_1_487 ec53842_526_1_2260 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 20) ec53842_526_1_487 ec53842_526_1_2260

private theorem ec53842_526_1_2801 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec53842_526_1_487 ec53842_526_1_2260 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec53842_526_1_487 ec53842_526_1_2260) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_487 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 20) ec53842_526_1_487 ec53842_526_1_2260

private theorem ec53842_526_1_2805 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec53842_526_1_487 ec53842_526_1_2260 ec53842_526_1_487 ec53842_526_1_2260 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 20) ec53842_526_1_487 ec53842_526_1_2260

private theorem ec53842_526_1_2809 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_526_1_222 ec53842_526_1_2382 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_526_1_222 ec53842_526_1_2382) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_222 d) :=
  ec53842_526_1_370 ec53842_526_1_2382

private theorem ec53842_526_1_2816 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_526_1_222 ec53842_526_1_2382 ec53842_526_1_222 ec53842_526_1_2382 :=
  ec53842_526_1_412 ec53842_526_1_2382

private theorem ec53842_526_1_2817 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_526_1_222 ec53842_526_1_2382 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_526_1_222 ec53842_526_1_2382) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_222 d) :=
  ec53842_526_1_381 ec53842_526_1_2382

private theorem ec53842_526_1_2866 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_2802 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_2802 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_2802 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec53842_526_1_2802

private theorem ec53842_526_1_2872 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_2802 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec53842_526_1_2802

private theorem ec53842_526_1_2912 :
    @LE.le Real Real.instLE ec53842_526_1_335 ec53842_526_1_563 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec53842_526_1_563 ec53842_526_1_335 ec53842_526_1_1820

private theorem ec53842_526_1_2917 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12808) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12808) ec53842_526_1_423 ec53842_526_1_2363 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12808) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12808) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12808) ec53842_526_1_423 ec53842_526_1_2363) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_423 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12808) ec53842_526_1_423 ec53842_526_1_2363

private theorem ec53842_526_1_2918 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 317544) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 317544) ec53842_526_1_491 ec53842_526_1_2356 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 317544) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 317544) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 317544) ec53842_526_1_491 ec53842_526_1_2356) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_491 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 317544) ec53842_526_1_491 ec53842_526_1_2356

private theorem ec53842_526_1_2921 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12808) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12808) ec53842_526_1_423 ec53842_526_1_2363 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12808) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12808) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12808) ec53842_526_1_423 ec53842_526_1_2363 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12808) ec53842_526_1_423 ec53842_526_1_2363

private theorem ec53842_526_1_2925 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 317544) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 317544) ec53842_526_1_491 ec53842_526_1_2356 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 317544) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 317544) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 317544) ec53842_526_1_491 ec53842_526_1_2356 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 317544) ec53842_526_1_491 ec53842_526_1_2356

private theorem ec53842_526_1_2926 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 317544) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 317544) ec53842_526_1_491 ec53842_526_1_2356 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 317544) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 317544) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 317544) ec53842_526_1_491 ec53842_526_1_2356) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_491 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 317544) ec53842_526_1_491 ec53842_526_1_2356

private theorem ec53842_526_1_2928 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 317544) ec53842_526_1_491 ec53842_526_1_2356 ec53842_526_1_491 ec53842_526_1_2356 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 317544) ec53842_526_1_491 ec53842_526_1_2356

private theorem ec53842_526_1_2930 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12808) ec53842_526_1_423 ec53842_526_1_2363 ec53842_526_1_423 ec53842_526_1_2363 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12808) ec53842_526_1_423 ec53842_526_1_2363

private theorem ec53842_526_1_2931 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12808) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12808) ec53842_526_1_423 ec53842_526_1_2363 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12808) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12808) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12808) ec53842_526_1_423 ec53842_526_1_2363) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_423 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12808) ec53842_526_1_423 ec53842_526_1_2363

private theorem ec53842_526_1_2953 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_2923 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_2923 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53842_526_1_2923

private theorem ec53842_526_1_2975 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_2923 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_2923 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec53842_526_1_2923

private theorem ec53842_526_1_2997 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_2920 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_2920 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53842_526_1_2920

private theorem ec53842_526_1_3009 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_2923 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_2923 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec53842_526_1_2923

private theorem ec53842_526_1_3011 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_2920 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_2920 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec53842_526_1_2920

private theorem ec53842_526_1_3013 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_2920 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_2920 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec53842_526_1_2920

private theorem ec53842_526_1_3039 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3400) ec53842_526_1_263 ec53842_526_1_2610 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3400) ec53842_526_1_263 ec53842_526_1_2610) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_263 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 3400) ec53842_526_1_263 ec53842_526_1_2610

private theorem ec53842_526_1_3045 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_186 ec53842_526_1_2687 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_186 ec53842_526_1_2687) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_186 d) :=
  ec53842_526_1_375 ec53842_526_1_2687

private theorem ec53842_526_1_3049 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3400) ec53842_526_1_263 ec53842_526_1_2610 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3400) ec53842_526_1_263 ec53842_526_1_2610) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_263 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 3400) ec53842_526_1_263 ec53842_526_1_2610

private theorem ec53842_526_1_3054 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3400) ec53842_526_1_263 ec53842_526_1_2610 ec53842_526_1_263 ec53842_526_1_2610 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 3400) ec53842_526_1_263 ec53842_526_1_2610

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

private theorem ec53842_526_1_3448 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 168363582464) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 168363582464) ec53842_526_1_377 ec53842_526_1_3052 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 168363582464) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 168363582464) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 168363582464) ec53842_526_1_377 ec53842_526_1_3052) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_377 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 168363582464) ec53842_526_1_377 ec53842_526_1_3052

private theorem ec53842_526_1_3462 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 168363582464) ec53842_526_1_377 ec53842_526_1_3052 ec53842_526_1_377 ec53842_526_1_3052 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 168363582464) ec53842_526_1_377 ec53842_526_1_3052

private theorem ec53842_526_1_3485 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 168363582464) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 168363582464) ec53842_526_1_377 ec53842_526_1_3052 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 168363582464) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 168363582464) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 168363582464) ec53842_526_1_377 ec53842_526_1_3052 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 168363582464) ec53842_526_1_377 ec53842_526_1_3052

private theorem ec53842_526_1_3498 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 168363582464) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 168363582464) ec53842_526_1_377 ec53842_526_1_3052 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 168363582464) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 168363582464) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 168363582464) ec53842_526_1_377 ec53842_526_1_3052) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_377 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 168363582464) ec53842_526_1_377 ec53842_526_1_3052

private theorem ec53842_526_1_3509 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3460 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3460 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53842_526_1_3460

private theorem ec53842_526_1_3518 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3460 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3460 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec53842_526_1_3460

private theorem ec53842_526_1_3524 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_3460 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_3460 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec53842_526_1_3460

private theorem ec53842_526_1_3610 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 106024) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 106024) ec53842_526_1_735 ec53842_526_1_3163 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 106024) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 106024) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 106024) ec53842_526_1_735 ec53842_526_1_3163) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_735 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 106024) ec53842_526_1_735 ec53842_526_1_3163

private theorem ec53842_526_1_3619 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 106024) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 106024) ec53842_526_1_735 ec53842_526_1_3163 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 106024) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 106024) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 106024) ec53842_526_1_735 ec53842_526_1_3163 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 106024) ec53842_526_1_735 ec53842_526_1_3163

private theorem ec53842_526_1_3625 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 106024) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 106024) ec53842_526_1_735 ec53842_526_1_3163 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 106024) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 106024) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 106024) ec53842_526_1_735 ec53842_526_1_3163) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_735 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 106024) ec53842_526_1_735 ec53842_526_1_3163

private theorem ec53842_526_1_3629 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26296400) ec53842_526_1_742 ec53842_526_1_3164 ec53842_526_1_742 ec53842_526_1_3164 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 26296400) ec53842_526_1_742 ec53842_526_1_3164

private theorem ec53842_526_1_3636 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 106024) ec53842_526_1_735 ec53842_526_1_3163 ec53842_526_1_735 ec53842_526_1_3163 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 106024) ec53842_526_1_735 ec53842_526_1_3163

private theorem ec53842_526_1_3641 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26296400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26296400) ec53842_526_1_742 ec53842_526_1_3164 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26296400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26296400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26296400) ec53842_526_1_742 ec53842_526_1_3164) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_742 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 26296400) ec53842_526_1_742 ec53842_526_1_3164

private theorem ec53842_526_1_3652 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26296400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26296400) ec53842_526_1_742 ec53842_526_1_3164 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26296400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26296400) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26296400) ec53842_526_1_742 ec53842_526_1_3164 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 26296400) ec53842_526_1_742 ec53842_526_1_3164

private theorem ec53842_526_1_3664 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26296400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26296400) ec53842_526_1_742 ec53842_526_1_3164 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26296400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26296400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26296400) ec53842_526_1_742 ec53842_526_1_3164) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_742 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 26296400) ec53842_526_1_742 ec53842_526_1_3164

private theorem ec53842_526_1_3671 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_3657 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_3657 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_3657 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec53842_526_1_3657

private theorem ec53842_526_1_3672 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_563 :=
  ec53842_526_1_533 ec53842_526_1_563 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule ec53842_526_1_2912

private theorem ec53842_526_1_3674 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3622 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3622 y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_3622 (Nat.add k l) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53842_526_1_3622

private theorem ec53842_526_1_3676 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3622 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3622 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53842_526_1_3622

private theorem ec53842_526_1_3680 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_3657 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_3657 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec53842_526_1_3657

private theorem ec53842_526_1_3681 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3657 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3657 y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_3657 (Nat.add k l) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53842_526_1_3657

private theorem ec53842_526_1_3684 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3657 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3657 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53842_526_1_3657

private theorem ec53842_526_1_3693 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_3622 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_3622 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec53842_526_1_3622

private theorem ec53842_526_1_3694 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3622 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3622 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec53842_526_1_3622

private theorem ec53842_526_1_3696 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_3622 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_3622 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_3622 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec53842_526_1_3622

private theorem ec53842_526_1_3698 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3657 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3657 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec53842_526_1_3657

private theorem ec53842_526_1_3701 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7434240) ec53842_526_1_469 ec53842_526_1_3366 ec53842_526_1_469 ec53842_526_1_3366 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 7434240) ec53842_526_1_469 ec53842_526_1_3366

private theorem ec53842_526_1_3702 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 50700) ec53842_526_1_410 ec53842_526_1_3357 ec53842_526_1_410 ec53842_526_1_3357 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 50700) ec53842_526_1_410 ec53842_526_1_3357

private theorem ec53842_526_1_3706 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec53842_526_1_444 ec53842_526_1_3360 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec53842_526_1_444 ec53842_526_1_3360) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_444 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 503944) ec53842_526_1_444 ec53842_526_1_3360

private theorem ec53842_526_1_3709 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec53842_526_1_433 ec53842_526_1_3364 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec53842_526_1_433 ec53842_526_1_3364) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_433 d) :=
  ec53842_526_1_750 ec53842_526_1_3364

private theorem ec53842_526_1_3717 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec53842_526_1_392 ec53842_526_1_3363 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108) ec53842_526_1_392 ec53842_526_1_3363) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_392 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 108) ec53842_526_1_392 ec53842_526_1_3363

private theorem ec53842_526_1_3718 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7434240) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7434240) ec53842_526_1_469 ec53842_526_1_3366 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7434240) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7434240) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7434240) ec53842_526_1_469 ec53842_526_1_3366) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_469 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 7434240) ec53842_526_1_469 ec53842_526_1_3366

private theorem ec53842_526_1_3719 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 50700) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 50700) ec53842_526_1_410 ec53842_526_1_3357 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50700) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 50700) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 50700) ec53842_526_1_410 ec53842_526_1_3357) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_410 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 50700) ec53842_526_1_410 ec53842_526_1_3357

private theorem ec53842_526_1_3726 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec53842_526_1_444 ec53842_526_1_3360 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec53842_526_1_444 ec53842_526_1_3360) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_444 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 503944) ec53842_526_1_444 ec53842_526_1_3360

private theorem ec53842_526_1_3729 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7434240) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7434240) ec53842_526_1_469 ec53842_526_1_3366 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7434240) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7434240) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7434240) ec53842_526_1_469 ec53842_526_1_3366 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 7434240) ec53842_526_1_469 ec53842_526_1_3366

private theorem ec53842_526_1_3739 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 50700) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 50700) ec53842_526_1_410 ec53842_526_1_3357 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50700) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 50700) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 50700) ec53842_526_1_410 ec53842_526_1_3357) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_410 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 50700) ec53842_526_1_410 ec53842_526_1_3357

private theorem ec53842_526_1_3740 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec53842_526_1_392 ec53842_526_1_3363 ec53842_526_1_392 ec53842_526_1_3363 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 108) ec53842_526_1_392 ec53842_526_1_3363

private theorem ec53842_526_1_3743 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec53842_526_1_392 ec53842_526_1_3363 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec53842_526_1_392 ec53842_526_1_3363 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 108) ec53842_526_1_392 ec53842_526_1_3363

private theorem ec53842_526_1_3746 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec53842_526_1_444 ec53842_526_1_3360 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec53842_526_1_444 ec53842_526_1_3360 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 503944) ec53842_526_1_444 ec53842_526_1_3360

private theorem ec53842_526_1_3750 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec53842_526_1_433 ec53842_526_1_3364 ec53842_526_1_433 ec53842_526_1_3364 :=
  ec53842_526_1_626 ec53842_526_1_3364

private theorem ec53842_526_1_3753 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7434240) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7434240) ec53842_526_1_469 ec53842_526_1_3366 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7434240) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7434240) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7434240) ec53842_526_1_469 ec53842_526_1_3366) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_469 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 7434240) ec53842_526_1_469 ec53842_526_1_3366

private theorem ec53842_526_1_3755 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec53842_526_1_444 ec53842_526_1_3360 ec53842_526_1_444 ec53842_526_1_3360 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 503944) ec53842_526_1_444 ec53842_526_1_3360

private theorem ec53842_526_1_3763 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec53842_526_1_433 ec53842_526_1_3364 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec53842_526_1_433 ec53842_526_1_3364 d t :=
  ec53842_526_1_638 ec53842_526_1_3364

private theorem ec53842_526_1_3765 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec53842_526_1_392 ec53842_526_1_3363 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108) ec53842_526_1_392 ec53842_526_1_3363) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_392 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 108) ec53842_526_1_392 ec53842_526_1_3363

private theorem ec53842_526_1_3774 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 50700) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 50700) ec53842_526_1_410 ec53842_526_1_3357 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50700) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 50700) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 50700) ec53842_526_1_410 ec53842_526_1_3357 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 50700) ec53842_526_1_410 ec53842_526_1_3357

private theorem ec53842_526_1_3778 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec53842_526_1_433 ec53842_526_1_3364 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec53842_526_1_433 ec53842_526_1_3364) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_433 d) :=
  ec53842_526_1_664 ec53842_526_1_3364

private theorem ec53842_526_1_3779 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_3759 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_3759 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_3759 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec53842_526_1_3759

private theorem ec53842_526_1_3780 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_3722 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_3722 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec53842_526_1_3722

private theorem ec53842_526_1_3783 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3759 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3759 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53842_526_1_3759

private theorem ec53842_526_1_3787 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3775 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3775 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec53842_526_1_3775

private theorem ec53842_526_1_3788 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3770 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3770 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec53842_526_1_3770

private theorem ec53842_526_1_3789 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3722 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3722 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec53842_526_1_3722

private theorem ec53842_526_1_3790 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3770 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3770 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53842_526_1_3770

private theorem ec53842_526_1_3791 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_3759 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_3759 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec53842_526_1_3759

private theorem ec53842_526_1_3792 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3759 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3759 y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_3759 (Nat.add k l) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53842_526_1_3759

private theorem ec53842_526_1_3795 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3776 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3776 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec53842_526_1_3776

private theorem ec53842_526_1_3796 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3722 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3722 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53842_526_1_3722

private theorem ec53842_526_1_3801 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3776 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3776 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53842_526_1_3776

private theorem ec53842_526_1_3804 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3759 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3759 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec53842_526_1_3759

private theorem ec53842_526_1_3805 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_3770 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_3770 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec53842_526_1_3770

private theorem ec53842_526_1_3807 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3775 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3775 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53842_526_1_3775

private theorem ec53842_526_1_4062 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_186 ec53842_526_1_1508 ec53842_526_1_94 ec53842_526_1_699 :=
  ec53842_526_1_462 ec53842_526_1_1508 ec53842_526_1_94 ec53842_526_1_179 ec53842_526_1_699 ec53842_526_1_1984

private theorem ec53842_526_1_4249 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 160564) ec53842_526_1_226 ec53842_526_1_1607 ec53842_526_1_101 ec53842_526_1_937 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 160564) ec53842_526_1_226 ec53842_526_1_1607 ec53842_526_1_101 ec53842_526_1_182 ec53842_526_1_937 ec53842_526_1_2101

private theorem ec53842_526_1_4276 :
    ∀ (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3622 ec53842_526_1_335 ec53842_526_1_796 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3622 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53842_526_1_335) (Nat.mul n ec53842_526_1_796) :=
  ec53842_526_1_3694 ec53842_526_1_335 ec53842_526_1_796

private theorem ec53842_526_1_4289 :
    ∀ (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3657 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53842_526_1_335) ec53842_526_1_897 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3657 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53842_526_1_335)) (Nat.mul n ec53842_526_1_897) :=
  ec53842_526_1_3684 ec53842_526_1_335 ec53842_526_1_897

private theorem ec53842_526_1_4586 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec53842_526_1_270 ec53842_526_1_1825 ec53842_526_1_58 ec53842_526_1_899 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 8) ec53842_526_1_270 ec53842_526_1_1825 ec53842_526_1_58 ec53842_526_1_563 ec53842_526_1_899 ec53842_526_1_2294

private theorem ec53842_526_1_4889 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec53842_526_1_487 ec53842_526_1_2260 ec53842_526_1_224 ec53842_526_1_1510 :=
  ec53842_526_1_2798 ec53842_526_1_224 ec53842_526_1_173 ec53842_526_1_1510 ec53842_526_1_2805

private theorem ec53842_526_1_4934 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_526_1_222 ec53842_526_1_2382 ec53842_526_1_130 ec53842_526_1_1009 :=
  ec53842_526_1_477 ec53842_526_1_2382 ec53842_526_1_130 ec53842_526_1_1318 ec53842_526_1_1009 ec53842_526_1_2816

private theorem ec53842_526_1_4987 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 160564) ec53842_526_1_226 ec53842_526_1_1607) ec53842_526_1_335 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_226 (nat_lit 1)) :=
  ec53842_526_1_2061 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 160564)) ec53842_526_1_4249

private theorem ec53842_526_1_5011 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 317544) ec53842_526_1_491 ec53842_526_1_2356 ec53842_526_1_223 ec53842_526_1_1597 :=
  ec53842_526_1_2925 ec53842_526_1_223 ec53842_526_1_179 ec53842_526_1_1597 ec53842_526_1_2928

private theorem ec53842_526_1_5014 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12808) ec53842_526_1_423 ec53842_526_1_2363 ec53842_526_1_237 ec53842_526_1_1606 :=
  ec53842_526_1_2921 ec53842_526_1_237 ec53842_526_1_179 ec53842_526_1_1606 ec53842_526_1_2930

private theorem ec53842_526_1_5108 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_186 ec53842_526_1_2687 ec53842_526_1_94 ec53842_526_1_926 :=
  ec53842_526_1_462 ec53842_526_1_2687 ec53842_526_1_94 ec53842_526_1_1576 ec53842_526_1_926 ec53842_526_1_3055

private theorem ec53842_526_1_5109 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3400) ec53842_526_1_263 ec53842_526_1_2610 ec53842_526_1_126 ec53842_526_1_2000 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 3400) ec53842_526_1_263 ec53842_526_1_2610 ec53842_526_1_126 ec53842_526_1_179 ec53842_526_1_2000 ec53842_526_1_3054

private theorem ec53842_526_1_5185 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec53842_526_1_306 ec53842_526_1_2741 ec53842_526_1_1 ec53842_526_1_908 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 680) ec53842_526_1_306 ec53842_526_1_2741 ec53842_526_1_1 ec53842_526_1_1638 ec53842_526_1_908 ec53842_526_1_3155

private theorem ec53842_526_1_5191 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1352) ec53842_526_1_218 ec53842_526_1_2745 ec53842_526_1_15 ec53842_526_1_969 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1352) ec53842_526_1_218 ec53842_526_1_2745 ec53842_526_1_15 ec53842_526_1_1638 ec53842_526_1_969 ec53842_526_1_3145

private theorem ec53842_526_1_5193 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec53842_526_1_214 ec53842_526_1_2717 ec53842_526_1_149 ec53842_526_1_898 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 676) ec53842_526_1_214 ec53842_526_1_2717 ec53842_526_1_149 ec53842_526_1_1638 ec53842_526_1_898 ec53842_526_1_3165

private theorem ec53842_526_1_5373 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 168363582464) ec53842_526_1_377 ec53842_526_1_3052 ec53842_526_1_286 ec53842_526_1_1612 :=
  ec53842_526_1_3485 ec53842_526_1_286 ec53842_526_1_1318 ec53842_526_1_1612 ec53842_526_1_3462

private theorem ec53842_526_1_5452 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 106024) ec53842_526_1_735 ec53842_526_1_3163 ec53842_526_1_432 ec53842_526_1_2372 :=
  ec53842_526_1_3619 ec53842_526_1_432 ec53842_526_1_173 ec53842_526_1_2372 ec53842_526_1_3636

private theorem ec53842_526_1_5457 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26296400) ec53842_526_1_742 ec53842_526_1_3164 ec53842_526_1_484 ec53842_526_1_2360 :=
  ec53842_526_1_3652 ec53842_526_1_484 ec53842_526_1_173 ec53842_526_1_2360 ec53842_526_1_3629

private theorem ec53842_526_1_5502 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec53842_526_1_487 ec53842_526_1_2260 ec53842_526_1_114 ec53842_526_1_658 :=
  ec53842_526_1_2798 ec53842_526_1_114 ec53842_526_1_180 ec53842_526_1_658 ec53842_526_1_4889

private theorem ec53842_526_1_5519 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec53842_526_1_392 ec53842_526_1_3363 ec53842_526_1_277 ec53842_526_1_1601 :=
  ec53842_526_1_3743 ec53842_526_1_277 ec53842_526_1_1638 ec53842_526_1_1601 ec53842_526_1_3740

private theorem ec53842_526_1_5520 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec53842_526_1_444 ec53842_526_1_3360 ec53842_526_1_221 ec53842_526_1_2757 :=
  ec53842_526_1_3746 ec53842_526_1_221 ec53842_526_1_179 ec53842_526_1_2757 ec53842_526_1_3755

private theorem ec53842_526_1_5521 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7434240) ec53842_526_1_469 ec53842_526_1_3366 ec53842_526_1_206 ec53842_526_1_1608 :=
  ec53842_526_1_3729 ec53842_526_1_206 ec53842_526_1_1638 ec53842_526_1_1608 ec53842_526_1_3701

private theorem ec53842_526_1_5522 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 50700) ec53842_526_1_410 ec53842_526_1_3357 ec53842_526_1_268 ec53842_526_1_2761 :=
  ec53842_526_1_3774 ec53842_526_1_268 ec53842_526_1_179 ec53842_526_1_2761 ec53842_526_1_3702

private theorem ec53842_526_1_5524 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec53842_526_1_433 ec53842_526_1_3364 ec53842_526_1_216 ec53842_526_1_1602 :=
  ec53842_526_1_3763 ec53842_526_1_216 ec53842_526_1_1638 ec53842_526_1_1602 ec53842_526_1_3750

private theorem ec53842_526_1_5581 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12808) ec53842_526_1_423 ec53842_526_1_2363 ec53842_526_1_50 ec53842_526_1_823 :=
  ec53842_526_1_2921 ec53842_526_1_50 ec53842_526_1_173 ec53842_526_1_823 ec53842_526_1_5014

private theorem ec53842_526_1_5583 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 317544) ec53842_526_1_491 ec53842_526_1_2356 ec53842_526_1_11 ec53842_526_1_812 :=
  ec53842_526_1_2925 ec53842_526_1_11 ec53842_526_1_173 ec53842_526_1_812 ec53842_526_1_5011

private theorem ec53842_526_1_5631 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1352) ec53842_526_1_218 ec53842_526_1_2745) ec53842_526_1_335 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_218 (nat_lit 1)) :=
  ec53842_526_1_3156 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1352)) ec53842_526_1_5191

private theorem ec53842_526_1_5785 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 168363582464) ec53842_526_1_377 ec53842_526_1_3052 ec53842_526_1_0 ec53842_526_1_954 :=
  ec53842_526_1_3485 ec53842_526_1_0 ec53842_526_1_182 ec53842_526_1_954 ec53842_526_1_5373

private theorem ec53842_526_1_5879 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7434240) ec53842_526_1_469 ec53842_526_1_3366 ec53842_526_1_155 ec53842_526_1_859 :=
  ec53842_526_1_3729 ec53842_526_1_155 ec53842_526_1_182 ec53842_526_1_859 ec53842_526_1_5521

private theorem ec53842_526_1_5880 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec53842_526_1_392 ec53842_526_1_3363 ec53842_526_1_163 ec53842_526_1_891 :=
  ec53842_526_1_3743 ec53842_526_1_163 ec53842_526_1_180 ec53842_526_1_891 ec53842_526_1_5519

private theorem ec53842_526_1_5881 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec53842_526_1_433 ec53842_526_1_3364 ec53842_526_1_109 ec53842_526_1_928 :=
  ec53842_526_1_3763 ec53842_526_1_109 ec53842_526_1_180 ec53842_526_1_928 ec53842_526_1_5524

private theorem ec53842_526_1_5886 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26296400) ec53842_526_1_742 ec53842_526_1_3164 ec53842_526_1_285 ec53842_526_1_1603 :=
  ec53842_526_1_3652 ec53842_526_1_285 ec53842_526_1_180 ec53842_526_1_1603 ec53842_526_1_5457

private theorem ec53842_526_1_5888 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 106024) ec53842_526_1_735 ec53842_526_1_3163 ec53842_526_1_291 ec53842_526_1_1611 :=
  ec53842_526_1_3619 ec53842_526_1_291 ec53842_526_1_180 ec53842_526_1_1611 ec53842_526_1_5452

private theorem ec53842_526_1_5926 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 50700) ec53842_526_1_410 ec53842_526_1_3357 ec53842_526_1_28 ec53842_526_1_1024 :=
  ec53842_526_1_3774 ec53842_526_1_28 ec53842_526_1_1638 ec53842_526_1_1024 ec53842_526_1_5522

private theorem ec53842_526_1_5929 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec53842_526_1_444 ec53842_526_1_3360 ec53842_526_1_141 ec53842_526_1_887 :=
  ec53842_526_1_3746 ec53842_526_1_141 ec53842_526_1_1638 ec53842_526_1_887 ec53842_526_1_5520

private theorem ec53842_526_1_6039 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7434240) ec53842_526_1_469 ec53842_526_1_3366) ec53842_526_1_335 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_469 (nat_lit 1)) :=
  ec53842_526_1_3753 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7434240)) ec53842_526_1_5879

private theorem ec53842_526_1_6046 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 106024) ec53842_526_1_735 ec53842_526_1_3163 ec53842_526_1_13 ec53842_526_1_832 :=
  ec53842_526_1_3619 ec53842_526_1_13 ec53842_526_1_182 ec53842_526_1_832 ec53842_526_1_5888

private theorem ec53842_526_1_6050 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26296400) ec53842_526_1_742 ec53842_526_1_3164 ec53842_526_1_147 ec53842_526_1_876 :=
  ec53842_526_1_3652 ec53842_526_1_147 ec53842_526_1_182 ec53842_526_1_876 ec53842_526_1_5886

private theorem ec53842_526_1_6131 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 106024) ec53842_526_1_735 ec53842_526_1_3163) ec53842_526_1_335 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_735 (nat_lit 1)) :=
  ec53842_526_1_3625 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 106024)) ec53842_526_1_6046

private theorem ec53842_526_1_6133 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26296400) ec53842_526_1_742 ec53842_526_1_3164) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53842_526_1_335) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_742 (nat_lit 1)) :=
  ec53842_526_1_3641 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 26296400)) ec53842_526_1_6050

private theorem ec53842_526_1_6295 :
    @LE.le Real Real.instLE ec53842_526_1_669 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 8) ec53842_526_1_270 ec53842_526_1_1825 (Nat.add ec53842_526_1_1463 ec53842_526_1_682) ec53842_526_1_669 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_357 ec53842_526_1_58) (nat_lit 0) (ec53842_526_1_2350 ec53842_526_1_58 ec53842_526_1_563 ec53842_526_1_899 ec53842_526_1_2294) ec53842_526_1_2426 (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec53842_526_1_2306 ec53842_526_1_1463 ec53842_526_1_682 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec53842_526_1_2306 ec53842_526_1_335 ec53842_526_1_563 ec53842_526_1_408 ec53842_526_1_649 (ec53842_526_1_2350 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)) ec53842_526_1_4586) (ec53842_526_1_2353 ec53842_526_1_58 ec53842_526_1_563 ec53842_526_1_899 ec53842_526_1_2294) ec53842_526_1_2912) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53842_526_1_2306 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 (nat_lit 0) ec53842_526_1_490 ec53842_526_1_2426 (ec53842_526_1_2353 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)) ec53842_526_1_4586) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

private theorem ec53842_526_1_6331 :
    @LT.lt Real Real.instLT ec53842_526_1_1786 ec53842_526_1_505 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 680) ec53842_526_1_306 ec53842_526_1_2741 (Nat.add ec53842_526_1_925 ec53842_526_1_728) ec53842_526_1_1786 ec53842_526_1_505 (Nat.mul (nat_lit 10) ec53842_526_1_670) (Nat.mul (nat_lit 7) ec53842_526_1_482) (ec53842_526_1_3209 ec53842_526_1_1638 ec53842_526_1_670 (nat_lit 10) (ec53842_526_1_3142 ec53842_526_1_1 ec53842_526_1_1638 ec53842_526_1_908 ec53842_526_1_3155)) (ec53842_526_1_3254 ec53842_526_1_335 ec53842_526_1_482 (nat_lit 7) (ec53842_526_1_3154 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec53842_526_1_5185)) (nat_lit 9) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53842_526_1_3152 ec53842_526_1_1818 ec53842_526_1_569 ec53842_526_1_925 ec53842_526_1_728 (ec53842_526_1_3254 ec53842_526_1_1638 ec53842_526_1_651 (nat_lit 100) (ec53842_526_1_3154 ec53842_526_1_1 ec53842_526_1_1638 ec53842_526_1_908 ec53842_526_1_3155)) (ec53842_526_1_3209 ec53842_526_1_335 ec53842_526_1_385 (nat_lit 70) (ec53842_526_1_3142 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec53842_526_1_5185)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2)

private theorem ec53842_526_1_6334 :
    @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_1318 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_1318 (ec53842_526_1_367 ec53842_526_1_2382 ec53842_526_1_2437 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_1318 (nat_lit 0) ec53842_526_1_604 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec53842_526_1_2810) (ec53842_526_1_2817 ec53842_526_1_130 ec53842_526_1_1318 ec53842_526_1_1009 ec53842_526_1_2816) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec53842_526_1_2810 ec53842_526_1_1032 ec53842_526_1_1550 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec53842_526_1_2810 ec53842_526_1_589 Bool.true (nat_lit 1048575) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53842_526_1_2810 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 (nat_lit 0) ec53842_526_1_438 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec53842_526_1_2810) (ec53842_526_1_2809 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) ec53842_526_1_4934) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec53842_526_1_2810 ec53842_526_1_512 ec53842_526_1_1318 ec53842_526_1_598 ec53842_526_1_592 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53842_526_1_2810 ec53842_526_1_335 ec53842_526_1_492 (nat_lit 1048576) (ec53842_526_1_2817 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) ec53842_526_1_4934)) (ec53842_526_1_2809 ec53842_526_1_130 ec53842_526_1_1318 ec53842_526_1_1009 ec53842_526_1_2816) (ec53842_526_1_1434 ec53842_526_1_335 (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeLeft ec53842_526_1_1318 ec53842_526_1_539 ec53842_526_1_358 ec53842_526_1_1372)).1)))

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

private theorem ec53842_526_1_6378 :
    @LT.lt Real Real.instLT ec53842_526_1_561 ec53842_526_1_361 :=
  ec53842_526_1_676 ec53842_526_1_3364 (Nat.add ec53842_526_1_2096 ec53842_526_1_2149) ec53842_526_1_561 ec53842_526_1_361 ec53842_526_1_942 (Nat.mul (nat_lit 100) ec53842_526_1_821) (ec53842_526_1_3787 ec53842_526_1_335 ec53842_526_1_616 (nat_lit 69) (ec53842_526_1_3709 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec53842_526_1_5881)) (ec53842_526_1_3807 ec53842_526_1_180 ec53842_526_1_821 (nat_lit 100) (ec53842_526_1_3778 ec53842_526_1_109 ec53842_526_1_180 ec53842_526_1_928 ec53842_526_1_5524)) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec53842_526_1_3775 ec53842_526_1_2096 ec53842_526_1_2149 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53842_526_1_3775 ec53842_526_1_561 ec53842_526_1_1818 ec53842_526_1_959 ec53842_526_1_1247 (ec53842_526_1_3807 ec53842_526_1_335 ec53842_526_1_734 (nat_lit 69) (ec53842_526_1_3778 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec53842_526_1_5881)) (ec53842_526_1_3787 ec53842_526_1_1638 ec53842_526_1_1058 (nat_lit 100) (ec53842_526_1_3709 ec53842_526_1_216 ec53842_526_1_1638 ec53842_526_1_1602 ec53842_526_1_3750)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec53842_526_1_3775 ec53842_526_1_1883 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec53842_526_1_3775 ec53842_526_1_1638 ec53842_526_1_180 ec53842_526_1_1162 ec53842_526_1_991 (ec53842_526_1_3778 ec53842_526_1_216 ec53842_526_1_1638 ec53842_526_1_1602 ec53842_526_1_3750) (ec53842_526_1_3709 ec53842_526_1_109 ec53842_526_1_180 ec53842_526_1_928 ec53842_526_1_5524) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false))))

private theorem ec53842_526_1_6381 :
    @LT.lt Real Real.instLT ec53842_526_1_542 ec53842_526_1_344 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 503944) ec53842_526_1_444 ec53842_526_1_3360 (Nat.add ec53842_526_1_2140 ec53842_526_1_2429) ec53842_526_1_542 ec53842_526_1_344 (Nat.mul (nat_lit 20493) ec53842_526_1_719) (Nat.mul (nat_lit 12800) ec53842_526_1_1212) (ec53842_526_1_3789 ec53842_526_1_335 ec53842_526_1_719 (nat_lit 20493) (ec53842_526_1_3726 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec53842_526_1_5929)) (ec53842_526_1_3796 ec53842_526_1_179 ec53842_526_1_1212 (nat_lit 12800) (ec53842_526_1_3706 ec53842_526_1_221 ec53842_526_1_179 ec53842_526_1_2757 ec53842_526_1_3755)) (nat_lit 1) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec53842_526_1_3722 ec53842_526_1_2140 ec53842_526_1_2429 Bool.true Bool.false (ec53842_526_1_3780 ec53842_526_1_1891 Bool.true (nat_lit 593) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53842_526_1_3722 ec53842_526_1_561 ec53842_526_1_1818 ec53842_526_1_929 ec53842_526_1_1123 (ec53842_526_1_3796 ec53842_526_1_335 ec53842_526_1_582 (nat_lit 69) (ec53842_526_1_3706 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec53842_526_1_5929)) (ec53842_526_1_3789 ec53842_526_1_1638 ec53842_526_1_828 (nat_lit 100) (ec53842_526_1_3726 ec53842_526_1_141 ec53842_526_1_1638 ec53842_526_1_887 ec53842_526_1_5520)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1)) (ec53842_526_1_3780 ec53842_526_1_2254 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec53842_526_1_3722 ec53842_526_1_1808 ec53842_526_1_333 ec53842_526_1_1100 ec53842_526_1_1271 (ec53842_526_1_3796 ec53842_526_1_1638 ec53842_526_1_943 (nat_lit 594) (ec53842_526_1_3706 ec53842_526_1_141 ec53842_526_1_1638 ec53842_526_1_887 ec53842_526_1_5520)) (ec53842_526_1_3789 ec53842_526_1_179 ec53842_526_1_1064 (nat_lit 256) (ec53842_526_1_3726 ec53842_526_1_221 ec53842_526_1_179 ec53842_526_1_2757 ec53842_526_1_3755)) ec53842_526_1_1053)))

private theorem ec53842_526_1_6389 :
    @LT.lt Real Real.instLT ec53842_526_1_542 ec53842_526_1_360 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 317544) ec53842_526_1_491 ec53842_526_1_2356 (Nat.add ec53842_526_1_2275 ec53842_526_1_2273) ec53842_526_1_542 ec53842_526_1_360 (Nat.mul (nat_lit 20493) ec53842_526_1_731) (Nat.mul (nat_lit 6400) ec53842_526_1_875) (ec53842_526_1_3013 ec53842_526_1_335 ec53842_526_1_731 (nat_lit 20493) (ec53842_526_1_2926 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 317544)) ec53842_526_1_5583)) (ec53842_526_1_2997 ec53842_526_1_173 ec53842_526_1_875 (nat_lit 6400) (ec53842_526_1_2918 ec53842_526_1_11 ec53842_526_1_173 ec53842_526_1_812 ec53842_526_1_5011)) (nat_lit 1) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec53842_526_1_2920 ec53842_526_1_2275 ec53842_526_1_2273 Bool.true Bool.false (ec53842_526_1_3011 ec53842_526_1_2052 Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53842_526_1_2920 ec53842_526_1_542 ec53842_526_1_344 ec53842_526_1_980 ec53842_526_1_1254 (ec53842_526_1_2997 ec53842_526_1_335 ec53842_526_1_749 (nat_lit 20493) (ec53842_526_1_2918 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 317544)) ec53842_526_1_5583)) (ec53842_526_1_3013 ec53842_526_1_179 ec53842_526_1_1135 (nat_lit 12800) (ec53842_526_1_2926 ec53842_526_1_223 ec53842_526_1_179 ec53842_526_1_1597 ec53842_526_1_2928)) ec53842_526_1_6381)) (ec53842_526_1_3011 ec53842_526_1_2074 Bool.false (nat_lit 12799) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec53842_526_1_2920 ec53842_526_1_345 ec53842_526_1_173 ec53842_526_1_1263 ec53842_526_1_860 (ec53842_526_1_2997 ec53842_526_1_179 ec53842_526_1_1168 (nat_lit 2) (ec53842_526_1_2918 ec53842_526_1_223 ec53842_526_1_179 ec53842_526_1_1597 ec53842_526_1_2928)) (ec53842_526_1_2926 ec53842_526_1_11 ec53842_526_1_173 ec53842_526_1_812 ec53842_526_1_5011) ec53842_526_1_518)))

private theorem ec53842_526_1_6391 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_3657 (Nat.add ec53842_526_1_2572 ec53842_526_1_4706) (Bool.or Bool.true Bool.true) :=
  ec53842_526_1_3671 ec53842_526_1_2572 ec53842_526_1_4706 Bool.true Bool.true (ec53842_526_1_3680 ec53842_526_1_2331 Bool.true (nat_lit 19199) (ec53842_526_1_3681 ec53842_526_1_561 ec53842_526_1_361 ec53842_526_1_1134 ec53842_526_1_1386 (ec53842_526_1_4289 (nat_lit 69) ec53842_526_1_6133) (ec53842_526_1_3698 ec53842_526_1_180 ec53842_526_1_1348 (nat_lit 100) (ec53842_526_1_3664 ec53842_526_1_285 ec53842_526_1_180 ec53842_526_1_1603 ec53842_526_1_5457)) ec53842_526_1_6378)) (ec53842_526_1_3671 ec53842_526_1_2695 ec53842_526_1_3505 Bool.true Bool.false (ec53842_526_1_3680 ec53842_526_1_2452 Bool.true (nat_lit 99) (ec53842_526_1_3681 ec53842_526_1_542 ec53842_526_1_360 ec53842_526_1_1132 ec53842_526_1_1544 (ec53842_526_1_4289 (nat_lit 20493) ec53842_526_1_6133) (ec53842_526_1_3698 ec53842_526_1_173 ec53842_526_1_1431 (nat_lit 6400) (ec53842_526_1_3664 ec53842_526_1_484 ec53842_526_1_173 ec53842_526_1_2360 ec53842_526_1_3629)) ec53842_526_1_6389)) (ec53842_526_1_3680 ec53842_526_1_3375 Bool.false (nat_lit 639999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec53842_526_1_3657 ec53842_526_1_919 ec53842_526_1_182 ec53842_526_1_2589 ec53842_526_1_1084 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM ec53842_526_1_3657 ec53842_526_1_334 ec53842_526_1_173 ec53842_526_1_1481 ec53842_526_1_1440 (ec53842_526_1_3684 ec53842_526_1_180 ec53842_526_1_1295 (nat_lit 3) (ec53842_526_1_3641 ec53842_526_1_285 ec53842_526_1_180 ec53842_526_1_1603 ec53842_526_1_5457)) (ec53842_526_1_3641 ec53842_526_1_484 ec53842_526_1_173 ec53842_526_1_2360 ec53842_526_1_3629)) (ec53842_526_1_3664 ec53842_526_1_147 ec53842_526_1_182 ec53842_526_1_876 ec53842_526_1_5886) ec53842_526_1_1045)))

private theorem ec53842_526_1_6397 :
    @LT.lt Real Real.instLT ec53842_526_1_526 ec53842_526_1_331 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 26296400) ec53842_526_1_742 ec53842_526_1_3164 (Nat.add ec53842_526_1_2572 ec53842_526_1_4706) ec53842_526_1_526 ec53842_526_1_331 (Nat.mul (nat_lit 33741) ec53842_526_1_855) (Nat.mul (nat_lit 6400) ec53842_526_1_1198) (ec53842_526_1_3698 ec53842_526_1_335 ec53842_526_1_855 (nat_lit 33741) (ec53842_526_1_3664 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 26296400)) ec53842_526_1_6050)) (ec53842_526_1_3684 ec53842_526_1_182 ec53842_526_1_1198 (nat_lit 6400) (ec53842_526_1_3641 ec53842_526_1_147 ec53842_526_1_182 ec53842_526_1_876 ec53842_526_1_5886)) (nat_lit 99) (@Eq.refl Bool Bool.true) ec53842_526_1_6391

private theorem ec53842_526_1_6399 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_2045 (Nat.add ec53842_526_1_696 ec53842_526_1_900) Bool.true :=
  ec53842_526_1_2142 ec53842_526_1_526 ec53842_526_1_331 ec53842_526_1_696 ec53842_526_1_900 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53842_526_1_2045 ec53842_526_1_335 ec53842_526_1_489 (nat_lit 33741) (ec53842_526_1_2105 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 160564)) ec53842_526_1_4249)) (ec53842_526_1_2135 ec53842_526_1_182 ec53842_526_1_622 (nat_lit 6400) (ec53842_526_1_2061 ec53842_526_1_101 ec53842_526_1_182 ec53842_526_1_937 ec53842_526_1_2101)) ec53842_526_1_6397

private theorem ec53842_526_1_6400 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_2045 ec53842_526_1_1033 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_2045 (Nat.add ec53842_526_1_1677 ec53842_526_1_1033) (Bool.or Bool.true Bool.true) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec53842_526_1_2045 ec53842_526_1_1677 ec53842_526_1_1033 Bool.true Bool.true ec53842_526_1_6399

private theorem ec53842_526_1_6401 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_2045 (Nat.add ec53842_526_1_1677 ec53842_526_1_1033) (Bool.or Bool.true Bool.true) :=
  ec53842_526_1_6400 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec53842_526_1_2045 ec53842_526_1_700 Bool.true (nat_lit 8140) (ec53842_526_1_2142 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 (nat_lit 0) ec53842_526_1_397 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec53842_526_1_2045) ec53842_526_1_4987 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

private theorem ec53842_526_1_6403 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_3460 (Nat.add ec53842_526_1_994 ec53842_526_1_1133) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53842_526_1_3460 ec53842_526_1_526 ec53842_526_1_331 ec53842_526_1_994 ec53842_526_1_1133 (ec53842_526_1_3509 ec53842_526_1_335 ec53842_526_1_688 (nat_lit 33741) (ec53842_526_1_3448 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 168363582464)) ec53842_526_1_5785)) (ec53842_526_1_3518 ec53842_526_1_182 ec53842_526_1_893 (nat_lit 6400) (ec53842_526_1_3498 ec53842_526_1_0 ec53842_526_1_182 ec53842_526_1_954 ec53842_526_1_5373)) ec53842_526_1_6397

private theorem ec53842_526_1_6406 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_3460 (Nat.mul (Nat.succ (nat_lit 1048575)) ec53842_526_1_1942) Bool.true :=
  ec53842_526_1_3524 ec53842_526_1_1942 Bool.true (nat_lit 1048575) ec53842_526_1_6403

private theorem ec53842_526_1_6407 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_3460 ec53842_526_1_2268 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_3460 (Nat.add ec53842_526_1_2138 ec53842_526_1_2268) (Bool.or Bool.true Bool.false) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec53842_526_1_3460 ec53842_526_1_2138 ec53842_526_1_2268 Bool.true Bool.false ec53842_526_1_6406

private theorem ec53842_526_1_6409 :
    @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec53842_526_1_335) ec53842_526_1_182 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 160564) ec53842_526_1_226 ec53842_526_1_1607 (Nat.add ec53842_526_1_1677 ec53842_526_1_1033) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec53842_526_1_335) ec53842_526_1_182 (Nat.mul (nat_lit 4) ec53842_526_1_397) (ec53842_526_1_319 ec53842_526_1_101) (ec53842_526_1_2135 ec53842_526_1_335 ec53842_526_1_397 (nat_lit 4) ec53842_526_1_4987) (ec53842_526_1_2105 ec53842_526_1_101 ec53842_526_1_182 ec53842_526_1_937 ec53842_526_1_2101) (nat_lit 6399) (@Eq.refl Bool Bool.true) ec53842_526_1_6401

private theorem ec53842_526_1_6410 :
    @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 2) ec53842_526_1_335) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) ec53842_526_1_182) :=
  ec53842_526_1_172 (nat_lit 2) (nat_lit 0) ec53842_526_1_335 ec53842_526_1_182 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule ec53842_526_1_6409

private theorem ec53842_526_1_6411 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_3622 (Nat.add ec53842_526_1_2570 ec53842_526_1_4713) (Bool.or Bool.true Bool.true) :=
  ec53842_526_1_3696 ec53842_526_1_2570 ec53842_526_1_4713 Bool.true Bool.true (ec53842_526_1_3693 ec53842_526_1_2299 Bool.true (nat_lit 767) (ec53842_526_1_3674 ec53842_526_1_351 ec53842_526_1_505 ec53842_526_1_1447 ec53842_526_1_1072 (ec53842_526_1_3676 ec53842_526_1_180 ec53842_526_1_1294 (nat_lit 10) (ec53842_526_1_3610 ec53842_526_1_291 ec53842_526_1_180 ec53842_526_1_1611 ec53842_526_1_5452)) (ec53842_526_1_4276 (nat_lit 7) ec53842_526_1_6131) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 108) ec53842_526_1_392 ec53842_526_1_3363 (Nat.add ec53842_526_1_2044 ec53842_526_1_2129) ec53842_526_1_351 ec53842_526_1_505 (Nat.mul (nat_lit 10) ec53842_526_1_917) (Nat.mul (nat_lit 7) ec53842_526_1_640) (ec53842_526_1_3795 ec53842_526_1_180 ec53842_526_1_917 (nat_lit 10) (ec53842_526_1_3765 ec53842_526_1_163 ec53842_526_1_180 ec53842_526_1_891 ec53842_526_1_5519)) (ec53842_526_1_3801 ec53842_526_1_335 ec53842_526_1_640 (nat_lit 7) (ec53842_526_1_3717 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 108)) ec53842_526_1_5880)) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec53842_526_1_3776 ec53842_526_1_2044 ec53842_526_1_2129 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53842_526_1_3776 ec53842_526_1_1786 ec53842_526_1_505 ec53842_526_1_1253 ec53842_526_1_820 (ec53842_526_1_3801 ec53842_526_1_1638 ec53842_526_1_1131 (nat_lit 10) (ec53842_526_1_3717 ec53842_526_1_277 ec53842_526_1_1638 ec53842_526_1_1601 ec53842_526_1_3740)) (ec53842_526_1_3795 ec53842_526_1_335 ec53842_526_1_613 (nat_lit 7) (ec53842_526_1_3765 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 108)) ec53842_526_1_5880)) ec53842_526_1_6331) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec53842_526_1_3776 ec53842_526_1_1978 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq ec53842_526_1_3776 ec53842_526_1_180 ec53842_526_1_1638 ec53842_526_1_807 ec53842_526_1_1059 (ec53842_526_1_3717 ec53842_526_1_163 ec53842_526_1_180 ec53842_526_1_891 ec53842_526_1_5519) (ec53842_526_1_3765 ec53842_526_1_277 ec53842_526_1_1638 ec53842_526_1_1601 ec53842_526_1_3740) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false))))))) (ec53842_526_1_3696 ec53842_526_1_2691 ec53842_526_1_3506 Bool.true Bool.false (ec53842_526_1_3693 ec53842_526_1_2496 Bool.true (nat_lit 9) (ec53842_526_1_3674 ec53842_526_1_339 ec53842_526_1_508 ec53842_526_1_1538 ec53842_526_1_1187 (ec53842_526_1_3676 ec53842_526_1_173 ec53842_526_1_1414 (nat_lit 256) (ec53842_526_1_3610 ec53842_526_1_432 ec53842_526_1_173 ec53842_526_1_2372 ec53842_526_1_3636)) (ec53842_526_1_4276 (nat_lit 833) ec53842_526_1_6131) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12808) ec53842_526_1_423 ec53842_526_1_2363 (Nat.add ec53842_526_1_2270 ec53842_526_1_2280) ec53842_526_1_339 ec53842_526_1_508 (Nat.mul (nat_lit 256) ec53842_526_1_965) (Nat.mul (nat_lit 833) ec53842_526_1_583) (ec53842_526_1_2975 ec53842_526_1_173 ec53842_526_1_965 (nat_lit 256) (ec53842_526_1_2931 ec53842_526_1_50 ec53842_526_1_173 ec53842_526_1_823 ec53842_526_1_5014)) (ec53842_526_1_2953 ec53842_526_1_335 ec53842_526_1_583 (nat_lit 833) (ec53842_526_1_2917 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12808)) ec53842_526_1_5581)) (nat_lit 1) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec53842_526_1_2923 ec53842_526_1_2270 ec53842_526_1_2280 Bool.true Bool.false (ec53842_526_1_3009 ec53842_526_1_2059 Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53842_526_1_2923 ec53842_526_1_346 ec53842_526_1_508 ec53842_526_1_1344 ec53842_526_1_845 (ec53842_526_1_2953 ec53842_526_1_179 ec53842_526_1_1164 (nat_lit 512) (ec53842_526_1_2917 ec53842_526_1_237 ec53842_526_1_179 ec53842_526_1_1606 ec53842_526_1_2930)) (ec53842_526_1_2975 ec53842_526_1_335 ec53842_526_1_732 (nat_lit 833) (ec53842_526_1_2931 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12808)) ec53842_526_1_5581)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 50700) ec53842_526_1_410 ec53842_526_1_3357 (Nat.add ec53842_526_1_2148 ec53842_526_1_2427) ec53842_526_1_346 ec53842_526_1_508 (Nat.mul (nat_lit 512) ec53842_526_1_1112) (Nat.mul (nat_lit 833) ec53842_526_1_675) (ec53842_526_1_3788 ec53842_526_1_179 ec53842_526_1_1112 (nat_lit 512) (ec53842_526_1_3719 ec53842_526_1_268 ec53842_526_1_179 ec53842_526_1_2761 ec53842_526_1_3702)) (ec53842_526_1_3790 ec53842_526_1_335 ec53842_526_1_675 (nat_lit 833) (ec53842_526_1_3739 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 50700)) ec53842_526_1_5926)) (nat_lit 4) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec53842_526_1_3770 ec53842_526_1_2148 ec53842_526_1_2427 Bool.true Bool.false (ec53842_526_1_3805 ec53842_526_1_1900 Bool.true (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53842_526_1_3770 ec53842_526_1_1786 ec53842_526_1_505 ec53842_526_1_1190 ec53842_526_1_862 (ec53842_526_1_3790 ec53842_526_1_1638 ec53842_526_1_962 (nat_lit 10) (ec53842_526_1_3739 ec53842_526_1_28 ec53842_526_1_1638 ec53842_526_1_1024 ec53842_526_1_5522)) (ec53842_526_1_3788 ec53842_526_1_335 ec53842_526_1_724 (nat_lit 7) (ec53842_526_1_3719 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 50700)) ec53842_526_1_5926)) ec53842_526_1_6331)) (ec53842_526_1_3805 ec53842_526_1_2166 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec53842_526_1_3770 ec53842_526_1_333 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) ec53842_526_1_1638) ec53842_526_1_1258 ec53842_526_1_1115 (ec53842_526_1_3790 ec53842_526_1_179 ec53842_526_1_1077 (nat_lit 256) (ec53842_526_1_3739 ec53842_526_1_268 ec53842_526_1_179 ec53842_526_1_2761 ec53842_526_1_3702)) (ec53842_526_1_3788 ec53842_526_1_1638 ec53842_526_1_838 (nat_lit 595) (ec53842_526_1_3719 ec53842_526_1_28 ec53842_526_1_1638 ec53842_526_1_1024 ec53842_526_1_5522)) ec53842_526_1_1035.2)))))) (ec53842_526_1_3009 ec53842_526_1_2085 Bool.false (nat_lit 511) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq ec53842_526_1_2923 ec53842_526_1_173 ec53842_526_1_345 ec53842_526_1_1014 ec53842_526_1_1341 (ec53842_526_1_2917 ec53842_526_1_50 ec53842_526_1_173 ec53842_526_1_823 ec53842_526_1_5014) (ec53842_526_1_2975 ec53842_526_1_179 ec53842_526_1_1209 (nat_lit 2) (ec53842_526_1_2931 ec53842_526_1_237 ec53842_526_1_179 ec53842_526_1_1606 ec53842_526_1_2930)) ec53842_526_1_518)))))) (ec53842_526_1_3693 ec53842_526_1_3404 Bool.false (nat_lit 2559) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq ec53842_526_1_3622 ec53842_526_1_182 ec53842_526_1_919 ec53842_526_1_1165 ec53842_526_1_2616 (ec53842_526_1_3610 ec53842_526_1_13 ec53842_526_1_182 ec53842_526_1_832 ec53842_526_1_5888) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP ec53842_526_1_3622 ec53842_526_1_334 ec53842_526_1_173 ec53842_526_1_1500 ec53842_526_1_1466 (ec53842_526_1_3694 ec53842_526_1_180 ec53842_526_1_1265 (nat_lit 3) (ec53842_526_1_3625 ec53842_526_1_291 ec53842_526_1_180 ec53842_526_1_1611 ec53842_526_1_5452)) (ec53842_526_1_3625 ec53842_526_1_432 ec53842_526_1_173 ec53842_526_1_2372 ec53842_526_1_3636)) ec53842_526_1_1045)))

private theorem ec53842_526_1_6413 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_3460 (Nat.add ec53842_526_1_2138 ec53842_526_1_2268) (Bool.or Bool.true Bool.false) :=
  ec53842_526_1_6407 (ec53842_526_1_3524 ec53842_526_1_2120 Bool.false (nat_lit 6399) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec53842_526_1_3460 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec53842_526_1_182) ec53842_526_1_1318 ec53842_526_1_1118 ec53842_526_1_1105 (ec53842_526_1_3509 ec53842_526_1_182 ec53842_526_1_976 (nat_lit 1048576) (ec53842_526_1_3448 ec53842_526_1_0 ec53842_526_1_182 ec53842_526_1_954 ec53842_526_1_5373)) (ec53842_526_1_3498 ec53842_526_1_286 ec53842_526_1_1318 ec53842_526_1_1612 ec53842_526_1_3462) (ec53842_526_1_1434 ec53842_526_1_182 (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeRight ec53842_526_1_1318 ec53842_526_1_539 ec53842_526_1_358 ec53842_526_1_1372)).1))

private theorem ec53842_526_1_6415 :
    @LT.lt Real Real.instLT ec53842_526_1_326 ec53842_526_1_501 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 106024) ec53842_526_1_735 ec53842_526_1_3163 (Nat.add ec53842_526_1_2570 ec53842_526_1_4713) ec53842_526_1_326 ec53842_526_1_501 (Nat.mul (nat_lit 1280) ec53842_526_1_1176) (Nat.mul (nat_lit 6853) ec53842_526_1_847) (ec53842_526_1_3694 ec53842_526_1_182 ec53842_526_1_1176 (nat_lit 1280) (ec53842_526_1_3625 ec53842_526_1_13 ec53842_526_1_182 ec53842_526_1_832 ec53842_526_1_5888)) (ec53842_526_1_3676 ec53842_526_1_335 ec53842_526_1_847 (nat_lit 6853) (ec53842_526_1_3610 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 106024)) ec53842_526_1_6046)) (nat_lit 1) (@Eq.refl Bool Bool.true) ec53842_526_1_6411

private theorem ec53842_526_1_6417 :
    @LT.lt Real Real.instLT ec53842_526_1_553 ec53842_526_1_1461 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 168363582464) ec53842_526_1_377 ec53842_526_1_3052 (Nat.add ec53842_526_1_2138 ec53842_526_1_2268) ec53842_526_1_553 ec53842_526_1_1461 (Nat.mul (nat_lit 138203136) ec53842_526_1_619) (Nat.mul (nat_lit 25) ec53842_526_1_1224) (ec53842_526_1_3518 ec53842_526_1_335 ec53842_526_1_619 (nat_lit 138203136) (ec53842_526_1_3498 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 168363582464)) ec53842_526_1_5785)) (ec53842_526_1_3509 ec53842_526_1_1318 ec53842_526_1_1224 (nat_lit 25) (ec53842_526_1_3448 ec53842_526_1_286 ec53842_526_1_1318 ec53842_526_1_1612 ec53842_526_1_3462)) (nat_lit 255) (@Eq.refl Bool Bool.true) ec53842_526_1_6413

private theorem ec53842_526_1_6418 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_3759 (Nat.add ec53842_526_1_1191 ec53842_526_1_873) Bool.true :=
  ec53842_526_1_3792 ec53842_526_1_326 ec53842_526_1_501 ec53842_526_1_1191 ec53842_526_1_873 (ec53842_526_1_3783 ec53842_526_1_182 ec53842_526_1_941 (nat_lit 1280) (ec53842_526_1_3718 ec53842_526_1_155 ec53842_526_1_182 ec53842_526_1_859 ec53842_526_1_5521)) (ec53842_526_1_3804 ec53842_526_1_335 ec53842_526_1_609 (nat_lit 6853) ec53842_526_1_6039) ec53842_526_1_6415

private theorem ec53842_526_1_6419 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_3759 (Nat.mul (Nat.succ (nat_lit 99)) ec53842_526_1_1962) Bool.true :=
  ec53842_526_1_3791 ec53842_526_1_1962 Bool.true (nat_lit 99) ec53842_526_1_6418

private theorem ec53842_526_1_6420 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_3759 ec53842_526_1_3221 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_3759 (Nat.add ec53842_526_1_2153 ec53842_526_1_3221) (Bool.or Bool.true Bool.true) :=
  ec53842_526_1_3779 ec53842_526_1_2153 ec53842_526_1_3221 Bool.true Bool.true ec53842_526_1_6419

private theorem ec53842_526_1_6421 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_3759 (Nat.add ec53842_526_1_2153 ec53842_526_1_3221) (Bool.or Bool.true Bool.true) :=
  ec53842_526_1_6420 (ec53842_526_1_3779 ec53842_526_1_2277 ec53842_526_1_1238 Bool.true Bool.true (ec53842_526_1_3791 ec53842_526_1_2067 Bool.true (nat_lit 10239) (ec53842_526_1_3792 ec53842_526_1_561 ec53842_526_1_1818 ec53842_526_1_913 ec53842_526_1_1342 (ec53842_526_1_3783 ec53842_526_1_335 ec53842_526_1_579 (nat_lit 69) (ec53842_526_1_3718 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7434240)) ec53842_526_1_5879)) (ec53842_526_1_3804 ec53842_526_1_1638 ec53842_526_1_1183 (nat_lit 100) (ec53842_526_1_3753 ec53842_526_1_206 ec53842_526_1_1638 ec53842_526_1_1608 ec53842_526_1_3701)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1)) (ec53842_526_1_3791 ec53842_526_1_979 Bool.true (nat_lit 21259) (ec53842_526_1_3792 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 (nat_lit 0) ec53842_526_1_609 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec53842_526_1_3759) ec53842_526_1_6039 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)))

private theorem ec53842_526_1_6422 :
    @LT.lt Real Real.instLT ec53842_526_1_182 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) ec53842_526_1_1638) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 7434240) ec53842_526_1_469 ec53842_526_1_3366 (Nat.add ec53842_526_1_2153 ec53842_526_1_3221) ec53842_526_1_182 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) ec53842_526_1_1638) (ec53842_526_1_565 ec53842_526_1_155) (Nat.mul (nat_lit 8) ec53842_526_1_1081) (ec53842_526_1_3753 ec53842_526_1_155 ec53842_526_1_182 ec53842_526_1_859 ec53842_526_1_5521) (ec53842_526_1_3783 ec53842_526_1_1638 ec53842_526_1_1081 (nat_lit 8) (ec53842_526_1_3718 ec53842_526_1_206 ec53842_526_1_1638 ec53842_526_1_1608 ec53842_526_1_3701)) (nat_lit 127999) (@Eq.refl Bool Bool.true) ec53842_526_1_6421

private theorem ec53842_526_1_6423 :
    @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) ec53842_526_1_182) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 3) ec53842_526_1_1638) :=
  ec53842_526_1_231 (nat_lit 3) ec53842_526_1_182 ec53842_526_1_1638 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 20) ec53842_526_1_487 ec53842_526_1_2260 (Nat.add ec53842_526_1_1363 ec53842_526_1_3587) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_182 (nat_lit 0) (ec53842_526_1_566 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec53842_526_1_2802) (ec53842_526_1_2801 (nat_lit 1) ec53842_526_1_182 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) ec53842_526_1_5502) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec53842_526_1_2866 ec53842_526_1_1363 ec53842_526_1_3587 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec53842_526_1_2802 ec53842_526_1_1055 Bool.true (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53842_526_1_2802 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_180 (nat_lit 0) ec53842_526_1_955 ec53842_526_1_2872 (ec53842_526_1_2797 ec53842_526_1_114 ec53842_526_1_180 ec53842_526_1_658 ec53842_526_1_4889) (ec53842_526_1_1763 ec53842_526_1_180 ec53842_526_1_6342 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec53842_526_1_180 ec53842_526_1_1638 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false))))) (ec53842_526_1_2866 ec53842_526_1_1351 ec53842_526_1_2740 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec53842_526_1_2802 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_173 (nat_lit 0) ec53842_526_1_1111 ec53842_526_1_2872 (ec53842_526_1_2797 ec53842_526_1_224 ec53842_526_1_173 ec53842_526_1_1510 ec53842_526_1_2805) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_173 (ec53842_526_1_420 ec53842_526_1_1508 ec53842_526_1_2578 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_173 (nat_lit 0) ec53842_526_1_418 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec53842_526_1_1974) (ec53842_526_1_1904 (nat_lit 1) ec53842_526_1_173 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) ec53842_526_1_4062) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec53842_526_1_1974 ec53842_526_1_1237 ec53842_526_1_1588 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec53842_526_1_1974 ec53842_526_1_982 Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53842_526_1_1974 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_179 (nat_lit 0) ec53842_526_1_752 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec53842_526_1_1974) (ec53842_526_1_1938 ec53842_526_1_94 ec53842_526_1_179 ec53842_526_1_699 ec53842_526_1_1984) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 3400) ec53842_526_1_263 ec53842_526_1_2610 (Nat.add ec53842_526_1_1043 ec53842_526_1_1682) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_179 (nat_lit 0) (ec53842_526_1_338 ec53842_526_1_126) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec53842_526_1_3037) (ec53842_526_1_3039 ec53842_526_1_126 ec53842_526_1_179 ec53842_526_1_2000 ec53842_526_1_3054) (nat_lit 255) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec53842_526_1_3037 ec53842_526_1_1043 ec53842_526_1_1682 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec53842_526_1_3037 ec53842_526_1_610 Bool.true (nat_lit 593) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53842_526_1_3037 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_1638 (nat_lit 0) ec53842_526_1_389 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec53842_526_1_3037) (ec53842_526_1_3049 (nat_lit 1) ec53842_526_1_1638 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3400)) ec53842_526_1_5109) ec53842_526_1_6342)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec53842_526_1_3037 ec53842_526_1_1808 ec53842_526_1_333 ec53842_526_1_635 ec53842_526_1_871 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53842_526_1_3037 ec53842_526_1_1638 ec53842_526_1_478 (nat_lit 594) (ec53842_526_1_3039 (nat_lit 1) ec53842_526_1_1638 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3400)) ec53842_526_1_5109)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec53842_526_1_3037 ec53842_526_1_179 ec53842_526_1_681 (nat_lit 256) (ec53842_526_1_3049 ec53842_526_1_126 ec53842_526_1_179 ec53842_526_1_2000 ec53842_526_1_3054)) ec53842_526_1_1053))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec53842_526_1_1974 ec53842_526_1_345 ec53842_526_1_173 ec53842_526_1_916 ec53842_526_1_457 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53842_526_1_1974 ec53842_526_1_179 ec53842_526_1_730 (nat_lit 2) (ec53842_526_1_1904 ec53842_526_1_94 ec53842_526_1_179 ec53842_526_1_699 ec53842_526_1_1984)) (ec53842_526_1_1938 (nat_lit 1) ec53842_526_1_173 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) ec53842_526_1_4062) ec53842_526_1_518))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec53842_526_1_2802 ec53842_526_1_919 ec53842_526_1_182 ec53842_526_1_2122 ec53842_526_1_701 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM ec53842_526_1_2802 ec53842_526_1_334 ec53842_526_1_173 ec53842_526_1_1096 ec53842_526_1_1156 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53842_526_1_2802 ec53842_526_1_180 ec53842_526_1_1013 (nat_lit 3) (ec53842_526_1_2801 ec53842_526_1_114 ec53842_526_1_180 ec53842_526_1_658 ec53842_526_1_4889)) (ec53842_526_1_2801 ec53842_526_1_224 ec53842_526_1_173 ec53842_526_1_1510 ec53842_526_1_2805)) (ec53842_526_1_2797 (nat_lit 1) ec53842_526_1_182 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) ec53842_526_1_5502) ec53842_526_1_1045)))) ec53842_526_1_6422

private theorem ec53842_526_1_6430 :
    ∀ (s : Nat), @Eq Real (ec53842_526_1_140 s) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec53842_526_1_140 s)

private theorem ec53842_526_1_6435 :
    ∀ (s n : Nat), @Even Nat instAddNat n → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) n)) (@LT.lt Real Real.instLT (ec53842_526_1_140 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) n)) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec53842_526_1_140 s)

private theorem ec53842_526_1_6437 :
    ∀ (s : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) s ec53842_526_1_228)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast s) ec53842_526_1_228) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow s ec53842_526_1_228

private theorem ec53842_526_1_6438 :
    ∀ (s : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) s ec53842_526_1_272)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast s) ec53842_526_1_272) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow s ec53842_526_1_272

private theorem ec53842_526_1_6454 :
    ∀ (s : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) s ec53842_526_1_260)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast s) ec53842_526_1_260) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow s ec53842_526_1_260

private theorem ec53842_526_1_6460 :
    ∀ (s n : Nat) (x y : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) x) y → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast n) x)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast n) y) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.scale (ec53842_526_1_140 s)

private theorem ec53842_526_1_6487 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec53842_526_1_64 (ec53842_526_1_233 (ec53842_526_1_271 ec53842_526_1_1809 ec53842_526_1_2188) (ec53842_526_1_271 ec53842_526_1_1771 ec53842_526_1_2160)) s :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ genericMarker.1.2.2.1.1.1

private theorem ec53842_526_1_6506 :
    ∀ (s : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) ec53842_526_1_234 (ec53842_526_1_6436 s))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast ec53842_526_1_234) (ec53842_526_1_6436 s)) :=
  fun (s : Nat) ↦ ec53842_526_1_312 (ec53842_526_1_6436 s)

private theorem ec53842_526_1_6507 :
    ∀ (b : Type) (inst : Fintype b), Nonempty b → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (@Fintype.card b inst) :=
  fun (b : Type) (inst : Fintype b) (inst_1 : Nonempty b) ↦ @Fintype.card_pos b inst inst_1

private theorem ec53842_526_1_6540 :
    ∀ (s : Nat), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_1576 → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_1576 s)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_1576 → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_1576 s)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_1576 s)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast s) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_1576))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_1576 s) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_1576 → @LE.le Real Real.instLE ec53842_526_1_1576 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast s) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_1576 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.pow_rules Bool.false ec53842_526_1_1576 s

private theorem ec53842_526_1_6541 :
    ∀ (s : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) ec53842_526_1_234 (ec53842_526_1_6456 s))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast ec53842_526_1_234) (ec53842_526_1_6456 s)) :=
  fun (s : Nat) ↦ ec53842_526_1_312 (ec53842_526_1_6456 s)

private theorem ec53842_526_1_6543 :
    ∀ (s n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_140 s)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LE.le Real Real.instLE (ec53842_526_1_140 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec53842_526_1_140 s)

private theorem ec53842_526_1_6545 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_1576 → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_1576 s)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_1576 s)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast s) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_1576))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_1576 s) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_1576 → @LE.le Real Real.instLE ec53842_526_1_1576 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast s) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_1576 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (s : Nat) ↦ (ec53842_526_1_6540 s).2

private theorem ec53842_526_1_6546 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_520 → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_520 (ec53842_526_1_6456 s))) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_520 (ec53842_526_1_6456 s))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec53842_526_1_6456 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_520))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (ec53842_526_1_6456 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_520 (ec53842_526_1_6456 s)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_520 → @LE.le Real Real.instLE ec53842_526_1_520 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec53842_526_1_6456 s)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_520 (ec53842_526_1_6456 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (s : Nat) ↦ (ec53842_526_1_765 (ec53842_526_1_6456 s)).2

private theorem ec53842_526_1_6548 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_520 → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_520 (ec53842_526_1_6436 s))) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_520 (ec53842_526_1_6436 s))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec53842_526_1_6436 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_520))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (ec53842_526_1_6436 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_520 (ec53842_526_1_6436 s)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_520 → @LE.le Real Real.instLE ec53842_526_1_520 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec53842_526_1_6436 s)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_520 (ec53842_526_1_6436 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (s : Nat) ↦ (ec53842_526_1_765 (ec53842_526_1_6436 s)).2

private theorem ec53842_526_1_6559 :
    ∀ (s : Nat) (y a b c : Real), @Eq Real (ec53842_526_1_6528 s) a → @Eq Real y b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6528 s) y) c :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec53842_526_1_6528 s)

private theorem ec53842_526_1_6560 :
    ∀ (s : Nat), @Eq Real (ec53842_526_1_6473 s) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6473 s) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec53842_526_1_6473 s)

private theorem ec53842_526_1_6562 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_1638 → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6480 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6480 s))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_1638 → @LT.lt Real Real.instLT (ec53842_526_1_6480 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6480 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT ec53842_526_1_1638 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6480 s) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6480 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT ec53842_526_1_1638 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec53842_526_1_6480 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6480 s))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_1638 → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6480 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6480 s))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_1638 → @LE.le Real Real.instLE (ec53842_526_1_6480 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6480 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE ec53842_526_1_1638 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6480 s) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6480 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE ec53842_526_1_1638 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec53842_526_1_6480 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6480 s))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_1638 → @LE.le Real Real.instLE ec53842_526_1_1638 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6480 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6480 s) → @LE.le Real Real.instLE (ec53842_526_1_6480 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6480 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6480 s)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6480 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_1638) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6480 s)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6480 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6480 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_1638) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6480 s)))))))))))))) :=
  fun (s : Nat) ↦ ec53842_526_1_1781 (ec53842_526_1_6480 s)

private theorem ec53842_526_1_6570 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_1638 → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6472 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6472 s))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_1638 → @LT.lt Real Real.instLT (ec53842_526_1_6472 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6472 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT ec53842_526_1_1638 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6472 s) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6472 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT ec53842_526_1_1638 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec53842_526_1_6472 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6472 s))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_1638 → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6472 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6472 s))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_1638 → @LE.le Real Real.instLE (ec53842_526_1_6472 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6472 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE ec53842_526_1_1638 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6472 s) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6472 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE ec53842_526_1_1638 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec53842_526_1_6472 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6472 s))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_1638 → @LE.le Real Real.instLE ec53842_526_1_1638 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6472 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6472 s) → @LE.le Real Real.instLE (ec53842_526_1_6472 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6472 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6472 s)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6472 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_1638) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6472 s)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6472 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6472 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_1638) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6472 s)))))))))))))) :=
  fun (s : Nat) ↦ ec53842_526_1_1781 (ec53842_526_1_6472 s)

private theorem ec53842_526_1_6587 :
    ∀ (s : Nat), @Eq Real (ec53842_526_1_6528 s) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6528 s) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec53842_526_1_6528 s)

private theorem ec53842_526_1_6595 :
    ∀ (s : Nat), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec53842_526_1_6535 s))) (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec53842_526_1_6535 s)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@Nat.cast Real Real.instNatCast (ec53842_526_1_6535 s))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec53842_526_1_6535 s)

private theorem ec53842_526_1_6603 :
    ∀ (s : Nat), @Eq Real (ec53842_526_1_6469 s) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6469 s) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec53842_526_1_6469 s)

private theorem ec53842_526_1_6612 :
    ∀ (s : Nat) (a b c : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6528 s) b)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6528 s) c) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec53842_526_1_6528 s)

private theorem ec53842_526_1_6614 :
    ∀ (b : Type) (inst : Fintype b), @Eq Real (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) ec53842_526_1_244 (ec53842_526_1_6459 b inst))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast ec53842_526_1_244) (@Nat.cast Real Real.instNatCast (ec53842_526_1_6459 b inst))) :=
  fun (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul ec53842_526_1_244 (ec53842_526_1_6459 b inst)

private theorem ec53842_526_1_6617 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_520 (ec53842_526_1_6456 s))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec53842_526_1_6456 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_520)) :=
  fun (s : Nat) ↦ (ec53842_526_1_6546 s).2.1

private theorem ec53842_526_1_6622 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_1576 s)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast s) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_1576)) :=
  fun (s : Nat) ↦ (ec53842_526_1_6545 s).2.1

private theorem ec53842_526_1_6625 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_520 (ec53842_526_1_6436 s))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec53842_526_1_6436 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_520)) :=
  fun (s : Nat) ↦ (ec53842_526_1_6548 s).2.1

private theorem ec53842_526_1_6626 :
    ∀ (s : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec53842_526_1_6535 s)) :=
  fun (s : Nat) ↦ (ec53842_526_1_6595 s).1

private theorem ec53842_526_1_6628 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_520 (ec53842_526_1_6456 s)) :=
  fun (s : Nat) ↦ (ec53842_526_1_6546 s).1 ec53842_526_1_6338

private theorem ec53842_526_1_6629 :
    ∀ (b : Type) (inst : Fintype b), @Eq Real (ec53842_526_1_6569 b inst) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6569 b inst) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec53842_526_1_6569 b inst)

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

private theorem ec53842_526_1_6656 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), ec53842_526_1_45 (@Fintype.card b inst) s → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (ec53842_526_1_6459 b inst)) (@Nat.cast Real Real.instNatCast s) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) (hb : ec53842_526_1_45 (@Fintype.card b inst) s) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (ec53842_526_1_6459 b inst) s hb

private theorem ec53842_526_1_6661 :
    ∀ (s : Nat) (y a b c : Real), @Eq Real (ec53842_526_1_6602 s) a → @Eq Real y b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6602 s) y) c :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec53842_526_1_6602 s)

private theorem ec53842_526_1_6684 :
    ∀ (s : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (ec53842_526_1_6535 s) ec53842_526_1_259)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast Real Real.instNatCast (ec53842_526_1_6535 s)) (@Nat.cast Real Real.instNatCast ec53842_526_1_259)) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_add (ec53842_526_1_6535 s) ec53842_526_1_259

private theorem ec53842_526_1_6737 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec53842_526_1_6600 s))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec53842_526_1_6600 s))) (ec53842_526_1_6600 s)) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec53842_526_1_6600 s)

private theorem ec53842_526_1_6741 :
    ∀ (s : Nat), @Eq Real (ec53842_526_1_6602 s) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6602 s) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec53842_526_1_6602 s)

private theorem ec53842_526_1_6743 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6480 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6480 s)) :=
  fun (s : Nat) ↦ (ec53842_526_1_6562 s).1 ec53842_526_1_6342

private theorem ec53842_526_1_6744 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec53842_526_1_6600 s)) :=
  fun (s : Nat) ↦ (ec53842_526_1_6737 s).1

private theorem ec53842_526_1_6745 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6472 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6472 s)) :=
  fun (s : Nat) ↦ (ec53842_526_1_6570 s).1 ec53842_526_1_6342

private theorem ec53842_526_1_6765 :
    ∀ (s : Nat) (f : Real → Real), @Eq Real (OAI.NumberTheory.Transcendence.LoopD.ampFrame s) (ec53842_526_1_6536 s) → @Eq Real (f (OAI.NumberTheory.Transcendence.LoopD.ampFrame s)) (f (ec53842_526_1_6536 s)) :=
  fun (s : Nat) ↦ @ec53842_526_1_91 (OAI.NumberTheory.Transcendence.LoopD.ampFrame s) (ec53842_526_1_6536 s)

private theorem ec53842_526_1_6785 :
    ∀ (s : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6523 s) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6523 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6523 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (s : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec53842_526_1_6523 s)).2.1

private theorem ec53842_526_1_6801 :
    ∀ (b : Type) (inst : Fintype b), @Eq Real (ec53842_526_1_6646 b inst) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6646 b inst) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec53842_526_1_6646 b inst)

private theorem ec53842_526_1_6818 :
    ∀ (s : Nat) (p : Nat.Primes) (a b c : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) b)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) c) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec53842_526_1_6764 s p)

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

private theorem ec53842_526_1_6872 :
    ∀ (p : Nat.Primes), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast ec53842_526_1_234) (@Nat.cast Real Real.instNatCast (ec53842_526_1_251 p)) :=
  fun (p : Nat.Primes) ↦ ec53842_526_1_320 (ec53842_526_1_251 p) (@Nat.Prime.two_le (ec53842_526_1_251 p) (ec53842_526_1_273 p))

private theorem ec53842_526_1_6901 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_272)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_272)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53842_526_1_272 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_140 s)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LE.le Real Real.instLE (ec53842_526_1_140 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_272) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (s : Nat) ↦ (ec53842_526_1_6543 s ec53842_526_1_272 (@Eq.refl Bool Bool.true)).2

private theorem ec53842_526_1_6902 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_228)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_228)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53842_526_1_228 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_140 s)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LE.le Real Real.instLE (ec53842_526_1_140 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_228) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (s : Nat) ↦ (ec53842_526_1_6543 s ec53842_526_1_228 (@Eq.refl Bool Bool.true)).2

private theorem ec53842_526_1_6903 :
    ∀ (s : Nat) (p : Nat.Primes), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6444 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_6444 p) (ec53842_526_1_6449 s))) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_6444 p) (ec53842_526_1_6449 s))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec53842_526_1_6449 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6444 p)))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (ec53842_526_1_6449 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_6444 p) (ec53842_526_1_6449 s)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6444 p) → @LE.le Real Real.instLE (ec53842_526_1_6444 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec53842_526_1_6449 s)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_6444 p) (ec53842_526_1_6449 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (s : Nat) (p : Nat.Primes) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.pow_rules Bool.false (ec53842_526_1_6444 p) (ec53842_526_1_6449 s)).2

private theorem ec53842_526_1_6909 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_260)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_260)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53842_526_1_260 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_140 s)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LE.le Real Real.instLE (ec53842_526_1_140 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_260) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (s : Nat) ↦ (ec53842_526_1_6543 s ec53842_526_1_260 (@Eq.refl Bool Bool.true)).2

private theorem ec53842_526_1_6926 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_260) :=
  fun (s : Nat) ↦ (ec53842_526_1_6909 s).1

private theorem ec53842_526_1_6934 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_272) :=
  fun (s : Nat) ↦ (ec53842_526_1_6901 s).1

private theorem ec53842_526_1_6938 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), @Eq Real (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (ec53842_526_1_6524 b inst) (ec53842_526_1_6514 s))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec53842_526_1_6524 b inst)) (@Nat.cast Real Real.instNatCast (ec53842_526_1_6514 s))) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul (ec53842_526_1_6524 b inst) (ec53842_526_1_6514 s)

private theorem ec53842_526_1_6942 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_228) :=
  fun (s : Nat) ↦ (ec53842_526_1_6902 s).1

private theorem ec53842_526_1_6954 :
    ∀ (s : Nat) (p : Nat.Primes) (b c : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_335 b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) ec53842_526_1_335) b) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) c) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec53842_526_1_6764 s p) ec53842_526_1_335

private theorem ec53842_526_1_6958 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_228)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53842_526_1_228 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_140 s))) :=
  fun (s : Nat) ↦ (ec53842_526_1_6902 s).2.1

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

private theorem ec53842_526_1_7035 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6472 s)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6472 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_1638) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6472 s))) :=
  fun (s : Nat) ↦ (ec53842_526_1_6570 s).2.2.2.2.2.2.2.2.2.2.1

private theorem ec53842_526_1_7036 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6480 s)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6480 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_1638) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6480 s))) :=
  fun (s : Nat) ↦ (ec53842_526_1_6562 s).2.2.2.2.2.2.2.2.2.2.1

private theorem ec53842_526_1_7040 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Nat (ec53842_526_1_6447 p (OAI.NumberTheory.Transcendence.MixedTate.Kalman.digits s)) (ec53842_526_1_6447 p (ec53842_526_1_6449 s)) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @ec53842_526_1_71 (OAI.NumberTheory.Transcendence.MixedTate.Kalman.digits s) (ec53842_526_1_6449 s) (ec53842_526_1_6447 p) (OAI.NumberTheory.Transcendence.MixedTate.Kalman.digits_def s)

private theorem ec53842_526_1_7061 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Real), (@LE.le Real Real.instLE (ec53842_526_1_6987 s p) b → False) → @LT.lt Real Real.instLT b (ec53842_526_1_6987 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec53842_526_1_6987 s p)

private theorem ec53842_526_1_7075 :
    ∀ (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_560 (ec53842_526_1_6519 b inst)) (ec53842_526_1_6519 b inst) Bool.false (nat_lit 200) (nat_lit 1) :=
  fun (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec53842_526_1_560 (ec53842_526_1_6519 b inst) Bool.false (nat_lit 200) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec53842_526_1_244)

private theorem ec53842_526_1_7076 :
    ∀ (s : Nat) (p : Nat.Primes), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6554 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6516 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6554 p) (ec53842_526_1_6516 s))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6554 p) → @LT.lt Real Real.instLT (ec53842_526_1_6516 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6554 p) (ec53842_526_1_6516 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_526_1_6554 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6516 s) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6554 p) (ec53842_526_1_6516 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_526_1_6554 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec53842_526_1_6516 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6554 p) (ec53842_526_1_6516 s))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6554 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6516 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6554 p) (ec53842_526_1_6516 s))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6554 p) → @LE.le Real Real.instLE (ec53842_526_1_6516 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6554 p) (ec53842_526_1_6516 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_526_1_6554 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6516 s) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6554 p) (ec53842_526_1_6516 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_526_1_6554 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec53842_526_1_6516 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6554 p) (ec53842_526_1_6516 s))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6554 p) → @LE.le Real Real.instLE (ec53842_526_1_6554 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6554 p) (ec53842_526_1_6516 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6516 s) → @LE.le Real Real.instLE (ec53842_526_1_6516 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6554 p) (ec53842_526_1_6516 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6554 p) (ec53842_526_1_6516 s)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6554 p) (ec53842_526_1_6516 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6554 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6516 s)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6554 p) (ec53842_526_1_6516 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6554 p) (ec53842_526_1_6516 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6554 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6516 s)))))))))))))) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec53842_526_1_6554 p) (ec53842_526_1_6516 s)

private theorem ec53842_526_1_7088 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6646 b inst) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6513 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6646 b inst) (ec53842_526_1_6513 s))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6646 b inst) → @LT.lt Real Real.instLT (ec53842_526_1_6513 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6646 b inst) (ec53842_526_1_6513 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_526_1_6646 b inst) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6513 s) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6646 b inst) (ec53842_526_1_6513 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_526_1_6646 b inst) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec53842_526_1_6513 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6646 b inst) (ec53842_526_1_6513 s))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6646 b inst) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6513 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6646 b inst) (ec53842_526_1_6513 s))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6646 b inst) → @LE.le Real Real.instLE (ec53842_526_1_6513 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6646 b inst) (ec53842_526_1_6513 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_526_1_6646 b inst) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6513 s) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6646 b inst) (ec53842_526_1_6513 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_526_1_6646 b inst) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec53842_526_1_6513 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6646 b inst) (ec53842_526_1_6513 s))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6646 b inst) → @LE.le Real Real.instLE (ec53842_526_1_6646 b inst) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6646 b inst) (ec53842_526_1_6513 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6513 s) → @LE.le Real Real.instLE (ec53842_526_1_6513 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6646 b inst) (ec53842_526_1_6513 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6646 b inst) (ec53842_526_1_6513 s)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6646 b inst) (ec53842_526_1_6513 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6646 b inst)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6513 s)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6646 b inst) (ec53842_526_1_6513 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6646 b inst) (ec53842_526_1_6513 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6646 b inst)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6513 s)))))))))))))) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec53842_526_1_6646 b inst) (ec53842_526_1_6513 s)

private theorem ec53842_526_1_7127 :
    ∀ (s : Nat) (p : Nat.Primes) (y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_526_1_6987 s p)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_526_1_6987 s p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 3) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec53842_526_1_6987 s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 3) y) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_202 (nat_lit 3) (ec53842_526_1_6987 s p)

private theorem ec53842_526_1_7141 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ec53842_526_1_1505 (ec53842_526_1_140 s) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ @id (ec53842_526_1_1505 (ec53842_526_1_140 s)) (@ec53842_526_1_262 ec53842_526_1_1771 ec53842_526_1_2160 s (ec53842_526_1_6487 s genericMarker).2)

private theorem ec53842_526_1_7150 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (ec53842_526_1_6719 s p) (ec53842_526_1_6725 s))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec53842_526_1_6719 s p)) (@Nat.cast Real Real.instNatCast (ec53842_526_1_6725 s))) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul (ec53842_526_1_6719 s p) (ec53842_526_1_6725 s)

private theorem ec53842_526_1_7160 :
    ∀ (p : Nat.Primes), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6444 p) :=
  fun (p : Nat.Primes) ↦ ec53842_526_1_1679 (ec53842_526_1_6444 p) ec53842_526_1_6338 (ec53842_526_1_6872 p)

private theorem ec53842_526_1_7171 :
    ∀ (p : Nat.Primes), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_1576) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6444 p)) :=
  fun (p : Nat.Primes) ↦ ec53842_526_1_1678 (ec53842_526_1_6444 p) (ec53842_526_1_6872 p) ec53842_526_1_6338

private theorem ec53842_526_1_7176 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6536 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6536 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (s : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec53842_526_1_6536 s)).2.1 (ec53842_526_1_6435 s ec53842_526_1_298 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 6000))).1

private theorem ec53842_526_1_7214 :
    ∀ (s : Nat) (p : Nat.Primes), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec53842_526_1_7153 s p)) :=
  fun (s : Nat) (p : Nat.Primes) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec53842_526_1_7153 s p)).1

private theorem ec53842_526_1_7218 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 552812744) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 552812744) ec53842_526_1_465 (ec53842_526_1_7104 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 552812744) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 552812744) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 552812744) ec53842_526_1_465 (ec53842_526_1_7104 s)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_465 d) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 552812744) ec53842_526_1_465 (ec53842_526_1_7104 s)

private theorem ec53842_526_1_7222 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6607 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6526 s)) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec53842_526_1_6607 s) (ec53842_526_1_6526 s) (ec53842_526_1_6506 s)

private theorem ec53842_526_1_7225 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5528191440) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5528191440) ec53842_526_1_663 (ec53842_526_1_7101 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5528191440) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5528191440) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5528191440) ec53842_526_1_663 (ec53842_526_1_7101 s) d t :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 5528191440) ec53842_526_1_663 (ec53842_526_1_7101 s)

private theorem ec53842_526_1_7229 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 552812744) ec53842_526_1_465 (ec53842_526_1_7104 s) ec53842_526_1_465 (ec53842_526_1_7104 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 552812744) ec53842_526_1_465 (ec53842_526_1_7104 s)

private theorem ec53842_526_1_7231 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5528191440) ec53842_526_1_663 (ec53842_526_1_7101 s) ec53842_526_1_663 (ec53842_526_1_7101 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 5528191440) ec53842_526_1_663 (ec53842_526_1_7101 s)

private theorem ec53842_526_1_7238 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 552812744) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 552812744) ec53842_526_1_465 (ec53842_526_1_7104 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 552812744) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 552812744) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 552812744) ec53842_526_1_465 (ec53842_526_1_7104 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_465 d) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 552812744) ec53842_526_1_465 (ec53842_526_1_7104 s)

private theorem ec53842_526_1_7242 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5528191440) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5528191440) ec53842_526_1_663 (ec53842_526_1_7101 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5528191440) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5528191440) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5528191440) ec53842_526_1_663 (ec53842_526_1_7101 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_663 d) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 5528191440) ec53842_526_1_663 (ec53842_526_1_7101 s)

private theorem ec53842_526_1_7243 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 552812744) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 552812744) ec53842_526_1_465 (ec53842_526_1_7104 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 552812744) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 552812744) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 552812744) ec53842_526_1_465 (ec53842_526_1_7104 s) d t :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 552812744) ec53842_526_1_465 (ec53842_526_1_7104 s)

private theorem ec53842_526_1_7262 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5528191440) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5528191440) ec53842_526_1_663 (ec53842_526_1_7101 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5528191440) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5528191440) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5528191440) ec53842_526_1_663 (ec53842_526_1_7101 s)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_663 d) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 5528191440) ec53842_526_1_663 (ec53842_526_1_7101 s)

private theorem ec53842_526_1_7268 :
    ∀ (s : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7261 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7261 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53842_526_1_7261 s)

private theorem ec53842_526_1_7274 :
    ∀ (s : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7239 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7239 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53842_526_1_7239 s)

private theorem ec53842_526_1_7276 :
    ∀ (s k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7239 s) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7239 s) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7239 s) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53842_526_1_7239 s)

private theorem ec53842_526_1_7283 :
    ∀ (s : Nat) (p : Nat.Primes), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6747 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6761 s p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6747 s) (ec53842_526_1_6761 s p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6747 s) → @LT.lt Real Real.instLT (ec53842_526_1_6761 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6747 s) (ec53842_526_1_6761 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_526_1_6747 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6761 s p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6747 s) (ec53842_526_1_6761 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_526_1_6747 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec53842_526_1_6761 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6747 s) (ec53842_526_1_6761 s p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6747 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6761 s p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6747 s) (ec53842_526_1_6761 s p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6747 s) → @LE.le Real Real.instLE (ec53842_526_1_6761 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6747 s) (ec53842_526_1_6761 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_526_1_6747 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6761 s p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6747 s) (ec53842_526_1_6761 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_526_1_6747 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec53842_526_1_6761 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6747 s) (ec53842_526_1_6761 s p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6747 s) → @LE.le Real Real.instLE (ec53842_526_1_6747 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6747 s) (ec53842_526_1_6761 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6761 s p) → @LE.le Real Real.instLE (ec53842_526_1_6761 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6747 s) (ec53842_526_1_6761 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6747 s) (ec53842_526_1_6761 s p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6747 s) (ec53842_526_1_6761 s p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6747 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6761 s p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6747 s) (ec53842_526_1_6761 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6747 s) (ec53842_526_1_6761 s p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6747 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6761 s p)))))))))))))) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec53842_526_1_6747 s) (ec53842_526_1_6761 s p)

private theorem ec53842_526_1_7285 :
    ∀ (s k : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7239 s) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7239 s) (Nat.mul (Nat.succ n) k) s_1 :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53842_526_1_7239 s)

private theorem ec53842_526_1_7286 :
    ∀ (s : Nat) (p : Nat.Primes), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec53842_526_1_7187 s p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_7187 s p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_7187 s p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec53842_526_1_7187 s p))) (And (@LT.lt Real Real.instLT (ec53842_526_1_7187 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec53842_526_1_7187 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_7187 s p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec53842_526_1_7187 s p))) (@LE.le Real Real.instLE (ec53842_526_1_7187 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec53842_526_1_7187 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.false (ec53842_526_1_7187 s p)

private theorem ec53842_526_1_7288 :
    ∀ (s : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7261 s) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7261 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53842_526_1_7261 s)

private theorem ec53842_526_1_7293 :
    ∀ (s : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7261 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7261 s) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7261 s) (Nat.add k l) Bool.true :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53842_526_1_7261 s)

private theorem ec53842_526_1_7295 :
    ∀ (s : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7239 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7239 s) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7239 s) (Nat.add k l) Bool.true :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53842_526_1_7239 s)

private theorem ec53842_526_1_7319 :
    ∀ (s : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7239 s) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7239 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53842_526_1_7239 s)

private theorem ec53842_526_1_7324 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec53842_526_1_7187 s p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_7187 s p))) :=
  fun (s : Nat) (p : Nat.Primes) ↦ (ec53842_526_1_7286 s p).1

private theorem ec53842_526_1_7328 :
    ∀ (s : Nat) (p : Nat.Primes), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6554 p) (ec53842_526_1_6516 s)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6554 p) (ec53842_526_1_6516 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6554 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6516 s))) :=
  fun (s : Nat) (p : Nat.Primes) ↦ (ec53842_526_1_7076 s p).2.2.2.2.2.2.2.2.2.2.1

private theorem ec53842_526_1_7332 :
    ∀ (s : Nat) (p : Nat.Primes), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6747 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6761 s p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6747 s) (ec53842_526_1_6761 s p)) :=
  fun (s : Nat) (p : Nat.Primes) ↦ (ec53842_526_1_7283 s p).1

private theorem ec53842_526_1_7334 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_1318 (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_140 s)) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_1493 (nat_lit 2) (ec53842_526_1_140 s) (ec53842_526_1_7141 s genericMarker)

private theorem ec53842_526_1_7369 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_464 (ec53842_526_1_7337 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_464 (ec53842_526_1_7337 s) d t :=
  fun (s : Nat) ↦ ec53842_526_1_755 (ec53842_526_1_7337 s)

private theorem ec53842_526_1_7373 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_464 (ec53842_526_1_7337 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_464 (ec53842_526_1_7337 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_464 d) :=
  fun (s : Nat) ↦ ec53842_526_1_754 (ec53842_526_1_7337 s)

private theorem ec53842_526_1_7376 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_464 (ec53842_526_1_7337 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_464 (ec53842_526_1_7337 s)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_464 d) :=
  fun (s : Nat) ↦ ec53842_526_1_685 (ec53842_526_1_7337 s)

private theorem ec53842_526_1_7384 :
    ∀ (s : Nat), (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_526_1_6726 s) ec53842_526_1_543 → @LE.le Real Real.instLE (ec53842_526_1_6814 s) ec53842_526_1_2433) → @LT.lt Real Real.instLT ec53842_526_1_2433 (ec53842_526_1_6814 s) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_526_1_6726 s) ec53842_526_1_543 → False :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_526_1_6726 s) ec53842_526_1_543) (ec53842_526_1_6814 s) ec53842_526_1_2433

private theorem ec53842_526_1_7387 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_464 (ec53842_526_1_7337 s) ec53842_526_1_464 (ec53842_526_1_7337 s) :=
  fun (s : Nat) ↦ ec53842_526_1_631 (ec53842_526_1_7337 s)

private theorem ec53842_526_1_7414 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7367 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53842_526_1_7367 s)

private theorem ec53842_526_1_7424 :
    ∀ (s : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7367 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7367 s) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7367 s) (Nat.add k l) Bool.false :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53842_526_1_7367 s)

private theorem ec53842_526_1_7427 :
    ∀ (s k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7367 s) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7367 s) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7367 s) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53842_526_1_7367 s)

private theorem ec53842_526_1_7433 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7367 s) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec53842_526_1_7367 s)

private theorem ec53842_526_1_7452 :
    ∀ (p : Nat.Primes), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6554 p) :=
  fun (p : Nat.Primes) ↦ ec53842_526_1_1763 (ec53842_526_1_6554 p) ec53842_526_1_6342 (ec53842_526_1_7171 p)

private theorem ec53842_526_1_7478 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_140 s) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_1471 (ec53842_526_1_140 s) ec53842_526_1_6334 (ec53842_526_1_1416 (nat_lit 3) (ec53842_526_1_140 s) (ec53842_526_1_7141 s genericMarker))

private theorem ec53842_526_1_7486 :
    ∀ (b : Type) (inst : Fintype b) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 804) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 804) ec53842_526_1_269 (ec53842_526_1_7381 b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 804) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 804) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 804) ec53842_526_1_269 (ec53842_526_1_7381 b inst)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_269 d) :=
  fun (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 804) ec53842_526_1_269 (ec53842_526_1_7381 b inst)

private theorem ec53842_526_1_7487 :
    ∀ (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 804) ec53842_526_1_269 (ec53842_526_1_7381 b inst) ec53842_526_1_269 (ec53842_526_1_7381 b inst) :=
  fun (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 804) ec53842_526_1_269 (ec53842_526_1_7381 b inst)

private theorem ec53842_526_1_7497 :
    ∀ (b : Type) (inst : Fintype b) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 804) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 804) ec53842_526_1_269 (ec53842_526_1_7381 b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 804) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 804) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 804) ec53842_526_1_269 (ec53842_526_1_7381 b inst)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_269 d) :=
  fun (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 804) ec53842_526_1_269 (ec53842_526_1_7381 b inst)

private theorem ec53842_526_1_7500 :
    ∀ (s : Nat) (p : Nat.Primes), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6747 s) (ec53842_526_1_6761 s p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6747 s) (ec53842_526_1_6761 s p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6747 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6761 s p))) :=
  fun (s : Nat) (p : Nat.Primes) ↦ (ec53842_526_1_7283 s p).2.2.2.2.2.2.2.2.2.2.1

private theorem ec53842_526_1_7501 :
    ∀ (p : Nat.Primes), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_1638) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6554 p)) :=
  fun (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec53842_526_1_1638 (ec53842_526_1_6554 p) (ec53842_526_1_7171 p) ec53842_526_1_6342

private theorem ec53842_526_1_7504 :
    ∀ (s : Nat) (p : Nat.Primes), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6998 s p) → @LE.le Real Real.instLE (ec53842_526_1_6998 s p) (ec53842_526_1_6987 s p) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6987 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6998 s p) (ec53842_526_1_6987 s p)

private theorem ec53842_526_1_7509 :
    ∀ (s : Nat) (p : Nat.Primes), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_6444 p) (ec53842_526_1_6449 s)) :=
  fun (s : Nat) (p : Nat.Primes) ↦ (ec53842_526_1_6903 s p).1 (ec53842_526_1_7160 p)

private theorem ec53842_526_1_7526 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_1318 (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6523 s)) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_1493 (nat_lit 1) (ec53842_526_1_6523 s) (ec53842_526_1_7334 s genericMarker)

private theorem ec53842_526_1_7554 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6678 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6678 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (s : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec53842_526_1_6678 s)).2.1 ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec53842_526_1_6473 s) ec53842_526_1_780).2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec53842_526_1_6436 s)).1 ec53842_526_1_6344)

private theorem ec53842_526_1_7571 :
    ∀ (b : Type) (inst : Fintype b), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec53842_526_1_6646 b inst)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 200) (ec53842_526_1_6519 b inst))) :=
  fun (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec53842_526_1_6646 b inst) (ec53842_526_1_6519 b inst) Bool.false (nat_lit 200) (nat_lit 0) (ec53842_526_1_7075 b inst)

private theorem ec53842_526_1_7604 :
    ∀ (b : Type) (inst : Fintype b), Nonempty b → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6519 b inst) :=
  fun (b : Type) (inst : Fintype b) (inst_1 : Nonempty b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_558 (ec53842_526_1_6519 b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec53842_526_1_558 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.zeroLinear ec53842_526_1_558 ec53842_526_1_335 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec53842_526_1_303))) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLt ec53842_526_1_303 (ec53842_526_1_6459 b inst) (ec53842_526_1_6507 b inst inst_1)).1

private theorem ec53842_526_1_7660 :
    ∀ (s : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6607 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6526 s) (ec53842_526_1_6607 s) ((ec53842_526_1_6548 s).1 ec53842_526_1_6338) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec53842_526_1_6607 s) (ec53842_526_1_6526 s) (ec53842_526_1_6506 s))

private theorem ec53842_526_1_7668 :
    ∀ (s : Nat) (p : Nat.Primes), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6516 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6554 p) (ec53842_526_1_6516 s)) :=
  fun (s : Nat) (p : Nat.Primes) ↦ (ec53842_526_1_7076 s p).1 (ec53842_526_1_7452 p)

private theorem ec53842_526_1_7677 :
    ∀ (s : Nat) (p : Nat.Primes), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec53842_526_1_7187 s p)) :=
  fun (s : Nat) (p : Nat.Primes) ↦ (ec53842_526_1_7286 s p).2.2.2.1 (ec53842_526_1_7214 s p)

private theorem ec53842_526_1_7680 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), And (@LE.le Real Real.instLE (ec53842_526_1_7159 s b inst) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_7259 s p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_7159 s b inst) (ec53842_526_1_7259 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_526_1_7159 s b inst) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec53842_526_1_7259 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_7159 s b inst) (ec53842_526_1_7259 s p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_7159 s b inst) → @LE.le Real Real.instLE (ec53842_526_1_7159 s b inst) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_7159 s b inst) (ec53842_526_1_7259 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_7259 s p) → @LE.le Real Real.instLE (ec53842_526_1_7259 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_7159 s b inst) (ec53842_526_1_7259 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_7159 s b inst) (ec53842_526_1_7259 s p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_7159 s b inst) (ec53842_526_1_7259 s p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_7159 s b inst)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_7259 s p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_7159 s b inst) (ec53842_526_1_7259 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_7159 s b inst) (ec53842_526_1_7259 s p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_7159 s b inst)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_7259 s p)))))))) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec53842_526_1_7159 s b inst) (ec53842_526_1_7259 s p)).2.2.2.2.2.2

private theorem ec53842_526_1_7699 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real) (b : Type) (inst : Fintype b), @Eq Real (ec53842_526_1_140 (ec53842_526_1_6776 s p B b inst)) (ec53842_526_1_140 (ec53842_526_1_6933 s b inst)) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) (b : Type) (inst : Fintype b) ↦ @ec53842_526_1_80 (ec53842_526_1_6776 s p B b inst) (ec53842_526_1_6933 s b inst) ec53842_526_1_140 (@ec53842_526_1_71 (ec53842_526_1_6557 s p B) (ec53842_526_1_6514 s) (ec53842_526_1_6601 b inst) (OAI.NumberTheory.Transcendence.MixedTate.Kalman.alphabet_def s))

private theorem ec53842_526_1_7785 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5528191440) ec53842_526_1_663 (ec53842_526_1_7101 s) ec53842_526_1_378 ec53842_526_1_3525 :=
  fun (s : Nat) ↦ ec53842_526_1_7225 s ec53842_526_1_378 (ec53842_526_1_6814 s) ec53842_526_1_3525 (ec53842_526_1_7231 s)

private theorem ec53842_526_1_7788 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 552812744) ec53842_526_1_465 (ec53842_526_1_7104 s) ec53842_526_1_311 ec53842_526_1_2287 :=
  fun (s : Nat) ↦ ec53842_526_1_7243 s ec53842_526_1_311 (ec53842_526_1_6814 s) ec53842_526_1_2287 (ec53842_526_1_7229 s)

private theorem ec53842_526_1_7804 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6523 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6523 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_6785 s (ec53842_526_1_6651 s (ec53842_526_1_1471 (ec53842_526_1_6523 s) ec53842_526_1_6334 (ec53842_526_1_1416 (nat_lit 2) (ec53842_526_1_6523 s) (ec53842_526_1_7334 s genericMarker))))

private theorem ec53842_526_1_7851 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_7187 s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_7219 s p)) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec53842_526_1_7187 s p) (ec53842_526_1_7219 s p) (ec53842_526_1_7150 s p)

private theorem ec53842_526_1_7854 :
    ∀ (s : Nat), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_526_1_6607 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_526_1_6747 s))) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec53842_526_1_6607 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec53842_526_1_6747 s)) :=
  fun (s : Nat) ↦ ec53842_526_1_355 (ec53842_526_1_6607 s) (ec53842_526_1_6747 s) (ec53842_526_1_7660 s)

private theorem ec53842_526_1_7921 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Nat (ec53842_526_1_422 (ec53842_526_1_6440 s p) (OAI.NumberTheory.Transcendence.MixedTate.Kalman.extra s)) (ec53842_526_1_6759 s p (ec53842_526_1_6725 s)) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @congr Nat Nat (ec53842_526_1_422 (ec53842_526_1_6440 s p)) (ec53842_526_1_6759 s p) (OAI.NumberTheory.Transcendence.MixedTate.Kalman.extra s) (ec53842_526_1_6725 s) (@congrArg Nat (Nat → Nat) (ec53842_526_1_6440 s p) (ec53842_526_1_6719 s p) ec53842_526_1_422 (ec53842_526_1_7040 s p)) (OAI.NumberTheory.Transcendence.MixedTate.Kalman.extra_def s)

private theorem ec53842_526_1_7946 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_464 (ec53842_526_1_7337 s) ec53842_526_1_186 (ec53842_526_1_6921 s) :=
  fun (s : Nat) ↦ ec53842_526_1_7369 s ec53842_526_1_186 (ec53842_526_1_6747 s) (ec53842_526_1_6921 s) (ec53842_526_1_7387 s)

private theorem ec53842_526_1_7948 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_464 (ec53842_526_1_7337 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53842_526_1_6747 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_464 ec53842_526_1_186) :=
  fun (s : Nat) ↦ ec53842_526_1_7373 s ec53842_526_1_186 (ec53842_526_1_6747 s) (ec53842_526_1_6921 s) (ec53842_526_1_7387 s)

private theorem ec53842_526_1_7986 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5528191440) ec53842_526_1_663 (ec53842_526_1_7101 s) ec53842_526_1_267 ec53842_526_1_1865 :=
  fun (s : Nat) ↦ ec53842_526_1_7225 s ec53842_526_1_267 ec53842_526_1_1638 ec53842_526_1_1865 (ec53842_526_1_7785 s)

private theorem ec53842_526_1_7995 :
    ∀ (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 804) ec53842_526_1_269 (ec53842_526_1_7381 b inst) ec53842_526_1_146 (ec53842_526_1_6955 b inst) :=
  fun (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 804) ec53842_526_1_269 (ec53842_526_1_7381 b inst) ec53842_526_1_146 (ec53842_526_1_6646 b inst) (ec53842_526_1_6955 b inst) (ec53842_526_1_7487 b inst)

private theorem ec53842_526_1_8001 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 552812744) ec53842_526_1_465 (ec53842_526_1_7104 s) ec53842_526_1_18 ec53842_526_1_983 :=
  fun (s : Nat) ↦ ec53842_526_1_7243 s ec53842_526_1_18 ec53842_526_1_1318 ec53842_526_1_983 (ec53842_526_1_7788 s)

private theorem ec53842_526_1_8038 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6554 p) (ec53842_526_1_6516 s)) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) ↦ ec53842_526_1_7668 s p (ec53842_526_1_6926 s (ec53842_526_1_7478 s genericMarker))

private theorem ec53842_526_1_8103 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (ec53842_526_1_140 (ec53842_526_1_6425 s p)) (ec53842_526_1_140 (ec53842_526_1_7153 s p)) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @ec53842_526_1_80 (ec53842_526_1_6425 s p) (ec53842_526_1_7153 s p) ec53842_526_1_140 (ec53842_526_1_7921 s p)

private theorem ec53842_526_1_8171 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LT.lt Real Real.instLT ec53842_526_1_1786 ec53842_526_1_505 → @LT.lt Real Real.instLT (ec53842_526_1_6643 s) (ec53842_526_1_6503 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Project.posLt (ec53842_526_1_140 s) ec53842_526_1_1786 ec53842_526_1_505 (ec53842_526_1_6643 s) (ec53842_526_1_6503 s) (ec53842_526_1_6460 s (nat_lit 10) ec53842_526_1_1638 (ec53842_526_1_6483 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec53842_526_1_6483 s))) (ec53842_526_1_6460 s (nat_lit 7) ec53842_526_1_335 (ec53842_526_1_140 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec53842_526_1_6515 s) (ec53842_526_1_140 s) (ec53842_526_1_6515 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec53842_526_1_140 s) ec53842_526_1_335 (ec53842_526_1_6515 s) ec53842_526_1_335 (ec53842_526_1_6515 s) (ec53842_526_1_6430 s) ec53842_526_1_475 (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec53842_526_1_6515 s))) (ec53842_526_1_6430 s)))

private theorem ec53842_526_1_8195 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5528191440) ec53842_526_1_663 (ec53842_526_1_7101 s) ec53842_526_1_35 ec53842_526_1_852 :=
  fun (s : Nat) ↦ ec53842_526_1_7225 s ec53842_526_1_35 ec53842_526_1_513 ec53842_526_1_852 (ec53842_526_1_7986 s)

private theorem ec53842_526_1_8219 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6554 p) (ec53842_526_1_6516 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6554 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6516 s))) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) ↦ ec53842_526_1_7328 s p (ec53842_526_1_8038 s genericMarker p)

private theorem ec53842_526_1_8236 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_464 (ec53842_526_1_7337 s)) ec53842_526_1_563 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_464 ec53842_526_1_94) :=
  fun (s : Nat) ↦ ec53842_526_1_7376 s ec53842_526_1_94 ec53842_526_1_563 (ec53842_526_1_6864 s) (ec53842_526_1_7946 s)

private theorem ec53842_526_1_8238 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_464 (ec53842_526_1_7337 s) ec53842_526_1_94 (ec53842_526_1_6864 s) :=
  fun (s : Nat) ↦ ec53842_526_1_7369 s ec53842_526_1_94 ec53842_526_1_563 (ec53842_526_1_6864 s) (ec53842_526_1_7946 s)

private theorem ec53842_526_1_8257 :
    ∀ (s : Nat) (p : Nat.Primes) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2417730746647296886625948830100) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2417730746647296886625948830100) ec53842_526_1_1726 (ec53842_526_1_8248 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2417730746647296886625948830100) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2417730746647296886625948830100) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2417730746647296886625948830100) ec53842_526_1_1726 (ec53842_526_1_8248 s p) d t :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 2417730746647296886625948830100) ec53842_526_1_1726 (ec53842_526_1_8248 s p)

private theorem ec53842_526_1_8259 :
    ∀ (s : Nat) (p : Nat.Primes) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2417730746647296886625948830100) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2417730746647296886625948830100) ec53842_526_1_1726 (ec53842_526_1_8248 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2417730746647296886625948830100) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2417730746647296886625948830100) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2417730746647296886625948830100) ec53842_526_1_1726 (ec53842_526_1_8248 s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_1726 d) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 2417730746647296886625948830100) ec53842_526_1_1726 (ec53842_526_1_8248 s p)

private theorem ec53842_526_1_8261 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2417730746647296886625948830100) ec53842_526_1_1726 (ec53842_526_1_8248 s p) ec53842_526_1_1726 (ec53842_526_1_8248 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 2417730746647296886625948830100) ec53842_526_1_1726 (ec53842_526_1_8248 s p)

private theorem ec53842_526_1_8265 :
    ∀ (s : Nat) (p : Nat.Primes) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2417730746647296886625948830100) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2417730746647296886625948830100) ec53842_526_1_1726 (ec53842_526_1_8248 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2417730746647296886625948830100) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2417730746647296886625948830100) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2417730746647296886625948830100) ec53842_526_1_1726 (ec53842_526_1_8248 s p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_1726 d) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 2417730746647296886625948830100) ec53842_526_1_1726 (ec53842_526_1_8248 s p)

private theorem ec53842_526_1_8273 :
    ∀ (s : Nat) (p : Nat.Primes) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8260 s p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8260 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53842_526_1_8260 s p)

private theorem ec53842_526_1_8274 :
    ∀ (s : Nat) (p : Nat.Primes) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8260 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8260 s p) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8260 s p) (Nat.add k l) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec53842_526_1_8260 s p)

private theorem ec53842_526_1_8275 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8260 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53842_526_1_8260 s p)

private theorem ec53842_526_1_8278 :
    ∀ (s : Nat) (p : Nat.Primes) (k : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8260 s p) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8260 s p) (Nat.mul (Nat.succ n) k) s_1 :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53842_526_1_8260 s p)

private theorem ec53842_526_1_8279 :
    ∀ (s : Nat) (p : Nat.Primes) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8260 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8260 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53842_526_1_8260 s p)

private theorem ec53842_526_1_8283 :
    ∀ (s : Nat) (p : Nat.Primes) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8260 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8260 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8260 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec53842_526_1_8260 s p)

private theorem ec53842_526_1_8285 :
    ∀ (s : Nat) (p : Nat.Primes) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8260 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8260 s p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8260 s p) (Nat.add k l) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53842_526_1_8260 s p)

private theorem ec53842_526_1_8286 :
    ∀ (s : Nat) (p : Nat.Primes) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8260 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8260 s p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8260 s p) (Nat.add k l) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53842_526_1_8260 s p)

private theorem ec53842_526_1_8289 :
    ∀ (s : Nat) (p : Nat.Primes) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8260 s p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8260 s p) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8260 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec53842_526_1_8260 s p)

private theorem ec53842_526_1_8291 :
    ∀ (s : Nat) (p : Nat.Primes) (k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8260 s p) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8260 s p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8260 s p) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53842_526_1_8260 s p)

private theorem ec53842_526_1_8318 :
    ∀ (s : Nat) (p : Nat.Primes) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8260 s p) ec53842_526_1_335 ec53842_526_1_1983 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8260 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53842_526_1_335) (Nat.mul n ec53842_526_1_1983) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8273 s p ec53842_526_1_335 ec53842_526_1_1983

private theorem ec53842_526_1_8319 :
    ∀ (s : Nat) (p : Nat.Primes) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8260 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53842_526_1_1638) ec53842_526_1_2317 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8260 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53842_526_1_1638)) (Nat.mul n ec53842_526_1_2317) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8279 s p ec53842_526_1_1638 ec53842_526_1_2317

private theorem ec53842_526_1_8327 :
    ∀ (s : Nat) (p : Nat.Primes) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3868562622766813359269486407200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3868562622766813359269486407200) ec53842_526_1_1799 (ec53842_526_1_8303 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3868562622766813359269486407200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3868562622766813359269486407200) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3868562622766813359269486407200) ec53842_526_1_1799 (ec53842_526_1_8303 s p) d t :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 3868562622766813359269486407200) ec53842_526_1_1799 (ec53842_526_1_8303 s p)

private theorem ec53842_526_1_8328 :
    ∀ (s : Nat) (p : Nat.Primes) (y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8260 s p) (ec53842_526_1_6523 s) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8260 s p) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8260 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6523 s) y) (Nat.add k l) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8289 s p (ec53842_526_1_6523 s)

private theorem ec53842_526_1_8331 :
    ∀ (s : Nat) (p : Nat.Primes) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3868562622766813359269486407200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3868562622766813359269486407200) ec53842_526_1_1799 (ec53842_526_1_8303 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3868562622766813359269486407200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3868562622766813359269486407200) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3868562622766813359269486407200) ec53842_526_1_1799 (ec53842_526_1_8303 s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_1799 d) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 3868562622766813359269486407200) ec53842_526_1_1799 (ec53842_526_1_8303 s p)

private theorem ec53842_526_1_8333 :
    ∀ (s : Nat) (p : Nat.Primes) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3868562622766813359269486407200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3868562622766813359269486407200) ec53842_526_1_1799 (ec53842_526_1_8303 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3868562622766813359269486407200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3868562622766813359269486407200) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3868562622766813359269486407200) ec53842_526_1_1799 (ec53842_526_1_8303 s p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_1799 d) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 3868562622766813359269486407200) ec53842_526_1_1799 (ec53842_526_1_8303 s p)

private theorem ec53842_526_1_8336 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3868562622766813359269486407200) ec53842_526_1_1799 (ec53842_526_1_8303 s p) ec53842_526_1_1799 (ec53842_526_1_8303 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 3868562622766813359269486407200) ec53842_526_1_1799 (ec53842_526_1_8303 s p)

private theorem ec53842_526_1_8339 :
    ∀ (s : Nat) (p : Nat.Primes) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8334 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8334 s p) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8334 s p) (Nat.add k l) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec53842_526_1_8334 s p)

private theorem ec53842_526_1_8344 :
    ∀ (s : Nat) (p : Nat.Primes) (k : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8334 s p) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8334 s p) (Nat.mul (Nat.succ n) k) s_1 :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53842_526_1_8334 s p)

private theorem ec53842_526_1_8350 :
    ∀ (s : Nat) (p : Nat.Primes) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8334 s p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8334 s p) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8334 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec53842_526_1_8334 s p)

private theorem ec53842_526_1_8353 :
    ∀ (s : Nat) (p : Nat.Primes) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8334 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8334 s p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8334 s p) (Nat.add k l) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53842_526_1_8334 s p)

private theorem ec53842_526_1_8356 :
    ∀ (s : Nat) (p : Nat.Primes) (k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8334 s p) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8334 s p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8334 s p) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53842_526_1_8334 s p)

private theorem ec53842_526_1_8357 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8334 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53842_526_1_8334 s p)

private theorem ec53842_526_1_8358 :
    ∀ (s : Nat) (p : Nat.Primes) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8334 s p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8334 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53842_526_1_8334 s p)

private theorem ec53842_526_1_8359 :
    ∀ (s : Nat) (p : Nat.Primes) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8334 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8334 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53842_526_1_8334 s p)

private theorem ec53842_526_1_8377 :
    ∀ (s : Nat) (p : Nat.Primes) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8334 s p) ec53842_526_1_1638 ec53842_526_1_2397 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8334 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53842_526_1_1638) (Nat.mul n ec53842_526_1_2397) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8358 s p ec53842_526_1_1638 ec53842_526_1_2397

private theorem ec53842_526_1_8382 :
    ∀ (s : Nat) (p : Nat.Primes) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8334 s p) ec53842_526_1_335 ec53842_526_1_1875 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8334 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53842_526_1_335) (Nat.mul n ec53842_526_1_1875) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8358 s p ec53842_526_1_335 ec53842_526_1_1875

private theorem ec53842_526_1_8409 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5528191440) ec53842_526_1_663 (ec53842_526_1_7101 s)) ec53842_526_1_335 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_663 (nat_lit 1)) :=
  fun (s : Nat) ↦ ec53842_526_1_7262 s (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5528191440)) (ec53842_526_1_8195 s)

private theorem ec53842_526_1_8553 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_464 (ec53842_526_1_7337 s)) (ec53842_526_1_6607 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_464 (nat_lit 1)) :=
  fun (s : Nat) ↦ ec53842_526_1_7376 s (nat_lit 1) (ec53842_526_1_6607 s) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec53842_526_1_8238 s)

private theorem ec53842_526_1_8567 :
    ∀ (s : Nat) (p : Nat.Primes) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086856004400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516699086856004400) ec53842_526_1_1871 (ec53842_526_1_8560 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086856004400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699086856004400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278458516699086856004400) ec53842_526_1_1871 (ec53842_526_1_8560 s p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_1871 d) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4835703278458516699086856004400) ec53842_526_1_1871 (ec53842_526_1_8560 s p)

private theorem ec53842_526_1_8568 :
    ∀ (s : Nat) (p : Nat.Primes) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086856004400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516699086856004400) ec53842_526_1_1871 (ec53842_526_1_8560 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086856004400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699086856004400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278458516699086856004400) ec53842_526_1_1871 (ec53842_526_1_8560 s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_1871 d) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4835703278458516699086856004400) ec53842_526_1_1871 (ec53842_526_1_8560 s p)

private theorem ec53842_526_1_8569 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516699086856004400) ec53842_526_1_1871 (ec53842_526_1_8560 s p) ec53842_526_1_1871 (ec53842_526_1_8560 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4835703278458516699086856004400) ec53842_526_1_1871 (ec53842_526_1_8560 s p)

private theorem ec53842_526_1_8571 :
    ∀ (s : Nat) (p : Nat.Primes) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086856004400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516699086856004400) ec53842_526_1_1871 (ec53842_526_1_8560 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086856004400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699086856004400) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516699086856004400) ec53842_526_1_1871 (ec53842_526_1_8560 s p) d t :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4835703278458516699086856004400) ec53842_526_1_1871 (ec53842_526_1_8560 s p)

private theorem ec53842_526_1_8573 :
    ∀ (s : Nat) (p : Nat.Primes) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8570 s p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8570 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53842_526_1_8570 s p)

private theorem ec53842_526_1_8574 :
    ∀ (s : Nat) (p : Nat.Primes) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8570 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8570 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53842_526_1_8570 s p)

private theorem ec53842_526_1_8576 :
    ∀ (s : Nat) (p : Nat.Primes) (k : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8570 s p) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8570 s p) (Nat.mul (Nat.succ n) k) s_1 :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53842_526_1_8570 s p)

private theorem ec53842_526_1_8577 :
    ∀ (s : Nat) (p : Nat.Primes) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8570 s p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8570 s p) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8570 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec53842_526_1_8570 s p)

private theorem ec53842_526_1_8578 :
    ∀ (s : Nat) (p : Nat.Primes) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8570 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8570 s p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8570 s p) (Nat.add k l) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53842_526_1_8570 s p)

private theorem ec53842_526_1_8579 :
    ∀ (s : Nat) (p : Nat.Primes) (k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8570 s p) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8570 s p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8570 s p) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53842_526_1_8570 s p)

private theorem ec53842_526_1_8580 :
    ∀ (s : Nat) (p : Nat.Primes) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8570 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8570 s p) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8570 s p) (Nat.add k l) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec53842_526_1_8570 s p)

private theorem ec53842_526_1_8582 :
    ∀ (s : Nat) (p : Nat.Primes) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8570 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8570 s p) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8570 s p) (Nat.add k l) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec53842_526_1_8570 s p)

private theorem ec53842_526_1_8583 :
    ∀ (s : Nat) (p : Nat.Primes) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8570 s p) ec53842_526_1_335 ec53842_526_1_2220 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8570 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53842_526_1_335) (Nat.mul n ec53842_526_1_2220) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8573 s p ec53842_526_1_335 ec53842_526_1_2220

private theorem ec53842_526_1_8657 :
    ∀ (s : Nat), @Eq Real (ec53842_526_1_6678 s) (ec53842_526_1_6597 s) :=
  fun (s : Nat) ↦ ec53842_526_1_1706 (ec53842_526_1_6473 s) (ec53842_526_1_6472 s) (ec53842_526_1_6678 s) (ec53842_526_1_6597 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec53842_526_1_2155 (ec53842_526_1_6473 s)) (ec53842_526_1_6678 s) (ec53842_526_1_6798 s) (ec53842_526_1_1719 (ec53842_526_1_6473 s) ec53842_526_1_2556 (ec53842_526_1_6701 s) (ec53842_526_1_6798 s) ec53842_526_1_1711 (ec53842_526_1_6560 s) (ec53842_526_1_2134 (ec53842_526_1_6701 s) (ec53842_526_1_6701 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec53842_526_1_6701 s)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec53842_526_1_6473 s) ec53842_526_1_1638 (ec53842_526_1_6701 s) ec53842_526_1_2556 (ec53842_526_1_6798 s) (ec53842_526_1_6560 s) ec53842_526_1_1711 (ec53842_526_1_1715 (ec53842_526_1_6701 s) ec53842_526_1_335 (ec53842_526_1_6701 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec53842_526_1_6701 s))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec53842_526_1_6597 s)) (ec53842_526_1_6438 s)

private theorem ec53842_526_1_8658 :
    ∀ (s : Nat), @Eq Real (ec53842_526_1_6721 s) (ec53842_526_1_6574 s) :=
  fun (s : Nat) ↦ ec53842_526_1_1706 (ec53842_526_1_6469 s) (ec53842_526_1_6480 s) (ec53842_526_1_6721 s) (ec53842_526_1_6574 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec53842_526_1_2155 (ec53842_526_1_6469 s)) (ec53842_526_1_6721 s) (ec53842_526_1_6752 s) (ec53842_526_1_1719 (ec53842_526_1_6469 s) ec53842_526_1_2556 (ec53842_526_1_6638 s) (ec53842_526_1_6752 s) ec53842_526_1_1711 (ec53842_526_1_6603 s) (ec53842_526_1_2134 (ec53842_526_1_6638 s) (ec53842_526_1_6638 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec53842_526_1_6638 s)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec53842_526_1_6469 s) ec53842_526_1_1638 (ec53842_526_1_6638 s) ec53842_526_1_2556 (ec53842_526_1_6752 s) (ec53842_526_1_6603 s) ec53842_526_1_1711 (ec53842_526_1_1715 (ec53842_526_1_6638 s) ec53842_526_1_335 (ec53842_526_1_6638 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec53842_526_1_6638 s))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec53842_526_1_6574 s)) (ec53842_526_1_6437 s)

private theorem ec53842_526_1_8679 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6721 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6574 s)) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec53842_526_1_6721 s) (ec53842_526_1_6574 s) (ec53842_526_1_8658 s)

private theorem ec53842_526_1_8680 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6678 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6597 s)) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec53842_526_1_6678 s) (ec53842_526_1_6597 s) (ec53842_526_1_8657 s)

private theorem ec53842_526_1_8909 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (ec53842_526_1_6987 s p) (ec53842_526_1_6998 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec53842_526_1_6554 p) (ec53842_526_1_6528 s) (ec53842_526_1_6516 s) (ec53842_526_1_6987 s p) (ec53842_526_1_6998 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec53842_526_1_6713 p (ec53842_526_1_6528 s)) (ec53842_526_1_6987 s p) (ec53842_526_1_7089 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec53842_526_1_6554 p) (ec53842_526_1_6528 s) (ec53842_526_1_6781 p) (ec53842_526_1_6671 s) (ec53842_526_1_7089 s p) (ec53842_526_1_6652 p) (ec53842_526_1_6587 s) (ec53842_526_1_6612 s (ec53842_526_1_6781 p) ec53842_526_1_335 (ec53842_526_1_6781 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec53842_526_1_6781 p)))) (ec53842_526_1_6559 s (ec53842_526_1_6554 p) (ec53842_526_1_6671 s) (ec53842_526_1_6781 p) (ec53842_526_1_7089 s p) (ec53842_526_1_6587 s) (ec53842_526_1_6652 p) (ec53842_526_1_6640 s (ec53842_526_1_6781 p) (ec53842_526_1_6781 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec53842_526_1_6781 p))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec53842_526_1_6998 s p)) (ec53842_526_1_6454 s)

private theorem ec53842_526_1_8922 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2417730746647296886625948830100) ec53842_526_1_1726 (ec53842_526_1_8248 s p) ec53842_526_1_1630 (ec53842_526_1_8168 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8257 s p ec53842_526_1_1630 (ec53842_526_1_6762 p) (ec53842_526_1_8168 s p) (ec53842_526_1_8261 s p)

private theorem ec53842_526_1_8923 :
    ∀ (s : Nat) (p : Nat.Primes), @LE.le Real Real.instLE (ec53842_526_1_6998 s p) (ec53842_526_1_6987 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec53842_526_1_6987 s p) (ec53842_526_1_6998 s p) (ec53842_526_1_8909 s p)

private theorem ec53842_526_1_8924 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6987 s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6998 s p)) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec53842_526_1_6987 s p) (ec53842_526_1_6998 s p) (ec53842_526_1_8909 s p)

private theorem ec53842_526_1_8937 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3868562622766813359269486407200) ec53842_526_1_1799 (ec53842_526_1_8303 s p) ec53842_526_1_1633 (ec53842_526_1_8206 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8327 s p ec53842_526_1_1633 (ec53842_526_1_6762 p) (ec53842_526_1_8206 s p) (ec53842_526_1_8336 s p)

private theorem ec53842_526_1_9024 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7367 s) (Nat.add ec53842_526_1_1703 ec53842_526_1_1202) Bool.false :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec53842_526_1_7367 s) (ec53842_526_1_6796 s) (ec53842_526_1_6747 s) ec53842_526_1_1703 ec53842_526_1_1202 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec53842_526_1_7367 s) (ec53842_526_1_6607 s) ec53842_526_1_563 ec53842_526_1_726 ec53842_526_1_877 (ec53842_526_1_7373 s (nat_lit 1) (ec53842_526_1_6607 s) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec53842_526_1_8238 s)) (ec53842_526_1_7373 s ec53842_526_1_94 ec53842_526_1_563 (ec53842_526_1_6864 s) (ec53842_526_1_7946 s))) (ec53842_526_1_7376 s ec53842_526_1_186 (ec53842_526_1_6747 s) (ec53842_526_1_6921 s) (ec53842_526_1_7387 s)) (ec53842_526_1_6684 s)

private theorem ec53842_526_1_9036 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (ec53842_526_1_7219 s p) (ec53842_526_1_7247 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec53842_526_1_6747 s) (ec53842_526_1_6764 s p) (ec53842_526_1_6761 s p) (ec53842_526_1_7219 s p) (ec53842_526_1_7247 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec53842_526_1_6825 s (ec53842_526_1_6764 s p)) (ec53842_526_1_7219 s p) (ec53842_526_1_7344 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec53842_526_1_6747 s) (ec53842_526_1_6764 s p) (ec53842_526_1_6914 s) (ec53842_526_1_6936 s p) (ec53842_526_1_7344 s p) (ec53842_526_1_6858 s) (ec53842_526_1_6846 s p) (ec53842_526_1_6818 s p (ec53842_526_1_6914 s) ec53842_526_1_335 (ec53842_526_1_6914 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec53842_526_1_6914 s)))) (ec53842_526_1_6839 s p (ec53842_526_1_6747 s) (ec53842_526_1_6936 s p) (ec53842_526_1_6914 s) (ec53842_526_1_7344 s p) (ec53842_526_1_6846 s p) (ec53842_526_1_6858 s) (ec53842_526_1_6954 s p (ec53842_526_1_6914 s) (ec53842_526_1_6914 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec53842_526_1_6914 s))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec53842_526_1_7247 s p)) (ec53842_526_1_6645 s p)

private theorem ec53842_526_1_9037 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516699086856004400) ec53842_526_1_1871 (ec53842_526_1_8560 s p) ec53842_526_1_1777 (ec53842_526_1_8476 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8571 s p ec53842_526_1_1777 (ec53842_526_1_6762 p) (ec53842_526_1_8476 s p) (ec53842_526_1_8569 s p)

private theorem ec53842_526_1_9038 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6987 s p) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) ↦ ec53842_526_1_7504 s p (ec53842_526_1_8038 s genericMarker p) (ec53842_526_1_8923 s p)

private theorem ec53842_526_1_9053 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_7219 s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_7247 s p)) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec53842_526_1_7219 s p) (ec53842_526_1_7247 s p) (ec53842_526_1_9036 s p)

private theorem ec53842_526_1_9072 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2417730746647296886625948830100) ec53842_526_1_1726 (ec53842_526_1_8248 s p) ec53842_526_1_1563 (ec53842_526_1_7982 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8257 s p ec53842_526_1_1563 (ec53842_526_1_7103 s p) (ec53842_526_1_7982 s p) (ec53842_526_1_8922 s p)

private theorem ec53842_526_1_9082 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4401568460319631897754735851913885018459400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4401568460319631897754735851913885018459400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4401568460319631897754735851913885018459400) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst) d t :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst)

private theorem ec53842_526_1_9083 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst)

private theorem ec53842_526_1_9085 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4401568460319631897754735851913885018459400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4401568460319631897754735851913885018459400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4401568460319631897754735851913885018459400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_4466 d) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst)

private theorem ec53842_526_1_9086 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4401568460319631897754735851913885018459400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4401568460319631897754735851913885018459400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4401568460319631897754735851913885018459400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_4466 d) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst)

private theorem ec53842_526_1_9087 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_9084 s p b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_9084 s p b inst) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add k l) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec53842_526_1_9084 s p b inst)

private theorem ec53842_526_1_9088 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_9084 s p b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_9084 s p b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_9084 s p b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec53842_526_1_9084 s p b inst)

private theorem ec53842_526_1_9089 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_9084 s p b inst) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_9084 s p b inst) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_9084 s p b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec53842_526_1_9084 s p b inst)

private theorem ec53842_526_1_9090 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_9084 s p b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_9084 s p b inst) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add k l) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53842_526_1_9084 s p b inst)

private theorem ec53842_526_1_9091 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_9084 s p b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_9084 s p b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53842_526_1_9084 s p b inst)

private theorem ec53842_526_1_9092 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_9084 s p b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_9084 s p b inst) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add k l) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53842_526_1_9084 s p b inst)

private theorem ec53842_526_1_9093 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) (k : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.mul (Nat.succ n) k) s_1 :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53842_526_1_9084 s p b inst)

private theorem ec53842_526_1_9094 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) (k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53842_526_1_9084 s p b inst)

private theorem ec53842_526_1_9095 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_9084 s p b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_9084 s p b inst) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add k l) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec53842_526_1_9084 s p b inst)

private theorem ec53842_526_1_9096 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_9084 s p b inst) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_9084 s p b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53842_526_1_9084 s p b inst)

private theorem ec53842_526_1_9097 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_9084 s p b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53842_526_1_9084 s p b inst)

private theorem ec53842_526_1_9099 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_9084 s p b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53842_526_1_1638) ec53842_526_1_4714 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_9084 s p b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53842_526_1_1638)) (Nat.mul n ec53842_526_1_4714) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9091 s p b inst ec53842_526_1_1638 ec53842_526_1_4714

private theorem ec53842_526_1_9101 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_9084 s p b inst) ec53842_526_1_335 ec53842_526_1_4504 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_9084 s p b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53842_526_1_335) (Nat.mul n ec53842_526_1_4504) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9096 s p b inst ec53842_526_1_335 ec53842_526_1_4504

private theorem ec53842_526_1_9102 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3868562622766813359269486407200) ec53842_526_1_1799 (ec53842_526_1_8303 s p) ec53842_526_1_1545 (ec53842_526_1_8139 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8327 s p ec53842_526_1_1545 (ec53842_526_1_6679 s) (ec53842_526_1_8139 s p) (ec53842_526_1_8937 s p)

private theorem ec53842_526_1_9105 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_9084 s p b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53842_526_1_6523 s)) ec53842_526_1_4837 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_9084 s p b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (ec53842_526_1_6523 s))) (Nat.mul n ec53842_526_1_4837) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9091 s p b inst (ec53842_526_1_6523 s) ec53842_526_1_4837

private theorem ec53842_526_1_9136 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516699086856004400) ec53842_526_1_1871 (ec53842_526_1_8560 s p) ec53842_526_1_1643 (ec53842_526_1_8256 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8571 s p ec53842_526_1_1643 (ec53842_526_1_7103 s p) (ec53842_526_1_8256 s p) (ec53842_526_1_9037 s p)

private theorem ec53842_526_1_9137 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2417730746647296886625948830100) ec53842_526_1_1726 (ec53842_526_1_8248 s p) ec53842_526_1_1453 (ec53842_526_1_7914 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8257 s p ec53842_526_1_1453 (ec53842_526_1_6726 s) (ec53842_526_1_7914 s p) (ec53842_526_1_9072 s p)

private theorem ec53842_526_1_9151 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3868562622766813359269486407200) ec53842_526_1_1799 (ec53842_526_1_8303 s p) ec53842_526_1_1484 (ec53842_526_1_7947 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8327 s p ec53842_526_1_1484 (ec53842_526_1_7103 s p) (ec53842_526_1_7947 s p) (ec53842_526_1_9102 s p)

private theorem ec53842_526_1_9181 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2417730746647296886625948830100) ec53842_526_1_1726 (ec53842_526_1_8248 s p)) (ec53842_526_1_6523 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_1726 ec53842_526_1_1281) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8265 s p ec53842_526_1_1281 (ec53842_526_1_6523 s) (ec53842_526_1_7794 s p) (ec53842_526_1_9137 s p)

private theorem ec53842_526_1_9182 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2417730746647296886625948830100) ec53842_526_1_1726 (ec53842_526_1_8248 s p) ec53842_526_1_1281 (ec53842_526_1_7794 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8257 s p ec53842_526_1_1281 (ec53842_526_1_6523 s) (ec53842_526_1_7794 s p) (ec53842_526_1_9137 s p)

private theorem ec53842_526_1_9190 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3868562622766813359269486407200) ec53842_526_1_1799 (ec53842_526_1_8303 s p) ec53842_526_1_1291 (ec53842_526_1_7859 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8327 s p ec53842_526_1_1291 (ec53842_526_1_6726 s) (ec53842_526_1_7859 s p) (ec53842_526_1_9151 s p)

private theorem ec53842_526_1_9192 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516699086856004400) ec53842_526_1_1871 (ec53842_526_1_8560 s p) ec53842_526_1_1529 (ec53842_526_1_8189 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8571 s p ec53842_526_1_1529 (ec53842_526_1_6726 s) (ec53842_526_1_8189 s p) (ec53842_526_1_9136 s p)

private theorem ec53842_526_1_9196 :
    ∀ (s : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6747 s) :=
  fun (s : Nat) ↦ ec53842_526_1_753 (ec53842_526_1_7337 s) ec53842_526_1_3885 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6747 s) (nat_lit 0) ec53842_526_1_1200 (ec53842_526_1_7433 s) (ec53842_526_1_7948 s) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec53842_526_1_7427 s ec53842_526_1_865 ec53842_526_1_3411 Bool.false Bool.true (ec53842_526_1_7424 s OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6607 s) (nat_lit 0) ec53842_526_1_689 (ec53842_526_1_7414 s) (ec53842_526_1_8553 s) (ec53842_526_1_6626 s)) (ec53842_526_1_7427 s ec53842_526_1_1094 ec53842_526_1_2665 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53842_526_1_7367 s) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_563 (nat_lit 0) ec53842_526_1_953 (ec53842_526_1_7414 s) (ec53842_526_1_8236 s) ec53842_526_1_3672) (ec53842_526_1_9024 s)))

private theorem ec53842_526_1_9206 :
    ∀ (s : Nat) (p : Nat.Primes), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6747 s) (ec53842_526_1_6761 s p)) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_7332 s p (ec53842_526_1_9196 s) (ec53842_526_1_7509 s p)

private theorem ec53842_526_1_9216 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2417730746647296886625948830100) ec53842_526_1_1726 (ec53842_526_1_8248 s p) ec53842_526_1_1063 (ec53842_526_1_7721 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8257 s p ec53842_526_1_1063 ec53842_526_1_364 (ec53842_526_1_7721 s p) (ec53842_526_1_9182 s p)

private theorem ec53842_526_1_9219 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6747 s) (ec53842_526_1_6761 s p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6747 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6761 s p))) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_7500 s p (ec53842_526_1_9206 s p)

private theorem ec53842_526_1_9238 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3868562622766813359269486407200) ec53842_526_1_1799 (ec53842_526_1_8303 s p)) (ec53842_526_1_6523 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_1799 ec53842_526_1_1080) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8333 s p ec53842_526_1_1080 (ec53842_526_1_6523 s) (ec53842_526_1_7720 s p) (ec53842_526_1_9190 s p)

private theorem ec53842_526_1_9239 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3868562622766813359269486407200) ec53842_526_1_1799 (ec53842_526_1_8303 s p) ec53842_526_1_1080 (ec53842_526_1_7720 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8327 s p ec53842_526_1_1080 (ec53842_526_1_6523 s) (ec53842_526_1_7720 s p) (ec53842_526_1_9190 s p)

private theorem ec53842_526_1_9252 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278458516699086856004400) ec53842_526_1_1871 (ec53842_526_1_8560 s p)) (ec53842_526_1_6523 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_1871 ec53842_526_1_1476) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8567 s p ec53842_526_1_1476 (ec53842_526_1_6523 s) (ec53842_526_1_8129 s p) (ec53842_526_1_9192 s p)

private theorem ec53842_526_1_9253 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516699086856004400) ec53842_526_1_1871 (ec53842_526_1_8560 s p) ec53842_526_1_1476 (ec53842_526_1_8129 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8571 s p ec53842_526_1_1476 (ec53842_526_1_6523 s) (ec53842_526_1_8129 s p) (ec53842_526_1_9192 s p)

private theorem ec53842_526_1_9254 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2417730746647296886625948830100) ec53842_526_1_1726 (ec53842_526_1_8248 s p) ec53842_526_1_801 (ec53842_526_1_7684 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8257 s p ec53842_526_1_801 ec53842_526_1_1804 (ec53842_526_1_7684 s p) (ec53842_526_1_9216 s p)

private theorem ec53842_526_1_9279 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3868562622766813359269486407200) ec53842_526_1_1799 (ec53842_526_1_8303 s p) ec53842_526_1_884 (ec53842_526_1_7682 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8327 s p ec53842_526_1_884 ec53842_526_1_1804 (ec53842_526_1_7682 s p) (ec53842_526_1_9239 s p)

private theorem ec53842_526_1_9294 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2417730746647296886625948830100) ec53842_526_1_1726 (ec53842_526_1_8248 s p) ec53842_526_1_725 (ec53842_526_1_7550 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8257 s p ec53842_526_1_725 (ec53842_526_1_6649 s) (ec53842_526_1_7550 s p) (ec53842_526_1_9254 s p)

private theorem ec53842_526_1_9308 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516699086856004400) ec53842_526_1_1871 (ec53842_526_1_8560 s p) ec53842_526_1_1316 (ec53842_526_1_7973 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8571 s p ec53842_526_1_1316 (ec53842_526_1_6862 s) (ec53842_526_1_7973 s p) (ec53842_526_1_9253 s p)

private theorem ec53842_526_1_9309 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3868562622766813359269486407200) ec53842_526_1_1799 (ec53842_526_1_8303 s p) ec53842_526_1_641 (ec53842_526_1_7563 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8327 s p ec53842_526_1_641 (ec53842_526_1_6649 s) (ec53842_526_1_7563 s p) (ec53842_526_1_9279 s p)

private theorem ec53842_526_1_9320 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2417730746647296886625948830100) ec53842_526_1_1726 (ec53842_526_1_8248 s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53842_526_1_1638) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_1726 ec53842_526_1_451) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8259 s p ec53842_526_1_451 ec53842_526_1_1638 (ec53842_526_1_7444 s p) (ec53842_526_1_9294 s p)

private theorem ec53842_526_1_9321 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2417730746647296886625948830100) ec53842_526_1_1726 (ec53842_526_1_8248 s p) ec53842_526_1_451 (ec53842_526_1_7444 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8257 s p ec53842_526_1_451 ec53842_526_1_1638 (ec53842_526_1_7444 s p) (ec53842_526_1_9294 s p)

private theorem ec53842_526_1_9334 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3868562622766813359269486407200) ec53842_526_1_1799 (ec53842_526_1_8303 s p) ec53842_526_1_416 (ec53842_526_1_7445 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8327 s p ec53842_526_1_416 ec53842_526_1_1638 (ec53842_526_1_7445 s p) (ec53842_526_1_9309 s p)

private theorem ec53842_526_1_9335 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3868562622766813359269486407200) ec53842_526_1_1799 (ec53842_526_1_8303 s p)) ec53842_526_1_1638 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_1799 ec53842_526_1_416) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8333 s p ec53842_526_1_416 ec53842_526_1_1638 (ec53842_526_1_7445 s p) (ec53842_526_1_9309 s p)

private theorem ec53842_526_1_9339 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8260 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec53842_526_1_1638) (Nat.mul (nat_lit 3) ec53842_526_1_2398) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8273 s p ec53842_526_1_1638 ec53842_526_1_2398 (nat_lit 3) (ec53842_526_1_8265 s p ec53842_526_1_451 ec53842_526_1_1638 (ec53842_526_1_7444 s p) (ec53842_526_1_9294 s p))

private theorem ec53842_526_1_9342 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2417730746647296886625948830100) ec53842_526_1_1726 (ec53842_526_1_8248 s p) ec53842_526_1_212 (ec53842_526_1_7300 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8257 s p ec53842_526_1_212 ec53842_526_1_513 (ec53842_526_1_7300 s p) (ec53842_526_1_9321 s p)

private theorem ec53842_526_1_9348 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516699086856004400) ec53842_526_1_1871 (ec53842_526_1_8560 s p) ec53842_526_1_1130 (ec53842_526_1_7951 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8571 s p ec53842_526_1_1130 ec53842_526_1_1804 (ec53842_526_1_7951 s p) (ec53842_526_1_9308 s p)

private theorem ec53842_526_1_9350 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst) ec53842_526_1_4383 (ec53842_526_1_9080 s p b inst) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9082 s p b inst ec53842_526_1_4383 ec53842_526_1_364 (ec53842_526_1_9080 s p b inst) (ec53842_526_1_9083 s p b inst)

private theorem ec53842_526_1_9361 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3868562622766813359269486407200) ec53842_526_1_1799 (ec53842_526_1_8303 s p) ec53842_526_1_242 (ec53842_526_1_7290 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8327 s p ec53842_526_1_242 ec53842_526_1_513 (ec53842_526_1_7290 s p) (ec53842_526_1_9334 s p)

private theorem ec53842_526_1_9367 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2417730746647296886625948830100) ec53842_526_1_1726 (ec53842_526_1_8248 s p) ec53842_526_1_124 ec53842_526_1_797 :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8257 s p ec53842_526_1_124 (ec53842_526_1_7130 s p) ec53842_526_1_797 (ec53842_526_1_9342 s p)

private theorem ec53842_526_1_9386 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516699086856004400) ec53842_526_1_1871 (ec53842_526_1_8560 s p) ec53842_526_1_944 (ec53842_526_1_7856 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8571 s p ec53842_526_1_944 (ec53842_526_1_6649 s) (ec53842_526_1_7856 s p) (ec53842_526_1_9348 s p)

private theorem ec53842_526_1_9389 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3868562622766813359269486407200) ec53842_526_1_1799 (ec53842_526_1_8303 s p) ec53842_526_1_158 ec53842_526_1_878 :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8327 s p ec53842_526_1_158 (ec53842_526_1_7130 s p) ec53842_526_1_878 (ec53842_526_1_9361 s p)

private theorem ec53842_526_1_9391 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2417730746647296886625948830100) ec53842_526_1_1726 (ec53842_526_1_8248 s p)) ec53842_526_1_335 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_1726 (nat_lit 1)) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8265 s p (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2417730746647296886625948830100)) (ec53842_526_1_9367 s p)

private theorem ec53842_526_1_9405 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3868562622766813359269486407200) ec53842_526_1_1799 (ec53842_526_1_8303 s p)) ec53842_526_1_335 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_1799 (nat_lit 1)) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8333 s p (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3868562622766813359269486407200)) (ec53842_526_1_9389 s p)

private theorem ec53842_526_1_9412 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516699086856004400) ec53842_526_1_1871 (ec53842_526_1_8560 s p) ec53842_526_1_587 (ec53842_526_1_7709 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8571 s p ec53842_526_1_587 (ec53842_526_1_6634 s) (ec53842_526_1_7709 s p) (ec53842_526_1_9386 s p)

private theorem ec53842_526_1_9434 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @LT.lt Real Real.instLT ec53842_526_1_543 (ec53842_526_1_6726 s) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_6859 s (ec53842_526_1_7384 s (ec53842_526_1_6850 s (ec53842_526_1_1471 (ec53842_526_1_6726 s) ec53842_526_1_6334 (ec53842_526_1_1416 (nat_lit 1) (ec53842_526_1_6726 s) (ec53842_526_1_7526 s genericMarker)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 5528191440) ec53842_526_1_663 (ec53842_526_1_7101 s) (Nat.add ec53842_526_1_3570 ec53842_526_1_3581) ec53842_526_1_2433 (ec53842_526_1_6814 s) (Nat.add ec53842_526_1_1226 ec53842_526_1_1454) (ec53842_526_1_757 ec53842_526_1_378) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec53842_526_1_7239 s) ec53842_526_1_513 ec53842_526_1_1774 ec53842_526_1_1226 ec53842_526_1_1454 (ec53842_526_1_7262 s ec53842_526_1_35 ec53842_526_1_513 ec53842_526_1_852 (ec53842_526_1_7986 s)) (ec53842_526_1_7319 s ec53842_526_1_1638 ec53842_526_1_1279 (nat_lit 64) (ec53842_526_1_7262 s ec53842_526_1_267 ec53842_526_1_1638 ec53842_526_1_1865 (ec53842_526_1_7785 s)))) (ec53842_526_1_7242 s ec53842_526_1_378 (ec53842_526_1_6814 s) ec53842_526_1_3525 (ec53842_526_1_7231 s)) (nat_lit 249) (@Eq.refl Bool Bool.true) (ec53842_526_1_7276 s ec53842_526_1_3570 ec53842_526_1_3581 Bool.true Bool.true (ec53842_526_1_7276 s ec53842_526_1_1503 ec53842_526_1_2565 Bool.false Bool.true (ec53842_526_1_7285 s ec53842_526_1_1320 Bool.false (nat_lit 249) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53842_526_1_7239 s) ec53842_526_1_513 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_1071 (nat_lit 0) (ec53842_526_1_7242 s ec53842_526_1_35 ec53842_526_1_513 ec53842_526_1_852 (ec53842_526_1_7986 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec53842_526_1_7239 s)) ec53842_526_1_1048)) (ec53842_526_1_7285 s ec53842_526_1_2377 Bool.true (nat_lit 1599) (ec53842_526_1_7295 s ec53842_526_1_1786 ec53842_526_1_505 ec53842_526_1_1404 ec53842_526_1_1107 (ec53842_526_1_7274 s ec53842_526_1_1638 ec53842_526_1_1321 (nat_lit 10) (ec53842_526_1_7242 s ec53842_526_1_267 ec53842_526_1_1638 ec53842_526_1_1865 (ec53842_526_1_7785 s))) (ec53842_526_1_7319 s ec53842_526_1_335 ec53842_526_1_790 (nat_lit 7) (ec53842_526_1_8409 s)) ec53842_526_1_6331))) (ec53842_526_1_7276 s ec53842_526_1_2692 ec53842_526_1_1366 Bool.true Bool.true (ec53842_526_1_7285 s ec53842_526_1_2451 Bool.true (nat_lit 9) (ec53842_526_1_7295 s ec53842_526_1_553 (ec53842_526_1_7004 s) ec53842_526_1_1160 ec53842_526_1_1556 (ec53842_526_1_7274 s ec53842_526_1_335 ec53842_526_1_1002 (nat_lit 138203136) (ec53842_526_1_7242 s (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5528191440)) (ec53842_526_1_8195 s))) (ec53842_526_1_7319 s (ec53842_526_1_6814 s) ec53842_526_1_1477 (nat_lit 25) (ec53842_526_1_7262 s ec53842_526_1_378 (ec53842_526_1_6814 s) ec53842_526_1_3525 (ec53842_526_1_7231 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 552812744) ec53842_526_1_465 (ec53842_526_1_7104 s) (Nat.add ec53842_526_1_1959 ec53842_526_1_2131) ec53842_526_1_553 (ec53842_526_1_7004 s) (Nat.mul (nat_lit 138203136) ec53842_526_1_687) (Nat.mul (nat_lit 25) ec53842_526_1_1125) (ec53842_526_1_7288 s ec53842_526_1_335 ec53842_526_1_687 (nat_lit 138203136) (ec53842_526_1_7218 s (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 552812744)) (ec53842_526_1_8001 s))) (ec53842_526_1_7268 s (ec53842_526_1_6814 s) ec53842_526_1_1125 (nat_lit 25) (ec53842_526_1_7238 s ec53842_526_1_311 (ec53842_526_1_6814 s) ec53842_526_1_2287 (ec53842_526_1_7229 s))) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53842_526_1_7261 s) ec53842_526_1_1959 ec53842_526_1_2131 Bool.true Bool.true (ec53842_526_1_7293 s ec53842_526_1_553 ec53842_526_1_1461 ec53842_526_1_945 ec53842_526_1_1199 (ec53842_526_1_7268 s ec53842_526_1_335 ec53842_526_1_648 (nat_lit 138203136) (ec53842_526_1_7238 s (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 552812744)) (ec53842_526_1_8001 s))) (ec53842_526_1_7288 s ec53842_526_1_1318 ec53842_526_1_888 (nat_lit 25) (ec53842_526_1_7218 s ec53842_526_1_18 ec53842_526_1_1318 ec53842_526_1_983 (ec53842_526_1_7788 s))) ec53842_526_1_6417) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53842_526_1_7261 s) ec53842_526_1_1986 Bool.true (nat_lit 24) (ec53842_526_1_7293 s ec53842_526_1_1318 (ec53842_526_1_6814 s) ec53842_526_1_848 ec53842_526_1_1203 (ec53842_526_1_7238 s ec53842_526_1_18 ec53842_526_1_1318 ec53842_526_1_983 (ec53842_526_1_7788 s)) (ec53842_526_1_7218 s ec53842_526_1_311 (ec53842_526_1_6814 s) ec53842_526_1_2287 (ec53842_526_1_7229 s)) (ec53842_526_1_1416 (nat_lit 0) (ec53842_526_1_6814 s) (ec53842_526_1_1493 (nat_lit 0) (ec53842_526_1_6726 s) (ec53842_526_1_7526 s genericMarker))))))))) (ec53842_526_1_7285 s ec53842_526_1_1143 Bool.true (nat_lit 1382020159) (ec53842_526_1_7295 s OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 (nat_lit 0) ec53842_526_1_790 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53842_526_1_7239 s)) (ec53842_526_1_8409 s) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))))))

private theorem ec53842_526_1_9437 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516699086856004400) ec53842_526_1_1871 (ec53842_526_1_8560 s p) ec53842_526_1_493 (ec53842_526_1_7659 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8571 s p ec53842_526_1_493 ec53842_526_1_1638 (ec53842_526_1_7659 s p) (ec53842_526_1_9412 s p)

private theorem ec53842_526_1_9458 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516699086856004400) ec53842_526_1_1871 (ec53842_526_1_8560 s p) ec53842_526_1_201 (ec53842_526_1_7314 s) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8571 s p ec53842_526_1_201 (ec53842_526_1_7130 s p) (ec53842_526_1_7314 s) (ec53842_526_1_9437 s p)

private theorem ec53842_526_1_9474 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516699086856004400) ec53842_526_1_1871 (ec53842_526_1_8560 s p) ec53842_526_1_38 (ec53842_526_1_7129 s) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8571 s p ec53842_526_1_38 ec53842_526_1_335 (ec53842_526_1_7129 s) (ec53842_526_1_9458 s p)

private theorem ec53842_526_1_9475 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278458516699086856004400) ec53842_526_1_1871 (ec53842_526_1_8560 s p)) ec53842_526_1_335 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_1871 ec53842_526_1_38) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8567 s p ec53842_526_1_38 ec53842_526_1_335 (ec53842_526_1_7129 s) (ec53842_526_1_9458 s p)

private theorem ec53842_526_1_9489 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst) ec53842_526_1_4340 (ec53842_526_1_9073 s p b inst) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9082 s p b inst ec53842_526_1_4340 (ec53842_526_1_6987 s p) (ec53842_526_1_9073 s p b inst) (ec53842_526_1_9350 s p b inst)

private theorem ec53842_526_1_9490 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst)) (ec53842_526_1_6987 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_4466 ec53842_526_1_4340) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9086 s p b inst ec53842_526_1_4340 (ec53842_526_1_6987 s p) (ec53842_526_1_9073 s p b inst) (ec53842_526_1_9350 s p b inst)

private theorem ec53842_526_1_9543 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst) ec53842_526_1_4288 (ec53842_526_1_9064 s p b inst) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9082 s p b inst ec53842_526_1_4288 (ec53842_526_1_6922 s p) (ec53842_526_1_9064 s p b inst) (ec53842_526_1_9489 s p b inst)

private theorem ec53842_526_1_9583 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst) ec53842_526_1_4214 (ec53842_526_1_9062 s p b inst) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9082 s p b inst ec53842_526_1_4214 (ec53842_526_1_6721 s) (ec53842_526_1_9062 s p b inst) (ec53842_526_1_9543 s p b inst)

private theorem ec53842_526_1_9616 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst) ec53842_526_1_4154 (ec53842_526_1_9059 s p b inst) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9082 s p b inst ec53842_526_1_4154 (ec53842_526_1_6728 s) (ec53842_526_1_9059 s p b inst) (ec53842_526_1_9583 s p b inst)

private theorem ec53842_526_1_9655 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst) ec53842_526_1_4084 (ec53842_526_1_9056 s p b inst) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9082 s p b inst ec53842_526_1_4084 (ec53842_526_1_6646 b inst) (ec53842_526_1_9056 s p b inst) (ec53842_526_1_9616 s p b inst)

private theorem ec53842_526_1_9686 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst) ec53842_526_1_4048 (ec53842_526_1_9048 s p b inst) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9082 s p b inst ec53842_526_1_4048 (ec53842_526_1_6932 s) (ec53842_526_1_9048 s p b inst) (ec53842_526_1_9655 s p b inst)

private theorem ec53842_526_1_9708 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst) ec53842_526_1_3954 (ec53842_526_1_9039 s p b inst) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9082 s p b inst ec53842_526_1_3954 (ec53842_526_1_7346 s p) (ec53842_526_1_9039 s p b inst) (ec53842_526_1_9686 s p b inst)

private theorem ec53842_526_1_9717 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst) ec53842_526_1_3901 (ec53842_526_1_9035 s p b inst) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9082 s p b inst ec53842_526_1_3901 (ec53842_526_1_6789 s) (ec53842_526_1_9035 s p b inst) (ec53842_526_1_9708 s p b inst)

private theorem ec53842_526_1_9724 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst) ec53842_526_1_3855 (ec53842_526_1_9033 s p b inst) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9082 s p b inst ec53842_526_1_3855 ec53842_526_1_1804 (ec53842_526_1_9033 s p b inst) (ec53842_526_1_9717 s p b inst)

private theorem ec53842_526_1_9731 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst) ec53842_526_1_3700 (ec53842_526_1_9021 s p b inst) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9082 s p b inst ec53842_526_1_3700 (ec53842_526_1_7172 s b inst) (ec53842_526_1_9021 s p b inst) (ec53842_526_1_9724 s p b inst)

private theorem ec53842_526_1_9741 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst) ec53842_526_1_3653 (ec53842_526_1_9012 s p b inst) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9082 s p b inst ec53842_526_1_3653 (ec53842_526_1_6803 b inst) (ec53842_526_1_9012 s p b inst) (ec53842_526_1_9731 s p b inst)

private theorem ec53842_526_1_9747 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_9084 s p b inst) (ec53842_526_1_7347 s p) ec53842_526_1_5220 → @Eq Real (ec53842_526_1_7347 s p) (ec53842_526_1_7435 s p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_6035 ec53842_526_1_5220) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9087 s p b inst (ec53842_526_1_7435 s p) (ec53842_526_1_7347 s p) ec53842_526_1_6035 ec53842_526_1_5220 (ec53842_526_1_9088 s p b inst (ec53842_526_1_6932 s) (ec53842_526_1_6922 s p) ec53842_526_1_5390 ec53842_526_1_5468 (ec53842_526_1_9085 s p b inst ec53842_526_1_4048 (ec53842_526_1_6932 s) (ec53842_526_1_9048 s p b inst) (ec53842_526_1_9655 s p b inst)) (ec53842_526_1_9085 s p b inst ec53842_526_1_4288 (ec53842_526_1_6922 s p) (ec53842_526_1_9064 s p b inst) (ec53842_526_1_9489 s p b inst)))

private theorem ec53842_526_1_9753 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8334 s p) ec53842_526_1_6243 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8334 s p) (Nat.add ec53842_526_1_6041 ec53842_526_1_6243) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8356 s p ec53842_526_1_6041 ec53842_526_1_6243 Bool.true Bool.true (ec53842_526_1_8356 s p ec53842_526_1_5102 ec53842_526_1_5683 Bool.true Bool.true (ec53842_526_1_8356 s p ec53842_526_1_4577 ec53842_526_1_2283 Bool.false Bool.true (ec53842_526_1_8344 s p ec53842_526_1_4503 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53842_526_1_8334 s p) ec53842_526_1_1804 (ec53842_526_1_6762 p) ec53842_526_1_2592 ec53842_526_1_3226 (ec53842_526_1_8331 s p ec53842_526_1_884 ec53842_526_1_1804 (ec53842_526_1_7682 s p) (ec53842_526_1_9239 s p)) (ec53842_526_1_8333 s p ec53842_526_1_1633 (ec53842_526_1_6762 p) (ec53842_526_1_8206 s p) (ec53842_526_1_8336 s p)) (ec53842_526_1_7501 p))) (ec53842_526_1_8344 s p ec53842_526_1_2124 Bool.true (nat_lit 967140655691703338926079999229) (ec53842_526_1_8353 s p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 (nat_lit 0) ec53842_526_1_1875 (ec53842_526_1_8357 s p) (ec53842_526_1_9405 s p) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (ec53842_526_1_8356 s p ec53842_526_1_2567 ec53842_526_1_5442 Bool.false Bool.true (ec53842_526_1_8344 s p ec53842_526_1_2289 Bool.false (nat_lit 99) (ec53842_526_1_8339 s p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_513 (nat_lit 0) ec53842_526_1_2182 (ec53842_526_1_8357 s p) (ec53842_526_1_8333 s p ec53842_526_1_242 ec53842_526_1_513 (ec53842_526_1_7290 s p) (ec53842_526_1_9334 s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false))) (ec53842_526_1_8356 s p ec53842_526_1_3994 ec53842_526_1_4636 Bool.true Bool.false (ec53842_526_1_8344 s p ec53842_526_1_3910 Bool.true (nat_lit 10) (ec53842_526_1_8353 s p ec53842_526_1_1818 ec53842_526_1_569 ec53842_526_1_2476 ec53842_526_1_2051 (ec53842_526_1_8359 s p ec53842_526_1_1638 ec53842_526_1_2332 (nat_lit 100) (ec53842_526_1_8331 s p ec53842_526_1_416 ec53842_526_1_1638 (ec53842_526_1_7445 s p) (ec53842_526_1_9309 s p))) (ec53842_526_1_8382 s p (nat_lit 70) (ec53842_526_1_9405 s p)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2)) (ec53842_526_1_8344 s p ec53842_526_1_4565 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec53842_526_1_8334 s p) (ec53842_526_1_6679 s) (ec53842_526_1_6711 s) ec53842_526_1_3105 ec53842_526_1_2849 (ec53842_526_1_8331 s p ec53842_526_1_1545 (ec53842_526_1_6679 s) (ec53842_526_1_8139 s p) (ec53842_526_1_8937 s p)) (ec53842_526_1_8358 s p (ec53842_526_1_6523 s) ec53842_526_1_2715 (nat_lit 12000) (ec53842_526_1_9238 s p)) (ec53842_526_1_6960 s))))))

private theorem ec53842_526_1_9791 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8260 s p) (Nat.add ec53842_526_1_5083 ec53842_526_1_5671) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) ↦ ec53842_526_1_8291 s p ec53842_526_1_5083 ec53842_526_1_5671 Bool.true Bool.true (ec53842_526_1_8278 s p ec53842_526_1_5044 Bool.true (nat_lit 499974) (ec53842_526_1_8286 s p (ec53842_526_1_6870 s) (ec53842_526_1_6686 s) ec53842_526_1_3108 ec53842_526_1_4093 (ec53842_526_1_8279 s p (ec53842_526_1_6726 s) ec53842_526_1_2965 (nat_lit 65536) (ec53842_526_1_8259 s p ec53842_526_1_1453 (ec53842_526_1_6726 s) (ec53842_526_1_7914 s p) (ec53842_526_1_9072 s p))) (ec53842_526_1_8328 s p ec53842_526_1_512 ec53842_526_1_2883 ec53842_526_1_2097 (ec53842_526_1_9181 s p) (ec53842_526_1_8318 s p (nat_lit 1048576) (ec53842_526_1_9391 s p))) (ec53842_526_1_7804 s genericMarker))) (ec53842_526_1_8291 s p ec53842_526_1_5025 ec53842_526_1_4235 Bool.false Bool.true (ec53842_526_1_8278 s p ec53842_526_1_4963 Bool.false (nat_lit 24) (ec53842_526_1_8274 s p (ec53842_526_1_7189 s p) (ec53842_526_1_7130 s p) ec53842_526_1_4463 ec53842_526_1_2068 (ec53842_526_1_8283 s p (ec53842_526_1_6762 p) (ec53842_526_1_6649 s) ec53842_526_1_3242 ec53842_526_1_2469 (ec53842_526_1_8259 s p ec53842_526_1_1630 (ec53842_526_1_6762 p) (ec53842_526_1_8168 s p) (ec53842_526_1_8261 s p)) (ec53842_526_1_8259 s p ec53842_526_1_725 (ec53842_526_1_6649 s) (ec53842_526_1_7550 s p) (ec53842_526_1_9254 s p))) (ec53842_526_1_8265 s p ec53842_526_1_124 (ec53842_526_1_7130 s p) ec53842_526_1_797 (ec53842_526_1_9342 s p)) (ec53842_526_1_8219 s genericMarker p))) (ec53842_526_1_8278 s p ec53842_526_1_4175 Bool.true (nat_lit 32766361599) (ec53842_526_1_8286 s p ec53842_526_1_543 (ec53842_526_1_6726 s) ec53842_526_1_2021 ec53842_526_1_3010 (ec53842_526_1_8279 s p ec53842_526_1_335 ec53842_526_1_1869 (nat_lit 18446744073709551616) (ec53842_526_1_8259 s p (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2417730746647296886625948830100)) (ec53842_526_1_9367 s p))) (ec53842_526_1_8265 s p ec53842_526_1_1453 (ec53842_526_1_6726 s) (ec53842_526_1_7914 s p) (ec53842_526_1_9072 s p)) (ec53842_526_1_9434 s genericMarker))))

private theorem ec53842_526_1_9792 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_9084 s p b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec53842_526_1_6803 b inst))) (Nat.mul (nat_lit 65536) ec53842_526_1_5320) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9091 s p b inst (ec53842_526_1_6803 b inst) ec53842_526_1_5320 (nat_lit 65536) (ec53842_526_1_9085 s p b inst ec53842_526_1_3653 (ec53842_526_1_6803 b inst) (ec53842_526_1_9012 s p b inst) (ec53842_526_1_9731 s p b inst))

private theorem ec53842_526_1_9798 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8260 s p) ec53842_526_1_6084 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8260 s p) (Nat.add ec53842_526_1_6032 ec53842_526_1_6084) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) ↦ ec53842_526_1_8291 s p ec53842_526_1_6032 ec53842_526_1_6084 Bool.true Bool.true (ec53842_526_1_9791 s genericMarker p)

private theorem ec53842_526_1_9829 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst)) (ec53842_526_1_7156 s b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_4466 ec53842_526_1_3539) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9086 s p b inst ec53842_526_1_3539 (ec53842_526_1_7156 s b inst) (ec53842_526_1_8967 s p b inst) (ec53842_526_1_9741 s p b inst)

private theorem ec53842_526_1_9830 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst) ec53842_526_1_3539 (ec53842_526_1_8967 s p b inst) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9082 s p b inst ec53842_526_1_3539 (ec53842_526_1_7156 s b inst) (ec53842_526_1_8967 s p b inst) (ec53842_526_1_9741 s p b inst)

private theorem ec53842_526_1_9831 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53842_526_1_7156 s b inst)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_4466 ec53842_526_1_3539) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9085 s p b inst ec53842_526_1_3539 (ec53842_526_1_7156 s b inst) (ec53842_526_1_8967 s p b inst) (ec53842_526_1_9741 s p b inst)

private theorem ec53842_526_1_9848 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_9084 s p b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6569 b inst) ec53842_526_1_512) ec53842_526_1_5795 → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec53842_526_1_6803 b inst)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6569 b inst) ec53842_526_1_512) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_5343 ec53842_526_1_5795) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9092 s p b inst (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec53842_526_1_6803 b inst)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6569 b inst) ec53842_526_1_512) ec53842_526_1_5343 ec53842_526_1_5795 (ec53842_526_1_9792 s p b inst)

private theorem ec53842_526_1_9868 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8570 s p) (Nat.add ec53842_526_1_4756 ec53842_526_1_5760) (Bool.or Bool.false Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) ↦ ec53842_526_1_8579 s p ec53842_526_1_4756 ec53842_526_1_5760 Bool.false Bool.true (ec53842_526_1_8576 s p ec53842_526_1_4704 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53842_526_1_8570 s p) ec53842_526_1_1804 (ec53842_526_1_6762 p) ec53842_526_1_2876 ec53842_526_1_3430 (ec53842_526_1_8568 s p ec53842_526_1_1130 ec53842_526_1_1804 (ec53842_526_1_7951 s p) (ec53842_526_1_9308 s p)) (ec53842_526_1_8567 s p ec53842_526_1_1777 (ec53842_526_1_6762 p) (ec53842_526_1_8476 s p) (ec53842_526_1_8569 s p)) (ec53842_526_1_7501 p))) (ec53842_526_1_8579 s p ec53842_526_1_5178 ec53842_526_1_4474 Bool.false Bool.true (ec53842_526_1_8576 s p ec53842_526_1_5138 Bool.false (nat_lit 99) (ec53842_526_1_8582 s p (ec53842_526_1_7189 s p) (ec53842_526_1_7130 s p) ec53842_526_1_4671 ec53842_526_1_2369 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec53842_526_1_8570 s p) (ec53842_526_1_6762 p) (ec53842_526_1_6649 s) ec53842_526_1_3400 ec53842_526_1_2730 (ec53842_526_1_8568 s p ec53842_526_1_1777 (ec53842_526_1_6762 p) (ec53842_526_1_8476 s p) (ec53842_526_1_8569 s p)) (ec53842_526_1_8568 s p ec53842_526_1_944 (ec53842_526_1_6649 s) (ec53842_526_1_7856 s p) (ec53842_526_1_9348 s p))) (ec53842_526_1_8567 s p ec53842_526_1_201 (ec53842_526_1_7130 s p) (ec53842_526_1_7314 s) (ec53842_526_1_9437 s p)) (ec53842_526_1_8219 s genericMarker p))) (ec53842_526_1_8576 s p ec53842_526_1_4363 Bool.true (nat_lit 65535999999) (ec53842_526_1_8578 s p ec53842_526_1_543 (ec53842_526_1_6726 s) ec53842_526_1_2296 ec53842_526_1_3194 (ec53842_526_1_8574 s p ec53842_526_1_335 ec53842_526_1_2158 (nat_lit 18446744073709551616) (ec53842_526_1_8568 s p ec53842_526_1_38 ec53842_526_1_335 (ec53842_526_1_7129 s) (ec53842_526_1_9458 s p))) (ec53842_526_1_8567 s p ec53842_526_1_1529 (ec53842_526_1_6726 s) (ec53842_526_1_8189 s p) (ec53842_526_1_9136 s p)) (ec53842_526_1_9434 s genericMarker))))

private theorem ec53842_526_1_9888 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_9084 s p b inst) (ec53842_526_1_7172 s b inst) ec53842_526_1_5338 → @Eq Real (ec53842_526_1_7156 s b inst) (ec53842_526_1_7172 s b inst) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_5300 ec53842_526_1_5338) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9095 s p b inst (ec53842_526_1_7156 s b inst) (ec53842_526_1_7172 s b inst) ec53842_526_1_5300 ec53842_526_1_5338 (ec53842_526_1_9831 s p b inst)

private theorem ec53842_526_1_9917 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst)) (ec53842_526_1_6753 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_4466 ec53842_526_1_3453) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9086 s p b inst ec53842_526_1_3453 (ec53842_526_1_6753 s) (ec53842_526_1_8947 s p b inst) (ec53842_526_1_9830 s p b inst)

private theorem ec53842_526_1_9918 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst) ec53842_526_1_3453 (ec53842_526_1_8947 s p b inst) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9082 s p b inst ec53842_526_1_3453 (ec53842_526_1_6753 s) (ec53842_526_1_8947 s p b inst) (ec53842_526_1_9830 s p b inst)

private theorem ec53842_526_1_9919 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53842_526_1_6753 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_4466 ec53842_526_1_3453) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9085 s p b inst ec53842_526_1_3453 (ec53842_526_1_6753 s) (ec53842_526_1_8947 s p b inst) (ec53842_526_1_9830 s p b inst)

private theorem ec53842_526_1_9948 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8334 s p) (Nat.add ec53842_526_1_5021 ec53842_526_1_5612) (Bool.or Bool.false Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) ↦ ec53842_526_1_8356 s p ec53842_526_1_5021 ec53842_526_1_5612 Bool.false Bool.true (ec53842_526_1_8344 s p ec53842_526_1_4976 Bool.false (nat_lit 99) (ec53842_526_1_8339 s p (ec53842_526_1_7189 s p) (ec53842_526_1_7130 s p) ec53842_526_1_4440 ec53842_526_1_2023 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec53842_526_1_8334 s p) (ec53842_526_1_6762 p) (ec53842_526_1_6649 s) ec53842_526_1_3262 ec53842_526_1_2515 (ec53842_526_1_8331 s p ec53842_526_1_1633 (ec53842_526_1_6762 p) (ec53842_526_1_8206 s p) (ec53842_526_1_8336 s p)) (ec53842_526_1_8331 s p ec53842_526_1_641 (ec53842_526_1_6649 s) (ec53842_526_1_7563 s p) (ec53842_526_1_9279 s p))) (ec53842_526_1_8333 s p ec53842_526_1_158 (ec53842_526_1_7130 s p) ec53842_526_1_878 (ec53842_526_1_9361 s p)) (ec53842_526_1_8219 s genericMarker p))) (ec53842_526_1_8356 s p ec53842_526_1_4877 ec53842_526_1_4183 Bool.true Bool.true (ec53842_526_1_8344 s p ec53842_526_1_4846 Bool.true (nat_lit 99) (ec53842_526_1_8353 s p ec53842_526_1_513 ec53842_526_1_3341 ec53842_526_1_2234 ec53842_526_1_4156 (ec53842_526_1_8331 s p ec53842_526_1_242 ec53842_526_1_513 (ec53842_526_1_7290 s p) (ec53842_526_1_9334 s p)) (ec53842_526_1_8350 s p ec53842_526_1_1804 ec53842_526_1_1796 ec53842_526_1_2661 ec53842_526_1_2465 (ec53842_526_1_8333 s p ec53842_526_1_884 ec53842_526_1_1804 (ec53842_526_1_7682 s p) (ec53842_526_1_9239 s p)) (ec53842_526_1_8377 s p (nat_lit 1) (ec53842_526_1_9335 s p))) ec53842_526_1_6360)) (ec53842_526_1_8344 s p ec53842_526_1_4102 Bool.true (nat_lit 52428799999) (ec53842_526_1_8353 s p ec53842_526_1_543 (ec53842_526_1_6726 s) ec53842_526_1_2069 ec53842_526_1_2894 (ec53842_526_1_8359 s p ec53842_526_1_335 ec53842_526_1_1881 (nat_lit 18446744073709551616) (ec53842_526_1_8331 s p (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3868562622766813359269486407200)) (ec53842_526_1_9389 s p))) (ec53842_526_1_8333 s p ec53842_526_1_1291 (ec53842_526_1_6726 s) (ec53842_526_1_7859 s p) (ec53842_526_1_9151 s p)) (ec53842_526_1_9434 s genericMarker))))

private theorem ec53842_526_1_9986 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_9084 s p b inst) (ec53842_526_1_6868 s) ec53842_526_1_4759 → @Eq Real (ec53842_526_1_6868 s) (ec53842_526_1_6753 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_5281 ec53842_526_1_4759) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9087 s p b inst (ec53842_526_1_6753 s) (ec53842_526_1_6868 s) ec53842_526_1_5281 ec53842_526_1_4759 (ec53842_526_1_9919 s p b inst)

private theorem ec53842_526_1_10011 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst)) (ec53842_526_1_6569 b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_4466 ec53842_526_1_3398) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9086 s p b inst ec53842_526_1_3398 (ec53842_526_1_6569 b inst) (ec53842_526_1_8935 s p b inst) (ec53842_526_1_9918 s p b inst)

private theorem ec53842_526_1_10012 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53842_526_1_6569 b inst)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_4466 ec53842_526_1_3398) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9085 s p b inst ec53842_526_1_3398 (ec53842_526_1_6569 b inst) (ec53842_526_1_8935 s p b inst) (ec53842_526_1_9918 s p b inst)

private theorem ec53842_526_1_10013 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst) ec53842_526_1_3398 (ec53842_526_1_8935 s p b inst) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9082 s p b inst ec53842_526_1_3398 (ec53842_526_1_6569 b inst) (ec53842_526_1_8935 s p b inst) (ec53842_526_1_9918 s p b inst)

private theorem ec53842_526_1_10025 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8260 s p) (Nat.add ec53842_526_1_5434 ec53842_526_1_5802) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8291 s p ec53842_526_1_5434 ec53842_526_1_5802 Bool.true Bool.true (ec53842_526_1_8291 s p ec53842_526_1_4587 ec53842_526_1_4013 Bool.false Bool.true (ec53842_526_1_8278 s p ec53842_526_1_4532 Bool.false (nat_lit 24) (ec53842_526_1_8285 s p ec53842_526_1_1804 (ec53842_526_1_6762 p) ec53842_526_1_2611 ec53842_526_1_3188 (ec53842_526_1_8259 s p ec53842_526_1_801 ec53842_526_1_1804 (ec53842_526_1_7684 s p) (ec53842_526_1_9216 s p)) (ec53842_526_1_8265 s p ec53842_526_1_1630 (ec53842_526_1_6762 p) (ec53842_526_1_8168 s p) (ec53842_526_1_8261 s p)) (ec53842_526_1_7501 p))) (ec53842_526_1_8291 s p ec53842_526_1_2285 ec53842_526_1_2559 Bool.true Bool.false (ec53842_526_1_8278 s p ec53842_526_1_2046 Bool.true (nat_lit 604432686661824221099458559929) (ec53842_526_1_8286 s p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 (nat_lit 0) ec53842_526_1_1983 (ec53842_526_1_8275 s p) (ec53842_526_1_9391 s p) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec53842_526_1_8278 s p ec53842_526_1_2301 Bool.false (nat_lit 24) (ec53842_526_1_8274 s p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_513 (nat_lit 0) ec53842_526_1_2232 (ec53842_526_1_8275 s p) (ec53842_526_1_8265 s p ec53842_526_1_212 ec53842_526_1_513 (ec53842_526_1_7300 s p) (ec53842_526_1_9321 s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false))))) (ec53842_526_1_8291 s p ec53842_526_1_3894 ec53842_526_1_5467 Bool.true Bool.false (ec53842_526_1_8286 s p ec53842_526_1_1818 ec53842_526_1_569 ec53842_526_1_2529 ec53842_526_1_2110 (ec53842_526_1_8319 s p (nat_lit 100) (ec53842_526_1_9320 s p)) (ec53842_526_1_8318 s p (nat_lit 70) (ec53842_526_1_9391 s p)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2) (ec53842_526_1_8291 s p ec53842_526_1_4420 ec53842_526_1_4300 Bool.false Bool.false (ec53842_526_1_8278 s p ec53842_526_1_4309 Bool.false (nat_lit 24) (ec53842_526_1_8274 s p (ec53842_526_1_6732 s) (ec53842_526_1_6649 s) ec53842_526_1_2934 ec53842_526_1_2455 (ec53842_526_1_8279 s p (ec53842_526_1_6523 s) ec53842_526_1_2893 (nat_lit 20000) (ec53842_526_1_8259 s p ec53842_526_1_1281 (ec53842_526_1_6523 s) (ec53842_526_1_7794 s p) (ec53842_526_1_9137 s p))) (ec53842_526_1_8265 s p ec53842_526_1_725 (ec53842_526_1_6649 s) (ec53842_526_1_7550 s p) (ec53842_526_1_9254 s p)) (ec53842_526_1_6962 s))) (ec53842_526_1_8278 s p ec53842_526_1_4205 Bool.false (nat_lit 24) (ec53842_526_1_8274 s p (ec53842_526_1_7130 s p) (ec53842_526_1_7103 s p) ec53842_526_1_2070 ec53842_526_1_3058 (ec53842_526_1_8259 s p ec53842_526_1_124 (ec53842_526_1_7130 s p) ec53842_526_1_797 (ec53842_526_1_9342 s p)) (ec53842_526_1_8265 s p ec53842_526_1_1563 (ec53842_526_1_7103 s p) (ec53842_526_1_7982 s p) (ec53842_526_1_8922 s p)) (ec53842_526_1_8924 s p)))))

private theorem ec53842_526_1_10034 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8260 s p) ec53842_526_1_6267 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8260 s p) (Nat.add ec53842_526_1_6119 ec53842_526_1_6267) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8291 s p ec53842_526_1_6119 ec53842_526_1_6267 Bool.true Bool.true (ec53842_526_1_10025 s p)

private theorem ec53842_526_1_10094 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_9084 s p b inst) ec53842_526_1_512 ec53842_526_1_4567 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_9084 s p b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6569 b inst) ec53842_526_1_512) (Nat.add ec53842_526_1_5262 ec53842_526_1_4567) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9089 s p b inst (ec53842_526_1_6569 b inst) ec53842_526_1_512 ec53842_526_1_5262 ec53842_526_1_4567 (ec53842_526_1_10011 s p b inst)

private theorem ec53842_526_1_10095 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_9084 s p b inst) (ec53842_526_1_6646 b inst) ec53842_526_1_5407 → @Eq Real (ec53842_526_1_6569 b inst) (ec53842_526_1_6646 b inst) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_5260 ec53842_526_1_5407) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9095 s p b inst (ec53842_526_1_6569 b inst) (ec53842_526_1_6646 b inst) ec53842_526_1_5260 ec53842_526_1_5407 (ec53842_526_1_10012 s p b inst)

private theorem ec53842_526_1_10119 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst) ec53842_526_1_3281 (ec53842_526_1_8931 s p b inst) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9082 s p b inst ec53842_526_1_3281 (ec53842_526_1_6483 s) (ec53842_526_1_8931 s p b inst) (ec53842_526_1_10013 s p b inst)

private theorem ec53842_526_1_10120 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst)) (ec53842_526_1_6483 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_4466 ec53842_526_1_3281) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9086 s p b inst ec53842_526_1_3281 (ec53842_526_1_6483 s) (ec53842_526_1_8931 s p b inst) (ec53842_526_1_10013 s p b inst)

private theorem ec53842_526_1_10121 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53842_526_1_6483 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_4466 ec53842_526_1_3281) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9085 s p b inst ec53842_526_1_3281 (ec53842_526_1_6483 s) (ec53842_526_1_8931 s p b inst) (ec53842_526_1_10013 s p b inst)

private theorem ec53842_526_1_10127 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8570 s p) (Nat.add ec53842_526_1_4541 ec53842_526_1_5873) (Bool.or Bool.false Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) ↦ ec53842_526_1_8579 s p ec53842_526_1_4541 ec53842_526_1_5873 Bool.false Bool.true (ec53842_526_1_8576 s p ec53842_526_1_4459 Bool.false (nat_lit 99) (ec53842_526_1_8582 s p (ec53842_526_1_7130 s p) (ec53842_526_1_7103 s p) ec53842_526_1_2367 ec53842_526_1_3316 (ec53842_526_1_8568 s p ec53842_526_1_201 (ec53842_526_1_7130 s p) (ec53842_526_1_7314 s) (ec53842_526_1_9437 s p)) (ec53842_526_1_8567 s p ec53842_526_1_1643 (ec53842_526_1_7103 s p) (ec53842_526_1_8256 s p) (ec53842_526_1_9037 s p)) (ec53842_526_1_8924 s p))) (ec53842_526_1_8579 s p ec53842_526_1_5233 ec53842_526_1_4941 Bool.true Bool.false (ec53842_526_1_8576 s p ec53842_526_1_5203 Bool.true (nat_lit 999999) (ec53842_526_1_8578 s p (ec53842_526_1_6870 s) (ec53842_526_1_6686 s) ec53842_526_1_3338 ec53842_526_1_4328 (ec53842_526_1_8574 s p (ec53842_526_1_6726 s) ec53842_526_1_3204 (nat_lit 65536) (ec53842_526_1_8568 s p ec53842_526_1_1529 (ec53842_526_1_6726 s) (ec53842_526_1_8189 s p) (ec53842_526_1_9136 s p))) (ec53842_526_1_8577 s p (ec53842_526_1_6523 s) ec53842_526_1_512 ec53842_526_1_3063 ec53842_526_1_2405 (ec53842_526_1_9252 s p) (ec53842_526_1_8583 s p (nat_lit 1048576) (ec53842_526_1_9475 s p))) (ec53842_526_1_7804 s genericMarker))) (ec53842_526_1_8576 s p ec53842_526_1_4888 Bool.false (nat_lit 99) (ec53842_526_1_8580 s p (ec53842_526_1_6790 s) (ec53842_526_1_6756 s) ec53842_526_1_2093 ec53842_526_1_4331 (ec53842_526_1_8568 s p (nat_lit 1) (ec53842_526_1_6790 s) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4835703278458516699086856004400)) (ec53842_526_1_9474 s p)) (ec53842_526_1_8577 s p ec53842_526_1_1804 (ec53842_526_1_6634 s) ec53842_526_1_2915 ec53842_526_1_2685 (ec53842_526_1_8567 s p ec53842_526_1_1130 ec53842_526_1_1804 (ec53842_526_1_7951 s p) (ec53842_526_1_9308 s p)) (ec53842_526_1_8567 s p ec53842_526_1_587 (ec53842_526_1_6634 s) (ec53842_526_1_7709 s p) (ec53842_526_1_9386 s p))) (ec53842_526_1_7036 s (ec53842_526_1_6743 s (ec53842_526_1_6942 s (ec53842_526_1_7478 s genericMarker)))))))

private theorem ec53842_526_1_10137 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8570 s p) ec53842_526_1_6031 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8570 s p) (Nat.add ec53842_526_1_6059 ec53842_526_1_6031) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) ↦ ec53842_526_1_8579 s p ec53842_526_1_6059 ec53842_526_1_6031 Bool.true Bool.true (ec53842_526_1_10127 s genericMarker p)

private theorem ec53842_526_1_10149 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_9084 s p b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec53842_526_1_6483 s))) (Nat.mul (nat_lit 10) ec53842_526_1_5246) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9091 s p b inst (ec53842_526_1_6483 s) ec53842_526_1_5246 (nat_lit 10) (ec53842_526_1_10121 s p b inst)

private theorem ec53842_526_1_10160 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53842_526_1_7347 s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_4466 ec53842_526_1_3208) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9085 s p b inst ec53842_526_1_3208 (ec53842_526_1_7347 s p) (ec53842_526_1_8913 s p b inst) (ec53842_526_1_10119 s p b inst)

private theorem ec53842_526_1_10161 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst)) (ec53842_526_1_7347 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_4466 ec53842_526_1_3208) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9086 s p b inst ec53842_526_1_3208 (ec53842_526_1_7347 s p) (ec53842_526_1_8913 s p b inst) (ec53842_526_1_10119 s p b inst)

private theorem ec53842_526_1_10162 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst) ec53842_526_1_3208 (ec53842_526_1_8913 s p b inst) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9082 s p b inst ec53842_526_1_3208 (ec53842_526_1_7347 s p) (ec53842_526_1_8913 s p b inst) (ec53842_526_1_10119 s p b inst)

private theorem ec53842_526_1_10177 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_9084 s p b inst) (ec53842_526_1_6503 s) ec53842_526_1_4763 → @LT.lt Real Real.instLT (ec53842_526_1_6643 s) (ec53842_526_1_6503 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_5263 ec53842_526_1_4763) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9092 s p b inst (ec53842_526_1_6643 s) (ec53842_526_1_6503 s) ec53842_526_1_5263 ec53842_526_1_4763 (ec53842_526_1_10149 s p b inst)

private theorem ec53842_526_1_10188 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_9084 s p b inst) (ec53842_526_1_7346 s p) ec53842_526_1_5381 → @Eq Real (ec53842_526_1_7346 s p) (ec53842_526_1_7347 s p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_5226 ec53842_526_1_5381) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9087 s p b inst (ec53842_526_1_7347 s p) (ec53842_526_1_7346 s p) ec53842_526_1_5226 ec53842_526_1_5381 (ec53842_526_1_10160 s p b inst)

private theorem ec53842_526_1_10203 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53842_526_1_6885 b inst)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_4466 ec53842_526_1_3092) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9085 s p b inst ec53842_526_1_3092 (ec53842_526_1_6885 b inst) (ec53842_526_1_8903 s p b inst) (ec53842_526_1_10162 s p b inst)

private theorem ec53842_526_1_10204 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst)) (ec53842_526_1_6885 b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_4466 ec53842_526_1_3092) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9086 s p b inst ec53842_526_1_3092 (ec53842_526_1_6885 b inst) (ec53842_526_1_8903 s p b inst) (ec53842_526_1_10162 s p b inst)

private theorem ec53842_526_1_10205 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst) ec53842_526_1_3092 (ec53842_526_1_8903 s p b inst) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9082 s p b inst ec53842_526_1_3092 (ec53842_526_1_6885 b inst) (ec53842_526_1_8903 s p b inst) (ec53842_526_1_10162 s p b inst)

private theorem ec53842_526_1_10212 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), @LE.le Real Real.instLE (ec53842_526_1_6789 s) (ec53842_526_1_6932 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_5370 ec53842_526_1_5392) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9090 s p b inst (ec53842_526_1_6789 s) (ec53842_526_1_6932 s) ec53842_526_1_5370 ec53842_526_1_5392 (ec53842_526_1_9085 s p b inst ec53842_526_1_3901 (ec53842_526_1_6789 s) (ec53842_526_1_9035 s p b inst) (ec53842_526_1_9708 s p b inst)) (ec53842_526_1_9086 s p b inst ec53842_526_1_4048 (ec53842_526_1_6932 s) (ec53842_526_1_9048 s p b inst) (ec53842_526_1_9655 s p b inst))

private theorem ec53842_526_1_10219 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_9084 s p b inst) (ec53842_526_1_6728 s) ec53842_526_1_5425 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_9084 s p b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6885 b inst) (ec53842_526_1_6728 s)) (Nat.add ec53842_526_1_5186 ec53842_526_1_5425) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9089 s p b inst (ec53842_526_1_6885 b inst) (ec53842_526_1_6728 s) ec53842_526_1_5186 ec53842_526_1_5425 (ec53842_526_1_10204 s p b inst)

private theorem ec53842_526_1_10220 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_9084 s p b inst) (ec53842_526_1_6803 b inst) ec53842_526_1_5323 → @Eq Real (ec53842_526_1_6803 b inst) (ec53842_526_1_6885 b inst) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_5188 ec53842_526_1_5323) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9087 s p b inst (ec53842_526_1_6885 b inst) (ec53842_526_1_6803 b inst) ec53842_526_1_5188 ec53842_526_1_5323 (ec53842_526_1_10203 s p b inst)

private theorem ec53842_526_1_10228 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53842_526_1_6679 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_4466 ec53842_526_1_3022) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9085 s p b inst ec53842_526_1_3022 (ec53842_526_1_6679 s) (ec53842_526_1_8893 s p b inst) (ec53842_526_1_10205 s p b inst)

private theorem ec53842_526_1_10229 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst)) (ec53842_526_1_6679 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_4466 ec53842_526_1_3022) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9086 s p b inst ec53842_526_1_3022 (ec53842_526_1_6679 s) (ec53842_526_1_8893 s p b inst) (ec53842_526_1_10205 s p b inst)

private theorem ec53842_526_1_10230 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst) ec53842_526_1_3022 (ec53842_526_1_8893 s p b inst) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9082 s p b inst ec53842_526_1_3022 (ec53842_526_1_6679 s) (ec53842_526_1_8893 s p b inst) (ec53842_526_1_10205 s p b inst)

private theorem ec53842_526_1_10242 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_5370 ec53842_526_1_5392) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10212 s p b inst (ec53842_526_1_7854 s (ec53842_526_1_656 (ec53842_526_1_7337 s) (Nat.add ec53842_526_1_2665 ec53842_526_1_1208) (ec53842_526_1_6607 s) (ec53842_526_1_6747 s) ec53842_526_1_689 ec53842_526_1_1200 (ec53842_526_1_8553 s) (ec53842_526_1_7948 s) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (ec53842_526_1_7427 s ec53842_526_1_2665 ec53842_526_1_1208 Bool.false Bool.false (ec53842_526_1_9024 s) (ec53842_526_1_7424 s ec53842_526_1_669 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_953 (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec53842_526_1_7367 s) ec53842_526_1_563 ec53842_526_1_953 (ec53842_526_1_8236 s)) (ec53842_526_1_7433 s) ec53842_526_1_6295))))

private theorem ec53842_526_1_10248 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_9084 s p b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec53842_526_1_6679 s))) (Nat.mul (nat_lit 65536) ec53842_526_1_5167) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9091 s p b inst (ec53842_526_1_6679 s) ec53842_526_1_5167 (nat_lit 65536) (ec53842_526_1_10228 s p b inst)

private theorem ec53842_526_1_10253 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53842_526_1_7266 s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_4466 ec53842_526_1_2865) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9085 s p b inst ec53842_526_1_2865 (ec53842_526_1_7266 s p) (ec53842_526_1_8788 s p b inst) (ec53842_526_1_10230 s p b inst)

private theorem ec53842_526_1_10254 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst) ec53842_526_1_2865 (ec53842_526_1_8788 s p b inst) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9082 s p b inst ec53842_526_1_2865 (ec53842_526_1_7266 s p) (ec53842_526_1_8788 s p b inst) (ec53842_526_1_10230 s p b inst)

private theorem ec53842_526_1_10255 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst)) (ec53842_526_1_7266 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_4466 ec53842_526_1_2865) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9086 s p b inst ec53842_526_1_2865 (ec53842_526_1_7266 s p) (ec53842_526_1_8788 s p b inst) (ec53842_526_1_10230 s p b inst)

private theorem ec53842_526_1_10259 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.mul (Nat.succ (nat_lit 1638399)) ec53842_526_1_6014) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9093 s p b inst ec53842_526_1_6014 Bool.false (nat_lit 1638399) (ec53842_526_1_10242 s p b inst)

private theorem ec53842_526_1_10263 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_9084 s p b inst) (ec53842_526_1_6704 s) ec53842_526_1_5735 → @LT.lt Real Real.instLT (ec53842_526_1_6892 s) (ec53842_526_1_6704 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_5192 ec53842_526_1_5735) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9092 s p b inst (ec53842_526_1_6892 s) (ec53842_526_1_6704 s) ec53842_526_1_5192 ec53842_526_1_5735 (ec53842_526_1_10248 s p b inst)

private theorem ec53842_526_1_10264 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_6042 ec53842_526_1_6056) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9094 s p b inst ec53842_526_1_6042 ec53842_526_1_6056 Bool.false Bool.false (ec53842_526_1_9093 s p b inst ec53842_526_1_6040 Bool.false (nat_lit 1638399) (ec53842_526_1_9095 s p b inst (ec53842_526_1_6728 s) (ec53842_526_1_6721 s) ec53842_526_1_5417 ec53842_526_1_5447 (ec53842_526_1_9085 s p b inst ec53842_526_1_4154 (ec53842_526_1_6728 s) (ec53842_526_1_9059 s p b inst) (ec53842_526_1_9583 s p b inst)) (ec53842_526_1_9086 s p b inst ec53842_526_1_4214 (ec53842_526_1_6721 s) (ec53842_526_1_9062 s p b inst) (ec53842_526_1_9543 s p b inst)) (ec53842_526_1_6617 s))) (ec53842_526_1_9093 s p b inst ec53842_526_1_6049 Bool.false (nat_lit 1638399) (ec53842_526_1_9087 s p b inst (ec53842_526_1_6987 s p) (ec53842_526_1_6922 s p) ec53842_526_1_5483 ec53842_526_1_5472 (ec53842_526_1_9085 s p b inst ec53842_526_1_4340 (ec53842_526_1_6987 s p) (ec53842_526_1_9073 s p b inst) (ec53842_526_1_9350 s p b inst)) (ec53842_526_1_9086 s p b inst ec53842_526_1_4288 (ec53842_526_1_6922 s p) (ec53842_526_1_9064 s p b inst) (ec53842_526_1_9489 s p b inst)) (ec53842_526_1_6967 s p)))

private theorem ec53842_526_1_10281 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) ec53842_526_1_5844 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_6018 ec53842_526_1_5844) (Bool.or Bool.false Bool.true) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9094 s p b inst ec53842_526_1_6018 ec53842_526_1_5844 Bool.false Bool.true (ec53842_526_1_10259 s p b inst)

private theorem ec53842_526_1_10288 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst) ec53842_526_1_2719 (ec53842_526_1_8776 s p b inst) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9082 s p b inst ec53842_526_1_2719 (ec53842_526_1_6497 s) (ec53842_526_1_8776 s p b inst) (ec53842_526_1_10254 s p b inst)

private theorem ec53842_526_1_10289 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53842_526_1_6497 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_4466 ec53842_526_1_2719) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9085 s p b inst ec53842_526_1_2719 (ec53842_526_1_6497 s) (ec53842_526_1_8776 s p b inst) (ec53842_526_1_10254 s p b inst)

private theorem ec53842_526_1_10290 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst)) (ec53842_526_1_6497 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_4466 ec53842_526_1_2719) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9086 s p b inst ec53842_526_1_2719 (ec53842_526_1_6497 s) (ec53842_526_1_8776 s p b inst) (ec53842_526_1_10254 s p b inst)

private theorem ec53842_526_1_10293 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) ec53842_526_1_6260 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_6264 ec53842_526_1_6260) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9094 s p b inst ec53842_526_1_6264 ec53842_526_1_6260 Bool.false Bool.false (ec53842_526_1_10264 s p b inst)

private theorem ec53842_526_1_10302 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8570 s p) (Nat.add ec53842_526_1_4927 ec53842_526_1_5906) (Bool.or Bool.true Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8579 s p ec53842_526_1_4927 ec53842_526_1_5906 Bool.true Bool.false (ec53842_526_1_8579 s p ec53842_526_1_2571 ec53842_526_1_4181 Bool.true Bool.true (ec53842_526_1_8576 s p ec53842_526_1_2359 Bool.true (nat_lit 1208925819614629173657599999789) (ec53842_526_1_8578 s p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 (nat_lit 0) ec53842_526_1_2220 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53842_526_1_8570 s p)) (ec53842_526_1_9475 s p) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec53842_526_1_8576 s p ec53842_526_1_4086 Bool.true (nat_lit 2) (ec53842_526_1_8578 s p ec53842_526_1_1818 ec53842_526_1_569 ec53842_526_1_2600 ec53842_526_1_2308 (ec53842_526_1_8574 s p ec53842_526_1_1638 ec53842_526_1_2498 (nat_lit 100) (ec53842_526_1_8568 s p ec53842_526_1_493 ec53842_526_1_1638 (ec53842_526_1_7659 s p) (ec53842_526_1_9412 s p))) (ec53842_526_1_8583 s p (nat_lit 70) (ec53842_526_1_9475 s p)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2))) (ec53842_526_1_8579 s p ec53842_526_1_4584 ec53842_526_1_5507 Bool.false Bool.false (ec53842_526_1_8576 s p ec53842_526_1_4505 Bool.false (nat_lit 99) (ec53842_526_1_8580 s p (ec53842_526_1_6634 s) (ec53842_526_1_6674 s) ec53842_526_1_2651 ec53842_526_1_3178 (ec53842_526_1_8568 s p ec53842_526_1_587 (ec53842_526_1_6634 s) (ec53842_526_1_7709 s p) (ec53842_526_1_9386 s p)) (ec53842_526_1_8573 s p (ec53842_526_1_6523 s) ec53842_526_1_3063 (nat_lit 10000) (ec53842_526_1_9252 s p)) (ec53842_526_1_6958 s))) (ec53842_526_1_8579 s p ec53842_526_1_4645 ec53842_526_1_4238 Bool.false Bool.false (ec53842_526_1_8576 s p ec53842_526_1_4545 Bool.false (nat_lit 99) (ec53842_526_1_8582 s p (ec53842_526_1_6732 s) (ec53842_526_1_6649 s) ec53842_526_1_3215 ec53842_526_1_2718 (ec53842_526_1_8574 s p (ec53842_526_1_6523 s) ec53842_526_1_3087 (nat_lit 20000) (ec53842_526_1_8568 s p ec53842_526_1_1476 (ec53842_526_1_6523 s) (ec53842_526_1_8129 s p) (ec53842_526_1_9192 s p))) (ec53842_526_1_8567 s p ec53842_526_1_944 (ec53842_526_1_6649 s) (ec53842_526_1_7856 s p) (ec53842_526_1_9348 s p)) (ec53842_526_1_6962 s))) (ec53842_526_1_8576 s p ec53842_526_1_4159 Bool.false (nat_lit 99) (ec53842_526_1_8580 s p (ec53842_526_1_6862 s) (ec53842_526_1_6790 s) ec53842_526_1_2943 ec53842_526_1_2117 (ec53842_526_1_8568 s p ec53842_526_1_1316 (ec53842_526_1_6862 s) (ec53842_526_1_7973 s p) (ec53842_526_1_9253 s p)) (ec53842_526_1_8567 s p (nat_lit 1) (ec53842_526_1_6790 s) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4835703278458516699086856004400)) (ec53842_526_1_9474 s p)) (ec53842_526_1_8679 s)))))

private theorem ec53842_526_1_10307 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8570 s p) ec53842_526_1_6263 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8570 s p) (Nat.add ec53842_526_1_6103 ec53842_526_1_6263) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8579 s p ec53842_526_1_6103 ec53842_526_1_6263 Bool.true Bool.true (ec53842_526_1_10302 s p)

private theorem ec53842_526_1_10312 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_9084 s p b inst) (ec53842_526_1_6483 s) ec53842_526_1_5245 → @Eq Real (ec53842_526_1_6497 s) (ec53842_526_1_6483 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_5113 ec53842_526_1_5245) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9095 s p b inst (ec53842_526_1_6497 s) (ec53842_526_1_6483 s) ec53842_526_1_5113 ec53842_526_1_5245 (ec53842_526_1_10289 s p b inst)

private theorem ec53842_526_1_10317 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53842_526_1_7132 s b inst)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_4466 ec53842_526_1_2597) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9085 s p b inst ec53842_526_1_2597 (ec53842_526_1_7132 s b inst) (ec53842_526_1_8741 s p b inst) (ec53842_526_1_10288 s p b inst)

private theorem ec53842_526_1_10318 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst) ec53842_526_1_2597 (ec53842_526_1_8741 s p b inst) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9082 s p b inst ec53842_526_1_2597 (ec53842_526_1_7132 s b inst) (ec53842_526_1_8741 s p b inst) (ec53842_526_1_10288 s p b inst)

private theorem ec53842_526_1_10319 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst)) (ec53842_526_1_7132 s b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_4466 ec53842_526_1_2597) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9086 s p b inst ec53842_526_1_2597 (ec53842_526_1_7132 s b inst) (ec53842_526_1_8741 s p b inst) (ec53842_526_1_10288 s p b inst)

private theorem ec53842_526_1_10329 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_9084 s p b inst) (ec53842_526_1_6497 s) ec53842_526_1_5112 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_9084 s p b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_7132 s b inst) (ec53842_526_1_6497 s)) (Nat.add ec53842_526_1_5089 ec53842_526_1_5112) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9089 s p b inst (ec53842_526_1_7132 s b inst) (ec53842_526_1_6497 s) ec53842_526_1_5089 ec53842_526_1_5112 (ec53842_526_1_10319 s p b inst)

private theorem ec53842_526_1_10330 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_9084 s p b inst) (ec53842_526_1_7156 s b inst) ec53842_526_1_5299 → @Eq Real (ec53842_526_1_7132 s b inst) (ec53842_526_1_7156 s b inst) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_5094 ec53842_526_1_5299) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9095 s p b inst (ec53842_526_1_7132 s b inst) (ec53842_526_1_7156 s b inst) ec53842_526_1_5094 ec53842_526_1_5299 (ec53842_526_1_10317 s p b inst)

private theorem ec53842_526_1_10337 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst) ec53842_526_1_2505 (ec53842_526_1_8709 s p b inst) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9082 s p b inst ec53842_526_1_2505 (ec53842_526_1_6536 s) (ec53842_526_1_8709 s p b inst) (ec53842_526_1_10318 s p b inst)

private theorem ec53842_526_1_10338 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst)) (ec53842_526_1_6536 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_4466 ec53842_526_1_2505) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9086 s p b inst ec53842_526_1_2505 (ec53842_526_1_6536 s) (ec53842_526_1_8709 s p b inst) (ec53842_526_1_10318 s p b inst)

private theorem ec53842_526_1_10339 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53842_526_1_6536 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_4466 ec53842_526_1_2505) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9085 s p b inst ec53842_526_1_2505 (ec53842_526_1_6536 s) (ec53842_526_1_8709 s p b inst) (ec53842_526_1_10318 s p b inst)

private theorem ec53842_526_1_10357 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_9084 s p b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1024) (ec53842_526_1_6536 s))) (Nat.mul (nat_lit 1024) ec53842_526_1_5065) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9091 s p b inst (ec53842_526_1_6536 s) ec53842_526_1_5065 (nat_lit 1024) (ec53842_526_1_10339 s p b inst)

private theorem ec53842_526_1_10358 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_9084 s p b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (ec53842_526_1_6536 s)) (Nat.mul (nat_lit 100) ec53842_526_1_5066) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9096 s p b inst (ec53842_526_1_6536 s) ec53842_526_1_5066 (nat_lit 100) (ec53842_526_1_10338 s p b inst)

private theorem ec53842_526_1_10359 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_9084 s p b inst) ec53842_526_1_512 ec53842_526_1_4567 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_9084 s p b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6536 s) ec53842_526_1_512) (Nat.add ec53842_526_1_5066 ec53842_526_1_4567) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9089 s p b inst (ec53842_526_1_6536 s) ec53842_526_1_512 ec53842_526_1_5066 ec53842_526_1_4567 (ec53842_526_1_10338 s p b inst)

private theorem ec53842_526_1_10363 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst) ec53842_526_1_2292 (ec53842_526_1_8667 s p b inst) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9082 s p b inst ec53842_526_1_2292 (ec53842_526_1_7353 s p) (ec53842_526_1_8667 s p b inst) (ec53842_526_1_10337 s p b inst)

private theorem ec53842_526_1_10364 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53842_526_1_7353 s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_4466 ec53842_526_1_2292) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9085 s p b inst ec53842_526_1_2292 (ec53842_526_1_7353 s p) (ec53842_526_1_8667 s p b inst) (ec53842_526_1_10337 s p b inst)

private theorem ec53842_526_1_10365 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst)) (ec53842_526_1_7353 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_4466 ec53842_526_1_2292) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9086 s p b inst ec53842_526_1_2292 (ec53842_526_1_7353 s p) (ec53842_526_1_8667 s p b inst) (ec53842_526_1_10337 s p b inst)

private theorem ec53842_526_1_10369 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), @Eq Real (ec53842_526_1_6569 b inst) (ec53842_526_1_6646 b inst) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_5260 ec53842_526_1_5407) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10095 s p b inst (ec53842_526_1_9086 s p b inst ec53842_526_1_4084 (ec53842_526_1_6646 b inst) (ec53842_526_1_9056 s p b inst) (ec53842_526_1_9616 s p b inst))

private theorem ec53842_526_1_10370 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_5260 ec53842_526_1_5407) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10369 s p b inst (ec53842_526_1_6614 b inst)

private theorem ec53842_526_1_10379 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_9084 s p b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53842_526_1_6730 s))) ec53842_526_1_5095 :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec53842_526_1_9084 s p b inst) (ec53842_526_1_6730 s) ec53842_526_1_5095 (ec53842_526_1_10358 s p b inst)

private theorem ec53842_526_1_10380 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_9084 s p b inst) (ec53842_526_1_6987 s p) ec53842_526_1_5485 → @LT.lt Real Real.instLT (ec53842_526_1_6627 s) (ec53842_526_1_6987 s p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_5093 ec53842_526_1_5485) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9092 s p b inst (ec53842_526_1_6627 s) (ec53842_526_1_6987 s p) ec53842_526_1_5093 ec53842_526_1_5485 (ec53842_526_1_10357 s p b inst)

private theorem ec53842_526_1_10388 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_9084 s p b inst) (ec53842_526_1_7359 s p) ec53842_526_1_5137 → @Eq Real (ec53842_526_1_7353 s p) (ec53842_526_1_7359 s p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_5050 ec53842_526_1_5137) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9095 s p b inst (ec53842_526_1_7353 s p) (ec53842_526_1_7359 s p) ec53842_526_1_5050 ec53842_526_1_5137 (ec53842_526_1_10364 s p b inst)

private theorem ec53842_526_1_10391 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.mul (Nat.succ (nat_lit 24)) ec53842_526_1_5992) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9093 s p b inst ec53842_526_1_5992 Bool.false (nat_lit 24) (ec53842_526_1_10370 s p b inst)

private theorem ec53842_526_1_10394 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst) ec53842_526_1_2248 (ec53842_526_1_8624 s p b inst) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9082 s p b inst ec53842_526_1_2248 (ec53842_526_1_7251 s b inst) (ec53842_526_1_8624 s p b inst) (ec53842_526_1_10363 s p b inst)

private theorem ec53842_526_1_10395 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst)) (ec53842_526_1_7251 s b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_4466 ec53842_526_1_2248) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9086 s p b inst ec53842_526_1_2248 (ec53842_526_1_7251 s b inst) (ec53842_526_1_8624 s p b inst) (ec53842_526_1_10363 s p b inst)

private theorem ec53842_526_1_10396 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53842_526_1_7251 s b inst)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_4466 ec53842_526_1_2248) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9085 s p b inst ec53842_526_1_2248 (ec53842_526_1_7251 s b inst) (ec53842_526_1_8624 s p b inst) (ec53842_526_1_10363 s p b inst)

private theorem ec53842_526_1_10400 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_9084 s p b inst) (ec53842_526_1_6600 s) ec53842_526_1_4930 → @Eq Real (ec53842_526_1_6600 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53842_526_1_6730 s)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_5095 ec53842_526_1_4930) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9087 s p b inst (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53842_526_1_6730 s)) (ec53842_526_1_6600 s) ec53842_526_1_5095 ec53842_526_1_4930 (ec53842_526_1_10379 s p b inst)

private theorem ec53842_526_1_10412 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) ec53842_526_1_6216 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_6001 ec53842_526_1_6216) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9094 s p b inst ec53842_526_1_6001 ec53842_526_1_6216 Bool.false Bool.false (ec53842_526_1_10391 s p b inst)

private theorem ec53842_526_1_10413 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_9084 s p b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_7132 s b inst) (ec53842_526_1_6497 s)) ec53842_526_1_5876 → @Eq Real (ec53842_526_1_7251 s b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_7132 s b inst) (ec53842_526_1_6497 s)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_5007 ec53842_526_1_5876) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9095 s p b inst (ec53842_526_1_7251 s b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_7132 s b inst) (ec53842_526_1_6497 s)) ec53842_526_1_5007 ec53842_526_1_5876 (ec53842_526_1_10396 s p b inst)

private theorem ec53842_526_1_10414 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_9084 s p b inst) (ec53842_526_1_7353 s p) ec53842_526_1_5038 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_9084 s p b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_7251 s b inst) (ec53842_526_1_7353 s p)) (Nat.add ec53842_526_1_4989 ec53842_526_1_5038) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9089 s p b inst (ec53842_526_1_7251 s b inst) (ec53842_526_1_7353 s p) ec53842_526_1_4989 ec53842_526_1_5038 (ec53842_526_1_10395 s p b inst)

private theorem ec53842_526_1_10418 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst)) (ec53842_526_1_7662 s p b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_4466 ec53842_526_1_2009) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9086 s p b inst ec53842_526_1_2009 (ec53842_526_1_7662 s p b inst) (ec53842_526_1_8391 s b inst) (ec53842_526_1_10394 s p b inst)

private theorem ec53842_526_1_10419 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst) ec53842_526_1_2009 (ec53842_526_1_8391 s b inst) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9082 s p b inst ec53842_526_1_2009 (ec53842_526_1_7662 s p b inst) (ec53842_526_1_8391 s b inst) (ec53842_526_1_10394 s p b inst)

private theorem ec53842_526_1_10420 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53842_526_1_7662 s p b inst)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_4466 ec53842_526_1_2009) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9085 s p b inst ec53842_526_1_2009 (ec53842_526_1_7662 s p b inst) (ec53842_526_1_8391 s b inst) (ec53842_526_1_10394 s p b inst)

private theorem ec53842_526_1_10427 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_9084 s p b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6885 b inst) (ec53842_526_1_6728 s)) (Nat.add ec53842_526_1_5186 ec53842_526_1_5425) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10219 s p b inst (ec53842_526_1_9086 s p b inst ec53842_526_1_4154 (ec53842_526_1_6728 s) (ec53842_526_1_9059 s p b inst) (ec53842_526_1_9583 s p b inst))

private theorem ec53842_526_1_10436 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_9084 s p b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_7251 s b inst) (ec53842_526_1_7353 s p)) ec53842_526_1_5824 → @Eq Real (ec53842_526_1_7662 s p b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_7251 s b inst) (ec53842_526_1_7353 s p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_4949 ec53842_526_1_5824) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9095 s p b inst (ec53842_526_1_7662 s p b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_7251 s b inst) (ec53842_526_1_7353 s p)) ec53842_526_1_4949 ec53842_526_1_5824 (ec53842_526_1_10420 s p b inst)

private theorem ec53842_526_1_10437 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst) ec53842_526_1_1939 (ec53842_526_1_8269 s b inst) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9082 s p b inst ec53842_526_1_1939 (ec53842_526_1_6600 s) (ec53842_526_1_8269 s b inst) (ec53842_526_1_10419 s p b inst)

private theorem ec53842_526_1_10438 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst)) (ec53842_526_1_6600 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_4466 ec53842_526_1_1939) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9086 s p b inst ec53842_526_1_1939 (ec53842_526_1_6600 s) (ec53842_526_1_8269 s b inst) (ec53842_526_1_10419 s p b inst)

private theorem ec53842_526_1_10439 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53842_526_1_6600 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_4466 ec53842_526_1_1939) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9085 s p b inst ec53842_526_1_1939 (ec53842_526_1_6600 s) (ec53842_526_1_8269 s b inst) (ec53842_526_1_10419 s p b inst)

private theorem ec53842_526_1_10455 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_9084 s p b inst) (ec53842_526_1_6822 s) ec53842_526_1_4891 → @Eq Real (ec53842_526_1_6822 s) (ec53842_526_1_6600 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_4932 ec53842_526_1_4891) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9087 s p b inst (ec53842_526_1_6600 s) (ec53842_526_1_6822 s) ec53842_526_1_4932 ec53842_526_1_4891 (ec53842_526_1_10439 s p b inst)

private theorem ec53842_526_1_10456 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst)) (ec53842_526_1_6822 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_4466 ec53842_526_1_1780) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9086 s p b inst ec53842_526_1_1780 (ec53842_526_1_6822 s) (ec53842_526_1_8188 s b inst) (ec53842_526_1_10437 s p b inst)

private theorem ec53842_526_1_10457 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53842_526_1_6822 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_4466 ec53842_526_1_1780) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9085 s p b inst ec53842_526_1_1780 (ec53842_526_1_6822 s) (ec53842_526_1_8188 s b inst) (ec53842_526_1_10437 s p b inst)

private theorem ec53842_526_1_10458 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst) ec53842_526_1_1780 (ec53842_526_1_8188 s b inst) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9082 s p b inst ec53842_526_1_1780 (ec53842_526_1_6822 s) (ec53842_526_1_8188 s b inst) (ec53842_526_1_10437 s p b inst)

private theorem ec53842_526_1_10462 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), @LT.lt Real Real.instLT (ec53842_526_1_6627 s) (ec53842_526_1_6987 s p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_5093 ec53842_526_1_5485) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10380 s p b inst (ec53842_526_1_9490 s p b inst)

private theorem ec53842_526_1_10464 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8334 s p) (Nat.add ec53842_526_1_5948 ec53842_526_1_6009) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) ↦ ec53842_526_1_8356 s p ec53842_526_1_5948 ec53842_526_1_6009 Bool.true Bool.true (ec53842_526_1_8356 s p ec53842_526_1_4350 ec53842_526_1_5662 Bool.false Bool.true (ec53842_526_1_8344 s p ec53842_526_1_4277 Bool.false (nat_lit 99) (ec53842_526_1_8339 s p (ec53842_526_1_6732 s) (ec53842_526_1_6649 s) ec53842_526_1_2839 ec53842_526_1_2527 (ec53842_526_1_8359 s p (ec53842_526_1_6523 s) ec53842_526_1_2758 (nat_lit 20000) (ec53842_526_1_8331 s p ec53842_526_1_1080 (ec53842_526_1_6523 s) (ec53842_526_1_7720 s p) (ec53842_526_1_9190 s p))) (ec53842_526_1_8333 s p ec53842_526_1_641 (ec53842_526_1_6649 s) (ec53842_526_1_7563 s p) (ec53842_526_1_9279 s p)) (ec53842_526_1_6962 s))) (ec53842_526_1_8356 s p ec53842_526_1_4239 ec53842_526_1_5032 Bool.false Bool.true (ec53842_526_1_8344 s p ec53842_526_1_4136 Bool.false (nat_lit 99) (ec53842_526_1_8339 s p (ec53842_526_1_7130 s p) (ec53842_526_1_7103 s p) ec53842_526_1_2028 ec53842_526_1_2983 (ec53842_526_1_8331 s p ec53842_526_1_158 (ec53842_526_1_7130 s p) ec53842_526_1_878 (ec53842_526_1_9361 s p)) (ec53842_526_1_8333 s p ec53842_526_1_1484 (ec53842_526_1_7103 s p) (ec53842_526_1_7947 s p) (ec53842_526_1_9102 s p)) (ec53842_526_1_8924 s p))) (ec53842_526_1_8344 s p ec53842_526_1_4966 Bool.true (nat_lit 799999) (ec53842_526_1_8353 s p (ec53842_526_1_6870 s) (ec53842_526_1_6686 s) ec53842_526_1_2963 ec53842_526_1_4038 (ec53842_526_1_8359 s p (ec53842_526_1_6726 s) ec53842_526_1_2826 (nat_lit 65536) (ec53842_526_1_8331 s p ec53842_526_1_1291 (ec53842_526_1_6726 s) (ec53842_526_1_7859 s p) (ec53842_526_1_9151 s p))) (ec53842_526_1_8350 s p (ec53842_526_1_6523 s) ec53842_526_1_512 ec53842_526_1_2715 ec53842_526_1_2092 (ec53842_526_1_9238 s p) (ec53842_526_1_8382 s p (nat_lit 1048576) (ec53842_526_1_9405 s p))) (ec53842_526_1_7804 s genericMarker))))) (ec53842_526_1_9948 s genericMarker p)

private theorem ec53842_526_1_10466 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), @Eq Real (ec53842_526_1_7156 s b inst) (ec53842_526_1_7172 s b inst) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_5300 ec53842_526_1_5338) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9888 s p b inst (ec53842_526_1_9086 s p b inst ec53842_526_1_3700 (ec53842_526_1_7172 s b inst) (ec53842_526_1_9021 s p b inst) (ec53842_526_1_9724 s p b inst))

private theorem ec53842_526_1_10467 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_9084 s p b inst) (ec53842_526_1_7662 s p b inst) ec53842_526_1_4961 → @LT.lt Real Real.instLT (ec53842_526_1_6822 s) (ec53842_526_1_7662 s p b inst) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_4896 ec53842_526_1_4961) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9092 s p b inst (ec53842_526_1_6822 s) (ec53842_526_1_7662 s p b inst) ec53842_526_1_4896 ec53842_526_1_4961 (ec53842_526_1_10457 s p b inst)

private theorem ec53842_526_1_10468 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst)) (ec53842_526_1_6726 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_4466 ec53842_526_1_1686) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9086 s p b inst ec53842_526_1_1686 (ec53842_526_1_6726 s) (ec53842_526_1_8092 s b inst) (ec53842_526_1_10458 s p b inst)

private theorem ec53842_526_1_10469 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst) ec53842_526_1_1686 (ec53842_526_1_8092 s b inst) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9082 s p b inst ec53842_526_1_1686 (ec53842_526_1_6726 s) (ec53842_526_1_8092 s b inst) (ec53842_526_1_10458 s p b inst)

private theorem ec53842_526_1_10470 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53842_526_1_6726 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_4466 ec53842_526_1_1686) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9085 s p b inst ec53842_526_1_1686 (ec53842_526_1_6726 s) (ec53842_526_1_8092 s b inst) (ec53842_526_1_10458 s p b inst)

private theorem ec53842_526_1_10480 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), @Eq Real (ec53842_526_1_7346 s p) (ec53842_526_1_7347 s p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_5226 ec53842_526_1_5381) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10188 s p b inst (ec53842_526_1_9086 s p b inst ec53842_526_1_3954 (ec53842_526_1_7346 s p) (ec53842_526_1_9039 s p b inst) (ec53842_526_1_9686 s p b inst))

private theorem ec53842_526_1_10481 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_9084 s p b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec53842_526_1_6726 s))) (Nat.mul (nat_lit 65536) ec53842_526_1_4862) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9091 s p b inst (ec53842_526_1_6726 s) ec53842_526_1_4862 (nat_lit 65536) (ec53842_526_1_10470 s p b inst)

private theorem ec53842_526_1_10484 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53842_526_1_6523 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_4466 ec53842_526_1_1581) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9085 s p b inst ec53842_526_1_1581 (ec53842_526_1_6523 s) (ec53842_526_1_8005 s b inst) (ec53842_526_1_10469 s p b inst)

private theorem ec53842_526_1_10485 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst) ec53842_526_1_1581 (ec53842_526_1_8005 s b inst) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9082 s p b inst ec53842_526_1_1581 (ec53842_526_1_6523 s) (ec53842_526_1_8005 s b inst) (ec53842_526_1_10469 s p b inst)

private theorem ec53842_526_1_10486 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst)) (ec53842_526_1_6523 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_4466 ec53842_526_1_1581) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9086 s p b inst ec53842_526_1_1581 (ec53842_526_1_6523 s) (ec53842_526_1_8005 s b inst) (ec53842_526_1_10469 s p b inst)

private theorem ec53842_526_1_10487 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_5300 ec53842_526_1_5338) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10466 s p b inst (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec53842_526_1_7053 s b inst) (ec53842_526_1_7055 s b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.eqComp (ec53842_526_1_7053 s b inst) (ec53842_526_1_7093 s b inst) (ec53842_526_1_7055 s b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.eqFlip (ec53842_526_1_7093 s b inst) (ec53842_526_1_7053 s b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.eqFlip (ec53842_526_1_7053 s b inst) (ec53842_526_1_7093 s b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec53842_526_1_6602 s) (ec53842_526_1_6569 b inst) (ec53842_526_1_6646 b inst) (ec53842_526_1_7053 s b inst) (ec53842_526_1_7093 s b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec53842_526_1_6685 s (ec53842_526_1_6569 b inst)) (ec53842_526_1_7053 s b inst) (ec53842_526_1_7155 s b inst) (ec53842_526_1_6661 s (ec53842_526_1_6569 b inst) (ec53842_526_1_6792 s) (ec53842_526_1_6777 b inst) (ec53842_526_1_7155 s b inst) (ec53842_526_1_6741 s) (ec53842_526_1_6629 b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec53842_526_1_6569 b inst) (ec53842_526_1_6792 s) ec53842_526_1_335 (ec53842_526_1_6792 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec53842_526_1_6792 s)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec53842_526_1_6569 b inst) (ec53842_526_1_6602 s) (ec53842_526_1_6777 b inst) (ec53842_526_1_6792 s) (ec53842_526_1_7155 s b inst) (ec53842_526_1_6629 b inst) (ec53842_526_1_6741 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec53842_526_1_6569 b inst) ec53842_526_1_335 (ec53842_526_1_6792 s) (ec53842_526_1_6792 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec53842_526_1_6792 s))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec53842_526_1_7093 s b inst)) (ec53842_526_1_6614 b inst)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec53842_526_1_6646 b inst) (ec53842_526_1_6602 s) (ec53842_526_1_6513 s) (ec53842_526_1_7093 s b inst) (ec53842_526_1_7055 s b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec53842_526_1_6805 b inst (ec53842_526_1_6602 s)) (ec53842_526_1_7093 s b inst) (ec53842_526_1_7207 s b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec53842_526_1_6646 b inst) (ec53842_526_1_6602 s) (ec53842_526_1_6816 b inst) (ec53842_526_1_6792 s) (ec53842_526_1_7207 s b inst) (ec53842_526_1_6801 b inst) (ec53842_526_1_6741 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec53842_526_1_6602 s) (ec53842_526_1_6816 b inst) ec53842_526_1_335 (ec53842_526_1_6816 b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec53842_526_1_6816 b inst)))) (ec53842_526_1_6661 s (ec53842_526_1_6646 b inst) (ec53842_526_1_6792 s) (ec53842_526_1_6816 b inst) (ec53842_526_1_7207 s b inst) (ec53842_526_1_6741 s) (ec53842_526_1_6801 b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec53842_526_1_6602 s) ec53842_526_1_335 (ec53842_526_1_6816 b inst) (ec53842_526_1_6816 b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec53842_526_1_6816 b inst))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec53842_526_1_7055 s b inst)) (ec53842_526_1_6541 s))))

private theorem ec53842_526_1_10492 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_5226 ec53842_526_1_5381) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10480 s p b inst (ec53842_526_1_9053 s p)

private theorem ec53842_526_1_10498 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_9084 s p b inst) (ec53842_526_1_6686 s) ec53842_526_1_5661 → @LT.lt Real Real.instLT (ec53842_526_1_6870 s) (ec53842_526_1_6686 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_4885 ec53842_526_1_5661) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9092 s p b inst (ec53842_526_1_6870 s) (ec53842_526_1_6686 s) ec53842_526_1_4885 ec53842_526_1_5661 (ec53842_526_1_10481 s p b inst)

private theorem ec53842_526_1_10500 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_9084 s p b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 12000) (ec53842_526_1_6523 s))) (Nat.mul (nat_lit 12000) ec53842_526_1_4837) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9105 s p b inst (nat_lit 12000) (ec53842_526_1_10484 s p b inst)

private theorem ec53842_526_1_10501 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_9084 s p b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5000) (ec53842_526_1_6523 s))) (Nat.mul (nat_lit 5000) ec53842_526_1_4837) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9105 s p b inst (nat_lit 5000) (ec53842_526_1_10484 s p b inst)

private theorem ec53842_526_1_10502 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_9084 s p b inst) ec53842_526_1_512 ec53842_526_1_4567 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_9084 s p b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6523 s) ec53842_526_1_512) (Nat.add ec53842_526_1_4836 ec53842_526_1_4567) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9089 s p b inst (ec53842_526_1_6523 s) ec53842_526_1_512 ec53842_526_1_4836 ec53842_526_1_4567 (ec53842_526_1_10486 s p b inst)

private theorem ec53842_526_1_10503 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.mul (Nat.succ (nat_lit 1638399)) ec53842_526_1_5974) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9093 s p b inst ec53842_526_1_5974 Bool.false (nat_lit 1638399) (ec53842_526_1_10487 s p b inst)

private theorem ec53842_526_1_10504 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53842_526_1_6687 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_4466 ec53842_526_1_1458) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9085 s p b inst ec53842_526_1_1458 (ec53842_526_1_6687 s) (ec53842_526_1_7931 s b inst) (ec53842_526_1_10485 s p b inst)

private theorem ec53842_526_1_10505 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst) ec53842_526_1_1458 (ec53842_526_1_7931 s b inst) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9082 s p b inst ec53842_526_1_1458 (ec53842_526_1_6687 s) (ec53842_526_1_7931 s b inst) (ec53842_526_1_10485 s p b inst)

private theorem ec53842_526_1_10506 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst)) (ec53842_526_1_6687 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_4466 ec53842_526_1_1458) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9086 s p b inst ec53842_526_1_1458 (ec53842_526_1_6687 s) (ec53842_526_1_7931 s b inst) (ec53842_526_1_10485 s p b inst)

private theorem ec53842_526_1_10518 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.mul (Nat.succ (nat_lit 1638399)) ec53842_526_1_5969) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9093 s p b inst ec53842_526_1_5969 Bool.false (nat_lit 1638399) (ec53842_526_1_10492 s p b inst)

private theorem ec53842_526_1_10531 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_9084 s p b inst) (ec53842_526_1_6687 s) ec53842_526_1_4809 → @Eq Real (ec53842_526_1_6687 s) (ec53842_526_1_6738 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_4856 ec53842_526_1_4809) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9087 s p b inst (ec53842_526_1_6738 s) (ec53842_526_1_6687 s) ec53842_526_1_4856 ec53842_526_1_4809 (ec53842_526_1_10501 s p b inst)

private theorem ec53842_526_1_10532 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_9084 s p b inst) (ec53842_526_1_6679 s) ec53842_526_1_5163 → @Eq Real (ec53842_526_1_6679 s) (ec53842_526_1_6711 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_4858 ec53842_526_1_5163) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9087 s p b inst (ec53842_526_1_6711 s) (ec53842_526_1_6679 s) ec53842_526_1_4858 ec53842_526_1_5163 (ec53842_526_1_10500 s p b inst)

private theorem ec53842_526_1_10533 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) ec53842_526_1_6239 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_5982 ec53842_526_1_6239) (Bool.or Bool.false Bool.true) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9094 s p b inst ec53842_526_1_5982 ec53842_526_1_6239 Bool.false Bool.true (ec53842_526_1_10503 s p b inst)

private theorem ec53842_526_1_10534 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst) ec53842_526_1_1280 (ec53842_526_1_7830 s) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9082 s p b inst ec53842_526_1_1280 (ec53842_526_1_6519 b inst) (ec53842_526_1_7830 s) (ec53842_526_1_10505 s p b inst)

private theorem ec53842_526_1_10535 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst)) (ec53842_526_1_6519 b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_4466 ec53842_526_1_1280) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9086 s p b inst ec53842_526_1_1280 (ec53842_526_1_6519 b inst) (ec53842_526_1_7830 s) (ec53842_526_1_10505 s p b inst)

private theorem ec53842_526_1_10536 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53842_526_1_6519 b inst)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_4466 ec53842_526_1_1280) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9085 s p b inst ec53842_526_1_1280 (ec53842_526_1_6519 b inst) (ec53842_526_1_7830 s) (ec53842_526_1_10505 s p b inst)

private theorem ec53842_526_1_10541 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) ec53842_526_1_5851 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_5978 ec53842_526_1_5851) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9094 s p b inst ec53842_526_1_5978 ec53842_526_1_5851 Bool.false Bool.false (ec53842_526_1_10518 s p b inst)

private theorem ec53842_526_1_10546 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_9084 s p b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 200) (ec53842_526_1_6519 b inst)) (Nat.mul (nat_lit 200) ec53842_526_1_4793) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9096 s p b inst (ec53842_526_1_6519 b inst) ec53842_526_1_4793 (nat_lit 200) (ec53842_526_1_10535 s p b inst)

private theorem ec53842_526_1_10547 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_9084 s p b inst) (ec53842_526_1_140 s) ec53842_526_1_4737 → @LE.le Real Real.instLE (ec53842_526_1_6519 b inst) (ec53842_526_1_140 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_4789 ec53842_526_1_4737) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9090 s p b inst (ec53842_526_1_6519 b inst) (ec53842_526_1_140 s) ec53842_526_1_4789 ec53842_526_1_4737 (ec53842_526_1_10536 s p b inst)

private theorem ec53842_526_1_10549 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53842_526_1_6868 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_4466 ec53842_526_1_1175) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9085 s p b inst ec53842_526_1_1175 (ec53842_526_1_6868 s) (ec53842_526_1_7673 s) (ec53842_526_1_10534 s p b inst)

private theorem ec53842_526_1_10550 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst)) (ec53842_526_1_6868 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_4466 ec53842_526_1_1175) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9086 s p b inst ec53842_526_1_1175 (ec53842_526_1_6868 s) (ec53842_526_1_7673 s) (ec53842_526_1_10534 s p b inst)

private theorem ec53842_526_1_10551 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst) ec53842_526_1_1175 (ec53842_526_1_7673 s) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9082 s p b inst ec53842_526_1_1175 (ec53842_526_1_6868 s) (ec53842_526_1_7673 s) (ec53842_526_1_10534 s p b inst)

private theorem ec53842_526_1_10556 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), @Eq Real (ec53842_526_1_7266 s p) (ec53842_526_1_7346 s p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_5383 ec53842_526_1_5148) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9087 s p b inst (ec53842_526_1_7346 s p) (ec53842_526_1_7266 s p) ec53842_526_1_5383 ec53842_526_1_5148 (ec53842_526_1_9085 s p b inst ec53842_526_1_3954 (ec53842_526_1_7346 s p) (ec53842_526_1_9039 s p b inst) (ec53842_526_1_9686 s p b inst)) (ec53842_526_1_10255 s p b inst)

private theorem ec53842_526_1_10558 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_9084 s p b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec53842_526_1_6868 s))) (Nat.mul (nat_lit 65536) ec53842_526_1_4762) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9091 s p b inst (ec53842_526_1_6868 s) ec53842_526_1_4762 (nat_lit 65536) (ec53842_526_1_10549 s p b inst)

private theorem ec53842_526_1_10559 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53842_526_1_140 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_4466 ec53842_526_1_934) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9085 s p b inst ec53842_526_1_934 (ec53842_526_1_140 s) (ec53842_526_1_7609 s) (ec53842_526_1_10551 s p b inst)

private theorem ec53842_526_1_10560 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst) ec53842_526_1_934 (ec53842_526_1_7609 s) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9082 s p b inst ec53842_526_1_934 (ec53842_526_1_140 s) (ec53842_526_1_7609 s) (ec53842_526_1_10551 s p b inst)

private theorem ec53842_526_1_10561 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst)) (ec53842_526_1_140 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_4466 ec53842_526_1_934) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9086 s p b inst ec53842_526_1_934 (ec53842_526_1_140 s) (ec53842_526_1_7609 s) (ec53842_526_1_10551 s p b inst)

private theorem ec53842_526_1_10562 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_5383 ec53842_526_1_5148) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10556 s p b inst (ec53842_526_1_7851 s p)

private theorem ec53842_526_1_10573 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_9084 s p b inst) (ec53842_526_1_6896 s) ec53842_526_1_5603 → @LT.lt Real Real.instLT (ec53842_526_1_7021 s) (ec53842_526_1_6896 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_4798 ec53842_526_1_5603) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9092 s p b inst (ec53842_526_1_7021 s) (ec53842_526_1_6896 s) ec53842_526_1_4798 ec53842_526_1_5603 (ec53842_526_1_10558 s p b inst)

private theorem ec53842_526_1_10574 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_9084 s p b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) (ec53842_526_1_140 s)) (Nat.mul (nat_lit 7) ec53842_526_1_4737) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9096 s p b inst (ec53842_526_1_140 s) ec53842_526_1_4737 (nat_lit 7) (ec53842_526_1_10561 s p b inst)

private theorem ec53842_526_1_10575 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_9084 s p b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec53842_526_1_140 s))) (Nat.mul (nat_lit 8) ec53842_526_1_4738) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9091 s p b inst (ec53842_526_1_140 s) ec53842_526_1_4738 (nat_lit 8) (ec53842_526_1_10559 s p b inst)

private theorem ec53842_526_1_10576 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.mul (Nat.succ (nat_lit 1638399)) ec53842_526_1_5953) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9093 s p b inst ec53842_526_1_5953 Bool.false (nat_lit 1638399) (ec53842_526_1_10562 s p b inst)

private theorem ec53842_526_1_10577 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53842_526_1_1638) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_4466 ec53842_526_1_671) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9085 s p b inst ec53842_526_1_671 ec53842_526_1_1638 (ec53842_526_1_7547 s) (ec53842_526_1_10560 s p b inst)

private theorem ec53842_526_1_10578 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst)) ec53842_526_1_1638 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_4466 ec53842_526_1_671) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9086 s p b inst ec53842_526_1_671 ec53842_526_1_1638 (ec53842_526_1_7547 s) (ec53842_526_1_10560 s p b inst)

private theorem ec53842_526_1_10579 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst) ec53842_526_1_671 (ec53842_526_1_7547 s) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9082 s p b inst ec53842_526_1_671 ec53842_526_1_1638 (ec53842_526_1_7547 s) (ec53842_526_1_10560 s p b inst)

private theorem ec53842_526_1_10586 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), @Eq Real (ec53842_526_1_7347 s p) (ec53842_526_1_7435 s p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_6035 ec53842_526_1_5220) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9747 s p b inst (ec53842_526_1_10161 s p b inst)

private theorem ec53842_526_1_10591 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_9084 s p b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec53842_526_1_1638) (Nat.mul (nat_lit 3) ec53842_526_1_4692) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9096 s p b inst ec53842_526_1_1638 ec53842_526_1_4692 (nat_lit 3) (ec53842_526_1_10578 s p b inst)

private theorem ec53842_526_1_10592 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_9084 s p b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec53842_526_1_1638)) (Nat.mul (nat_lit 2) ec53842_526_1_4714) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9099 s p b inst (nat_lit 2) (ec53842_526_1_10577 s p b inst)

private theorem ec53842_526_1_10593 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_9084 s p b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec53842_526_1_1638)) (Nat.mul (nat_lit 100) ec53842_526_1_4714) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9099 s p b inst (nat_lit 100) (ec53842_526_1_10577 s p b inst)

private theorem ec53842_526_1_10594 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53842_526_1_6678 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_4466 ec53842_526_1_439) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9085 s p b inst ec53842_526_1_439 (ec53842_526_1_6678 s) (ec53842_526_1_7186 s) (ec53842_526_1_10579 s p b inst)

private theorem ec53842_526_1_10595 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst)) (ec53842_526_1_6678 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_4466 ec53842_526_1_439) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9086 s p b inst ec53842_526_1_439 (ec53842_526_1_6678 s) (ec53842_526_1_7186 s) (ec53842_526_1_10579 s p b inst)

private theorem ec53842_526_1_10596 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst) ec53842_526_1_439 (ec53842_526_1_7186 s) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9082 s p b inst ec53842_526_1_439 (ec53842_526_1_6678 s) (ec53842_526_1_7186 s) (ec53842_526_1_10579 s p b inst)

private theorem ec53842_526_1_10602 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8570 s p) (Nat.add ec53842_526_1_6059 ec53842_526_1_6031) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) ↦ ec53842_526_1_10137 s genericMarker p (ec53842_526_1_9868 s genericMarker p)

private theorem ec53842_526_1_10605 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_9084 s p b inst) ec53842_526_1_569 ec53842_526_1_4546 → @LT.lt Real Real.instLT ec53842_526_1_1818 ec53842_526_1_569 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_4729 ec53842_526_1_4546) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9092 s p b inst ec53842_526_1_1818 ec53842_526_1_569 ec53842_526_1_4729 ec53842_526_1_4546 (ec53842_526_1_10593 s p b inst)

private theorem ec53842_526_1_10606 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_9084 s p b inst) ec53842_526_1_512 ec53842_526_1_4567 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_9084 s p b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6678 s) ec53842_526_1_512) (Nat.add ec53842_526_1_4665 ec53842_526_1_4567) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9089 s p b inst (ec53842_526_1_6678 s) ec53842_526_1_512 ec53842_526_1_4665 ec53842_526_1_4567 (ec53842_526_1_10595 s p b inst)

private theorem ec53842_526_1_10607 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53842_526_1_513) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_4466 ec53842_526_1_189) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9085 s p b inst ec53842_526_1_189 ec53842_526_1_513 (ec53842_526_1_7016 s) (ec53842_526_1_10596 s p b inst)

private theorem ec53842_526_1_10608 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst) ec53842_526_1_189 (ec53842_526_1_7016 s) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9082 s p b inst ec53842_526_1_189 ec53842_526_1_513 (ec53842_526_1_7016 s) (ec53842_526_1_10596 s p b inst)

private theorem ec53842_526_1_10609 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst)) ec53842_526_1_513 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_4466 ec53842_526_1_189) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9086 s p b inst ec53842_526_1_189 ec53842_526_1_513 (ec53842_526_1_7016 s) (ec53842_526_1_10596 s p b inst)

private theorem ec53842_526_1_10610 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_9084 s p b inst) (ec53842_526_1_6659 s) ec53842_526_1_4544 → @Eq Real (ec53842_526_1_6659 s) (ec53842_526_1_6678 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_4651 ec53842_526_1_4544) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9087 s p b inst (ec53842_526_1_6678 s) (ec53842_526_1_6659 s) ec53842_526_1_4651 ec53842_526_1_4544 (ec53842_526_1_10594 s p b inst)

private theorem ec53842_526_1_10611 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_6035 ec53842_526_1_5220) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10586 s p b inst (ec53842_526_1_9219 s p)

private theorem ec53842_526_1_10615 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), @Eq Real (ec53842_526_1_6803 b inst) (ec53842_526_1_6885 b inst) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_5188 ec53842_526_1_5323) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10220 s p b inst (ec53842_526_1_9086 s p b inst ec53842_526_1_3653 (ec53842_526_1_6803 b inst) (ec53842_526_1_9012 s p b inst) (ec53842_526_1_9731 s p b inst))

private theorem ec53842_526_1_10616 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_5188 ec53842_526_1_5323) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10615 s p b inst (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec53842_526_1_6569 b inst) (ec53842_526_1_6646 b inst) (ec53842_526_1_6614 b inst))

private theorem ec53842_526_1_10618 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_9084 s p b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53842_526_1_1778) ec53842_526_1_4728 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_9084 s p b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec53842_526_1_513 ec53842_526_1_1778)) (Nat.add ec53842_526_1_4597 ec53842_526_1_4728) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9088 s p b inst ec53842_526_1_513 ec53842_526_1_1778 ec53842_526_1_4597 ec53842_526_1_4728 (ec53842_526_1_10607 s p b inst)

private theorem ec53842_526_1_10621 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst) ec53842_526_1_143 ec53842_526_1_988 :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9082 s p b inst ec53842_526_1_143 (ec53842_526_1_6659 s) ec53842_526_1_988 (ec53842_526_1_10608 s p b inst)

private theorem ec53842_526_1_10622 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst)) (ec53842_526_1_6659 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_4466 ec53842_526_1_143) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9086 s p b inst ec53842_526_1_143 (ec53842_526_1_6659 s) ec53842_526_1_988 (ec53842_526_1_10608 s p b inst)

private theorem ec53842_526_1_10623 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53842_526_1_6659 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_4466 ec53842_526_1_143) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9085 s p b inst ec53842_526_1_143 (ec53842_526_1_6659 s) ec53842_526_1_988 (ec53842_526_1_10608 s p b inst)

private theorem ec53842_526_1_10625 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.mul (Nat.succ (nat_lit 1638399)) ec53842_526_1_6167) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9093 s p b inst ec53842_526_1_6167 Bool.false (nat_lit 1638399) (ec53842_526_1_10611 s p b inst)

private theorem ec53842_526_1_10630 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.mul (Nat.succ (nat_lit 1638399)) ec53842_526_1_5945) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9093 s p b inst ec53842_526_1_5945 Bool.false (nat_lit 1638399) (ec53842_526_1_10616 s p b inst)

private theorem ec53842_526_1_10631 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), @Eq Real ec53842_526_1_513 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add (nat_lit 0) ec53842_526_1_4621) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9087 s p b inst OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_513 (nat_lit 0) ec53842_526_1_4621 (ec53842_526_1_9097 s p b inst) (ec53842_526_1_10609 s p b inst)

private theorem ec53842_526_1_10632 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add (nat_lit 0) ec53842_526_1_4621) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10631 s p b inst (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)

private theorem ec53842_526_1_10633 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst)) ec53842_526_1_335 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_4466 (nat_lit 1)) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9086 s p b inst (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4401568460319631897754735851913885018459400)) (ec53842_526_1_10621 s p b inst)

private theorem ec53842_526_1_10634 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53842_526_1_335) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_4466 (nat_lit 1)) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9085 s p b inst (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4401568460319631897754735851913885018459400)) (ec53842_526_1_10621 s p b inst)

private theorem ec53842_526_1_10635 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_9084 s p b inst) (ec53842_526_1_6789 s) ec53842_526_1_5362 → @Eq Real (ec53842_526_1_6789 s) (ec53842_526_1_6659 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_4563 ec53842_526_1_5362) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9087 s p b inst (ec53842_526_1_6659 s) (ec53842_526_1_6789 s) ec53842_526_1_4563 ec53842_526_1_5362 (ec53842_526_1_10623 s p b inst)

private theorem ec53842_526_1_10638 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) ec53842_526_1_5912 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_5951 ec53842_526_1_5912) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9094 s p b inst ec53842_526_1_5951 ec53842_526_1_5912 Bool.false Bool.false (ec53842_526_1_10630 s p b inst)

private theorem ec53842_526_1_10639 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.mul (Nat.succ (nat_lit 107374182399)) ec53842_526_1_4664) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9093 s p b inst ec53842_526_1_4664 Bool.false (nat_lit 107374182399) (ec53842_526_1_10632 s p b inst)

private theorem ec53842_526_1_10640 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_9084 s p b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec53842_526_1_335) (Nat.mul (nat_lit 70) ec53842_526_1_4504) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9101 s p b inst (nat_lit 70) (ec53842_526_1_10633 s p b inst)

private theorem ec53842_526_1_10641 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_9084 s p b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec53842_526_1_335)) (Nat.mul (nat_lit 18446744073709551616) ec53842_526_1_4506) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9091 s p b inst ec53842_526_1_335 ec53842_526_1_4506 (nat_lit 18446744073709551616) (ec53842_526_1_10634 s p b inst)

private theorem ec53842_526_1_10642 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_9084 s p b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec53842_526_1_335) (Nat.mul (nat_lit 1048576) ec53842_526_1_4504) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9101 s p b inst (nat_lit 1048576) (ec53842_526_1_10633 s p b inst)

private theorem ec53842_526_1_10644 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (Nat.add ec53842_526_1_6395 (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 8) ec53842_526_1_4738) ec53842_526_1_5485)))) Bool.true → ∀ (s_1 : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst)) ec53842_526_1_6395 s_1 → @LE.le Real Real.instLE (ec53842_526_1_6987 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec53842_526_1_140 s)) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst) ec53842_526_1_6395 (ec53842_526_1_6987 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec53842_526_1_140 s)) ec53842_526_1_5485 (Nat.mul (nat_lit 8) ec53842_526_1_4738) (ec53842_526_1_9490 s p b inst) (ec53842_526_1_10575 s p b inst)

private theorem ec53842_526_1_10645 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (Nat.add ec53842_526_1_6395 (Nat.mul (Nat.succ (nat_lit 143984)) (Nat.add (Nat.mul (nat_lit 8) ec53842_526_1_4738) ec53842_526_1_5485)))) Bool.true → ∀ (s_1 : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst)) ec53842_526_1_6395 s_1 → @LE.le Real Real.instLE (ec53842_526_1_6987 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec53842_526_1_140 s)) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10644 s p b inst (nat_lit 143984)

private theorem ec53842_526_1_10646 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) (s_1 : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst)) ec53842_526_1_6395 s_1 → @LE.le Real Real.instLE (ec53842_526_1_6987 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec53842_526_1_140 s)) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10645 s p b inst (@Eq.refl Bool Bool.true)

private theorem ec53842_526_1_10647 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst)) ec53842_526_1_6395 Bool.true → @LE.le Real Real.instLE (ec53842_526_1_6987 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec53842_526_1_140 s)) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10646 s p b inst Bool.true

private theorem ec53842_526_1_10648 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) ec53842_526_1_5640 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_4722 ec53842_526_1_5640) (Bool.or Bool.false Bool.true) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9094 s p b inst ec53842_526_1_4722 ec53842_526_1_5640 Bool.false Bool.true (ec53842_526_1_10639 s p b inst)

private theorem ec53842_526_1_10649 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add (nat_lit 0) ec53842_526_1_4504) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9092 s p b inst OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 (nat_lit 0) ec53842_526_1_4504 (ec53842_526_1_9097 s p b inst) (ec53842_526_1_10633 s p b inst)

private theorem ec53842_526_1_10650 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add (nat_lit 0) ec53842_526_1_4504) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10649 s p b inst OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

private theorem ec53842_526_1_10651 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_9084 s p b inst) (ec53842_526_1_6726 s) ec53842_526_1_4854 → @LT.lt Real Real.instLT ec53842_526_1_543 (ec53842_526_1_6726 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_4569 ec53842_526_1_4854) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9092 s p b inst ec53842_526_1_543 (ec53842_526_1_6726 s) ec53842_526_1_4569 ec53842_526_1_4854 (ec53842_526_1_10641 s p b inst)

private theorem ec53842_526_1_10658 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.mul (Nat.succ (nat_lit 1100392115079907973424592657971742386421759)) ec53842_526_1_4553) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9093 s p b inst ec53842_526_1_4553 Bool.true (nat_lit 1100392115079907973424592657971742386421759) (ec53842_526_1_10650 s p b inst)

private theorem ec53842_526_1_10676 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), @Eq Real (ec53842_526_1_7132 s b inst) (ec53842_526_1_7156 s b inst) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_5094 ec53842_526_1_5299) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10330 s p b inst (ec53842_526_1_9829 s p b inst)

private theorem ec53842_526_1_10677 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_5094 ec53842_526_1_5299) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10676 s p b inst (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec53842_526_1_6981 s b inst) (ec53842_526_1_7053 s b inst) (ec53842_526_1_6938 s b inst))

private theorem ec53842_526_1_10684 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), @Eq Real (ec53842_526_1_6646 b inst) (ec53842_526_1_6718 b inst) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_5400 ec53842_526_1_4817) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9095 s p b inst (ec53842_526_1_6646 b inst) (ec53842_526_1_6718 b inst) ec53842_526_1_5400 ec53842_526_1_4817 (ec53842_526_1_9085 s p b inst ec53842_526_1_4084 (ec53842_526_1_6646 b inst) (ec53842_526_1_9056 s p b inst) (ec53842_526_1_9616 s p b inst)) (ec53842_526_1_10546 s p b inst)

private theorem ec53842_526_1_10685 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_5400 ec53842_526_1_4817) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10684 s p b inst (ec53842_526_1_7571 b inst)

private theorem ec53842_526_1_10686 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.mul (Nat.succ (nat_lit 1638399)) ec53842_526_1_5915) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9093 s p b inst ec53842_526_1_5915 Bool.false (nat_lit 1638399) (ec53842_526_1_10677 s p b inst)

private theorem ec53842_526_1_10692 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.mul (Nat.succ (nat_lit 24)) ec53842_526_1_5908) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9093 s p b inst ec53842_526_1_5908 Bool.false (nat_lit 24) (ec53842_526_1_10685 s p b inst)

private theorem ec53842_526_1_10694 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), @Eq Real (ec53842_526_1_7172 s b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6885 b inst) (ec53842_526_1_6728 s)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_5337 ec53842_526_1_5979) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9095 s p b inst (ec53842_526_1_7172 s b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6885 b inst) (ec53842_526_1_6728 s)) ec53842_526_1_5337 ec53842_526_1_5979 (ec53842_526_1_9085 s p b inst ec53842_526_1_3700 (ec53842_526_1_7172 s b inst) (ec53842_526_1_9021 s p b inst) (ec53842_526_1_9724 s p b inst)) (ec53842_526_1_10427 s p b inst)

private theorem ec53842_526_1_10698 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), @Eq Real (ec53842_526_1_6497 s) (ec53842_526_1_6483 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_5113 ec53842_526_1_5245) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10312 s p b inst (ec53842_526_1_10120 s p b inst)

private theorem ec53842_526_1_10699 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_5113 ec53842_526_1_5245) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10698 s p b inst (ec53842_526_1_6622 s)

private theorem ec53842_526_1_10701 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), Nonempty b → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_5337 ec53842_526_1_5979) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) (inst_1 : Nonempty b) ↦ ec53842_526_1_10694 s p b inst ((ec53842_526_1_7088 s b inst).2.2.2.2.2.2.2.2.2.2.1 ((ec53842_526_1_7088 s b inst).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 804) ec53842_526_1_269 (ec53842_526_1_7381 b inst) (Nat.add ec53842_526_1_1029 ec53842_526_1_1585) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6646 b inst) (nat_lit 0) (ec53842_526_1_350 ec53842_526_1_146) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec53842_526_1_7484 b inst)) (ec53842_526_1_7486 b inst ec53842_526_1_146 (ec53842_526_1_6646 b inst) (ec53842_526_1_6955 b inst) (ec53842_526_1_7487 b inst)) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53842_526_1_7484 b inst) ec53842_526_1_1029 ec53842_526_1_1585 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53842_526_1_7484 b inst) ec53842_526_1_737 Bool.true (nat_lit 199) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53842_526_1_7484 b inst) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6519 b inst) (nat_lit 0) ec53842_526_1_483 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53842_526_1_7484 b inst)) (ec53842_526_1_7497 b inst (nat_lit 1) (ec53842_526_1_6519 b inst) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 804)) (ec53842_526_1_7995 b inst)) (ec53842_526_1_7604 b inst inst_1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec53842_526_1_7484 b inst) (ec53842_526_1_6718 b inst) (ec53842_526_1_6646 b inst) ec53842_526_1_744 ec53842_526_1_578 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53842_526_1_7484 b inst) (ec53842_526_1_6519 b inst) ec53842_526_1_450 (nat_lit 200) (ec53842_526_1_7486 b inst (nat_lit 1) (ec53842_526_1_6519 b inst) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 804)) (ec53842_526_1_7995 b inst))) (ec53842_526_1_7497 b inst ec53842_526_1_146 (ec53842_526_1_6646 b inst) (ec53842_526_1_6955 b inst) (ec53842_526_1_7487 b inst)) (ec53842_526_1_7571 b inst)))) (ec53842_526_1_6628 s)))

private theorem ec53842_526_1_10705 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.mul (Nat.succ (nat_lit 1638399)) ec53842_526_1_5909) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9093 s p b inst ec53842_526_1_5909 Bool.false (nat_lit 1638399) (ec53842_526_1_10699 s p b inst)

private theorem ec53842_526_1_10709 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), Nonempty b → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.mul (Nat.succ (nat_lit 1638399)) ec53842_526_1_6156) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) (inst_1 : Nonempty b) ↦ ec53842_526_1_9093 s p b inst ec53842_526_1_6156 Bool.false (nat_lit 1638399) (ec53842_526_1_10701 s p b inst inst_1)

private theorem ec53842_526_1_10712 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) ec53842_526_1_5964 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_5914 ec53842_526_1_5964) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9094 s p b inst ec53842_526_1_5914 ec53842_526_1_5964 Bool.false Bool.false (ec53842_526_1_10705 s p b inst)

private theorem ec53842_526_1_10716 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), Nonempty b → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) ec53842_526_1_6230 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_6158 ec53842_526_1_6230) (Bool.or Bool.false Bool.true) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) (inst_1 : Nonempty b) ↦ ec53842_526_1_9094 s p b inst ec53842_526_1_6158 ec53842_526_1_6230 Bool.false Bool.true (ec53842_526_1_10709 s p b inst inst_1)

private theorem ec53842_526_1_10717 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_9084 s p b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec53842_526_1_1804 (ec53842_526_1_6687 s))) (Nat.add ec53842_526_1_5355 ec53842_526_1_4814) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9088 s p b inst ec53842_526_1_1804 (ec53842_526_1_6687 s) ec53842_526_1_5355 ec53842_526_1_4814 (ec53842_526_1_9085 s p b inst ec53842_526_1_3855 ec53842_526_1_1804 (ec53842_526_1_9033 s p b inst) (ec53842_526_1_9717 s p b inst)) (ec53842_526_1_10504 s p b inst)

private theorem ec53842_526_1_10718 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8334 s p) (Nat.add ec53842_526_1_6041 ec53842_526_1_6243) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) ↦ ec53842_526_1_9753 s p (ec53842_526_1_10464 s genericMarker p)

private theorem ec53842_526_1_10724 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_9084 s p b inst) (ec53842_526_1_6753 s) ec53842_526_1_5276 → @Eq Real (ec53842_526_1_6753 s) (ec53842_526_1_6795 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_5890 ec53842_526_1_5276) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9087 s p b inst (ec53842_526_1_6795 s) (ec53842_526_1_6753 s) ec53842_526_1_5890 ec53842_526_1_5276 (ec53842_526_1_10717 s p b inst)

private theorem ec53842_526_1_10740 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_9084 s p b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec53842_526_1_1804 ec53842_526_1_1752) (Nat.add ec53842_526_1_5356 ec53842_526_1_4731) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9089 s p b inst ec53842_526_1_1804 ec53842_526_1_1752 ec53842_526_1_5356 ec53842_526_1_4731 (ec53842_526_1_9086 s p b inst ec53842_526_1_3855 ec53842_526_1_1804 (ec53842_526_1_9033 s p b inst) (ec53842_526_1_9717 s p b inst)) (ec53842_526_1_10591 s p b inst)

private theorem ec53842_526_1_10741 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), @Eq Real (ec53842_526_1_6789 s) (ec53842_526_1_6659 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_4563 ec53842_526_1_5362) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10635 s p b inst (ec53842_526_1_9086 s p b inst ec53842_526_1_3901 (ec53842_526_1_6789 s) (ec53842_526_1_9035 s p b inst) (ec53842_526_1_9708 s p b inst))

private theorem ec53842_526_1_10742 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_4563 ec53842_526_1_5362) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10741 s p b inst (ec53842_526_1_7222 s)

private theorem ec53842_526_1_10743 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), @LT.lt Real Real.instLT (ec53842_526_1_6815 s) (ec53842_526_1_7103 s p) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 3868562622766813359269486407200) ec53842_526_1_1799 (ec53842_526_1_8303 s p) (Nat.add ec53842_526_1_6041 ec53842_526_1_6243) (ec53842_526_1_6815 s) (ec53842_526_1_7103 s p) (Nat.add ec53842_526_1_3075 ec53842_526_1_2472) (ec53842_526_1_1845 ec53842_526_1_1484) (ec53842_526_1_8350 s p (ec53842_526_1_6679 s) ec53842_526_1_1786 ec53842_526_1_3075 ec53842_526_1_2472 (ec53842_526_1_8333 s p ec53842_526_1_1545 (ec53842_526_1_6679 s) (ec53842_526_1_8139 s p) (ec53842_526_1_8937 s p)) (ec53842_526_1_8377 s p (nat_lit 10) (ec53842_526_1_9335 s p))) (ec53842_526_1_8331 s p ec53842_526_1_1484 (ec53842_526_1_7103 s p) (ec53842_526_1_7947 s p) (ec53842_526_1_9102 s p)) (nat_lit 99) (@Eq.refl Bool Bool.true) (ec53842_526_1_10718 s genericMarker p)

private theorem ec53842_526_1_10747 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_9084 s p b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_7132 s b inst) (ec53842_526_1_6497 s)) (Nat.add ec53842_526_1_5089 ec53842_526_1_5112) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10329 s p b inst (ec53842_526_1_10290 s p b inst)

private theorem ec53842_526_1_10749 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.mul (Nat.succ (nat_lit 1638399)) ec53842_526_1_5842) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9093 s p b inst ec53842_526_1_5842 Bool.false (nat_lit 1638399) (ec53842_526_1_10742 s p b inst)

private theorem ec53842_526_1_10751 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), ec53842_526_1_7050 s p (ec53842_526_1_6627 s) → False :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (ec53842_526_1_7050 s p (ec53842_526_1_6627 s)) (ec53842_526_1_7103 s p) (ec53842_526_1_6815 s) (ec53842_526_1_202 (nat_lit 10) (ec53842_526_1_6987 s p) (ec53842_526_1_6536 s) (ec53842_526_1_9038 s genericMarker p)) (ec53842_526_1_10743 s genericMarker p)

private theorem ec53842_526_1_10752 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), @LT.lt Real Real.instLT (ec53842_526_1_6627 s) (ec53842_526_1_6987 s p) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) ↦ ec53842_526_1_7061 s p (ec53842_526_1_6627 s) (ec53842_526_1_10751 s genericMarker p)

private theorem ec53842_526_1_10756 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) ec53842_526_1_6136 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_5853 ec53842_526_1_6136) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9094 s p b inst ec53842_526_1_5853 ec53842_526_1_6136 Bool.false Bool.false (ec53842_526_1_10749 s p b inst)

private theorem ec53842_526_1_10757 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), @Eq Real (ec53842_526_1_7353 s p) (ec53842_526_1_7359 s p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_5050 ec53842_526_1_5137) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10388 s p b inst (ec53842_526_1_10253 s p b inst)

private theorem ec53842_526_1_10758 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_5050 ec53842_526_1_5137) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10757 s p b inst (ec53842_526_1_7324 s p)

private theorem ec53842_526_1_10765 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.mul (Nat.succ (nat_lit 1638399)) ec53842_526_1_5865) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9093 s p b inst ec53842_526_1_5865 Bool.false (nat_lit 1638399) (ec53842_526_1_10758 s p b inst)

private theorem ec53842_526_1_10767 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), @Eq Real (ec53842_526_1_6868 s) (ec53842_526_1_6753 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_5281 ec53842_526_1_4759) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9986 s p b inst (ec53842_526_1_10550 s p b inst)

private theorem ec53842_526_1_10768 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), @LT.lt Real Real.instLT ec53842_526_1_364 ec53842_526_1_3284 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_5499 ec53842_526_1_5868) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9092 s p b inst ec53842_526_1_364 ec53842_526_1_3284 ec53842_526_1_5499 ec53842_526_1_5868 (ec53842_526_1_9085 s p b inst ec53842_526_1_4383 ec53842_526_1_364 (ec53842_526_1_9080 s p b inst) (ec53842_526_1_9083 s p b inst)) (ec53842_526_1_10740 s p b inst)

private theorem ec53842_526_1_10769 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_5499 ec53842_526_1_5868) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10768 s p b inst ec53842_526_1_6423

private theorem ec53842_526_1_10770 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_5281 ec53842_526_1_4759) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10767 s p b inst (ec53842_526_1_8680 s)

private theorem ec53842_526_1_10773 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) ec53842_526_1_6202 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_5878 ec53842_526_1_6202) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9094 s p b inst ec53842_526_1_5878 ec53842_526_1_6202 Bool.false Bool.false (ec53842_526_1_10765 s p b inst)

private theorem ec53842_526_1_10776 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.mul (Nat.succ (nat_lit 107374182399)) ec53842_526_1_6145) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9093 s p b inst ec53842_526_1_6145 Bool.true (nat_lit 107374182399) (ec53842_526_1_10769 s p b inst)

private theorem ec53842_526_1_10777 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.mul (Nat.succ (nat_lit 107374182399)) ec53842_526_1_5843) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9093 s p b inst ec53842_526_1_5843 Bool.false (nat_lit 107374182399) (ec53842_526_1_10770 s p b inst)

private theorem ec53842_526_1_10786 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), @Eq Real (ec53842_526_1_6679 s) (ec53842_526_1_6711 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_4858 ec53842_526_1_5163) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10532 s p b inst (ec53842_526_1_10229 s p b inst)

private theorem ec53842_526_1_10787 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_4858 ec53842_526_1_5163) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10786 s p b inst (ec53842_526_1_6960 s)

private theorem ec53842_526_1_10789 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_9084 s p b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_7251 s b inst) (ec53842_526_1_7353 s p)) (Nat.add ec53842_526_1_4989 ec53842_526_1_5038) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10414 s p b inst (ec53842_526_1_10365 s p b inst)

private theorem ec53842_526_1_10791 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), @LT.lt Real Real.instLT (ec53842_526_1_6643 s) (ec53842_526_1_6503 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_5263 ec53842_526_1_4763) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10177 s p b inst (ec53842_526_1_10574 s p b inst)

private theorem ec53842_526_1_10792 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_5263 ec53842_526_1_4763) Bool.true :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10791 s p b inst (ec53842_526_1_8171 s (ec53842_526_1_7478 s genericMarker) ec53842_526_1_6331)

private theorem ec53842_526_1_10793 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.mul (Nat.succ (nat_lit 75807179407359)) ec53842_526_1_5832) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9093 s p b inst ec53842_526_1_5832 Bool.false (nat_lit 75807179407359) (ec53842_526_1_10787 s p b inst)

private theorem ec53842_526_1_10797 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.mul (Nat.succ (nat_lit 163839)) ec53842_526_1_5833) Bool.true :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9093 s p b inst ec53842_526_1_5833 Bool.true (nat_lit 163839) (ec53842_526_1_10792 s genericMarker p b inst)

private theorem ec53842_526_1_10798 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) ec53842_526_1_5928 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_5845 ec53842_526_1_5928) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9094 s p b inst ec53842_526_1_5845 ec53842_526_1_5928 Bool.false Bool.false (ec53842_526_1_10793 s p b inst)

private theorem ec53842_526_1_10801 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), @Eq Real (ec53842_526_1_6600 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53842_526_1_6730 s)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_5095 ec53842_526_1_4930) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10400 s p b inst (ec53842_526_1_10438 s p b inst)

private theorem ec53842_526_1_10802 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_9084 s p b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6569 b inst) ec53842_526_1_512) (Nat.add ec53842_526_1_5262 ec53842_526_1_4567) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10094 s p b inst (ec53842_526_1_10642 s p b inst)

private theorem ec53842_526_1_10803 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_5095 ec53842_526_1_4930) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10801 s p b inst (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec53842_526_1_6600 s) (ec53842_526_1_6536 s) Bool.true (nat_lit 100) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec53842_526_1_1724 (ec53842_526_1_6536 s) Bool.true (nat_lit 100) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.negate ec53842_526_1_1560 Bool.false (nat_lit 100) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 100)))))

private theorem ec53842_526_1_10807 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.mul (Nat.succ (nat_lit 1638399)) ec53842_526_1_5826) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9093 s p b inst ec53842_526_1_5826 Bool.false (nat_lit 1638399) (ec53842_526_1_10803 s p b inst)

private theorem ec53842_526_1_10813 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), @LT.lt Real Real.instLT (ec53842_526_1_6822 s) (ec53842_526_1_7662 s p b inst) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_4896 ec53842_526_1_4961) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10467 s p b inst (ec53842_526_1_10418 s p b inst)

private theorem ec53842_526_1_10814 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), @Eq Real (ec53842_526_1_6822 s) (ec53842_526_1_6600 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_4932 ec53842_526_1_4891) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10455 s p b inst (ec53842_526_1_10456 s p b inst)

private theorem ec53842_526_1_10815 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_4932 ec53842_526_1_4891) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10814 s p b inst (ec53842_526_1_6737 s).2

private theorem ec53842_526_1_10820 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.mul (Nat.succ (nat_lit 1638399)) ec53842_526_1_5782) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9093 s p b inst ec53842_526_1_5782 Bool.false (nat_lit 1638399) (ec53842_526_1_10815 s p b inst)

private theorem ec53842_526_1_10821 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8570 s p) (Nat.add ec53842_526_1_6103 ec53842_526_1_6263) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) ↦ ec53842_526_1_10307 s p (ec53842_526_1_10602 s genericMarker p)

private theorem ec53842_526_1_10822 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) ec53842_526_1_5835 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_5794 ec53842_526_1_5835) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9094 s p b inst ec53842_526_1_5794 ec53842_526_1_5835 Bool.false Bool.false (ec53842_526_1_10820 s p b inst)

private theorem ec53842_526_1_10825 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), @Eq Real (ec53842_526_1_6753 s) (ec53842_526_1_6795 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_5890 ec53842_526_1_5276) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10724 s p b inst (ec53842_526_1_9917 s p b inst)

private theorem ec53842_526_1_10826 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_5890 ec53842_526_1_5276) Bool.false :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10825 s p b inst (ec53842_526_1_7035 s (ec53842_526_1_6745 s (ec53842_526_1_6934 s (ec53842_526_1_7478 s genericMarker))))

private theorem ec53842_526_1_10828 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.mul (Nat.succ (nat_lit 107374182399)) ec53842_526_1_6127) Bool.false :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9093 s p b inst ec53842_526_1_6127 Bool.false (nat_lit 107374182399) (ec53842_526_1_10826 s genericMarker p b inst)

private theorem ec53842_526_1_10829 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_9084 s p b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6536 s) ec53842_526_1_512) (Nat.add ec53842_526_1_5066 ec53842_526_1_4567) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10359 s p b inst (ec53842_526_1_10642 s p b inst)

private theorem ec53842_526_1_10830 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), @Eq Real (ec53842_526_1_6687 s) (ec53842_526_1_6738 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_4856 ec53842_526_1_4809) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10531 s p b inst (ec53842_526_1_10506 s p b inst)

private theorem ec53842_526_1_10831 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_4856 ec53842_526_1_4809) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10830 s p b inst (ec53842_526_1_6961 s)

private theorem ec53842_526_1_10832 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.mul (Nat.succ (nat_lit 107374182399)) ec53842_526_1_5740) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9093 s p b inst ec53842_526_1_5740 Bool.false (nat_lit 107374182399) (ec53842_526_1_10831 s p b inst)

private theorem ec53842_526_1_10834 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), @LT.lt Real Real.instLT (ec53842_526_1_6977 s) (ec53842_526_1_7103 s p) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4835703278458516699086856004400) ec53842_526_1_1871 (ec53842_526_1_8560 s p) (Nat.add ec53842_526_1_6103 ec53842_526_1_6263) (ec53842_526_1_6977 s) (ec53842_526_1_7103 s p) (Nat.add ec53842_526_1_2951 ec53842_526_1_2582) (ec53842_526_1_2003 ec53842_526_1_1643) (ec53842_526_1_8577 s p (ec53842_526_1_6862 s) ec53842_526_1_1752 ec53842_526_1_2951 ec53842_526_1_2582 (ec53842_526_1_8567 s p ec53842_526_1_1316 (ec53842_526_1_6862 s) (ec53842_526_1_7973 s p) (ec53842_526_1_9253 s p)) (ec53842_526_1_8573 s p ec53842_526_1_1638 ec53842_526_1_2510 (nat_lit 3) (ec53842_526_1_8567 s p ec53842_526_1_493 ec53842_526_1_1638 (ec53842_526_1_7659 s p) (ec53842_526_1_9412 s p)))) (ec53842_526_1_8568 s p ec53842_526_1_1643 (ec53842_526_1_7103 s p) (ec53842_526_1_8256 s p) (ec53842_526_1_9037 s p)) (nat_lit 99) (@Eq.refl Bool Bool.true) (ec53842_526_1_10821 s genericMarker p)

private theorem ec53842_526_1_10837 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), ec53842_526_1_7050 s p (ec53842_526_1_6849 s) → False :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (ec53842_526_1_7050 s p (ec53842_526_1_6849 s)) (ec53842_526_1_7103 s p) (ec53842_526_1_6977 s) (ec53842_526_1_7127 s p (ec53842_526_1_6721 s) (ec53842_526_1_9038 s genericMarker p)) (ec53842_526_1_10834 s genericMarker p)

private theorem ec53842_526_1_10838 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), @LT.lt Real Real.instLT (ec53842_526_1_6849 s) (ec53842_526_1_6987 s p) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) ↦ ec53842_526_1_7061 s p (ec53842_526_1_6849 s) (ec53842_526_1_10837 s genericMarker p)

private theorem ec53842_526_1_10841 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), @LE.le Real Real.instLE (ec53842_526_1_6519 b inst) (ec53842_526_1_140 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_4789 ec53842_526_1_4737) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10547 s p b inst (ec53842_526_1_10561 s p b inst)

private theorem ec53842_526_1_10842 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), ec53842_526_1_45 (@Fintype.card b inst) s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_4789 ec53842_526_1_4737) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) (hb : ec53842_526_1_45 (@Fintype.card b inst) s) ↦ ec53842_526_1_10841 s p b inst (ec53842_526_1_6656 s b inst hb)

private theorem ec53842_526_1_10845 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), ec53842_526_1_45 (@Fintype.card b inst) s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.mul (Nat.succ (nat_lit 4999)) ec53842_526_1_5690) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) (hb : ec53842_526_1_45 (@Fintype.card b inst) s) ↦ ec53842_526_1_9093 s p b inst ec53842_526_1_5690 Bool.false (nat_lit 4999) (ec53842_526_1_10842 s p b inst hb)

private theorem ec53842_526_1_10847 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), ec53842_526_1_45 (@Fintype.card b inst) s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) ec53842_526_1_4643 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_5708 ec53842_526_1_4643) (Bool.or Bool.false Bool.true) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) (hb : ec53842_526_1_45 (@Fintype.card b inst) s) ↦ ec53842_526_1_9094 s p b inst ec53842_526_1_5708 ec53842_526_1_4643 Bool.false Bool.true (ec53842_526_1_10845 s p b inst hb)

private theorem ec53842_526_1_10848 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), @LT.lt Real Real.instLT ec53842_526_1_543 (ec53842_526_1_6726 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_4569 ec53842_526_1_4854) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10651 s p b inst (ec53842_526_1_10468 s p b inst)

private theorem ec53842_526_1_10849 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_9084 s p b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6523 s) ec53842_526_1_512) (Nat.add ec53842_526_1_4836 ec53842_526_1_4567) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10502 s p b inst (ec53842_526_1_10642 s p b inst)

private theorem ec53842_526_1_10851 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_4569 ec53842_526_1_4854) Bool.true :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10848 s p b inst (ec53842_526_1_9434 s genericMarker)

private theorem ec53842_526_1_10852 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_9084 s p b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec53842_526_1_513 ec53842_526_1_1778)) (Nat.add ec53842_526_1_4597 ec53842_526_1_4728) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10618 s p b inst (ec53842_526_1_10592 s p b inst)

private theorem ec53842_526_1_10856 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.mul (Nat.succ (nat_lit 59652376087777771519999)) ec53842_526_1_5676) Bool.true :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9093 s p b inst ec53842_526_1_5676 Bool.true (nat_lit 59652376087777771519999) (ec53842_526_1_10851 s genericMarker p b inst)

private theorem ec53842_526_1_10859 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_9084 s p b inst) ec53842_526_1_364 ec53842_526_1_5501 → @LT.lt Real Real.instLT ec53842_526_1_2438 ec53842_526_1_364 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_5635 ec53842_526_1_5501) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9092 s p b inst ec53842_526_1_2438 ec53842_526_1_364 ec53842_526_1_5635 ec53842_526_1_5501 (ec53842_526_1_10852 s p b inst)

private theorem ec53842_526_1_10860 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), @Eq Real (ec53842_526_1_6659 s) (ec53842_526_1_6678 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_4651 ec53842_526_1_4544) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10610 s p b inst (ec53842_526_1_10622 s p b inst)

private theorem ec53842_526_1_10861 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_4651 ec53842_526_1_4544) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10860 s p b inst (ec53842_526_1_6625 s)

private theorem ec53842_526_1_10862 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec53842_526_1_6803 b inst)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6569 b inst) ec53842_526_1_512) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_5343 ec53842_526_1_5795) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9848 s p b inst (ec53842_526_1_10802 s p b inst)

private theorem ec53842_526_1_10863 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_5343 ec53842_526_1_5795) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10862 s p b inst ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec53842_526_1_6569 b inst)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec53842_526_1_6524 b inst)).1)

private theorem ec53842_526_1_10866 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) ec53842_526_1_6088 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_5695 ec53842_526_1_6088) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9094 s p b inst ec53842_526_1_5695 ec53842_526_1_6088 Bool.true Bool.true (ec53842_526_1_10856 s genericMarker p b inst)

private theorem ec53842_526_1_10870 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.mul (Nat.succ (nat_lit 1638399)) ec53842_526_1_5604) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9093 s p b inst ec53842_526_1_5604 Bool.false (nat_lit 1638399) (ec53842_526_1_10861 s p b inst)

private theorem ec53842_526_1_10871 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.mul (Nat.succ (nat_lit 24)) ec53842_526_1_6105) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9093 s p b inst ec53842_526_1_6105 Bool.true (nat_lit 24) (ec53842_526_1_10863 s p b inst)

private theorem ec53842_526_1_10872 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), @LT.lt Real Real.instLT ec53842_526_1_1818 ec53842_526_1_569 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_4729 ec53842_526_1_4546) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10605 s p b inst (ec53842_526_1_10640 s p b inst)

private theorem ec53842_526_1_10873 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_4729 ec53842_526_1_4546) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10872 s p b inst OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2

private theorem ec53842_526_1_10874 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_9084 s p b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6678 s) ec53842_526_1_512) (Nat.add ec53842_526_1_4665 ec53842_526_1_4567) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10606 s p b inst (ec53842_526_1_10642 s p b inst)

private theorem ec53842_526_1_10875 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) ec53842_526_1_5756 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_5615 ec53842_526_1_5756) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9094 s p b inst ec53842_526_1_5615 ec53842_526_1_5756 Bool.false Bool.false (ec53842_526_1_10870 s p b inst)

private theorem ec53842_526_1_10876 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) ec53842_526_1_6079 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_6111 ec53842_526_1_6079) (Bool.or Bool.true Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9094 s p b inst ec53842_526_1_6111 ec53842_526_1_6079 Bool.true Bool.false (ec53842_526_1_10871 s p b inst)

private theorem ec53842_526_1_10878 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), @LT.lt Real Real.instLT ec53842_526_1_2438 ec53842_526_1_364 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_5635 ec53842_526_1_5501) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10859 s p b inst (ec53842_526_1_9086 s p b inst ec53842_526_1_4383 ec53842_526_1_364 (ec53842_526_1_9080 s p b inst) (ec53842_526_1_9083 s p b inst))

private theorem ec53842_526_1_10879 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_5635 ec53842_526_1_5501) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10878 s p b inst ec53842_526_1_6410

private theorem ec53842_526_1_10880 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.mul (Nat.succ (nat_lit 1073741823)) ec53842_526_1_5621) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9093 s p b inst ec53842_526_1_5621 Bool.true (nat_lit 1073741823) (ec53842_526_1_10873 s p b inst)

private theorem ec53842_526_1_10882 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.mul (Nat.succ (nat_lit 107374182399)) ec53842_526_1_6083) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9093 s p b inst ec53842_526_1_6083 Bool.true (nat_lit 107374182399) (ec53842_526_1_10879 s p b inst)

private theorem ec53842_526_1_10896 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_5465 ec53842_526_1_5485) Bool.true :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9092 s p b inst (ec53842_526_1_6849 s) (ec53842_526_1_6987 s p) ec53842_526_1_5465 ec53842_526_1_5485 (ec53842_526_1_9091 s p b inst (ec53842_526_1_6721 s) ec53842_526_1_5446 (nat_lit 8) (ec53842_526_1_9085 s p b inst ec53842_526_1_4214 (ec53842_526_1_6721 s) (ec53842_526_1_9062 s p b inst) (ec53842_526_1_9543 s p b inst))) (ec53842_526_1_9490 s p b inst) (ec53842_526_1_10838 s genericMarker p)

private theorem ec53842_526_1_10900 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.mul (Nat.succ (nat_lit 204799)) ec53842_526_1_6047) Bool.true :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9093 s p b inst ec53842_526_1_6047 Bool.true (nat_lit 204799) (ec53842_526_1_10896 s genericMarker p b inst)

private theorem ec53842_526_1_10901 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), @Eq Real (ec53842_526_1_7251 s b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_7132 s b inst) (ec53842_526_1_6497 s)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_5007 ec53842_526_1_5876) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10413 s p b inst (ec53842_526_1_10747 s p b inst)

private theorem ec53842_526_1_10902 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) ec53842_526_1_6273 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_6055 ec53842_526_1_6273) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9094 s p b inst ec53842_526_1_6055 ec53842_526_1_6273 Bool.true Bool.true (ec53842_526_1_10900 s genericMarker p b inst)

private theorem ec53842_526_1_10906 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_5914 ec53842_526_1_5964) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10712 s p b inst (ec53842_526_1_10576 s p b inst)

private theorem ec53842_526_1_10907 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_6018 ec53842_526_1_5844) (Bool.or Bool.false Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10281 s p b inst (ec53842_526_1_10797 s genericMarker p b inst)

private theorem ec53842_526_1_10910 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_5093 ec53842_526_1_5485) Bool.true :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10462 s p b inst (ec53842_526_1_10752 s genericMarker p)

private theorem ec53842_526_1_10912 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) ec53842_526_1_6303 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_6219 ec53842_526_1_6303) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9094 s p b inst ec53842_526_1_6219 ec53842_526_1_6303 Bool.false Bool.false (ec53842_526_1_10906 s p b inst)

private theorem ec53842_526_1_10913 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) ec53842_526_1_6320 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_6222 ec53842_526_1_6320) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9094 s p b inst ec53842_526_1_6222 ec53842_526_1_6320 Bool.true Bool.true (ec53842_526_1_10907 s genericMarker p b inst)

private theorem ec53842_526_1_10914 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.mul (Nat.succ (nat_lit 1289614)) ec53842_526_1_5973) Bool.true :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9093 s p b inst ec53842_526_1_5973 Bool.true (nat_lit 1289614) (ec53842_526_1_10910 s genericMarker p b inst)

private theorem ec53842_526_1_10915 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_5951 ec53842_526_1_5912) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10638 s p b inst (ec53842_526_1_10692 s p b inst)

private theorem ec53842_526_1_10916 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) ec53842_526_1_6148 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_5984 ec53842_526_1_6148) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9094 s p b inst ec53842_526_1_5984 ec53842_526_1_6148 Bool.true Bool.true (ec53842_526_1_10914 s genericMarker p b inst)

private theorem ec53842_526_1_10922 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), @Eq Real (ec53842_526_1_7662 s p b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_7251 s b inst) (ec53842_526_1_7353 s p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_4949 ec53842_526_1_5824) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10436 s p b inst (ec53842_526_1_10789 s p b inst)

private theorem ec53842_526_1_10925 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_5978 ec53842_526_1_5851) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10541 s p b inst (ec53842_526_1_10777 s p b inst)

private theorem ec53842_526_1_10927 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) ec53842_526_1_6306 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_6211 ec53842_526_1_6306) (Bool.or Bool.false Bool.true) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9094 s p b inst ec53842_526_1_6211 ec53842_526_1_6306 Bool.false Bool.true (ec53842_526_1_10925 s p b inst)

private theorem ec53842_526_1_10932 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), @LT.lt Real Real.instLT (ec53842_526_1_6892 s) (ec53842_526_1_6704 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_5192 ec53842_526_1_5735) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10263 s p b inst (ec53842_526_1_10829 s p b inst)

private theorem ec53842_526_1_10933 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_5192 ec53842_526_1_5735) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10932 s p b inst (ec53842_526_1_7176 s)

private theorem ec53842_526_1_10934 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.mul (Nat.succ (nat_lit 1156725759)) ec53842_526_1_6065) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9093 s p b inst ec53842_526_1_6065 Bool.true (nat_lit 1156725759) (ec53842_526_1_10933 s p b inst)

private theorem ec53842_526_1_10964 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_5845 ec53842_526_1_5928) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10798 s p b inst (ec53842_526_1_10686 s p b inst)

private theorem ec53842_526_1_10972 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), @LT.lt Real Real.instLT (ec53842_526_1_6870 s) (ec53842_526_1_6686 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_4885 ec53842_526_1_5661) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10498 s p b inst (ec53842_526_1_10849 s p b inst)

private theorem ec53842_526_1_10973 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_4885 ec53842_526_1_5661) Bool.true :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10972 s p b inst (ec53842_526_1_7804 s genericMarker)

private theorem ec53842_526_1_10974 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.mul (Nat.succ (nat_lit 910223023800319999)) ec53842_526_1_6013) Bool.true :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9093 s p b inst ec53842_526_1_6013 Bool.true (nat_lit 910223023800319999) (ec53842_526_1_10973 s genericMarker p b inst)

private theorem ec53842_526_1_10978 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) ec53842_526_1_6268 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_6019 ec53842_526_1_6268) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9094 s p b inst ec53842_526_1_6019 ec53842_526_1_6268 Bool.true Bool.true (ec53842_526_1_10974 s genericMarker p b inst)

private theorem ec53842_526_1_10980 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), ec53842_526_1_45 (@Fintype.card b inst) s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_5708 ec53842_526_1_4643) (Bool.or Bool.false Bool.true) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) (hb : ec53842_526_1_45 (@Fintype.card b inst) s) ↦ ec53842_526_1_10847 s p b inst hb (ec53842_526_1_10658 s p b inst)

private theorem ec53842_526_1_10981 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_6001 ec53842_526_1_6216) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10412 s p b inst (ec53842_526_1_10915 s p b inst)

private theorem ec53842_526_1_10982 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), ec53842_526_1_45 (@Fintype.card b inst) s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) ec53842_526_1_5970 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_5991 ec53842_526_1_5970) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) (hb : ec53842_526_1_45 (@Fintype.card b inst) s) ↦ ec53842_526_1_9094 s p b inst ec53842_526_1_5991 ec53842_526_1_5970 Bool.true Bool.true (ec53842_526_1_10980 s p b inst hb)

private theorem ec53842_526_1_10983 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), @LT.lt Real Real.instLT (ec53842_526_1_7021 s) (ec53842_526_1_6896 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_4798 ec53842_526_1_5603) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10573 s p b inst (ec53842_526_1_10874 s p b inst)

private theorem ec53842_526_1_10984 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_4798 ec53842_526_1_5603) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10983 s p b inst (ec53842_526_1_7554 s)

private theorem ec53842_526_1_10985 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.mul (Nat.succ (nat_lit 1638399)) ec53842_526_1_5966) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9093 s p b inst ec53842_526_1_5966 Bool.true (nat_lit 1638399) (ec53842_526_1_10984 s p b inst)

private theorem ec53842_526_1_10986 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) ec53842_526_1_6128 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_5972 ec53842_526_1_6128) (Bool.or Bool.true Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9094 s p b inst ec53842_526_1_5972 ec53842_526_1_6128 Bool.true Bool.false (ec53842_526_1_10985 s p b inst)

private theorem ec53842_526_1_10989 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_4722 ec53842_526_1_5640) (Bool.or Bool.false Bool.true) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10648 s p b inst (ec53842_526_1_10880 s p b inst)

private theorem ec53842_526_1_10992 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_5794 ec53842_526_1_5835) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10822 s p b inst (ec53842_526_1_10807 s p b inst)

private theorem ec53842_526_1_10993 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) ec53842_526_1_6282 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_6177 ec53842_526_1_6282) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9094 s p b inst ec53842_526_1_6177 ec53842_526_1_6282 Bool.false Bool.false (ec53842_526_1_10992 s p b inst)

private theorem ec53842_526_1_11001 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_5984 ec53842_526_1_6148) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10916 s genericMarker p b inst (ec53842_526_1_10776 s p b inst)

private theorem ec53842_526_1_11002 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_5615 ec53842_526_1_5756) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10875 s p b inst (ec53842_526_1_10832 s p b inst)

private theorem ec53842_526_1_11010 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_5695 ec53842_526_1_6088) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10866 s genericMarker p b inst (ec53842_526_1_10882 s p b inst)

private theorem ec53842_526_1_11011 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_5878 ec53842_526_1_6202) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10773 s p b inst (ec53842_526_1_10964 s p b inst)

private theorem ec53842_526_1_11013 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_5972 ec53842_526_1_6128) (Bool.or Bool.true Bool.false) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10986 s p b inst (ec53842_526_1_10828 s genericMarker p b inst)

private theorem ec53842_526_1_11015 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_6219 ec53842_526_1_6303) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10912 s p b inst (ec53842_526_1_10981 s p b inst)

private theorem ec53842_526_1_11016 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) ec53842_526_1_6341 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_6347 ec53842_526_1_6341) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9094 s p b inst ec53842_526_1_6347 ec53842_526_1_6341 Bool.false Bool.false (ec53842_526_1_11015 s p b inst)

private theorem ec53842_526_1_11017 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_5853 ec53842_526_1_6136) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10756 s p b inst (ec53842_526_1_11002 s p b inst)

private theorem ec53842_526_1_11018 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes) (b : Type) (inst : Fintype b), Nonempty b → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_6158 ec53842_526_1_6230) (Bool.or Bool.false Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) (b : Type) (inst : Fintype b) (inst_1 : Nonempty b) ↦ ec53842_526_1_10716 s p b inst inst_1 (ec53842_526_1_11010 s genericMarker p b inst)

private theorem ec53842_526_1_11089 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_6055 ec53842_526_1_6273) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10902 s genericMarker p b inst (ec53842_526_1_11001 s genericMarker p b inst)

private theorem ec53842_526_1_11091 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_6264 ec53842_526_1_6260) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10293 s p b inst (ec53842_526_1_11017 s p b inst)

private theorem ec53842_526_1_11093 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), ec53842_526_1_45 (@Fintype.card b inst) s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_5991 ec53842_526_1_5970) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) (hb : ec53842_526_1_45 (@Fintype.card b inst) s) ↦ ec53842_526_1_10982 s p b inst hb (ec53842_526_1_10989 s p b inst)

private theorem ec53842_526_1_11094 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), ec53842_526_1_45 (@Fintype.card b inst) s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) ec53842_526_1_6340 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_6244 ec53842_526_1_6340) (Bool.or Bool.true Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) (hb : ec53842_526_1_45 (@Fintype.card b inst) s) ↦ ec53842_526_1_9094 s p b inst ec53842_526_1_6244 ec53842_526_1_6340 Bool.true Bool.false (ec53842_526_1_11093 s p b inst hb)

private theorem ec53842_526_1_11100 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_6177 ec53842_526_1_6282) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10993 s p b inst (ec53842_526_1_11011 s p b inst)

private theorem ec53842_526_1_11113 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_6019 ec53842_526_1_6268) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10978 s genericMarker p b inst (ec53842_526_1_11013 s genericMarker p b inst)

private theorem ec53842_526_1_11114 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_6222 ec53842_526_1_6320) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10913 s genericMarker p b inst (ec53842_526_1_11089 s genericMarker p b inst)

private theorem ec53842_526_1_11231 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_6347 ec53842_526_1_6341) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_11016 s p b inst (ec53842_526_1_11091 s p b inst)

private theorem ec53842_526_1_11267 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), ec53842_526_1_45 (@Fintype.card b inst) s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_6244 ec53842_526_1_6340) (Bool.or Bool.true Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) (hb : ec53842_526_1_45 (@Fintype.card b inst) s) ↦ ec53842_526_1_11094 s p b inst hb (ec53842_526_1_11100 s p b inst)

private theorem ec53842_526_1_11268 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), ec53842_526_1_45 (@Fintype.card b inst) s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) ec53842_526_1_6380 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_6364 ec53842_526_1_6380) (Bool.or Bool.true Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) (hb : ec53842_526_1_45 (@Fintype.card b inst) s) ↦ ec53842_526_1_9094 s p b inst ec53842_526_1_6364 ec53842_526_1_6380 Bool.true Bool.false (ec53842_526_1_11267 s p b inst hb)

private theorem ec53842_526_1_11320 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), ec53842_526_1_45 (@Fintype.card b inst) s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_6364 ec53842_526_1_6380) (Bool.or Bool.true Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) (hb : ec53842_526_1_45 (@Fintype.card b inst) s) ↦ ec53842_526_1_11268 s p b inst hb (ec53842_526_1_11231 s p b inst)

private theorem ec53842_526_1_11321 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), ec53842_526_1_45 (@Fintype.card b inst) s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) ec53842_526_1_6390 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_6387 ec53842_526_1_6390) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) (hb : ec53842_526_1_45 (@Fintype.card b inst) s) ↦ ec53842_526_1_9094 s p b inst ec53842_526_1_6387 ec53842_526_1_6390 Bool.true Bool.true (ec53842_526_1_11320 s p b inst hb)

private theorem ec53842_526_1_11398 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2417730746647296886625948830100) ec53842_526_1_1726 (ec53842_526_1_8248 s p) ec53842_526_1_1281 (ec53842_526_1_7794 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_9182 s p

private theorem ec53842_526_1_11399 :
    ∀ (s : Nat) (p : Nat.Primes) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2417730746647296886625948830100) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2417730746647296886625948830100) ec53842_526_1_1726 (ec53842_526_1_8248 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2417730746647296886625948830100) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2417730746647296886625948830100) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2417730746647296886625948830100) ec53842_526_1_1726 (ec53842_526_1_8248 s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_1726 d) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8259 s p

private theorem ec53842_526_1_11400 :
    ∀ (s : Nat) (p : Nat.Primes) (k : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8260 s p) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8260 s p) (Nat.mul (Nat.succ n) k) s_1 :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8278 s p

private theorem ec53842_526_1_11401 :
    ∀ (s : Nat) (p : Nat.Primes) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2417730746647296886625948830100) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2417730746647296886625948830100) ec53842_526_1_1726 (ec53842_526_1_8248 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2417730746647296886625948830100) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2417730746647296886625948830100) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2417730746647296886625948830100) ec53842_526_1_1726 (ec53842_526_1_8248 s p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_1726 d) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8265 s p

private theorem ec53842_526_1_11403 :
    ∀ (s : Nat) (p : Nat.Primes) (k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8260 s p) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8260 s p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8260 s p) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8291 s p

private theorem ec53842_526_1_11405 :
    ∀ (s : Nat) (p : Nat.Primes) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8260 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8260 s p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8260 s p) (Nat.add k l) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8286 s p

private theorem ec53842_526_1_11406 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8260 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec53842_526_1_1638) (Nat.mul (nat_lit 3) ec53842_526_1_2398) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_9339 s p

private theorem ec53842_526_1_11408 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) (k : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.mul (Nat.succ n) k) s_1 :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9093 s p b inst

private theorem ec53842_526_1_11409 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), And (@LE.le Real Real.instLE (ec53842_526_1_7159 s b inst) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_7259 s p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_7159 s b inst) (ec53842_526_1_7259 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_526_1_7159 s b inst) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec53842_526_1_7259 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_7159 s b inst) (ec53842_526_1_7259 s p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_7159 s b inst) → @LE.le Real Real.instLE (ec53842_526_1_7159 s b inst) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_7159 s b inst) (ec53842_526_1_7259 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_7259 s p) → @LE.le Real Real.instLE (ec53842_526_1_7259 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_7159 s b inst) (ec53842_526_1_7259 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_7159 s b inst) (ec53842_526_1_7259 s p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_7159 s b inst) (ec53842_526_1_7259 s p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_7159 s b inst)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_7259 s p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_7159 s b inst) (ec53842_526_1_7259 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_7159 s b inst) (ec53842_526_1_7259 s p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_7159 s b inst)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_7259 s p)))))))) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_7680 s p b inst

private theorem ec53842_526_1_11411 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) (k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9094 s p b inst

private theorem ec53842_526_1_11412 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), Not (ec53842_526_1_7641 s p b inst (ec53842_526_1_6632 s)) → @LT.lt Real Real.instLT (ec53842_526_1_6632 s) (ec53842_526_1_7625 s p b inst) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) (h : Not (ec53842_526_1_7641 s p b inst (ec53842_526_1_6632 s))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec53842_526_1_7625 s p b inst) (ec53842_526_1_6632 s) h

private theorem ec53842_526_1_11413 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), Not (ec53842_526_1_7641 s p b inst (ec53842_526_1_6632 s)) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_11410 s p b inst) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) (h : Not (ec53842_526_1_7641 s p b inst (ec53842_526_1_6632 s))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6632 s) (ec53842_526_1_11410 s p b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6632 s) (ec53842_526_1_6744 s)) (ec53842_526_1_11412 s p b inst h)

private theorem ec53842_526_1_11414 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes) (b : Type) (inst : Fintype b), Nonempty b → ec53842_526_1_45 (@Fintype.card b inst) s → Not (ec53842_526_1_7641 s p b inst (ec53842_526_1_6632 s)) → False :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) (b : Type) (inst : Fintype b) (inst_1 : Nonempty b) (hb : ec53842_526_1_45 (@Fintype.card b inst) s) (h : Not (ec53842_526_1_7641 s p b inst (ec53842_526_1_6632 s))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 2417730746647296886625948830100) ec53842_526_1_1726 (ec53842_526_1_8248 s p) (Nat.add ec53842_526_1_6119 ec53842_526_1_6267) (ec53842_526_1_10034 s p (ec53842_526_1_9798 s genericMarker p (ec53842_526_1_11403 s p ec53842_526_1_4907 ec53842_526_1_5866 Bool.true Bool.true (ec53842_526_1_11400 s p ec53842_526_1_4851 Bool.true (nat_lit 24) (ec53842_526_1_11405 s p ec53842_526_1_2438 ec53842_526_1_364 ec53842_526_1_3974 ec53842_526_1_2733 (ec53842_526_1_8283 s p ec53842_526_1_513 ec53842_526_1_1778 ec53842_526_1_2222 ec53842_526_1_2533 (ec53842_526_1_11399 s p ec53842_526_1_212 ec53842_526_1_513 (ec53842_526_1_7300 s p) (ec53842_526_1_9321 s p)) (ec53842_526_1_8319 s p (nat_lit 2) (ec53842_526_1_9320 s p))) (ec53842_526_1_11401 s p ec53842_526_1_1063 ec53842_526_1_364 (ec53842_526_1_11404 s p) (ec53842_526_1_11398 s p)) ec53842_526_1_6410)) (ec53842_526_1_11403 s p ec53842_526_1_5033 ec53842_526_1_5154 Bool.true Bool.false (ec53842_526_1_11400 s p ec53842_526_1_4946 Bool.true (nat_lit 24) (ec53842_526_1_11405 s p ec53842_526_1_364 ec53842_526_1_3284 ec53842_526_1_2724 ec53842_526_1_4168 (ec53842_526_1_11399 s p ec53842_526_1_1063 ec53842_526_1_364 (ec53842_526_1_11404 s p) (ec53842_526_1_11398 s p)) (ec53842_526_1_8289 s p ec53842_526_1_1804 ec53842_526_1_1752 ec53842_526_1_2673 ec53842_526_1_2489 (ec53842_526_1_11401 s p ec53842_526_1_801 ec53842_526_1_1804 (ec53842_526_1_7684 s p) (ec53842_526_1_9216 s p)) (ec53842_526_1_11406 s p)) ec53842_526_1_6423)) (ec53842_526_1_11400 s p ec53842_526_1_5122 Bool.false (nat_lit 24) (ec53842_526_1_8285 s p (ec53842_526_1_11402 s p) (ec53842_526_1_6551 s ec53842_526_1_1752) ec53842_526_1_3122 ec53842_526_1_4295 (ec53842_526_1_11399 s p ec53842_526_1_1563 (ec53842_526_1_11402 s p) (ec53842_526_1_7982 s p) (ec53842_526_1_8922 s p)) (ec53842_526_1_8328 s p ec53842_526_1_1752 ec53842_526_1_2883 ec53842_526_1_2489 (ec53842_526_1_9181 s p) (ec53842_526_1_11406 s p)) (ec53842_526_1_7127 s p (ec53842_526_1_140 s) (ec53842_526_1_9038 s genericMarker p) (ec53842_526_1_10647 s p b inst (ec53842_526_1_11321 s p b inst hb (ec53842_526_1_11411 s p b inst ec53842_526_1_6383 ec53842_526_1_6385 Bool.true Bool.true (ec53842_526_1_11411 s p b inst ec53842_526_1_6348 ec53842_526_1_6362 Bool.true Bool.true (ec53842_526_1_10927 s p b inst (ec53842_526_1_10533 s p b inst (ec53842_526_1_11411 s p b inst ec53842_526_1_5797 ec53842_526_1_6067 Bool.true Bool.true (ec53842_526_1_11408 s p b inst ec53842_526_1_5787 Bool.true (nat_lit 1638399) (ec53842_526_1_10813 s p b inst (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec53842_526_1_6632 s) (ec53842_526_1_11410 s p b inst) (ec53842_526_1_11412 s p b inst h) (ec53842_526_1_6744 s)))) (ec53842_526_1_10934 s p b inst)))) (ec53842_526_1_11411 s p b inst ec53842_526_1_6279 ec53842_526_1_6316 Bool.true Bool.true (ec53842_526_1_10876 s p b inst (ec53842_526_1_11408 s p b inst ec53842_526_1_6074 Bool.false (nat_lit 1638399) (ec53842_526_1_10922 s p b inst ((ec53842_526_1_11409 s p b inst).2.2.2.2.1 (ec53842_526_1_11413 s p b inst h))))) (ec53842_526_1_11113 s genericMarker p b inst))) (ec53842_526_1_11411 s p b inst ec53842_526_1_6366 ec53842_526_1_6357 Bool.true Bool.true (ec53842_526_1_11411 s p b inst ec53842_526_1_6297 ec53842_526_1_6318 Bool.false Bool.true (ec53842_526_1_11411 s p b inst ec53842_526_1_6096 ec53842_526_1_6169 Bool.false Bool.false (ec53842_526_1_11408 s p b inst ec53842_526_1_6091 Bool.false (nat_lit 1638399) (ec53842_526_1_10901 s p b inst ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec53842_526_1_6981 s b inst) (ec53842_526_1_2410 s)).2.2.2.2.2.2.2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec53842_526_1_11407 s b inst) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_526_1_11407 s b inst) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec53842_526_1_11410 s p b inst) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.skipGuard (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_526_1_11407 s b inst) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_7259 s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_526_1_11410 s p b inst) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec53842_526_1_11409 s p b inst).1 (ec53842_526_1_7677 s p)) (ec53842_526_1_11413 s p b inst h)))))) (ec53842_526_1_10625 s p b inst)) (ec53842_526_1_11018 s genericMarker p b inst inst_1)) (ec53842_526_1_11114 s genericMarker p b inst)))))))))))) (@Eq.refl Bool Bool.true)

private theorem ec53842_526_1_11415 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes) (b : Type) (inst : Fintype b), Nonempty b → ec53842_526_1_45 (@Fintype.card b inst) s → ec53842_526_1_7641 s p b inst (ec53842_526_1_6632 s) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) (b : Type) (inst : Fintype b) (inst_1 : Nonempty b) (hb : ec53842_526_1_45 (@Fintype.card b inst) s) ↦ @Classical.byContradiction (ec53842_526_1_7641 s p b inst (ec53842_526_1_6632 s)) (ec53842_526_1_11414 s genericMarker p b inst inst_1 hb)

private theorem ec53842_526_1_11416_oai :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes) (B : Real) (b : Type) (inst : Fintype b), Nonempty b → ec53842_526_1_45 (@Fintype.card b inst) s → ec53842_526_1_7358 s p B b inst (ec53842_526_1_6471 s) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) (B : Real) (b : Type) (inst : Fintype b) (inst_1 : Nonempty b) (hb : ec53842_526_1_45 (@Fintype.card b inst) s) ↦ @Eq.mpr (ec53842_526_1_7358 s p B b inst (ec53842_526_1_6471 s)) (ec53842_526_1_7641 s p b inst (ec53842_526_1_6632 s)) (@id (@Eq Prop (ec53842_526_1_7358 s p B b inst (ec53842_526_1_6471 s)) (ec53842_526_1_7641 s p b inst (ec53842_526_1_6632 s))) (@ec53842_526_1_117 (ec53842_526_1_7358 s p B b inst) (ec53842_526_1_7641 s p b inst) (ec53842_526_1_6471 s) (ec53842_526_1_6632 s) (@ec53842_526_1_178 (ec53842_526_1_7312 s p B b inst) (ec53842_526_1_7625 s p b inst) ec53842_526_1_16 (@ec53842_526_1_104 (ec53842_526_1_7097 s p B b inst) (ec53842_526_1_7192 s b inst) (ec53842_526_1_6530 s p) (ec53842_526_1_7187 s p) (@ec53842_526_1_170 (ec53842_526_1_7068 s p B b inst) (ec53842_526_1_7159 s b inst) ec53842_526_1_634 (@ec53842_526_1_29 (ec53842_526_1_6920 s p B b inst) (ec53842_526_1_7046 s b inst) (@ec53842_526_1_170 (ec53842_526_1_6882 s p B b inst) (ec53842_526_1_6981 s b inst) ec53842_526_1_473 (ec53842_526_1_7699 s p B b inst)) (ec53842_526_1_2410 s))) (ec53842_526_1_8103 s p))) (@ec53842_526_1_91 (ec53842_526_1_6428 s) (ec53842_526_1_6600 s) Real.exp (ec53842_526_1_6765 s ec53842_526_1_2226 (OAI.NumberTheory.Transcendence.LoopD.ampFrame_def s))))) (ec53842_526_1_11415 s genericMarker p b inst inst_1 hb)

end OAI.NumberTheory.Transcendence.LoopD
end

theorem solution : type_of% @OAI.NumberTheory.Transcendence.LoopD.ec53842_526_1_11416_oai := @OAI.NumberTheory.Transcendence.LoopD.ec53842_526_1_11416_oai
