-- Prove2me | solution 1 for OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.leaves_bound_q846
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T15:54:48.560479+00:00
-- url     : https://prove2.me/submissions/4170ed87-191d-4671-87b7-9ab2dd6ccf2a

import Lean
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Algebra.BigOperators.Ring.Multiset
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Pi
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basis
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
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
import Mathlib.Tactic.NoncommRing
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_7f.hex_0a.Def_OAIQ846ER019
import Definitions.hex_1b.hex_1e.Def_OAIQ846ER035
import Theorems.hex_96.hex_37.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_Clock_Formula_ec7940_1604_1_1829_q846
import Theorems.hex_3c.hex_5a.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_Clock_Formula_ec7940_1604_1_1834_q846

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Params
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Parameters for the clock construction

Finite quantitative estimates are collected separately from checking them under asymptotic
hypotheses. `Params` contains the inputs to these estimates. In addition to parameters from
the paper (`q` prime, `m` multiplicity, `M` a bound for Seed geometry) it includes a convenient
slack parameter `B`: this can be taken polylogarithmic in `m`.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock

namespace Params

variable (p : Params)

/-- Shorthand to pass all lower bounds to `scl`. -/
theorem lower :
    1000000 ≤ p.q ∧ p.q ≤ p.B ∧ p.B ^ 500 ≤ p.m ∧ 1000 * (p.q : ℝ) ≤ p.M :=
  ⟨p.q_lower, p.B_lower, p.m_lower, p.M_lower⟩

/-- Shorthand to pass all bounds to `scl`. -/
theorem bounds :
    (1000000 ≤ p.q ∧ p.q ≤ p.B ∧ p.B ^ 500 ≤ p.m ∧ 1000 * (p.q : ℝ) ≤ p.M) ∧
    ((p.m : ℝ) ≤ Real.exp p.B ∧ p.M ≤ Real.exp p.B) :=
  ⟨p.lower, p.m_upper, p.M_upper⟩

end Params

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Scl_Rules
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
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

local infix:70 " ⋆ₗ " => RealTerm.scale

-- The shape of the following lemmas is used by a light-weight rule parser.
section

/-! ## Rational scaling
A compact path for literals and multiplications/divisions by them.
We do not aim to normalize arbitrary numerical expressions.
-/

theorem log_two_false :
    69 ⋆ₗ 1 < 100 ⋆ₗ L false 2 ∧ 100 ⋆ₗ L false 2 < 70 ⋆ₗ 1 := by
  simp [RealTerm.scale, L_eq, den]
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

theorem exp_false (x : ℝ) : 0 < Real.exp x ∧ L false (Real.exp x) = x := by simp [L_eq, den, Real.exp_pos]

section Natural
variable (m n : ℕ)

theorem nat_mul : ((m * n : ℕ):ℝ) = m * n := Nat.cast_mul ..
theorem nat_pow : ((m ^ n : ℕ):ℝ) = (m : ℝ) ^ n := Nat.cast_pow ..
end Natural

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
-- module Solutions.OAIQ846ER.Transcendence_Arith_Scl_Generate
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

theorem left (x : ℝ) : 1 * x = x := one_mul x
theorem right (x : ℝ) : x * 1 = x := mul_one x
theorem single (x : ℝ) : x = x * 1 := (mul_one x).symm

theorem takeL (x a b c : ℝ) (h : a * b = c) : (x * a) * b = x * c := by rw [mul_assoc, h]
theorem takeR (x a b c : ℝ) (h : a * b = c) : a * (x * b) = x * c := by rw [mul_left_comm, h]
theorem merge (x y a b c : ℝ) (e : x = a) (f : y = b) (h : a * b = c) : x * y = c := by rw [e, f, h]
theorem join (x y z : ℝ) (e : x = z) (f : y = z) : x = y := e.trans f.symm

end Proof

end
end OAI.NumberTheory.Transcendence.Arith.Scl.Monomial
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Formula_Assemble
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Assemble the correction formula

Apply the calculus to the template term-by-term. We score_approx one round on
integer coefficients and one round on their sum. Finally we check the
mass and leaf estimates, taking more rounds than necessary for simplicity.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula

open Window Series

variable (p : Setup)

private theorem ec7940_839_1_10 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), And (And (@LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p))) (And (@LE.le Nat instLENat (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p))) (And (@LE.le Nat instLENat (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p)) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p))) (@LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p)))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p)))))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p))) (Real.exp (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p))))) (@LE.le Real Real.instLE (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p)) (Real.exp (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p)))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.bounds (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p)

private theorem ec7940_839_1_16 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), And (@LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p))) (And (@LE.le Nat instLENat (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p))) (And (@LE.le Nat instLENat (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p)) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p))) (@LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p)))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ (ec7940_839_1_10 p).1

private theorem ec7940_839_1_18 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (n : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (ec7940_839_1_14 p) n)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (ec7940_839_1_14 p)) n) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow (ec7940_839_1_14 p)

private theorem ec7940_839_1_23 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), And (@LE.le Nat instLENat (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p))) (And (@LE.le Nat instLENat (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p)) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p))) (@LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p)))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p)))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ (ec7940_839_1_16 p).2

private theorem ec7940_839_1_37 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@Nat.cast Real Real.instNatCast ec7940_839_1_26) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false ec7940_839_1_26 (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec7940_839_1_26

private theorem ec7940_839_1_68 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_839_1_42 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec7940_839_1_42 p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_839_1_42 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec7940_839_1_42 p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec7940_839_1_42 p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_839_1_42 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_839_1_42 p) → @LE.le Real Real.instLE (ec7940_839_1_42 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec7940_839_1_42 p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec7940_839_1_42 p)

private theorem ec7940_839_1_107 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (ec7940_839_1_11 p)) (@Nat.cast Real Real.instNatCast (ec7940_839_1_14 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (ec7940_839_1_11 p) (ec7940_839_1_14 p) (ec7940_839_1_23 p).1

private theorem ec7940_839_1_114 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast ec7940_839_1_26) (@Nat.cast Real Real.instNatCast (ec7940_839_1_11 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe ec7940_839_1_26 (ec7940_839_1_11 p) (ec7940_839_1_16 p).1

private theorem ec7940_839_1_156 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec7940_839_1_75) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1000000) ec7940_839_1_46)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec7940_839_1_75 ec7940_839_1_46 Bool.false (nat_lit 1000000) (nat_lit 0) ec7940_839_1_37

private theorem ec7940_839_1_177 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec7940_839_1_34 ec7940_839_1_154 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec7940_839_1_34 ec7940_839_1_154) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_839_1_34 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4000004) ec7940_839_1_34 ec7940_839_1_154

private theorem ec7940_839_1_181 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec7940_839_1_34 ec7940_839_1_154 ec7940_839_1_34 ec7940_839_1_154 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000004) ec7940_839_1_34 ec7940_839_1_154

private theorem ec7940_839_1_184 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec7940_839_1_34 ec7940_839_1_154 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec7940_839_1_34 ec7940_839_1_154) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_839_1_34 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4000004) ec7940_839_1_34 ec7940_839_1_154

private theorem ec7940_839_1_326 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec7940_839_1_34 ec7940_839_1_154 ec7940_839_1_7 ec7940_839_1_98 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000004) ec7940_839_1_34 ec7940_839_1_154 ec7940_839_1_7 ec7940_839_1_75 ec7940_839_1_98 ec7940_839_1_181

private theorem ec7940_839_1_442 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1397708) ec7940_839_1_171 (ec7940_839_1_441 p) ec7940_839_1_171 (ec7940_839_1_441 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1397708) ec7940_839_1_171 (ec7940_839_1_441 p)

private theorem ec7940_839_1_443 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1397708) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1397708) ec7940_839_1_171 (ec7940_839_1_441 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1397708) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1397708) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1397708) ec7940_839_1_171 (ec7940_839_1_441 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_839_1_171 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1397708) ec7940_839_1_171 (ec7940_839_1_441 p)

private theorem ec7940_839_1_444 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1397708) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1397708) ec7940_839_1_171 (ec7940_839_1_441 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1397708) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1397708) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1397708) ec7940_839_1_171 (ec7940_839_1_441 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1397708) ec7940_839_1_171 (ec7940_839_1_441 p)

private theorem ec7940_839_1_445 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1397708) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1397708) ec7940_839_1_171 (ec7940_839_1_441 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1397708) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1397708) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1397708) ec7940_839_1_171 (ec7940_839_1_441 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_839_1_171 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1397708) ec7940_839_1_171 (ec7940_839_1_441 p)

private theorem ec7940_839_1_447 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_839_1_446 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_839_1_446 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec7940_839_1_446 p)

private theorem ec7940_839_1_448 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_446 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_446 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_446 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec7940_839_1_446 p)

private theorem ec7940_839_1_449 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_446 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_446 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec7940_839_1_446 p)

private theorem ec7940_839_1_451 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_839_1_446 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_839_1_446 p) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_446 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec7940_839_1_446 p)

private theorem ec7940_839_1_453 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_839_1_446 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_839_1_446 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_839_1_446 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec7940_839_1_446 p)

private theorem ec7940_839_1_454 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_839_1_446 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_839_1_446 p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_446 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec7940_839_1_446 p)

private theorem ec7940_839_1_456 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_839_1_446 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_839_1_446 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec7940_839_1_446 p)

private theorem ec7940_839_1_469 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19660890054200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19660890054200) ec7940_839_1_214 (ec7940_839_1_467 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19660890054200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19660890054200) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19660890054200) ec7940_839_1_214 (ec7940_839_1_467 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_839_1_214 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 19660890054200) ec7940_839_1_214 (ec7940_839_1_467 p)

private theorem ec7940_839_1_471 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19660890054200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19660890054200) ec7940_839_1_214 (ec7940_839_1_467 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19660890054200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19660890054200) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19660890054200) ec7940_839_1_214 (ec7940_839_1_467 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_839_1_214 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 19660890054200) ec7940_839_1_214 (ec7940_839_1_467 p)

private theorem ec7940_839_1_472 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19660890054200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19660890054200) ec7940_839_1_214 (ec7940_839_1_467 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19660890054200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19660890054200) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19660890054200) ec7940_839_1_214 (ec7940_839_1_467 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 19660890054200) ec7940_839_1_214 (ec7940_839_1_467 p)

private theorem ec7940_839_1_473 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19660890054200) ec7940_839_1_214 (ec7940_839_1_467 p) ec7940_839_1_214 (ec7940_839_1_467 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 19660890054200) ec7940_839_1_214 (ec7940_839_1_467 p)

private theorem ec7940_839_1_476 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_839_1_470 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_839_1_470 p) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_839_1_470 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec7940_839_1_470 p)

private theorem ec7940_839_1_479 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_839_1_470 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_839_1_470 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec7940_839_1_470 p)

private theorem ec7940_839_1_480 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_839_1_470 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_839_1_470 p) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_470 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec7940_839_1_470 p)

private theorem ec7940_839_1_483 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec7940_839_1_75 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4000004) ec7940_839_1_34 ec7940_839_1_154 (Nat.add ec7940_839_1_112 ec7940_839_1_132) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec7940_839_1_75 (nat_lit 0) (ec7940_839_1_38 ec7940_839_1_7) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec7940_839_1_178) (ec7940_839_1_184 ec7940_839_1_7 ec7940_839_1_75 ec7940_839_1_98 ec7940_839_1_181) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec7940_839_1_178 ec7940_839_1_112 ec7940_839_1_132 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec7940_839_1_178 ec7940_839_1_81 Bool.true (nat_lit 999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec7940_839_1_178 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec7940_839_1_46 (nat_lit 0) ec7940_839_1_49 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec7940_839_1_178) (ec7940_839_1_177 (nat_lit 1) ec7940_839_1_46 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec7940_839_1_326) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec7940_839_1_178 ec7940_839_1_73 ec7940_839_1_75 ec7940_839_1_80 ec7940_839_1_94 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec7940_839_1_178 ec7940_839_1_46 ec7940_839_1_61 (nat_lit 1000000) (ec7940_839_1_184 (nat_lit 1) ec7940_839_1_46 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec7940_839_1_326)) (ec7940_839_1_177 ec7940_839_1_7 ec7940_839_1_75 ec7940_839_1_98 ec7940_839_1_181) ec7940_839_1_156))

private theorem ec7940_839_1_484 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec7940_839_1_45 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec7940_839_1_75 (ec7940_839_1_45 p) ec7940_839_1_483 (ec7940_839_1_114 p)

private theorem ec7940_839_1_486 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec7940_839_1_42 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec7940_839_1_45 p) (ec7940_839_1_42 p) (ec7940_839_1_484 p) (ec7940_839_1_107 p)

private theorem ec7940_839_1_489 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec7940_839_1_39 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec7940_839_1_150 p) (ec7940_839_1_39 p) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec7940_839_1_151 p) (ec7940_839_1_150 p) ((ec7940_839_1_68 p ec7940_839_1_27 ((by decide +kernel))).2.1 (ec7940_839_1_486 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec7940_839_1_150 p) (ec7940_839_1_151 p) (ec7940_839_1_18 p ec7940_839_1_27))) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (ec7940_839_1_133 p) (ec7940_839_1_5 p) (ec7940_839_1_23 p).2.1)

private theorem ec7940_839_1_492 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1397708) ec7940_839_1_171 (ec7940_839_1_441 p) ec7940_839_1_166 (ec7940_839_1_434 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_444 p ec7940_839_1_166 (ec7940_839_1_160 p) (ec7940_839_1_434 p) (ec7940_839_1_442 p)

private theorem ec7940_839_1_495 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1397708) ec7940_839_1_171 (ec7940_839_1_441 p) ec7940_839_1_164 (ec7940_839_1_433 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_444 p ec7940_839_1_164 ec7940_839_1_21 (ec7940_839_1_433 p) (ec7940_839_1_492 p)

private theorem ec7940_839_1_496 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19660890054200) ec7940_839_1_214 (ec7940_839_1_467 p) ec7940_839_1_206 (ec7940_839_1_466 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_472 p ec7940_839_1_206 (ec7940_839_1_187 p) (ec7940_839_1_466 p) (ec7940_839_1_473 p)

private theorem ec7940_839_1_497 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1397708) ec7940_839_1_171 (ec7940_839_1_441 p) ec7940_839_1_144 (ec7940_839_1_429 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_444 p ec7940_839_1_144 ec7940_839_1_143 (ec7940_839_1_429 p) (ec7940_839_1_495 p)

private theorem ec7940_839_1_498 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1397708) ec7940_839_1_171 (ec7940_839_1_441 p) ec7940_839_1_141 (ec7940_839_1_427 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_444 p ec7940_839_1_141 ec7940_839_1_22 (ec7940_839_1_427 p) (ec7940_839_1_497 p)

private theorem ec7940_839_1_499 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19660890054200) ec7940_839_1_214 (ec7940_839_1_467 p) ec7940_839_1_194 (ec7940_839_1_464 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_472 p ec7940_839_1_194 (ec7940_839_1_218 p) (ec7940_839_1_464 p) (ec7940_839_1_496 p)

private theorem ec7940_839_1_500 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1397708) ec7940_839_1_171 (ec7940_839_1_441 p) ec7940_839_1_127 (ec7940_839_1_417 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_444 p ec7940_839_1_127 (ec7940_839_1_227 p) (ec7940_839_1_417 p) (ec7940_839_1_498 p)

private theorem ec7940_839_1_501 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1397708) ec7940_839_1_171 (ec7940_839_1_441 p) ec7940_839_1_122 (ec7940_839_1_410 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_444 p ec7940_839_1_122 ec7940_839_1_20 (ec7940_839_1_410 p) (ec7940_839_1_500 p)

private theorem ec7940_839_1_502 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19660890054200) ec7940_839_1_214 (ec7940_839_1_467 p) ec7940_839_1_191 (ec7940_839_1_462 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_472 p ec7940_839_1_191 (ec7940_839_1_174 p) (ec7940_839_1_462 p) (ec7940_839_1_499 p)

private theorem ec7940_839_1_504 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1397708) ec7940_839_1_171 (ec7940_839_1_441 p) ec7940_839_1_117 (ec7940_839_1_404 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_444 p ec7940_839_1_117 (ec7940_839_1_71 p) (ec7940_839_1_404 p) (ec7940_839_1_501 p)

private theorem ec7940_839_1_505 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1397708) ec7940_839_1_171 (ec7940_839_1_441 p) ec7940_839_1_116 (ec7940_839_1_394 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_444 p ec7940_839_1_116 (ec7940_839_1_70 p) (ec7940_839_1_394 p) (ec7940_839_1_504 p)

private theorem ec7940_839_1_506 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19660890054200) ec7940_839_1_214 (ec7940_839_1_467 p) ec7940_839_1_180 (ec7940_839_1_457 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_472 p ec7940_839_1_180 (ec7940_839_1_231 p) (ec7940_839_1_457 p) (ec7940_839_1_502 p)

private theorem ec7940_839_1_507 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1397708) ec7940_839_1_171 (ec7940_839_1_441 p) ec7940_839_1_103 (ec7940_839_1_378 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_444 p ec7940_839_1_103 ec7940_839_1_96 (ec7940_839_1_378 p) (ec7940_839_1_505 p)

private theorem ec7940_839_1_508 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1397708) ec7940_839_1_171 (ec7940_839_1_441 p) ec7940_839_1_89 (ec7940_839_1_365 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_444 p ec7940_839_1_89 ec7940_839_1_17 (ec7940_839_1_365 p) (ec7940_839_1_507 p)

private theorem ec7940_839_1_509 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19660890054200) ec7940_839_1_214 (ec7940_839_1_467 p) ec7940_839_1_170 (ec7940_839_1_439 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_472 p ec7940_839_1_170 (ec7940_839_1_257 p) (ec7940_839_1_439 p) (ec7940_839_1_506 p)

private theorem ec7940_839_1_510 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1397708) ec7940_839_1_171 (ec7940_839_1_441 p) ec7940_839_1_67 ec7940_839_1_279 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_444 p ec7940_839_1_67 (ec7940_839_1_284 p) ec7940_839_1_279 (ec7940_839_1_508 p)

private theorem ec7940_839_1_511 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1397708) ec7940_839_1_171 (ec7940_839_1_441 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec7940_839_1_137) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_839_1_171 ec7940_839_1_24) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_445 p ec7940_839_1_24 ec7940_839_1_137 ec7940_839_1_159 (ec7940_839_1_510 p)

private theorem ec7940_839_1_515 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19660890054200) ec7940_839_1_214 (ec7940_839_1_467 p) ec7940_839_1_167 (ec7940_839_1_435 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_472 p ec7940_839_1_167 (ec7940_839_1_71 p) (ec7940_839_1_435 p) (ec7940_839_1_509 p)

private theorem ec7940_839_1_519 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_839_1_446 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec7940_839_1_21) ec7940_839_1_290 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec7940_839_1_137) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec7940_839_1_21) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_446 p) (Nat.add ec7940_839_1_207 ec7940_839_1_290) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_454 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec7940_839_1_137) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec7940_839_1_21) ec7940_839_1_207 ec7940_839_1_290 (ec7940_839_1_447 p ec7940_839_1_137 ec7940_839_1_195 (nat_lit 594) (ec7940_839_1_511 p))

private theorem ec7940_839_1_527 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19660890054200) ec7940_839_1_214 (ec7940_839_1_467 p) ec7940_839_1_162 (ec7940_839_1_430 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_472 p ec7940_839_1_162 (ec7940_839_1_228 p) (ec7940_839_1_430 p) (ec7940_839_1_515 p)

private theorem ec7940_839_1_537 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19660890054200) ec7940_839_1_214 (ec7940_839_1_467 p) ec7940_839_1_147 (ec7940_839_1_424 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_472 p ec7940_839_1_147 (ec7940_839_1_233 p) (ec7940_839_1_424 p) (ec7940_839_1_527 p)

private theorem ec7940_839_1_542 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_839_1_446 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec7940_839_1_40 ec7940_839_1_22)) (Nat.add ec7940_839_1_222 ec7940_839_1_277) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_453 p ec7940_839_1_40 ec7940_839_1_22 ec7940_839_1_222 ec7940_839_1_277 (ec7940_839_1_447 p ec7940_839_1_17 ec7940_839_1_215 (nat_lit 6) (ec7940_839_1_445 p ec7940_839_1_89 ec7940_839_1_17 (ec7940_839_1_365 p) (ec7940_839_1_507 p))) (ec7940_839_1_445 p ec7940_839_1_141 ec7940_839_1_22 (ec7940_839_1_427 p) (ec7940_839_1_497 p))

private theorem ec7940_839_1_543 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec7940_839_1_137) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec7940_839_1_21) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_446 p) (Nat.add ec7940_839_1_207 ec7940_839_1_290) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_519 p (ec7940_839_1_456 p ec7940_839_1_21 ec7940_839_1_285 (nat_lit 256) (ec7940_839_1_443 p ec7940_839_1_164 ec7940_839_1_21 (ec7940_839_1_433 p) (ec7940_839_1_492 p)))

private theorem ec7940_839_1_544 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_446 p) (Nat.add ec7940_839_1_207 ec7940_839_1_290) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_543 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).1

private theorem ec7940_839_1_548 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19660890054200) ec7940_839_1_214 (ec7940_839_1_467 p) ec7940_839_1_139 (ec7940_839_1_418 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_472 p ec7940_839_1_139 (ec7940_839_1_84 p) (ec7940_839_1_418 p) (ec7940_839_1_537 p)

private theorem ec7940_839_1_554 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_839_1_446 p) ec7940_839_1_20 ec7940_839_1_262 → @Eq Real ec7940_839_1_20 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec7940_839_1_40 ec7940_839_1_22) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_446 p) (Nat.add ec7940_839_1_340 ec7940_839_1_262) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_451 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec7940_839_1_40 ec7940_839_1_22) ec7940_839_1_20 ec7940_839_1_340 ec7940_839_1_262 (ec7940_839_1_542 p)

private theorem ec7940_839_1_560 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19660890054200) ec7940_839_1_214 (ec7940_839_1_467 p)) ec7940_839_1_17 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_839_1_214 ec7940_839_1_131) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_471 p ec7940_839_1_131 ec7940_839_1_17 (ec7940_839_1_413 p) (ec7940_839_1_548 p)

private theorem ec7940_839_1_561 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19660890054200) ec7940_839_1_214 (ec7940_839_1_467 p) ec7940_839_1_131 (ec7940_839_1_413 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_472 p ec7940_839_1_131 ec7940_839_1_17 (ec7940_839_1_413 p) (ec7940_839_1_548 p)

private theorem ec7940_839_1_566 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LE.le Real Real.instLE ec7940_839_1_96 (ec7940_839_1_70 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_446 p) (Nat.add ec7940_839_1_223 ec7940_839_1_236) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_454 p ec7940_839_1_96 (ec7940_839_1_70 p) ec7940_839_1_223 ec7940_839_1_236 (ec7940_839_1_445 p ec7940_839_1_103 ec7940_839_1_96 (ec7940_839_1_378 p) (ec7940_839_1_505 p)) (ec7940_839_1_443 p ec7940_839_1_116 (ec7940_839_1_70 p) (ec7940_839_1_394 p) (ec7940_839_1_504 p))

private theorem ec7940_839_1_569 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_839_1_470 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec7940_839_1_17) (Nat.mul (nat_lit 2) ec7940_839_1_296) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_479 p ec7940_839_1_17 ec7940_839_1_296 (nat_lit 2) (ec7940_839_1_560 p)

private theorem ec7940_839_1_571 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19660890054200) ec7940_839_1_214 (ec7940_839_1_467 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec7940_839_1_19) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_839_1_214 ec7940_839_1_123) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_469 p ec7940_839_1_123 ec7940_839_1_19 (ec7940_839_1_406 p) (ec7940_839_1_561 p)

private theorem ec7940_839_1_572 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19660890054200) ec7940_839_1_214 (ec7940_839_1_467 p)) ec7940_839_1_19 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_839_1_214 ec7940_839_1_123) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_471 p ec7940_839_1_123 ec7940_839_1_19 (ec7940_839_1_406 p) (ec7940_839_1_561 p)

private theorem ec7940_839_1_573 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19660890054200) ec7940_839_1_214 (ec7940_839_1_467 p) ec7940_839_1_123 (ec7940_839_1_406 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_472 p ec7940_839_1_123 ec7940_839_1_19 (ec7940_839_1_406 p) (ec7940_839_1_561 p)

private theorem ec7940_839_1_574 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_446 p) (Nat.add ec7940_839_1_223 ec7940_839_1_236) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_566 p (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec7940_839_1_75 (ec7940_839_1_45 p) (ec7940_839_1_114 p) ec7940_839_1_483)

private theorem ec7940_839_1_577 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_446 p) (Nat.mul (Nat.succ (nat_lit 6399)) ec7940_839_1_327) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_449 p ec7940_839_1_327 Bool.false (nat_lit 6399) (ec7940_839_1_574 p)

private theorem ec7940_839_1_578 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_839_1_470 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec7940_839_1_17) ec7940_839_1_299 → @Eq Real ec7940_839_1_19 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec7940_839_1_17) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_470 p) (Nat.add ec7940_839_1_289 ec7940_839_1_299) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_480 p ec7940_839_1_19 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec7940_839_1_17) ec7940_839_1_289 ec7940_839_1_299 (ec7940_839_1_571 p)

private theorem ec7940_839_1_580 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19660890054200) ec7940_839_1_214 (ec7940_839_1_467 p)) (ec7940_839_1_78 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_839_1_214 ec7940_839_1_118) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_471 p ec7940_839_1_118 (ec7940_839_1_78 p) (ec7940_839_1_397 p) (ec7940_839_1_573 p)

private theorem ec7940_839_1_582 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19660890054200) ec7940_839_1_214 (ec7940_839_1_467 p) ec7940_839_1_118 (ec7940_839_1_397 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_472 p ec7940_839_1_118 (ec7940_839_1_78 p) (ec7940_839_1_397 p) (ec7940_839_1_573 p)

private theorem ec7940_839_1_585 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_839_1_470 p) ec7940_839_1_19 ec7940_839_1_291 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_839_1_470 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_839_1_78 p) ec7940_839_1_19) (Nat.add ec7940_839_1_288 ec7940_839_1_291) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_476 p (ec7940_839_1_78 p) ec7940_839_1_19 ec7940_839_1_288 ec7940_839_1_291 (ec7940_839_1_580 p)

private theorem ec7940_839_1_588 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19660890054200) ec7940_839_1_214 (ec7940_839_1_467 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec7940_839_1_146 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_839_1_214 ec7940_839_1_115) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_469 p ec7940_839_1_115 (ec7940_839_1_146 p) (ec7940_839_1_367 p) (ec7940_839_1_582 p)

private theorem ec7940_839_1_597 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_839_1_470 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_839_1_78 p) ec7940_839_1_19) ec7940_839_1_363 → @Eq Real (ec7940_839_1_146 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_839_1_78 p) ec7940_839_1_19) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_470 p) (Nat.add ec7940_839_1_283 ec7940_839_1_363) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_480 p (ec7940_839_1_146 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_839_1_78 p) ec7940_839_1_19) ec7940_839_1_283 ec7940_839_1_363 (ec7940_839_1_588 p)

private theorem ec7940_839_1_598 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real ec7940_839_1_20 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec7940_839_1_40 ec7940_839_1_22) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_446 p) (Nat.add ec7940_839_1_340 ec7940_839_1_262) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_554 p (ec7940_839_1_443 p ec7940_839_1_122 ec7940_839_1_20 (ec7940_839_1_410 p) (ec7940_839_1_500 p))

private theorem ec7940_839_1_599 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_446 p) (Nat.add ec7940_839_1_340 ec7940_839_1_262) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_598 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 1000000) (nat_lit 6) (nat_lit 2) (nat_lit 15625) ((by decide +kernel)) ((by decide +kernel)))

private theorem ec7940_839_1_647 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_446 p) (Nat.add ec7940_839_1_362 ec7940_839_1_331) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_448 p ec7940_839_1_362 ec7940_839_1_331 Bool.false Bool.false (ec7940_839_1_449 p ec7940_839_1_359 Bool.false (nat_lit 6399) (ec7940_839_1_451 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec7940_839_1_21) ec7940_839_1_22 ec7940_839_1_294 ec7940_839_1_274 (ec7940_839_1_447 p ec7940_839_1_21 ec7940_839_1_286 (nat_lit 6) (ec7940_839_1_445 p ec7940_839_1_164 ec7940_839_1_21 (ec7940_839_1_433 p) (ec7940_839_1_492 p))) (ec7940_839_1_443 p ec7940_839_1_141 ec7940_839_1_22 (ec7940_839_1_427 p) (ec7940_839_1_497 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 15625) (nat_lit 6) (nat_lit 5) ((by decide +kernel))))) (ec7940_839_1_577 p)

private theorem ec7940_839_1_658 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real ec7940_839_1_19 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec7940_839_1_17) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_470 p) (Nat.add ec7940_839_1_289 ec7940_839_1_299) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_578 p (ec7940_839_1_569 p)

private theorem ec7940_839_1_659 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_470 p) (Nat.add ec7940_839_1_289 ec7940_839_1_299) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_658 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 4) (nat_lit 2) (nat_lit 2) ((by decide +kernel)))

private theorem ec7940_839_1_666 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_839_1_470 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_839_1_78 p) ec7940_839_1_19) (Nat.add ec7940_839_1_288 ec7940_839_1_291) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_585 p (ec7940_839_1_572 p)

private theorem ec7940_839_1_702 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (ec7940_839_1_146 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_839_1_78 p) ec7940_839_1_19) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_470 p) (Nat.add ec7940_839_1_283 ec7940_839_1_363) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_597 p (ec7940_839_1_666 p)

private theorem ec7940_839_1_703 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_470 p) (Nat.add ec7940_839_1_283 ec7940_839_1_363) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_702 p ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec7940_839_1_138 p) (ec7940_839_1_39 p) Bool.false (nat_lit 4) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec7940_839_1_74 (ec7940_839_1_39 p) Bool.false (nat_lit 4) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec7940_839_1_29)) ((by decide +kernel))).1 (ec7940_839_1_489 p))

private theorem ec7940_1604_1_26 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), And (And (@LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p))) (And (@LE.le Nat instLENat (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p))) (And (@LE.le Nat instLENat (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p)) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p))) (@LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p)))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p)))))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p))) (Real.exp (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p))))) (@LE.le Real Real.instLE (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p)) (Real.exp (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p)))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.bounds (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p)

private theorem ec7940_1604_1_31 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), And (@LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p))) (And (@LE.le Nat instLENat (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p))) (And (@LE.le Nat instLENat (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p)) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p))) (@LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p)))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ (ec7940_1604_1_26 p).1

private theorem ec7940_1604_1_39 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec7940_1604_1_0 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec7940_1604_1_0 p)).1

private theorem ec7940_1604_1_53 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false (nat_lit 0)

private theorem ec7940_1604_1_77 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@Nat.cast Real Real.instNatCast ec7940_1604_1_40) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false ec7940_1604_1_40 (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec7940_1604_1_40

private theorem ec7940_1604_1_93 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (ec7940_1604_1_76 p) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1604_1_76 p) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec7940_1604_1_76 p)

private theorem ec7940_1604_1_108 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (a b c : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1604_1_76 p) b)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1604_1_76 p) c) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec7940_1604_1_76 p)

private theorem ec7940_1604_1_111 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (a b c : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1604_1_76 p) a) b) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1604_1_76 p) c) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec7940_1604_1_76 p)

private theorem ec7940_1604_1_112 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec7940_1604_1_76 p))) (ec7940_1604_1_76 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec7940_1604_1_76 p)).2

private theorem ec7940_1604_1_117 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 15625) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 15625) (nat_lit 6) (nat_lit 5) ((by decide +kernel))

private theorem ec7940_1604_1_132 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_1604_1_76 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec7940_1604_1_76 p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_1604_1_76 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec7940_1604_1_76 p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec7940_1604_1_76 p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1604_1_76 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_1604_1_76 p) → @LE.le Real Real.instLE (ec7940_1604_1_76 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec7940_1604_1_76 p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec7940_1604_1_76 p)

private theorem ec7940_1604_1_135 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 4) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 4) (nat_lit 2) (nat_lit 2) ((by decide +kernel))

private theorem ec7940_1604_1_148 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec7940_1604_1_95), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec7940_1604_1_95 s ec7940_1604_1_95 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 16124) ec7940_1604_1_95

private theorem ec7940_1604_1_150 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec7940_1604_1_95) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec7940_1604_1_95 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec7940_1604_1_95 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1604_1_95 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 16124) ec7940_1604_1_95

private theorem ec7940_1604_1_151 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec7940_1604_1_95) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec7940_1604_1_95 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec7940_1604_1_95 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 16124) ec7940_1604_1_95 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec7940_1604_1_95 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 16124) ec7940_1604_1_95

private theorem ec7940_1604_1_152 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) ec7940_1604_1_60 (ec7940_1604_1_3 p))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast ec7940_1604_1_60) (@Nat.cast Real Real.instNatCast (ec7940_1604_1_3 p))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul ec7940_1604_1_60 (ec7940_1604_1_3 p)

private theorem ec7940_1604_1_160 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec7940_1604_1_95) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec7940_1604_1_95 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec7940_1604_1_95 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1604_1_95 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 16124) ec7940_1604_1_95

private theorem ec7940_1604_1_175 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec7940_1604_1_95) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec7940_1604_1_95 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec7940_1604_1_95 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 16124) ec7940_1604_1_95

private theorem ec7940_1604_1_228 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (ec7940_1604_1_4 p)) (@Nat.cast Real Real.instNatCast (ec7940_1604_1_0 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (ec7940_1604_1_4 p) (ec7940_1604_1_0 p) (ec7940_1604_1_31 p).2.1

private theorem ec7940_1604_1_231 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1000000) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 15625) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 1000000) (nat_lit 6) (nat_lit 2) (nat_lit 15625) ((by decide +kernel)) ((by decide +kernel))

private theorem ec7940_1604_1_233 :
    @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).1

private theorem ec7940_1604_1_266 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast ec7940_1604_1_40) (@Nat.cast Real Real.instNatCast (ec7940_1604_1_4 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe ec7940_1604_1_40 (ec7940_1604_1_4 p) (ec7940_1604_1_31 p).1

private theorem ec7940_1604_1_267 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1604_1_76 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_1604_1_76 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec7940_1604_1_76 p)).2.1 (ec7940_1604_1_39 p)

private theorem ec7940_1604_1_285 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_1604_1_76 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec7940_1604_1_76 p) ec7940_1604_1_51)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec7940_1604_1_76 p) ec7940_1604_1_51)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec7940_1604_1_51 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1604_1_76 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_1604_1_76 p) → @LE.le Real Real.instLE (ec7940_1604_1_76 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec7940_1604_1_76 p) ec7940_1604_1_51) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ (ec7940_1604_1_132 p ec7940_1604_1_51 ((by decide +kernel))).2

private theorem ec7940_1604_1_286 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_1604_1_76 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec7940_1604_1_76 p) ec7940_1604_1_46)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec7940_1604_1_76 p) ec7940_1604_1_46)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec7940_1604_1_46 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1604_1_76 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_1604_1_76 p) → @LE.le Real Real.instLE (ec7940_1604_1_76 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec7940_1604_1_76 p) ec7940_1604_1_46) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ (ec7940_1604_1_132 p ec7940_1604_1_46 ((by decide +kernel))).2

private theorem ec7940_1604_1_299 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec7940_1604_1_76 p) ec7940_1604_1_51)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec7940_1604_1_51 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1604_1_76 p))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ (ec7940_1604_1_285 p).2.1

private theorem ec7940_1604_1_306 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec7940_1604_1_122) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1000000) (nat_lit 1)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.false ec7940_1604_1_122 Bool.false (nat_lit 1000000) (nat_lit 1) ec7940_1604_1_77

private theorem ec7940_1604_1_316 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (ec7940_1604_1_301 p) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1604_1_301 p) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec7940_1604_1_301 p)

private theorem ec7940_1604_1_349 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec7940_1604_1_330 p))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec7940_1604_1_330 p))) (ec7940_1604_1_330 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec7940_1604_1_330 p)

private theorem ec7940_1604_1_353 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (b : Real), (@LE.le Real Real.instLE (ec7940_1604_1_333 p) b → False) → @LT.lt Real Real.instLT b (ec7940_1604_1_333 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec7940_1604_1_333 p)

private theorem ec7940_1604_1_356 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec7940_1604_1_115 (ec7940_1604_1_65 p)) (ec7940_1604_1_65 p) Bool.false (nat_lit 4) (nat_lit 1) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec7940_1604_1_115 (ec7940_1604_1_65 p) Bool.false (nat_lit 4) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec7940_1604_1_60)

private theorem ec7940_1604_1_357 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec7940_1604_1_330 p))) (ec7940_1604_1_330 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ (ec7940_1604_1_349 p).2

private theorem ec7940_1604_1_358 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec7940_1604_1_330 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ (ec7940_1604_1_349 p).1

private theorem ec7940_1604_1_359 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec7940_1604_1_333 p))) (ec7940_1604_1_333 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec7940_1604_1_333 p)).2

private theorem ec7940_1604_1_404 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.base p) (ec7940_1604_1_379 p))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.base p)) (ec7940_1604_1_379 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.base p) (ec7940_1604_1_379 p)

private theorem ec7940_1604_1_405 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec7940_1604_1_333 p)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec7940_1604_1_333 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec7940_1604_1_333 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 8) y) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_53 (nat_lit 8) (ec7940_1604_1_333 p)

private theorem ec7940_1604_1_425 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec7940_1604_1_48 ec7940_1604_1_346 ec7940_1604_1_48 ec7940_1604_1_346 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000004) ec7940_1604_1_48 ec7940_1604_1_346

private theorem ec7940_1604_1_428 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec7940_1604_1_48 ec7940_1604_1_346 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec7940_1604_1_48 ec7940_1604_1_346) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1604_1_48 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4000004) ec7940_1604_1_48 ec7940_1604_1_346

private theorem ec7940_1604_1_438 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec7940_1604_1_307 (ec7940_1604_1_81 p)) (ec7940_1604_1_81 p) Bool.false (nat_lit 1000) (nat_lit 1) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec7940_1604_1_307 (ec7940_1604_1_81 p) Bool.false (nat_lit 1000) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000))

private theorem ec7940_1604_1_440 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) ec7940_1604_1_49 (ec7940_1604_1_371 p))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast ec7940_1604_1_49) (@Nat.cast Real Real.instNatCast (ec7940_1604_1_371 p))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul ec7940_1604_1_49 (ec7940_1604_1_371 p)

private theorem ec7940_1604_1_442 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec7940_1604_1_48 ec7940_1604_1_346 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec7940_1604_1_48 ec7940_1604_1_346) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1604_1_48 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4000004) ec7940_1604_1_48 ec7940_1604_1_346

private theorem ec7940_1604_1_510 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec7940_1604_1_89 ec7940_1604_1_432 ec7940_1604_1_89 ec7940_1604_1_432 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 850232) ec7940_1604_1_89 ec7940_1604_1_432

private theorem ec7940_1604_1_513 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec7940_1604_1_89 ec7940_1604_1_432 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec7940_1604_1_89 ec7940_1604_1_432 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 850232) ec7940_1604_1_89 ec7940_1604_1_432

private theorem ec7940_1604_1_515 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec7940_1604_1_89 ec7940_1604_1_432 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 850232) ec7940_1604_1_89 ec7940_1604_1_432) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1604_1_89 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 850232) ec7940_1604_1_89 ec7940_1604_1_432

private theorem ec7940_1604_1_516 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec7940_1604_1_89 ec7940_1604_1_432 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 850232) ec7940_1604_1_89 ec7940_1604_1_432) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1604_1_89 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 850232) ec7940_1604_1_89 ec7940_1604_1_432

private theorem ec7940_1604_1_518 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (y a b c : Real), @Eq Real (ec7940_1604_1_512 p) a → @Eq Real y b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1604_1_512 p) y) c :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec7940_1604_1_512 p)

private theorem ec7940_1604_1_520 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (ec7940_1604_1_512 p) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1604_1_512 p) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec7940_1604_1_512 p)

private theorem ec7940_1604_1_522 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec7940_1604_1_511 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec7940_1604_1_511 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec7940_1604_1_511

private theorem ec7940_1604_1_524 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec7940_1604_1_511 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec7940_1604_1_511 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec7940_1604_1_511

private theorem ec7940_1604_1_530 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec7940_1604_1_511 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec7940_1604_1_511 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec7940_1604_1_511

private theorem ec7940_1604_1_548 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec7940_1604_1_58 ec7940_1604_1_496 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec7940_1604_1_58 ec7940_1604_1_496) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1604_1_58 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 680) ec7940_1604_1_58 ec7940_1604_1_496

private theorem ec7940_1604_1_549 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (ec7940_1604_1_536 p) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1604_1_536 p) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec7940_1604_1_536 p)

private theorem ec7940_1604_1_550 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (y a b c : Real), @Eq Real (ec7940_1604_1_536 p) a → @Eq Real y b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1604_1_536 p) y) c :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec7940_1604_1_536 p)

private theorem ec7940_1604_1_552 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec7940_1604_1_58 ec7940_1604_1_496 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec7940_1604_1_58 ec7940_1604_1_496) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1604_1_58 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 680) ec7940_1604_1_58 ec7940_1604_1_496

private theorem ec7940_1604_1_553 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (ec7940_1604_1_547 p) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1604_1_547 p) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec7940_1604_1_547 p)

private theorem ec7940_1604_1_555 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x y a b : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1604_1_536 p) x) a → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1604_1_536 p) y) b → @Eq Real x y → @Eq Real a b :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec7940_1604_1_536 p)

private theorem ec7940_1604_1_556 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec7940_1604_1_58 ec7940_1604_1_496 ec7940_1604_1_58 ec7940_1604_1_496 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 680) ec7940_1604_1_58 ec7940_1604_1_496

private theorem ec7940_1604_1_563 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec7940_1604_1_551 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec7940_1604_1_551 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec7940_1604_1_551

private theorem ec7940_1604_1_569 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec7940_1604_1_551 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec7940_1604_1_551 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec7940_1604_1_551

private theorem ec7940_1604_1_573 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec7940_1604_1_95 ec7940_1604_1_492 ec7940_1604_1_95 ec7940_1604_1_492 :=
  ec7940_1604_1_148 ec7940_1604_1_492

private theorem ec7940_1604_1_574 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec7940_1604_1_95 ec7940_1604_1_492 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec7940_1604_1_95 ec7940_1604_1_492 d t :=
  ec7940_1604_1_175 ec7940_1604_1_492

private theorem ec7940_1604_1_576 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec7940_1604_1_95 ec7940_1604_1_492 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec7940_1604_1_95 ec7940_1604_1_492) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1604_1_95 d) :=
  ec7940_1604_1_160 ec7940_1604_1_492

private theorem ec7940_1604_1_577 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec7940_1604_1_125 (ec7940_1604_1_400 p)) (ec7940_1604_1_400 p) Bool.false (nat_lit 2) (nat_lit 1) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec7940_1604_1_125 (ec7940_1604_1_400 p) Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec7940_1604_1_49)

private theorem ec7940_1604_1_578 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec7940_1604_1_95 ec7940_1604_1_492 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec7940_1604_1_95 ec7940_1604_1_492) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1604_1_95 d) :=
  ec7940_1604_1_150 ec7940_1604_1_492

private theorem ec7940_1604_1_581 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec7940_1604_1_575 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec7940_1604_1_575 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec7940_1604_1_575

private theorem ec7940_1604_1_582 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec7940_1604_1_575 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec7940_1604_1_575 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec7940_1604_1_575

private theorem ec7940_1604_1_586 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec7940_1604_1_95 (ec7940_1604_1_507 p) ec7940_1604_1_95 (ec7940_1604_1_507 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_148 (ec7940_1604_1_507 p)

private theorem ec7940_1604_1_589 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec7940_1604_1_95 (ec7940_1604_1_507 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec7940_1604_1_95 (ec7940_1604_1_507 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_175 (ec7940_1604_1_507 p)

private theorem ec7940_1604_1_591 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec7940_1604_1_95 (ec7940_1604_1_507 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec7940_1604_1_95 (ec7940_1604_1_507 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1604_1_95 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_150 (ec7940_1604_1_507 p)

private theorem ec7940_1604_1_594 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec7940_1604_1_95 (ec7940_1604_1_507 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec7940_1604_1_95 (ec7940_1604_1_507 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1604_1_95 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_160 (ec7940_1604_1_507 p)

private theorem ec7940_1604_1_599 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_593 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_593 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec7940_1604_1_593 p)

private theorem ec7940_1604_1_600 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_593 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_593 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec7940_1604_1_593 p)

private theorem ec7940_1604_1_606 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec7940_1604_1_95 (ec7940_1604_1_532 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec7940_1604_1_95 (ec7940_1604_1_532 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1604_1_95 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_160 (ec7940_1604_1_532 p)

private theorem ec7940_1604_1_607 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec7940_1604_1_95 (ec7940_1604_1_532 p) ec7940_1604_1_95 (ec7940_1604_1_532 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_148 (ec7940_1604_1_532 p)

private theorem ec7940_1604_1_610 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec7940_1604_1_95 (ec7940_1604_1_532 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec7940_1604_1_95 (ec7940_1604_1_532 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1604_1_95 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_150 (ec7940_1604_1_532 p)

private theorem ec7940_1604_1_611 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (b c : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec7940_1604_1_69 b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1604_1_536 p) ec7940_1604_1_69) b) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1604_1_536 p) c) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec7940_1604_1_536 p) ec7940_1604_1_69

private theorem ec7940_1604_1_612 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec7940_1604_1_95 (ec7940_1604_1_532 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec7940_1604_1_95 (ec7940_1604_1_532 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_175 (ec7940_1604_1_532 p)

private theorem ec7940_1604_1_613 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_609 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_609 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec7940_1604_1_609 p)

private theorem ec7940_1604_1_616 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_609 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_609 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec7940_1604_1_609 p)

private theorem ec7940_1604_1_635 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_1604_1_76 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_1604_1_536 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1604_1_76 p) (ec7940_1604_1_536 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_1604_1_76 p) → @LE.le Real Real.instLE (ec7940_1604_1_536 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1604_1_76 p) (ec7940_1604_1_536 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec7940_1604_1_76 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_1604_1_536 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1604_1_76 p) (ec7940_1604_1_536 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec7940_1604_1_76 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec7940_1604_1_536 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1604_1_76 p) (ec7940_1604_1_536 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_1604_1_76 p) → @LE.le Real Real.instLE (ec7940_1604_1_76 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1604_1_76 p) (ec7940_1604_1_536 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_1604_1_536 p) → @LE.le Real Real.instLE (ec7940_1604_1_536 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1604_1_76 p) (ec7940_1604_1_536 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1604_1_76 p) (ec7940_1604_1_536 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1604_1_76 p) (ec7940_1604_1_536 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1604_1_76 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1604_1_536 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1604_1_76 p) (ec7940_1604_1_536 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1604_1_76 p) (ec7940_1604_1_536 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1604_1_76 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1604_1_536 p)))))))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec7940_1604_1_76 p) (ec7940_1604_1_536 p)).2.2.2.2

private theorem ec7940_1604_1_637 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1604_1_633 p) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (ec7940_1604_1_633 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec7940_1604_1_633 p)

private theorem ec7940_1604_1_641 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (ec7940_1604_1_633 p)) (ec7940_1604_1_633 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec7940_1604_1_633 p)

private theorem ec7940_1604_1_643 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec7940_1604_1_171 ec7940_1604_1_554 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55670000) ec7940_1604_1_171 ec7940_1604_1_554) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1604_1_171 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 55670000) ec7940_1604_1_171 ec7940_1604_1_554

private theorem ec7940_1604_1_645 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec7940_1604_1_171 ec7940_1604_1_554 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55670000) ec7940_1604_1_171 ec7940_1604_1_554) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1604_1_171 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 55670000) ec7940_1604_1_171 ec7940_1604_1_554

private theorem ec7940_1604_1_647 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec7940_1604_1_171 ec7940_1604_1_554 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec7940_1604_1_171 ec7940_1604_1_554 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 55670000) ec7940_1604_1_171 ec7940_1604_1_554

private theorem ec7940_1604_1_649 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec7940_1604_1_171 ec7940_1604_1_554 ec7940_1604_1_171 ec7940_1604_1_554 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 55670000) ec7940_1604_1_171 ec7940_1604_1_554

private theorem ec7940_1604_1_653 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec7940_1604_1_648 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec7940_1604_1_648 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec7940_1604_1_648

private theorem ec7940_1604_1_654 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec7940_1604_1_648 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec7940_1604_1_648 y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec7940_1604_1_648 (Nat.add k l) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec7940_1604_1_648

private theorem ec7940_1604_1_656 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec7940_1604_1_648 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec7940_1604_1_648 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec7940_1604_1_648

private theorem ec7940_1604_1_659 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec7940_1604_1_648 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec7940_1604_1_648 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec7940_1604_1_648

private theorem ec7940_1604_1_660 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec7940_1604_1_648 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec7940_1604_1_648 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec7940_1604_1_648 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec7940_1604_1_648

private theorem ec7940_1604_1_666 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec7940_1604_1_97 ec7940_1604_1_592 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec7940_1604_1_97 ec7940_1604_1_592) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1604_1_97 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 503944) ec7940_1604_1_97 ec7940_1604_1_592

private theorem ec7940_1604_1_668 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x y a b : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1604_1_655 p) x) a → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1604_1_655 p) y) b → @Eq Real x y → @Eq Real a b :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec7940_1604_1_655 p)

private theorem ec7940_1604_1_669 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec7940_1604_1_87 ec7940_1604_1_588 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec7940_1604_1_87 ec7940_1604_1_588 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1076) ec7940_1604_1_87 ec7940_1604_1_588

private theorem ec7940_1604_1_672 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec7940_1604_1_97 ec7940_1604_1_592 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec7940_1604_1_97 ec7940_1604_1_592) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1604_1_97 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 503944) ec7940_1604_1_97 ec7940_1604_1_592

private theorem ec7940_1604_1_673 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec7940_1604_1_87 ec7940_1604_1_588 ec7940_1604_1_87 ec7940_1604_1_588 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1076) ec7940_1604_1_87 ec7940_1604_1_588

private theorem ec7940_1604_1_676 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec7940_1604_1_97 ec7940_1604_1_592 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec7940_1604_1_97 ec7940_1604_1_592 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 503944) ec7940_1604_1_97 ec7940_1604_1_592

private theorem ec7940_1604_1_677 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec7940_1604_1_97 ec7940_1604_1_592 ec7940_1604_1_97 ec7940_1604_1_592 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 503944) ec7940_1604_1_97 ec7940_1604_1_592

private theorem ec7940_1604_1_680 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec7940_1604_1_87 ec7940_1604_1_588 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec7940_1604_1_87 ec7940_1604_1_588) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1604_1_87 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1076) ec7940_1604_1_87 ec7940_1604_1_588

private theorem ec7940_1604_1_681 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec7940_1604_1_87 ec7940_1604_1_588 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec7940_1604_1_87 ec7940_1604_1_588) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1604_1_87 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1076) ec7940_1604_1_87 ec7940_1604_1_588

private theorem ec7940_1604_1_682 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec7940_1604_1_674 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec7940_1604_1_674 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec7940_1604_1_674

private theorem ec7940_1604_1_685 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec7940_1604_1_670 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec7940_1604_1_670 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec7940_1604_1_670

private theorem ec7940_1604_1_686 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec7940_1604_1_670 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec7940_1604_1_670 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec7940_1604_1_670

private theorem ec7940_1604_1_687 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec7940_1604_1_670 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec7940_1604_1_670 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec7940_1604_1_670

private theorem ec7940_1604_1_689 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (y : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_1604_1_655 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1604_1_655 p) y)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_1604_1_655 p) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1604_1_655 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec7940_1604_1_655 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1604_1_655 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec7940_1604_1_655 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1604_1_655 p) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_1604_1_655 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1604_1_655 p) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_1604_1_655 p) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1604_1_655 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec7940_1604_1_655 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1604_1_655 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec7940_1604_1_655 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1604_1_655 p) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_1604_1_655 p) → @LE.le Real Real.instLE (ec7940_1604_1_655 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1604_1_655 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1604_1_655 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1604_1_655 p) y) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1604_1_655 p) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1604_1_655 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1604_1_655 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1604_1_655 p) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1604_1_655 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))))))))))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec7940_1604_1_655 p)

private theorem ec7940_1604_1_690 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec7940_1604_1_674 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec7940_1604_1_674 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec7940_1604_1_674

private theorem ec7940_1604_1_713 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 242624) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 242624) ec7940_1604_1_98 (ec7940_1604_1_661 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 242624) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 242624) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 242624) ec7940_1604_1_98 (ec7940_1604_1_661 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 242624) ec7940_1604_1_98 (ec7940_1604_1_661 p)

private theorem ec7940_1604_1_714 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 242624) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 242624) ec7940_1604_1_98 (ec7940_1604_1_661 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 242624) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 242624) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 242624) ec7940_1604_1_98 (ec7940_1604_1_661 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1604_1_98 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 242624) ec7940_1604_1_98 (ec7940_1604_1_661 p)

private theorem ec7940_1604_1_715 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 242624) ec7940_1604_1_98 (ec7940_1604_1_661 p) ec7940_1604_1_98 (ec7940_1604_1_661 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 242624) ec7940_1604_1_98 (ec7940_1604_1_661 p)

private theorem ec7940_1604_1_719 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 242624) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 242624) ec7940_1604_1_98 (ec7940_1604_1_661 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 242624) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 242624) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 242624) ec7940_1604_1_98 (ec7940_1604_1_661 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1604_1_98 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 242624) ec7940_1604_1_98 (ec7940_1604_1_661 p)

private theorem ec7940_1604_1_724 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_717 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_717 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec7940_1604_1_717 p)

private theorem ec7940_1604_1_725 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_717 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_717 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec7940_1604_1_717 p)

private theorem ec7940_1604_1_727 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_717 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_717 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec7940_1604_1_717 p)

private theorem ec7940_1604_1_759 :
    ∀ (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec7940_1604_1_648 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec7940_1604_1_69) ec7940_1604_1_221 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec7940_1604_1_648 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec7940_1604_1_69)) (Nat.mul n ec7940_1604_1_221) :=
  ec7940_1604_1_659 ec7940_1604_1_69 ec7940_1604_1_221

private theorem ec7940_1604_1_770 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_1604_1_536 p) → @LE.le Real Real.instLE (ec7940_1604_1_400 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1604_1_536 p) (ec7940_1604_1_400 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec7940_1604_1_536 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_1604_1_400 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1604_1_536 p) (ec7940_1604_1_400 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec7940_1604_1_536 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec7940_1604_1_400 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1604_1_536 p) (ec7940_1604_1_400 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_1604_1_536 p) → @LE.le Real Real.instLE (ec7940_1604_1_536 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1604_1_536 p) (ec7940_1604_1_400 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_1604_1_400 p) → @LE.le Real Real.instLE (ec7940_1604_1_400 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1604_1_536 p) (ec7940_1604_1_400 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1604_1_536 p) (ec7940_1604_1_400 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1604_1_536 p) (ec7940_1604_1_400 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1604_1_536 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1604_1_400 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1604_1_536 p) (ec7940_1604_1_400 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1604_1_536 p) (ec7940_1604_1_400 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1604_1_536 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1604_1_400 p))))))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec7940_1604_1_536 p) (ec7940_1604_1_400 p)).2.2.2.2.2

private theorem ec7940_1604_1_783 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (ec7940_1604_1_514 p) (ec7940_1604_1_484 p))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec7940_1604_1_514 p)) (@Nat.cast Real Real.instNatCast (ec7940_1604_1_484 p))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul (ec7940_1604_1_514 p) (ec7940_1604_1_484 p)

private theorem ec7940_1604_1_786 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (ec7940_1604_1_781 p) (ec7940_1604_1_781 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec7940_1604_1_781 p)

private theorem ec7940_1604_1_808 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), And (@LE.le Real Real.instLE (ec7940_1604_1_655 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_1604_1_326 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1604_1_655 p) (ec7940_1604_1_326 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec7940_1604_1_655 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec7940_1604_1_326 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1604_1_655 p) (ec7940_1604_1_326 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_1604_1_655 p) → @LE.le Real Real.instLE (ec7940_1604_1_655 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1604_1_655 p) (ec7940_1604_1_326 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_1604_1_326 p) → @LE.le Real Real.instLE (ec7940_1604_1_326 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1604_1_655 p) (ec7940_1604_1_326 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1604_1_655 p) (ec7940_1604_1_326 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1604_1_655 p) (ec7940_1604_1_326 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1604_1_655 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1604_1_326 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1604_1_655 p) (ec7940_1604_1_326 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1604_1_655 p) (ec7940_1604_1_326 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1604_1_655 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1604_1_326 p)))))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ (ec7940_1604_1_689 p (ec7940_1604_1_326 p)).2.2.2.2.2.2

private theorem ec7940_1604_1_821 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec7940_1604_1_48 ec7940_1604_1_346 ec7940_1604_1_18 ec7940_1604_1_194 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000004) ec7940_1604_1_48 ec7940_1604_1_346 ec7940_1604_1_18 ec7940_1604_1_122 ec7940_1604_1_194 ec7940_1604_1_425

private theorem ec7940_1604_1_829 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (ec7940_1604_1_822 p) (ec7940_1604_1_822 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec7940_1604_1_822 p)

private theorem ec7940_1604_1_841 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), And (@LE.le Real Real.instLE (ec7940_1604_1_547 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_1604_1_512 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1604_1_547 p) (ec7940_1604_1_512 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec7940_1604_1_547 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec7940_1604_1_512 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1604_1_547 p) (ec7940_1604_1_512 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_1604_1_547 p) → @LE.le Real Real.instLE (ec7940_1604_1_547 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1604_1_547 p) (ec7940_1604_1_512 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_1604_1_512 p) → @LE.le Real Real.instLE (ec7940_1604_1_512 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1604_1_547 p) (ec7940_1604_1_512 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1604_1_547 p) (ec7940_1604_1_512 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1604_1_547 p) (ec7940_1604_1_512 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1604_1_547 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1604_1_512 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1604_1_547 p) (ec7940_1604_1_512 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1604_1_547 p) (ec7940_1604_1_512 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1604_1_547 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1604_1_512 p)))))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec7940_1604_1_547 p) (ec7940_1604_1_512 p)).2.2.2.2.2.2

private theorem ec7940_1604_1_871 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (ec7940_1604_1_862 p) (ec7940_1604_1_862 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec7940_1604_1_862 p)

private theorem ec7940_1604_1_879 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 183000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 183000) ec7940_1604_1_167 (ec7940_1604_1_834 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 183000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 183000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 183000) ec7940_1604_1_167 (ec7940_1604_1_834 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 183000) ec7940_1604_1_167 (ec7940_1604_1_834 p)

private theorem ec7940_1604_1_884 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 183000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 183000) ec7940_1604_1_167 (ec7940_1604_1_834 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 183000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 183000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 183000) ec7940_1604_1_167 (ec7940_1604_1_834 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1604_1_167 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 183000) ec7940_1604_1_167 (ec7940_1604_1_834 p)

private theorem ec7940_1604_1_885 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 183000) ec7940_1604_1_167 (ec7940_1604_1_834 p) ec7940_1604_1_167 (ec7940_1604_1_834 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 183000) ec7940_1604_1_167 (ec7940_1604_1_834 p)

private theorem ec7940_1604_1_887 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 183000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 183000) ec7940_1604_1_167 (ec7940_1604_1_834 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 183000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 183000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 183000) ec7940_1604_1_167 (ec7940_1604_1_834 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1604_1_167 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 183000) ec7940_1604_1_167 (ec7940_1604_1_834 p)

private theorem ec7940_1604_1_889 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_881 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_881 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_881 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec7940_1604_1_881 p)

private theorem ec7940_1604_1_891 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_881 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_881 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec7940_1604_1_881 p)

private theorem ec7940_1604_1_892 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_881 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_881 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec7940_1604_1_881 p)

private theorem ec7940_1604_1_893 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_881 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_881 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec7940_1604_1_881 p)

private theorem ec7940_1604_1_894 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_881 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_881 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_881 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec7940_1604_1_881 p)

private theorem ec7940_1604_1_915 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec7940_1604_1_89 ec7940_1604_1_432 ec7940_1604_1_62 ec7940_1604_1_319 :=
  ec7940_1604_1_513 ec7940_1604_1_62 ec7940_1604_1_35 ec7940_1604_1_319 ec7940_1604_1_510

private theorem ec7940_1604_1_923 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1604_1_512 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1604_1_540 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec7940_1604_1_512 p) (ec7940_1604_1_540 p) (ec7940_1604_1_440 p)

private theorem ec7940_1604_1_934 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec7940_1604_1_58 ec7940_1604_1_496 ec7940_1604_1_28 ec7940_1604_1_199 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 680) ec7940_1604_1_58 ec7940_1604_1_496 ec7940_1604_1_28 ec7940_1604_1_327 ec7940_1604_1_199 ec7940_1604_1_556

private theorem ec7940_1604_1_937 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec7940_1604_1_95 ec7940_1604_1_492 ec7940_1604_1_54 ec7940_1604_1_320 :=
  ec7940_1604_1_574 ec7940_1604_1_54 ec7940_1604_1_181 ec7940_1604_1_320 ec7940_1604_1_573

private theorem ec7940_1604_1_942 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec7940_1604_1_95 (ec7940_1604_1_507 p) ec7940_1604_1_54 (ec7940_1604_1_345 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_589 p ec7940_1604_1_54 (ec7940_1604_1_129 p) (ec7940_1604_1_345 p) (ec7940_1604_1_586 p)

private theorem ec7940_1604_1_946 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec7940_1604_1_95 (ec7940_1604_1_532 p) ec7940_1604_1_54 ec7940_1604_1_382 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_612 p ec7940_1604_1_54 (ec7940_1604_1_113 p) ec7940_1604_1_382 (ec7940_1604_1_607 p)

private theorem ec7940_1604_1_956 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1604_1_536 p) ec7940_1604_1_69) (ec7940_1604_1_434 p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1604_1_536 p) (ec7940_1604_1_434 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_611 p (ec7940_1604_1_434 p) (ec7940_1604_1_434 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec7940_1604_1_434 p))

private theorem ec7940_1604_1_976 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec7940_1604_1_171 ec7940_1604_1_554 ec7940_1604_1_92 ec7940_1604_1_433 :=
  ec7940_1604_1_647 ec7940_1604_1_92 ec7940_1604_1_32 ec7940_1604_1_433 ec7940_1604_1_649

private theorem ec7940_1604_1_986 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec7940_1604_1_87 ec7940_1604_1_588 ec7940_1604_1_55 ec7940_1604_1_486 :=
  ec7940_1604_1_669 ec7940_1604_1_55 ec7940_1604_1_34 ec7940_1604_1_486 ec7940_1604_1_673

private theorem ec7940_1604_1_988 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec7940_1604_1_97 ec7940_1604_1_592 ec7940_1604_1_41 ec7940_1604_1_489 :=
  ec7940_1604_1_676 ec7940_1604_1_41 ec7940_1604_1_35 ec7940_1604_1_489 ec7940_1604_1_677

private theorem ec7940_1604_1_996 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec7940_1604_1_89 ec7940_1604_1_432 ec7940_1604_1_16 ec7940_1604_1_191 :=
  ec7940_1604_1_513 ec7940_1604_1_16 ec7940_1604_1_32 ec7940_1604_1_191 ec7940_1604_1_915

private theorem ec7940_1604_1_1003 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec7940_1604_1_42 (ec7940_1604_1_993 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec7940_1604_1_42 (ec7940_1604_1_993 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1604_1_42 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 20) ec7940_1604_1_42 (ec7940_1604_1_993 p)

private theorem ec7940_1604_1_1004 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec7940_1604_1_42 (ec7940_1604_1_993 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec7940_1604_1_42 (ec7940_1604_1_993 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1604_1_42 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 20) ec7940_1604_1_42 (ec7940_1604_1_993 p)

private theorem ec7940_1604_1_1005 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec7940_1604_1_42 (ec7940_1604_1_993 p) ec7940_1604_1_42 (ec7940_1604_1_993 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 20) ec7940_1604_1_42 (ec7940_1604_1_993 p)

private theorem ec7940_1604_1_1024 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 242624) ec7940_1604_1_98 (ec7940_1604_1_661 p) ec7940_1604_1_44 (ec7940_1604_1_347 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_713 p ec7940_1604_1_44 (ec7940_1604_1_363 p) (ec7940_1604_1_347 p) (ec7940_1604_1_715 p)

private theorem ec7940_1604_1_1033 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec7940_1604_1_50 (ec7940_1604_1_1020 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec7940_1604_1_50 (ec7940_1604_1_1020 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1604_1_50 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec7940_1604_1_50 (ec7940_1604_1_1020 p)

private theorem ec7940_1604_1_1034 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec7940_1604_1_50 (ec7940_1604_1_1020 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec7940_1604_1_50 (ec7940_1604_1_1020 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1604_1_50 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec7940_1604_1_50 (ec7940_1604_1_1020 p)

private theorem ec7940_1604_1_1035 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec7940_1604_1_50 (ec7940_1604_1_1020 p) ec7940_1604_1_50 (ec7940_1604_1_1020 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec7940_1604_1_50 (ec7940_1604_1_1020 p)

private theorem ec7940_1604_1_1043 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec7940_1604_1_95 ec7940_1604_1_492 ec7940_1604_1_17 ec7940_1604_1_219 :=
  ec7940_1604_1_574 ec7940_1604_1_17 ec7940_1604_1_38 ec7940_1604_1_219 ec7940_1604_1_937

private theorem ec7940_1604_1_1050 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec7940_1604_1_95 (ec7940_1604_1_507 p) ec7940_1604_1_17 ec7940_1604_1_219 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_589 p ec7940_1604_1_17 (ec7940_1604_1_113 p) ec7940_1604_1_219 (ec7940_1604_1_942 p)

private theorem ec7940_1604_1_1060 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec7940_1604_1_95 (ec7940_1604_1_532 p) ec7940_1604_1_17 ec7940_1604_1_219 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_612 p ec7940_1604_1_17 ec7940_1604_1_181 ec7940_1604_1_219 (ec7940_1604_1_946 p)

private theorem ec7940_1604_1_1079 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec7940_1604_1_171 ec7940_1604_1_554 ec7940_1604_1_61 ec7940_1604_1_317 :=
  ec7940_1604_1_647 ec7940_1604_1_61 ec7940_1604_1_34 ec7940_1604_1_317 ec7940_1604_1_976

private theorem ec7940_1604_1_1081 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19366388) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19366388) ec7940_1604_1_323 (ec7940_1604_1_1066 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19366388) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19366388) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19366388) ec7940_1604_1_323 (ec7940_1604_1_1066 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1604_1_323 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 19366388) ec7940_1604_1_323 (ec7940_1604_1_1066 p)

private theorem ec7940_1604_1_1083 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19366388) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19366388) ec7940_1604_1_323 (ec7940_1604_1_1066 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19366388) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19366388) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19366388) ec7940_1604_1_323 (ec7940_1604_1_1066 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1604_1_323 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 19366388) ec7940_1604_1_323 (ec7940_1604_1_1066 p)

private theorem ec7940_1604_1_1085 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19366388) ec7940_1604_1_323 (ec7940_1604_1_1066 p) ec7940_1604_1_323 (ec7940_1604_1_1066 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 19366388) ec7940_1604_1_323 (ec7940_1604_1_1066 p)

private theorem ec7940_1604_1_1086 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19366388) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19366388) ec7940_1604_1_323 (ec7940_1604_1_1066 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19366388) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19366388) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19366388) ec7940_1604_1_323 (ec7940_1604_1_1066 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 19366388) ec7940_1604_1_323 (ec7940_1604_1_1066 p)

private theorem ec7940_1604_1_1087 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1082 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1082 p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1082 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec7940_1604_1_1082 p)

private theorem ec7940_1604_1_1088 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1082 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1082 p) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1082 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec7940_1604_1_1082 p)

private theorem ec7940_1604_1_1089 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1082 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1082 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1082 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec7940_1604_1_1082 p)

private theorem ec7940_1604_1_1090 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1082 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1082 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1082 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec7940_1604_1_1082 p)

private theorem ec7940_1604_1_1091 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1082 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1082 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec7940_1604_1_1082 p)

private theorem ec7940_1604_1_1092 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1082 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1082 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec7940_1604_1_1082 p)

private theorem ec7940_1604_1_1094 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1082 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1082 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec7940_1604_1_1082 p)

private theorem ec7940_1604_1_1097 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec7940_1604_1_536 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec7940_1604_1_547 p) (ec7940_1604_1_536 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec7940_1604_1_514 p)).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe (ec7940_1604_1_547 p) (ec7940_1604_1_536 p) (ec7940_1604_1_404 p))

private theorem ec7940_1604_1_1101 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec7940_1604_1_97 ec7940_1604_1_592 ec7940_1604_1_12 ec7940_1604_1_196 :=
  ec7940_1604_1_676 ec7940_1604_1_12 ec7940_1604_1_327 ec7940_1604_1_196 ec7940_1604_1_988

private theorem ec7940_1604_1_1102 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec7940_1604_1_87 ec7940_1604_1_588 ec7940_1604_1_23 ec7940_1604_1_220 :=
  ec7940_1604_1_669 ec7940_1604_1_23 ec7940_1604_1_327 ec7940_1604_1_220 ec7940_1604_1_986

private theorem ec7940_1604_1_1103 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1604_1_836 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1604_1_852 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec7940_1604_1_836 p) (ec7940_1604_1_852 p) (ec7940_1604_1_783 p)

private theorem ec7940_1604_1_1108 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 242624) ec7940_1604_1_98 (ec7940_1604_1_661 p) ec7940_1604_1_19 ec7940_1604_1_208 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_713 p ec7940_1604_1_19 (ec7940_1604_1_129 p) ec7940_1604_1_208 (ec7940_1604_1_1024 p)

private theorem ec7940_1604_1_1113 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 183000) ec7940_1604_1_167 (ec7940_1604_1_834 p) ec7940_1604_1_104 ec7940_1604_1_621 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_879 p ec7940_1604_1_104 (ec7940_1604_1_363 p) ec7940_1604_1_621 (ec7940_1604_1_885 p)

private theorem ec7940_1604_1_1117 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1082 p) ec7940_1604_1_327 ec7940_1604_1_393 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1082 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec7940_1604_1_327) (Nat.mul n ec7940_1604_1_393) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1092 p ec7940_1604_1_327 ec7940_1604_1_393

private theorem ec7940_1604_1_1118 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9301268) ec7940_1604_1_342 (ec7940_1604_1_1104 p) ec7940_1604_1_342 (ec7940_1604_1_1104 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 9301268) ec7940_1604_1_342 (ec7940_1604_1_1104 p)

private theorem ec7940_1604_1_1119 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9301268) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9301268) ec7940_1604_1_342 (ec7940_1604_1_1104 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9301268) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9301268) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9301268) ec7940_1604_1_342 (ec7940_1604_1_1104 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1604_1_342 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 9301268) ec7940_1604_1_342 (ec7940_1604_1_1104 p)

private theorem ec7940_1604_1_1120 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9301268) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9301268) ec7940_1604_1_342 (ec7940_1604_1_1104 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9301268) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9301268) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9301268) ec7940_1604_1_342 (ec7940_1604_1_1104 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1604_1_342 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 9301268) ec7940_1604_1_342 (ec7940_1604_1_1104 p)

private theorem ec7940_1604_1_1122 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9301268) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9301268) ec7940_1604_1_342 (ec7940_1604_1_1104 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9301268) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9301268) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9301268) ec7940_1604_1_342 (ec7940_1604_1_1104 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 9301268) ec7940_1604_1_342 (ec7940_1604_1_1104 p)

private theorem ec7940_1604_1_1123 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1121 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1121 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec7940_1604_1_1121 p)

private theorem ec7940_1604_1_1124 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1121 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1121 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1121 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec7940_1604_1_1121 p)

private theorem ec7940_1604_1_1125 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1121 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1121 p) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1121 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec7940_1604_1_1121 p)

private theorem ec7940_1604_1_1126 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1121 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1121 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec7940_1604_1_1121 p)

private theorem ec7940_1604_1_1127 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1121 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1121 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec7940_1604_1_1121 p)

private theorem ec7940_1604_1_1128 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1121 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1121 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1121 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec7940_1604_1_1121 p)

private theorem ec7940_1604_1_1129 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1121 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1121 p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1121 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec7940_1604_1_1121 p)

private theorem ec7940_1604_1_1133 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec7940_1604_1_171 ec7940_1604_1_554 ec7940_1604_1_14 ec7940_1604_1_195 :=
  ec7940_1604_1_647 ec7940_1604_1_14 ec7940_1604_1_38 ec7940_1604_1_195 ec7940_1604_1_1079

private theorem ec7940_1604_1_1144 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1121 p) ec7940_1604_1_327 ec7940_1604_1_445 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1121 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec7940_1604_1_327) (Nat.mul n ec7940_1604_1_445) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1123 p ec7940_1604_1_327 ec7940_1604_1_445

private theorem ec7940_1604_1_1147 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 38075676) ec7940_1604_1_390 (ec7940_1604_1_1143 p) ec7940_1604_1_390 (ec7940_1604_1_1143 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 38075676) ec7940_1604_1_390 (ec7940_1604_1_1143 p)

private theorem ec7940_1604_1_1149 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 38075676) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 38075676) ec7940_1604_1_390 (ec7940_1604_1_1143 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38075676) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 38075676) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 38075676) ec7940_1604_1_390 (ec7940_1604_1_1143 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 38075676) ec7940_1604_1_390 (ec7940_1604_1_1143 p)

private theorem ec7940_1604_1_1150 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 38075676) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 38075676) ec7940_1604_1_390 (ec7940_1604_1_1143 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38075676) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 38075676) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 38075676) ec7940_1604_1_390 (ec7940_1604_1_1143 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1604_1_390 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 38075676) ec7940_1604_1_390 (ec7940_1604_1_1143 p)

private theorem ec7940_1604_1_1151 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 38075676) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 38075676) ec7940_1604_1_390 (ec7940_1604_1_1143 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38075676) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 38075676) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 38075676) ec7940_1604_1_390 (ec7940_1604_1_1143 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1604_1_390 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 38075676) ec7940_1604_1_390 (ec7940_1604_1_1143 p)

private theorem ec7940_1604_1_1153 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1148 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1148 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec7940_1604_1_1148 p)

private theorem ec7940_1604_1_1154 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1148 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1148 p) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1148 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec7940_1604_1_1148 p)

private theorem ec7940_1604_1_1155 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1148 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1148 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec7940_1604_1_1148 p)

private theorem ec7940_1604_1_1156 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1148 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1148 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1148 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec7940_1604_1_1148 p)

private theorem ec7940_1604_1_1157 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1148 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1148 p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1148 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec7940_1604_1_1148 p)

private theorem ec7940_1604_1_1158 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1148 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1148 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec7940_1604_1_1148 p)

private theorem ec7940_1604_1_1159 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1148 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1148 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1148 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec7940_1604_1_1148 p)

private theorem ec7940_1604_1_1160 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1148 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1148 p) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1148 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec7940_1604_1_1148 p)

private theorem ec7940_1604_1_1161 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1148 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1148 p) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1148 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec7940_1604_1_1148 p)

private theorem ec7940_1604_1_1163 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55670000) ec7940_1604_1_171 ec7940_1604_1_554) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec7940_1604_1_69) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1604_1_171 (nat_lit 1)) :=
  ec7940_1604_1_645 (nat_lit 1) ec7940_1604_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 55670000)) ec7940_1604_1_1133

private theorem ec7940_1604_1_1169 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1148 p) ec7940_1604_1_35 ec7940_1604_1_526 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1148 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec7940_1604_1_35) (Nat.mul n ec7940_1604_1_526) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1158 p ec7940_1604_1_35 ec7940_1604_1_526

private theorem ec7940_1604_1_1170 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1148 p) ec7940_1604_1_327 ec7940_1604_1_444 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1148 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec7940_1604_1_327) (Nat.mul n ec7940_1604_1_444) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1158 p ec7940_1604_1_327 ec7940_1604_1_444

private theorem ec7940_1604_1_1173 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 183000) ec7940_1604_1_167 (ec7940_1604_1_834 p) ec7940_1604_1_43 ec7940_1604_1_351 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_879 p ec7940_1604_1_43 ec7940_1604_1_327 ec7940_1604_1_351 (ec7940_1604_1_1113 p)

private theorem ec7940_1604_1_1177 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (ec7940_1604_1_781 p) (ec7940_1604_1_799 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_555 p (ec7940_1604_1_400 p) (ec7940_1604_1_427 p) (ec7940_1604_1_781 p) (ec7940_1604_1_799 p) (ec7940_1604_1_786 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec7940_1604_1_799 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul (ec7940_1604_1_276 p) (ec7940_1604_1_0 p))

private theorem ec7940_1604_1_1188 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec7940_1604_1_42 (ec7940_1604_1_993 p) ec7940_1604_1_24 (ec7940_1604_1_842 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 20) ec7940_1604_1_42 (ec7940_1604_1_993 p) ec7940_1604_1_24 (ec7940_1604_1_742 p) (ec7940_1604_1_842 p) (ec7940_1604_1_1005 p)

private theorem ec7940_1604_1_1191 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 183000) ec7940_1604_1_167 (ec7940_1604_1_834 p) ec7940_1604_1_1 ec7940_1604_1_198 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_879 p ec7940_1604_1_1 ec7940_1604_1_133 ec7940_1604_1_198 (ec7940_1604_1_1173 p)

private theorem ec7940_1604_1_1193 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec7940_1604_1_50 (ec7940_1604_1_1020 p) ec7940_1604_1_13 (ec7940_1604_1_890 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec7940_1604_1_50 (ec7940_1604_1_1020 p) ec7940_1604_1_13 (ec7940_1604_1_781 p) (ec7940_1604_1_890 p) (ec7940_1604_1_1035 p)

private theorem ec7940_1604_1_1198 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1604_1_781 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1604_1_799 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec7940_1604_1_781 p) (ec7940_1604_1_799 p) (ec7940_1604_1_1177 p)

private theorem ec7940_1604_1_1200 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 183000) ec7940_1604_1_167 (ec7940_1604_1_834 p)) ec7940_1604_1_69 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1604_1_167 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_884 p (nat_lit 1) ec7940_1604_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 183000)) (ec7940_1604_1_1191 p)

private theorem ec7940_1604_1_1204 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19366388) ec7940_1604_1_323 (ec7940_1604_1_1066 p) ec7940_1604_1_308 (ec7940_1604_1_1001 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1086 p ec7940_1604_1_308 (ec7940_1604_1_363 p) (ec7940_1604_1_1001 p) (ec7940_1604_1_1085 p)

private theorem ec7940_1604_1_1214 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9301268) ec7940_1604_1_342 (ec7940_1604_1_1104 p) ec7940_1604_1_321 (ec7940_1604_1_1064 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1122 p ec7940_1604_1_321 (ec7940_1604_1_363 p) (ec7940_1604_1_1064 p) (ec7940_1604_1_1118 p)

private theorem ec7940_1604_1_1217 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec7940_1604_1_122 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4000004) ec7940_1604_1_48 ec7940_1604_1_346 (Nat.add ec7940_1604_1_230 ec7940_1604_1_311) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec7940_1604_1_122 (nat_lit 0) (ec7940_1604_1_78 ec7940_1604_1_18) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec7940_1604_1_426) (ec7940_1604_1_428 ec7940_1604_1_18 ec7940_1604_1_122 ec7940_1604_1_194 ec7940_1604_1_425) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec7940_1604_1_426 ec7940_1604_1_230 ec7940_1604_1_311 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec7940_1604_1_426 ec7940_1604_1_141 Bool.true (nat_lit 999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec7940_1604_1_426 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec7940_1604_1_69 (nat_lit 0) ec7940_1604_1_86 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec7940_1604_1_426) (ec7940_1604_1_442 (nat_lit 1) ec7940_1604_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec7940_1604_1_821) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec7940_1604_1_426 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) ec7940_1604_1_69) ec7940_1604_1_122 ec7940_1604_1_170 ec7940_1604_1_163 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec7940_1604_1_426 ec7940_1604_1_69 ec7940_1604_1_91 (nat_lit 1000000) (ec7940_1604_1_428 (nat_lit 1) ec7940_1604_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec7940_1604_1_821)) (ec7940_1604_1_442 ec7940_1604_1_18 ec7940_1604_1_122 ec7940_1604_1_194 ec7940_1604_1_425) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec7940_1604_1_122 ec7940_1604_1_69 Bool.false (nat_lit 1000000) (nat_lit 0) ec7940_1604_1_77)))

private theorem ec7940_1604_1_1218 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec7940_1604_1_81 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec7940_1604_1_122 (ec7940_1604_1_81 p) ec7940_1604_1_1217 (ec7940_1604_1_266 p)

private theorem ec7940_1604_1_1219 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec7940_1604_1_122) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1604_1_81 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec7940_1604_1_122 (ec7940_1604_1_81 p) (ec7940_1604_1_266 p) ec7940_1604_1_1217

private theorem ec7940_1604_1_1222 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec7940_1604_1_76 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec7940_1604_1_81 p) (ec7940_1604_1_76 p) (ec7940_1604_1_1218 p) (ec7940_1604_1_228 p)

private theorem ec7940_1604_1_1223 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1604_1_81 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1604_1_76 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec7940_1604_1_81 p) (ec7940_1604_1_76 p) (ec7940_1604_1_228 p) (ec7940_1604_1_1218 p)

private theorem ec7940_1604_1_1225 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec7940_1604_1_76 p) ec7940_1604_1_51) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ (ec7940_1604_1_285 p).1 (ec7940_1604_1_1222 p)

private theorem ec7940_1604_1_1232 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 38075676) ec7940_1604_1_390 (ec7940_1604_1_1143 p) ec7940_1604_1_367 (ec7940_1604_1_1115 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1149 p ec7940_1604_1_367 (ec7940_1604_1_363 p) (ec7940_1604_1_1115 p) (ec7940_1604_1_1147 p)

private theorem ec7940_1604_1_1235 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19366388) ec7940_1604_1_323 (ec7940_1604_1_1066 p) ec7940_1604_1_295 (ec7940_1604_1_954 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1086 p ec7940_1604_1_295 (ec7940_1604_1_129 p) (ec7940_1604_1_954 p) (ec7940_1604_1_1204 p)

private theorem ec7940_1604_1_1236 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19366388) ec7940_1604_1_323 (ec7940_1604_1_1066 p)) (ec7940_1604_1_129 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1604_1_323 ec7940_1604_1_295) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1081 p ec7940_1604_1_295 (ec7940_1604_1_129 p) (ec7940_1604_1_954 p) (ec7940_1604_1_1204 p)

private theorem ec7940_1604_1_1244 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9301268) ec7940_1604_1_342 (ec7940_1604_1_1104 p)) (ec7940_1604_1_129 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1604_1_342 ec7940_1604_1_312) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1119 p ec7940_1604_1_312 (ec7940_1604_1_129 p) (ec7940_1604_1_1030 p) (ec7940_1604_1_1214 p)

private theorem ec7940_1604_1_1245 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9301268) ec7940_1604_1_342 (ec7940_1604_1_1104 p) ec7940_1604_1_312 (ec7940_1604_1_1030 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1122 p ec7940_1604_1_312 (ec7940_1604_1_129 p) (ec7940_1604_1_1030 p) (ec7940_1604_1_1214 p)

private theorem ec7940_1604_1_1250 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19366388) ec7940_1604_1_323 (ec7940_1604_1_1066 p) ec7940_1604_1_281 (ec7940_1604_1_933 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1086 p ec7940_1604_1_281 ec7940_1604_1_35 (ec7940_1604_1_933 p) (ec7940_1604_1_1235 p)

private theorem ec7940_1604_1_1253 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 30827606555498636631028556800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30827606555498636631028556800) ec7940_1604_1_602 (ec7940_1604_1_1251 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 30827606555498636631028556800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 30827606555498636631028556800) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30827606555498636631028556800) ec7940_1604_1_602 (ec7940_1604_1_1251 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 30827606555498636631028556800) ec7940_1604_1_602 (ec7940_1604_1_1251 p)

private theorem ec7940_1604_1_1254 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 30827606555498636631028556800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30827606555498636631028556800) ec7940_1604_1_602 (ec7940_1604_1_1251 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 30827606555498636631028556800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 30827606555498636631028556800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 30827606555498636631028556800) ec7940_1604_1_602 (ec7940_1604_1_1251 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1604_1_602 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 30827606555498636631028556800) ec7940_1604_1_602 (ec7940_1604_1_1251 p)

private theorem ec7940_1604_1_1256 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30827606555498636631028556800) ec7940_1604_1_602 (ec7940_1604_1_1251 p) ec7940_1604_1_602 (ec7940_1604_1_1251 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 30827606555498636631028556800) ec7940_1604_1_602 (ec7940_1604_1_1251 p)

private theorem ec7940_1604_1_1257 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 30827606555498636631028556800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30827606555498636631028556800) ec7940_1604_1_602 (ec7940_1604_1_1251 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 30827606555498636631028556800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 30827606555498636631028556800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 30827606555498636631028556800) ec7940_1604_1_602 (ec7940_1604_1_1251 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1604_1_602 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 30827606555498636631028556800) ec7940_1604_1_602 (ec7940_1604_1_1251 p)

private theorem ec7940_1604_1_1258 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1255 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1255 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1255 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec7940_1604_1_1255 p)

private theorem ec7940_1604_1_1259 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1255 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1255 p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1255 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec7940_1604_1_1255 p)

private theorem ec7940_1604_1_1260 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1255 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1255 p) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1255 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec7940_1604_1_1255 p)

private theorem ec7940_1604_1_1261 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1255 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1255 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec7940_1604_1_1255 p)

private theorem ec7940_1604_1_1262 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1255 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1255 p) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1255 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec7940_1604_1_1255 p)

private theorem ec7940_1604_1_1263 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1255 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1255 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec7940_1604_1_1255 p)

private theorem ec7940_1604_1_1264 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1255 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1255 p) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1255 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec7940_1604_1_1255 p)

private theorem ec7940_1604_1_1265 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1255 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1255 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1255 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec7940_1604_1_1255 p)

private theorem ec7940_1604_1_1266 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1255 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1255 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec7940_1604_1_1255 p)

private theorem ec7940_1604_1_1267 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1255 p) ec7940_1604_1_69 ec7940_1604_1_615 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1255 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec7940_1604_1_69) (Nat.mul n ec7940_1604_1_615) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1263 p ec7940_1604_1_69 ec7940_1604_1_615

private theorem ec7940_1604_1_1270 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 38075676) ec7940_1604_1_390 (ec7940_1604_1_1143 p) ec7940_1604_1_344 (ec7940_1604_1_1099 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1149 p ec7940_1604_1_344 (ec7940_1604_1_129 p) (ec7940_1604_1_1099 p) (ec7940_1604_1_1232 p)

private theorem ec7940_1604_1_1272 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1237935203508314842033813406720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1237935203508314842033813406720) ec7940_1604_1_624 (ec7940_1604_1_1268 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1237935203508314842033813406720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1237935203508314842033813406720) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1237935203508314842033813406720) ec7940_1604_1_624 (ec7940_1604_1_1268 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1604_1_624 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1237935203508314842033813406720) ec7940_1604_1_624 (ec7940_1604_1_1268 p)

private theorem ec7940_1604_1_1273 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1237935203508314842033813406720) ec7940_1604_1_624 (ec7940_1604_1_1268 p) ec7940_1604_1_624 (ec7940_1604_1_1268 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1237935203508314842033813406720) ec7940_1604_1_624 (ec7940_1604_1_1268 p)

private theorem ec7940_1604_1_1274 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1237935203508314842033813406720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1237935203508314842033813406720) ec7940_1604_1_624 (ec7940_1604_1_1268 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1237935203508314842033813406720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1237935203508314842033813406720) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1237935203508314842033813406720) ec7940_1604_1_624 (ec7940_1604_1_1268 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1604_1_624 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1237935203508314842033813406720) ec7940_1604_1_624 (ec7940_1604_1_1268 p)

private theorem ec7940_1604_1_1275 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1237935203508314842033813406720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1237935203508314842033813406720) ec7940_1604_1_624 (ec7940_1604_1_1268 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1237935203508314842033813406720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1237935203508314842033813406720) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1237935203508314842033813406720) ec7940_1604_1_624 (ec7940_1604_1_1268 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1237935203508314842033813406720) ec7940_1604_1_624 (ec7940_1604_1_1268 p)

private theorem ec7940_1604_1_1276 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1271 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1271 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec7940_1604_1_1271 p)

private theorem ec7940_1604_1_1277 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1271 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1271 p) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1271 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec7940_1604_1_1271 p)

private theorem ec7940_1604_1_1278 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1271 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1271 p) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1271 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec7940_1604_1_1271 p)

private theorem ec7940_1604_1_1279 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1271 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1271 p) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1271 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec7940_1604_1_1271 p)

private theorem ec7940_1604_1_1280 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1271 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1271 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec7940_1604_1_1271 p)

private theorem ec7940_1604_1_1281 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1271 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1271 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1271 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec7940_1604_1_1271 p)

private theorem ec7940_1604_1_1282 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1271 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1271 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec7940_1604_1_1271 p)

private theorem ec7940_1604_1_1283 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1271 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1271 p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1271 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec7940_1604_1_1271 p)

private theorem ec7940_1604_1_1284 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1271 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1271 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1271 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec7940_1604_1_1271 p)

private theorem ec7940_1604_1_1285 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1271 p) ec7940_1604_1_69 ec7940_1604_1_651 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1271 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec7940_1604_1_69) (Nat.mul n ec7940_1604_1_651) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1282 p ec7940_1604_1_69 ec7940_1604_1_651

private theorem ec7940_1604_1_1286 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9301268) ec7940_1604_1_342 (ec7940_1604_1_1104 p) ec7940_1604_1_297 (ec7940_1604_1_994 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1122 p ec7940_1604_1_297 ec7940_1604_1_35 (ec7940_1604_1_994 p) (ec7940_1604_1_1245 p)

private theorem ec7940_1604_1_1287 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19366388) ec7940_1604_1_323 (ec7940_1604_1_1066 p) ec7940_1604_1_263 ec7940_1604_1_898 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1086 p ec7940_1604_1_263 (ec7940_1604_1_113 p) ec7940_1604_1_898 (ec7940_1604_1_1250 p)

private theorem ec7940_1604_1_1289 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19366388) ec7940_1604_1_323 (ec7940_1604_1_1066 p) ec7940_1604_1_201 ec7940_1604_1_772 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1086 p ec7940_1604_1_201 ec7940_1604_1_181 ec7940_1604_1_772 (ec7940_1604_1_1287 p)

private theorem ec7940_1604_1_1290 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9301268) ec7940_1604_1_342 (ec7940_1604_1_1104 p) ec7940_1604_1_282 (ec7940_1604_1_947 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1122 p ec7940_1604_1_282 (ec7940_1604_1_113 p) (ec7940_1604_1_947 p) (ec7940_1604_1_1286 p)

private theorem ec7940_1604_1_1292 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 38075676) ec7940_1604_1_390 (ec7940_1604_1_1143 p) ec7940_1604_1_325 (ec7940_1604_1_1042 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1149 p ec7940_1604_1_325 (ec7940_1604_1_466 p) (ec7940_1604_1_1042 p) (ec7940_1604_1_1270 p)

private theorem ec7940_1604_1_1293 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19366388) ec7940_1604_1_323 (ec7940_1604_1_1066 p) ec7940_1604_1_144 ec7940_1604_1_703 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1086 p ec7940_1604_1_144 ec7940_1604_1_32 ec7940_1604_1_703 (ec7940_1604_1_1289 p)

private theorem ec7940_1604_1_1294 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (ec7940_1604_1_799 p) (ec7940_1604_1_822 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_668 p (ec7940_1604_1_301 p) (ec7940_1604_1_326 p) (ec7940_1604_1_799 p) (ec7940_1604_1_822 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec7940_1604_1_710 p (ec7940_1604_1_301 p)) (ec7940_1604_1_799 p) (ec7940_1604_1_870 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec7940_1604_1_655 p) (ec7940_1604_1_301 p) (ec7940_1604_1_739 p) (ec7940_1604_1_434 p) (ec7940_1604_1_870 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec7940_1604_1_76 p) (ec7940_1604_1_536 p) (ec7940_1604_1_309 p) (ec7940_1604_1_658 p) (ec7940_1604_1_739 p) (ec7940_1604_1_93 p) (ec7940_1604_1_549 p) (ec7940_1604_1_111 p ec7940_1604_1_69 (ec7940_1604_1_658 p) (ec7940_1604_1_658 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec7940_1604_1_658 p)))) (ec7940_1604_1_316 p) (ec7940_1604_1_111 p (ec7940_1604_1_658 p) (ec7940_1604_1_434 p) (ec7940_1604_1_801 p) (ec7940_1604_1_956 p))) (ec7940_1604_1_550 p (ec7940_1604_1_427 p) (ec7940_1604_1_658 p) (ec7940_1604_1_557 p) (ec7940_1604_1_870 p) (ec7940_1604_1_549 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec7940_1604_1_301 p) (ec7940_1604_1_76 p) (ec7940_1604_1_434 p) (ec7940_1604_1_309 p) (ec7940_1604_1_557 p) (ec7940_1604_1_316 p) (ec7940_1604_1_93 p) (ec7940_1604_1_108 p (ec7940_1604_1_434 p) ec7940_1604_1_69 (ec7940_1604_1_434 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec7940_1604_1_434 p)))) (ec7940_1604_1_108 p (ec7940_1604_1_658 p) (ec7940_1604_1_434 p) (ec7940_1604_1_801 p) (ec7940_1604_1_956 p)))) (ec7940_1604_1_829 p) (ec7940_1604_1_152 p)

private theorem ec7940_1604_1_1295 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9301268) ec7940_1604_1_342 (ec7940_1604_1_1104 p) ec7940_1604_1_249 (ec7940_1604_1_921 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1122 p ec7940_1604_1_249 ec7940_1604_1_181 (ec7940_1604_1_921 p) (ec7940_1604_1_1290 p)

private theorem ec7940_1604_1_1296 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1604_1_799 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1604_1_822 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec7940_1604_1_799 p) (ec7940_1604_1_822 p) (ec7940_1604_1_1294 p)

private theorem ec7940_1604_1_1298 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19366388) ec7940_1604_1_323 (ec7940_1604_1_1066 p) ec7940_1604_1_100 ec7940_1604_1_590 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1086 p ec7940_1604_1_100 ec7940_1604_1_34 ec7940_1604_1_590 (ec7940_1604_1_1293 p)

private theorem ec7940_1604_1_1299 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 38075676) ec7940_1604_1_390 (ec7940_1604_1_1143 p)) (ec7940_1604_1_113 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1604_1_390 ec7940_1604_1_303) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1151 p ec7940_1604_1_303 (ec7940_1604_1_113 p) ec7940_1604_1_991 (ec7940_1604_1_1292 p)

private theorem ec7940_1604_1_1300 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 38075676) ec7940_1604_1_390 (ec7940_1604_1_1143 p) ec7940_1604_1_303 ec7940_1604_1_991 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1149 p ec7940_1604_1_303 (ec7940_1604_1_113 p) ec7940_1604_1_991 (ec7940_1604_1_1292 p)

private theorem ec7940_1604_1_1301 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19366388) ec7940_1604_1_323 (ec7940_1604_1_1066 p) ec7940_1604_1_47 ec7940_1604_1_318 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1086 p ec7940_1604_1_47 ec7940_1604_1_327 ec7940_1604_1_318 (ec7940_1604_1_1298 p)

private theorem ec7940_1604_1_1302 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19366388) ec7940_1604_1_323 (ec7940_1604_1_1066 p)) ec7940_1604_1_327 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1604_1_323 ec7940_1604_1_47) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1081 p ec7940_1604_1_47 ec7940_1604_1_327 ec7940_1604_1_318 (ec7940_1604_1_1298 p)

private theorem ec7940_1604_1_1303 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19366388) ec7940_1604_1_323 (ec7940_1604_1_1066 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec7940_1604_1_327) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1604_1_323 ec7940_1604_1_47) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1083 p ec7940_1604_1_47 ec7940_1604_1_327 ec7940_1604_1_318 (ec7940_1604_1_1298 p)

private theorem ec7940_1604_1_1304 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9301268) ec7940_1604_1_342 (ec7940_1604_1_1104 p) ec7940_1604_1_215 (ec7940_1604_1_878 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1122 p ec7940_1604_1_215 ec7940_1604_1_32 (ec7940_1604_1_878 p) (ec7940_1604_1_1295 p)

private theorem ec7940_1604_1_1305 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19366388) ec7940_1604_1_323 (ec7940_1604_1_1066 p) ec7940_1604_1_27 ec7940_1604_1_202 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1086 p ec7940_1604_1_27 ec7940_1604_1_38 ec7940_1604_1_202 (ec7940_1604_1_1301 p)

private theorem ec7940_1604_1_1306 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 38075676) ec7940_1604_1_390 (ec7940_1604_1_1143 p) ec7940_1604_1_290 ec7940_1604_1_941 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1149 p ec7940_1604_1_290 ec7940_1604_1_181 ec7940_1604_1_941 (ec7940_1604_1_1300 p)

private theorem ec7940_1604_1_1307 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9301268) ec7940_1604_1_342 (ec7940_1604_1_1104 p) ec7940_1604_1_143 (ec7940_1604_1_804 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1122 p ec7940_1604_1_143 ec7940_1604_1_34 (ec7940_1604_1_804 p) (ec7940_1604_1_1304 p)

private theorem ec7940_1604_1_1308 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9301268) ec7940_1604_1_342 (ec7940_1604_1_1104 p) ec7940_1604_1_94 (ec7940_1604_1_622 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1122 p ec7940_1604_1_94 ec7940_1604_1_327 (ec7940_1604_1_622 p) (ec7940_1604_1_1307 p)

private theorem ec7940_1604_1_1309 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9301268) ec7940_1604_1_342 (ec7940_1604_1_1104 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec7940_1604_1_327) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1604_1_342 ec7940_1604_1_94) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1120 p ec7940_1604_1_94 ec7940_1604_1_327 (ec7940_1604_1_622 p) (ec7940_1604_1_1307 p)

private theorem ec7940_1604_1_1310 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9301268) ec7940_1604_1_342 (ec7940_1604_1_1104 p)) ec7940_1604_1_327 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1604_1_342 ec7940_1604_1_94) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1119 p ec7940_1604_1_94 ec7940_1604_1_327 (ec7940_1604_1_622 p) (ec7940_1604_1_1307 p)

private theorem ec7940_1604_1_1311 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 38075676) ec7940_1604_1_390 (ec7940_1604_1_1143 p)) ec7940_1604_1_34 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1604_1_390 ec7940_1604_1_277) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1151 p ec7940_1604_1_277 ec7940_1604_1_34 ec7940_1604_1_918 (ec7940_1604_1_1306 p)

private theorem ec7940_1604_1_1312 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 38075676) ec7940_1604_1_390 (ec7940_1604_1_1143 p) ec7940_1604_1_277 ec7940_1604_1_918 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1149 p ec7940_1604_1_277 ec7940_1604_1_34 ec7940_1604_1_918 (ec7940_1604_1_1306 p)

private theorem ec7940_1604_1_1313 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9301268) ec7940_1604_1_342 (ec7940_1604_1_1104 p) ec7940_1604_1_52 (ec7940_1604_1_531 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1122 p ec7940_1604_1_52 ec7940_1604_1_38 (ec7940_1604_1_531 p) (ec7940_1604_1_1308 p)

private theorem ec7940_1604_1_1314 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 38075676) ec7940_1604_1_390 (ec7940_1604_1_1143 p)) ec7940_1604_1_35 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1604_1_390 ec7940_1604_1_256) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1151 p ec7940_1604_1_256 ec7940_1604_1_35 ec7940_1604_1_868 (ec7940_1604_1_1312 p)

private theorem ec7940_1604_1_1315 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 38075676) ec7940_1604_1_390 (ec7940_1604_1_1143 p) ec7940_1604_1_256 ec7940_1604_1_868 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1149 p ec7940_1604_1_256 ec7940_1604_1_35 ec7940_1604_1_868 (ec7940_1604_1_1312 p)

private theorem ec7940_1604_1_1316 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9301268) ec7940_1604_1_342 (ec7940_1604_1_1104 p) ec7940_1604_1_6 (ec7940_1604_1_418 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1122 p ec7940_1604_1_6 ec7940_1604_1_69 (ec7940_1604_1_418 p) (ec7940_1604_1_1313 p)

private theorem ec7940_1604_1_1317 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30827606555498636631028556800) ec7940_1604_1_602 (ec7940_1604_1_1251 p) ec7940_1604_1_580 (ec7940_1604_1_1247 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1253 p ec7940_1604_1_580 (ec7940_1604_1_844 p) (ec7940_1604_1_1247 p) (ec7940_1604_1_1256 p)

private theorem ec7940_1604_1_1318 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 38075676) ec7940_1604_1_390 (ec7940_1604_1_1143 p) ec7940_1604_1_226 ec7940_1604_1_773 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1149 p ec7940_1604_1_226 ec7940_1604_1_33 ec7940_1604_1_773 (ec7940_1604_1_1315 p)

private theorem ec7940_1604_1_1319 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1237935203508314842033813406720) ec7940_1604_1_624 (ec7940_1604_1_1268 p) ec7940_1604_1_619 (ec7940_1604_1_1252 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1275 p ec7940_1604_1_619 (ec7940_1604_1_533 p) (ec7940_1604_1_1252 p) (ec7940_1604_1_1273 p)

private theorem ec7940_1604_1_1320 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 38075676) ec7940_1604_1_390 (ec7940_1604_1_1143 p) ec7940_1604_1_158 ec7940_1604_1_700 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1149 p ec7940_1604_1_158 ec7940_1604_1_32 ec7940_1604_1_700 (ec7940_1604_1_1318 p)

private theorem ec7940_1604_1_1321 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 38075676) ec7940_1604_1_390 (ec7940_1604_1_1143 p) ec7940_1604_1_110 ec7940_1604_1_587 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1149 p ec7940_1604_1_110 ec7940_1604_1_37 ec7940_1604_1_587 (ec7940_1604_1_1320 p)

private theorem ec7940_1604_1_1322 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 38075676) ec7940_1604_1_390 (ec7940_1604_1_1143 p) ec7940_1604_1_45 ec7940_1604_1_488 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1149 p ec7940_1604_1_45 ec7940_1604_1_38 ec7940_1604_1_488 (ec7940_1604_1_1321 p)

private theorem ec7940_1604_1_1323 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 38075676) ec7940_1604_1_390 (ec7940_1604_1_1143 p)) ec7940_1604_1_327 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1604_1_390 ec7940_1604_1_21) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1151 p ec7940_1604_1_21 ec7940_1604_1_327 ec7940_1604_1_209 (ec7940_1604_1_1322 p)

private theorem ec7940_1604_1_1324 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 38075676) ec7940_1604_1_390 (ec7940_1604_1_1143 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec7940_1604_1_327) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1604_1_390 ec7940_1604_1_21) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1150 p ec7940_1604_1_21 ec7940_1604_1_327 ec7940_1604_1_209 (ec7940_1604_1_1322 p)

private theorem ec7940_1604_1_1325 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 38075676) ec7940_1604_1_390 (ec7940_1604_1_1143 p) ec7940_1604_1_21 ec7940_1604_1_209 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1149 p ec7940_1604_1_21 ec7940_1604_1_327 ec7940_1604_1_209 (ec7940_1604_1_1322 p)

private theorem ec7940_1604_1_1326 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30827606555498636631028556800) ec7940_1604_1_602 (ec7940_1604_1_1251 p) ec7940_1604_1_572 (ec7940_1604_1_1242 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1253 p ec7940_1604_1_572 (ec7940_1604_1_562 p) (ec7940_1604_1_1242 p) (ec7940_1604_1_1317 p)

private theorem ec7940_1604_1_1327 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1237935203508314842033813406720) ec7940_1604_1_624 (ec7940_1604_1_1268 p) ec7940_1604_1_601 (ec7940_1604_1_1249 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1275 p ec7940_1604_1_601 (ec7940_1604_1_571 p) (ec7940_1604_1_1249 p) (ec7940_1604_1_1319 p)

private theorem ec7940_1604_1_1328 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real ec7940_1604_1_33 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec7940_1604_1_35) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1148 p) (Nat.add ec7940_1604_1_506 ec7940_1604_1_534) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1154 p ec7940_1604_1_33 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec7940_1604_1_35) ec7940_1604_1_506 ec7940_1604_1_534 (ec7940_1604_1_1150 p ec7940_1604_1_226 ec7940_1604_1_33 ec7940_1604_1_773 (ec7940_1604_1_1315 p)) (ec7940_1604_1_1169 p (nat_lit 3) (ec7940_1604_1_1314 p))

private theorem ec7940_1604_1_1329 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1148 p) (Nat.add ec7940_1604_1_506 ec7940_1604_1_534) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1328 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 125) (nat_lit 3) (nat_lit 5) ((by decide +kernel)))

private theorem ec7940_1604_1_1330 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec7940_1604_1_648 (Nat.add ec7940_1604_1_468 ec7940_1604_1_851) (Bool.or Bool.true Bool.true) :=
  ec7940_1604_1_660 ec7940_1604_1_468 ec7940_1604_1_851 Bool.true Bool.true (ec7940_1604_1_653 ec7940_1604_1_439 Bool.true (nat_lit 38399) (ec7940_1604_1_654 ec7940_1604_1_116 ec7940_1604_1_71 ec7940_1604_1_264 ec7940_1604_1_292 (ec7940_1604_1_759 (nat_lit 69) ec7940_1604_1_1163) (ec7940_1604_1_656 ec7940_1604_1_34 ec7940_1604_1_268 (nat_lit 100) (ec7940_1604_1_643 ec7940_1604_1_61 ec7940_1604_1_34 ec7940_1604_1_317 ec7940_1604_1_976)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1076) ec7940_1604_1_87 ec7940_1604_1_588 (Nat.add ec7940_1604_1_366 ec7940_1604_1_397) ec7940_1604_1_116 ec7940_1604_1_71 (Nat.mul (nat_lit 69) ec7940_1604_1_142) (Nat.mul (nat_lit 100) ec7940_1604_1_238) (ec7940_1604_1_690 ec7940_1604_1_69 ec7940_1604_1_142 (nat_lit 69) (ec7940_1604_1_680 (nat_lit 1) ec7940_1604_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec7940_1604_1_1102)) (ec7940_1604_1_682 ec7940_1604_1_34 ec7940_1604_1_238 (nat_lit 100) (ec7940_1604_1_681 ec7940_1604_1_55 ec7940_1604_1_34 ec7940_1604_1_486 ec7940_1604_1_673)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec7940_1604_1_674 ec7940_1604_1_366 ec7940_1604_1_397 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec7940_1604_1_674 ec7940_1604_1_116 ec7940_1604_1_338 ec7940_1604_1_217 ec7940_1604_1_254 (ec7940_1604_1_682 ec7940_1604_1_69 ec7940_1604_1_164 (nat_lit 69) (ec7940_1604_1_681 (nat_lit 1) ec7940_1604_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec7940_1604_1_1102)) (ec7940_1604_1_690 ec7940_1604_1_327 ec7940_1604_1_203 (nat_lit 100) (ec7940_1604_1_680 ec7940_1604_1_23 ec7940_1604_1_327 ec7940_1604_1_220 ec7940_1604_1_986)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec7940_1604_1_674 ec7940_1604_1_365 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec7940_1604_1_674 ec7940_1604_1_327 ec7940_1604_1_34 ec7940_1604_1_205 ec7940_1604_1_253 (ec7940_1604_1_681 ec7940_1604_1_23 ec7940_1604_1_327 ec7940_1604_1_220 ec7940_1604_1_986) (ec7940_1604_1_680 ec7940_1604_1_55 ec7940_1604_1_34 ec7940_1604_1_486 ec7940_1604_1_673) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false))))))) (ec7940_1604_1_660 ec7940_1604_1_483 ec7940_1604_1_620 Bool.true Bool.false (ec7940_1604_1_653 ec7940_1604_1_452 Bool.true (nat_lit 99) (ec7940_1604_1_654 ec7940_1604_1_121 ec7940_1604_1_70 ec7940_1604_1_251 ec7940_1604_1_313 (ec7940_1604_1_759 (nat_lit 61479) ec7940_1604_1_1163) (ec7940_1604_1_656 ec7940_1604_1_32 ec7940_1604_1_296 (nat_lit 6400) (ec7940_1604_1_643 ec7940_1604_1_92 ec7940_1604_1_32 ec7940_1604_1_433 ec7940_1604_1_649)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 850232) ec7940_1604_1_89 ec7940_1604_1_432 (Nat.add ec7940_1604_1_420 ec7940_1604_1_422) ec7940_1604_1_121 ec7940_1604_1_70 (Nat.mul (nat_lit 61479) ec7940_1604_1_162) (Nat.mul (nat_lit 6400) ec7940_1604_1_227) (ec7940_1604_1_522 ec7940_1604_1_69 ec7940_1604_1_162 (nat_lit 61479) (ec7940_1604_1_516 (nat_lit 1) ec7940_1604_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 850232)) ec7940_1604_1_996)) (ec7940_1604_1_524 ec7940_1604_1_32 ec7940_1604_1_227 (nat_lit 6400) (ec7940_1604_1_515 ec7940_1604_1_16 ec7940_1604_1_32 ec7940_1604_1_191 ec7940_1604_1_915)) (nat_lit 1) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec7940_1604_1_511 ec7940_1604_1_420 ec7940_1604_1_422 Bool.true Bool.false (ec7940_1604_1_530 ec7940_1604_1_392 Bool.true (nat_lit 5) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec7940_1604_1_511 ec7940_1604_1_119 ec7940_1604_1_73 ec7940_1604_1_193 ec7940_1604_1_274 (ec7940_1604_1_524 ec7940_1604_1_69 ec7940_1604_1_157 (nat_lit 20493) (ec7940_1604_1_515 (nat_lit 1) ec7940_1604_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 850232)) ec7940_1604_1_996)) (ec7940_1604_1_522 ec7940_1604_1_35 ec7940_1604_1_237 (nat_lit 12800) (ec7940_1604_1_516 ec7940_1604_1_62 ec7940_1604_1_35 ec7940_1604_1_319 ec7940_1604_1_510)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 503944) ec7940_1604_1_97 ec7940_1604_1_592 (Nat.add ec7940_1604_1_394 ec7940_1604_1_446) ec7940_1604_1_119 ec7940_1604_1_73 (Nat.mul (nat_lit 20493) ec7940_1604_1_168) (Nat.mul (nat_lit 12800) ec7940_1604_1_240) (ec7940_1604_1_687 ec7940_1604_1_69 ec7940_1604_1_168 (nat_lit 20493) (ec7940_1604_1_666 (nat_lit 1) ec7940_1604_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec7940_1604_1_1101)) (ec7940_1604_1_685 ec7940_1604_1_35 ec7940_1604_1_240 (nat_lit 12800) (ec7940_1604_1_672 ec7940_1604_1_41 ec7940_1604_1_35 ec7940_1604_1_489 ec7940_1604_1_677)) (nat_lit 1) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec7940_1604_1_670 ec7940_1604_1_394 ec7940_1604_1_446 Bool.true Bool.false (ec7940_1604_1_686 ec7940_1604_1_370 Bool.true (nat_lit 593) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec7940_1604_1_670 ec7940_1604_1_116 ec7940_1604_1_338 ec7940_1604_1_222 ec7940_1604_1_242 (ec7940_1604_1_685 ec7940_1604_1_69 ec7940_1604_1_169 (nat_lit 69) (ec7940_1604_1_672 (nat_lit 1) ec7940_1604_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec7940_1604_1_1101)) (ec7940_1604_1_687 ec7940_1604_1_327 ec7940_1604_1_211 (nat_lit 100) (ec7940_1604_1_666 ec7940_1604_1_12 ec7940_1604_1_327 ec7940_1604_1_196 ec7940_1604_1_988)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1)) (ec7940_1604_1_686 ec7940_1604_1_412 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec7940_1604_1_670 ec7940_1604_1_334 ec7940_1604_1_82 ec7940_1604_1_257 ec7940_1604_1_283 (ec7940_1604_1_685 ec7940_1604_1_327 ec7940_1604_1_186 (nat_lit 594) (ec7940_1604_1_672 ec7940_1604_1_12 ec7940_1604_1_327 ec7940_1604_1_196 ec7940_1604_1_988)) (ec7940_1604_1_687 ec7940_1604_1_35 ec7940_1604_1_236 (nat_lit 256) (ec7940_1604_1_666 ec7940_1604_1_41 ec7940_1604_1_35 ec7940_1604_1_489 ec7940_1604_1_677)) ec7940_1604_1_233)))))) (ec7940_1604_1_530 ec7940_1604_1_387 Bool.false (nat_lit 12799) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec7940_1604_1_511 ec7940_1604_1_74 ec7940_1604_1_32 ec7940_1604_1_279 ec7940_1604_1_200 (ec7940_1604_1_524 ec7940_1604_1_35 ec7940_1604_1_248 (nat_lit 6) (ec7940_1604_1_515 ec7940_1604_1_62 ec7940_1604_1_35 ec7940_1604_1_319 ec7940_1604_1_510)) (ec7940_1604_1_516 ec7940_1604_1_16 ec7940_1604_1_32 ec7940_1604_1_191 ec7940_1604_1_915) ec7940_1604_1_117)))))) (ec7940_1604_1_653 ec7940_1604_1_597 Bool.false (nat_lit 639999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec7940_1604_1_648 ec7940_1604_1_204 ec7940_1604_1_38 ec7940_1604_1_475 ec7940_1604_1_250 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM ec7940_1604_1_648 ec7940_1604_1_67 ec7940_1604_1_32 ec7940_1604_1_287 ec7940_1604_1_293 (ec7940_1604_1_659 ec7940_1604_1_34 ec7940_1604_1_270 (nat_lit 6) (ec7940_1604_1_645 ec7940_1604_1_61 ec7940_1604_1_34 ec7940_1604_1_317 ec7940_1604_1_976)) (ec7940_1604_1_645 ec7940_1604_1_92 ec7940_1604_1_32 ec7940_1604_1_433 ec7940_1604_1_649)) (ec7940_1604_1_643 ec7940_1604_1_14 ec7940_1604_1_38 ec7940_1604_1_195 ec7940_1604_1_1079) ec7940_1604_1_231)))

private theorem ec7940_1604_1_1331 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1082 p) ec7940_1604_1_763 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1082 p) (Nat.add ec7940_1604_1_860 ec7940_1604_1_763) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1089 p ec7940_1604_1_860 ec7940_1604_1_763 Bool.false Bool.false (ec7940_1604_1_1094 p ec7940_1604_1_845 Bool.false (nat_lit 95999) (ec7940_1604_1_1088 p ec7940_1604_1_204 ec7940_1604_1_38 ec7940_1604_1_712 ec7940_1604_1_361 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec7940_1604_1_1082 p) ec7940_1604_1_67 ec7940_1604_1_32 ec7940_1604_1_431 ec7940_1604_1_441 (ec7940_1604_1_1091 p ec7940_1604_1_34 ec7940_1604_1_402 (nat_lit 6) (ec7940_1604_1_1083 p ec7940_1604_1_100 ec7940_1604_1_34 ec7940_1604_1_590 (ec7940_1604_1_1293 p))) (ec7940_1604_1_1083 p ec7940_1604_1_144 ec7940_1604_1_32 ec7940_1604_1_703 (ec7940_1604_1_1289 p))) (ec7940_1604_1_1081 p ec7940_1604_1_27 ec7940_1604_1_38 ec7940_1604_1_202 (ec7940_1604_1_1301 p)) ec7940_1604_1_231))

private theorem ec7940_1604_1_1332 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1271 p) (ec7940_1604_1_381 p) ec7940_1604_1_827 → @LE.le Real Real.instLE (ec7940_1604_1_571 p) (ec7940_1604_1_381 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1271 p) (Nat.add ec7940_1604_1_905 ec7940_1604_1_827) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1283 p (ec7940_1604_1_571 p) (ec7940_1604_1_381 p) ec7940_1604_1_905 ec7940_1604_1_827 (ec7940_1604_1_1272 p ec7940_1604_1_601 (ec7940_1604_1_571 p) (ec7940_1604_1_1249 p) (ec7940_1604_1_1319 p))

private theorem ec7940_1604_1_1333 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1121 p) ec7940_1604_1_1000 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1121 p) (Nat.add ec7940_1604_1_726 ec7940_1604_1_1000) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1124 p ec7940_1604_1_726 ec7940_1604_1_1000 Bool.true Bool.false (ec7940_1604_1_1126 p ec7940_1604_1_707 Bool.true (nat_lit 8892) (ec7940_1604_1_1128 p ec7940_1604_1_116 ec7940_1604_1_338 ec7940_1604_1_403 ec7940_1604_1_451 (ec7940_1604_1_1127 p ec7940_1604_1_69 ec7940_1604_1_383 (nat_lit 69) (ec7940_1604_1_1120 p ec7940_1604_1_6 ec7940_1604_1_69 (ec7940_1604_1_418 p) (ec7940_1604_1_1313 p))) (ec7940_1604_1_1144 p (nat_lit 100) (ec7940_1604_1_1310 p)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1))

private theorem ec7940_1604_1_1334 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1271 p) (ec7940_1604_1_533 p) ec7940_1604_1_912 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1271 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_1604_1_571 p) (ec7940_1604_1_533 p)) (Nat.add ec7940_1604_1_909 ec7940_1604_1_912) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1278 p (ec7940_1604_1_571 p) (ec7940_1604_1_533 p) ec7940_1604_1_909 ec7940_1604_1_912 (ec7940_1604_1_1274 p ec7940_1604_1_601 (ec7940_1604_1_571 p) (ec7940_1604_1_1249 p) (ec7940_1604_1_1319 p))

private theorem ec7940_1604_1_1335 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1148 p) (Nat.mul (Nat.succ (nat_lit 191999)) ec7940_1604_1_788) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1153 p ec7940_1604_1_788 Bool.false (nat_lit 191999) (ec7940_1604_1_1161 p ec7940_1604_1_38 ec7940_1604_1_181 ec7940_1604_1_455 ec7940_1604_1_566 (ec7940_1604_1_1150 p ec7940_1604_1_45 ec7940_1604_1_38 ec7940_1604_1_488 (ec7940_1604_1_1321 p)) (ec7940_1604_1_1151 p ec7940_1604_1_290 ec7940_1604_1_181 ec7940_1604_1_941 (ec7940_1604_1_1300 p)) ec7940_1604_1_306)

private theorem ec7940_1604_1_1336 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 30827606555498636631028556800) ec7940_1604_1_602 (ec7940_1604_1_1251 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec7940_1604_1_129 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1604_1_602 ec7940_1604_1_537) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1254 p ec7940_1604_1_537 (ec7940_1604_1_129 p) (ec7940_1604_1_1241 p) (ec7940_1604_1_1326 p)

private theorem ec7940_1604_1_1337 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30827606555498636631028556800) ec7940_1604_1_602 (ec7940_1604_1_1251 p) ec7940_1604_1_537 (ec7940_1604_1_1241 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1253 p ec7940_1604_1_537 (ec7940_1604_1_129 p) (ec7940_1604_1_1241 p) (ec7940_1604_1_1326 p)

private theorem ec7940_1604_1_1338 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 30827606555498636631028556800) ec7940_1604_1_602 (ec7940_1604_1_1251 p)) (ec7940_1604_1_129 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1604_1_602 ec7940_1604_1_537) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1257 p ec7940_1604_1_537 (ec7940_1604_1_129 p) (ec7940_1604_1_1241 p) (ec7940_1604_1_1326 p)

private theorem ec7940_1604_1_1339 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real ec7940_1604_1_32 ec7940_1604_1_74 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1148 p) (Nat.add ec7940_1604_1_544 ec7940_1604_1_490) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1161 p ec7940_1604_1_74 ec7940_1604_1_32 ec7940_1604_1_544 ec7940_1604_1_490 (ec7940_1604_1_1155 p ec7940_1604_1_35 ec7940_1604_1_527 (nat_lit 6) (ec7940_1604_1_1150 p ec7940_1604_1_256 ec7940_1604_1_35 ec7940_1604_1_868 (ec7940_1604_1_1312 p))) (ec7940_1604_1_1151 p ec7940_1604_1_158 ec7940_1604_1_32 ec7940_1604_1_700 (ec7940_1604_1_1318 p))

private theorem ec7940_1604_1_1340 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1148 p) (Nat.add ec7940_1604_1_544 ec7940_1604_1_490) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1339 p ec7940_1604_1_117

private theorem ec7940_1604_1_1341 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1148 p) (Nat.mul (Nat.succ (nat_lit 12799)) ec7940_1604_1_813) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1153 p ec7940_1604_1_813 Bool.false (nat_lit 12799) (ec7940_1604_1_1329 p)

private theorem ec7940_1604_1_1342 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1148 p) ec7940_1604_1_38 ec7940_1604_1_456 → @Eq Real ec7940_1604_1_38 ec7940_1604_1_204 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1148 p) (Nat.add ec7940_1604_1_812 ec7940_1604_1_456) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1161 p ec7940_1604_1_204 ec7940_1604_1_38 ec7940_1604_1_812 ec7940_1604_1_456 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec7940_1604_1_1148 p) ec7940_1604_1_67 ec7940_1604_1_32 ec7940_1604_1_570 ec7940_1604_1_497 (ec7940_1604_1_1155 p ec7940_1604_1_34 ec7940_1604_1_546 (nat_lit 6) (ec7940_1604_1_1150 p ec7940_1604_1_277 ec7940_1604_1_34 ec7940_1604_1_918 (ec7940_1604_1_1306 p))) (ec7940_1604_1_1150 p ec7940_1604_1_158 ec7940_1604_1_32 ec7940_1604_1_700 (ec7940_1604_1_1318 p)))

private theorem ec7940_1604_1_1343 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1082 p) (Nat.add ec7940_1604_1_756 ec7940_1604_1_401) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1089 p ec7940_1604_1_756 ec7940_1604_1_401 Bool.false Bool.true (ec7940_1604_1_1094 p ec7940_1604_1_737 Bool.false (nat_lit 2249) (ec7940_1604_1_1087 p ec7940_1604_1_334 ec7940_1604_1_82 ec7940_1604_1_416 ec7940_1604_1_502 (ec7940_1604_1_1091 p ec7940_1604_1_327 ec7940_1604_1_388 (nat_lit 594) (ec7940_1604_1_1303 p)) (ec7940_1604_1_1092 p ec7940_1604_1_35 ec7940_1604_1_487 (nat_lit 256) (ec7940_1604_1_1081 p ec7940_1604_1_281 ec7940_1604_1_35 (ec7940_1604_1_933 p) (ec7940_1604_1_1235 p))) ec7940_1604_1_233)) (ec7940_1604_1_1094 p ec7940_1604_1_372 Bool.true (nat_lit 1284296) (ec7940_1604_1_1090 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec7940_1604_1_69 (nat_lit 0) ec7940_1604_1_341 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec7940_1604_1_1082 p)) (ec7940_1604_1_1081 p (nat_lit 1) ec7940_1604_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 19366388)) (ec7940_1604_1_1305 p)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

private theorem ec7940_1604_1_1344 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real ec7940_1604_1_34 ec7940_1604_1_327 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1148 p) (Nat.add ec7940_1604_1_424 ec7940_1604_1_539) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1161 p ec7940_1604_1_327 ec7940_1604_1_34 ec7940_1604_1_424 ec7940_1604_1_539 (ec7940_1604_1_1324 p) (ec7940_1604_1_1311 p)

private theorem ec7940_1604_1_1345 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1148 p) (Nat.add ec7940_1604_1_424 ec7940_1604_1_539) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1344 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)

private theorem ec7940_1604_1_1346 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1148 p) (Nat.mul (Nat.succ (nat_lit 191999)) ec7940_1604_1_803) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1153 p ec7940_1604_1_803 Bool.false (nat_lit 191999) (ec7940_1604_1_1340 p)

private theorem ec7940_1604_1_1347 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1148 p) ec7940_1604_1_877 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1148 p) (Nat.add ec7940_1604_1_830 ec7940_1604_1_877) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1159 p ec7940_1604_1_830 ec7940_1604_1_877 Bool.false Bool.false (ec7940_1604_1_1341 p)

private theorem ec7940_1604_1_1348 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1082 p) ec7940_1604_1_1053 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1082 p) (Nat.add ec7940_1604_1_902 ec7940_1604_1_1053) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1089 p ec7940_1604_1_902 ec7940_1604_1_1053 Bool.true Bool.true (ec7940_1604_1_1343 p)

private theorem ec7940_1604_1_1349 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1121 p) (Nat.add ec7940_1604_1_869 ec7940_1604_1_762) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1124 p ec7940_1604_1_869 ec7940_1604_1_762 Bool.false Bool.false (ec7940_1604_1_1126 p ec7940_1604_1_858 Bool.false (nat_lit 3199) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec7940_1604_1_1121 p) (ec7940_1604_1_363 p) (ec7940_1604_1_180 p) ec7940_1604_1_568 ec7940_1604_1_565 (ec7940_1604_1_1120 p ec7940_1604_1_321 (ec7940_1604_1_363 p) (ec7940_1604_1_1064 p) (ec7940_1604_1_1118 p)) (ec7940_1604_1_1123 p (ec7940_1604_1_129 p) ec7940_1604_1_543 (nat_lit 16) (ec7940_1604_1_1244 p)) (ec7940_1604_1_299 p))) (ec7940_1604_1_1126 p ec7940_1604_1_750 Bool.false (nat_lit 3199) (ec7940_1604_1_1125 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 30) (ec7940_1604_1_129 p)) (ec7940_1604_1_360 p) ec7940_1604_1_564 ec7940_1604_1_375 (ec7940_1604_1_1127 p (ec7940_1604_1_129 p) ec7940_1604_1_541 (nat_lit 30) (ec7940_1604_1_1120 p ec7940_1604_1_312 (ec7940_1604_1_129 p) (ec7940_1604_1_1030 p) (ec7940_1604_1_1214 p))) (ec7940_1604_1_1119 p (nat_lit 1) (ec7940_1604_1_360 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9301268)) (ec7940_1604_1_1316 p)) (ec7940_1604_1_286 p).2.1))

private theorem ec7940_1604_1_1350 :
    @LT.lt Real Real.instLT ec7940_1604_1_130 ec7940_1604_1_80 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 55670000) ec7940_1604_1_171 ec7940_1604_1_554 (Nat.add ec7940_1604_1_468 ec7940_1604_1_851) ec7940_1604_1_130 ec7940_1604_1_80 (Nat.mul (nat_lit 3519) ec7940_1604_1_213) (Nat.mul (nat_lit 256) ec7940_1604_1_234) (ec7940_1604_1_656 ec7940_1604_1_69 ec7940_1604_1_213 (nat_lit 3519) (ec7940_1604_1_643 (nat_lit 1) ec7940_1604_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 55670000)) ec7940_1604_1_1133)) (ec7940_1604_1_659 ec7940_1604_1_38 ec7940_1604_1_234 (nat_lit 256) (ec7940_1604_1_645 ec7940_1604_1_14 ec7940_1604_1_38 ec7940_1604_1_195 ec7940_1604_1_1079)) (nat_lit 2499) ((by decide +kernel)) ec7940_1604_1_1330

private theorem ec7940_1604_1_1351 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1148 p) (Nat.mul (Nat.succ (nat_lit 1113599)) ec7940_1604_1_764) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1153 p ec7940_1604_1_764 Bool.false (nat_lit 1113599) (ec7940_1604_1_1345 p)

private theorem ec7940_1604_1_1352 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 38075676) ec7940_1604_1_390 (ec7940_1604_1_1143 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec7940_1604_1_363 p)) (ec7940_1604_1_396 ec7940_1604_1_367) → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 38075676) ec7940_1604_1_390 (Nat.add (Nat.add ec7940_1604_1_1178 ec7940_1604_1_1209) (Nat.mul (Nat.succ n) (Nat.add (ec7940_1604_1_396 ec7940_1604_1_367) (Nat.add ec7940_1604_1_598 ec7940_1604_1_460))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 38075676) ec7940_1604_1_390 (ec7940_1604_1_1143 p)) (Nat.add ec7940_1604_1_1178 ec7940_1604_1_1209) Bool.true → @LT.lt Real Real.instLT (ec7940_1604_1_688 p) (ec7940_1604_1_363 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 38075676) ec7940_1604_1_390 (ec7940_1604_1_1143 p) (Nat.add ec7940_1604_1_1178 ec7940_1604_1_1209) (ec7940_1604_1_688 p) (ec7940_1604_1_363 p) (Nat.add ec7940_1604_1_598 ec7940_1604_1_460) (ec7940_1604_1_396 ec7940_1604_1_367) (ec7940_1604_1_1160 p (ec7940_1604_1_466 p) ec7940_1604_1_335 ec7940_1604_1_598 ec7940_1604_1_460 (ec7940_1604_1_1151 p ec7940_1604_1_325 (ec7940_1604_1_466 p) (ec7940_1604_1_1042 p) (ec7940_1604_1_1270 p)) (ec7940_1604_1_1170 p (nat_lit 8) (ec7940_1604_1_1323 p)))

private theorem ec7940_1604_1_1353 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1237935203508314842033813406720) ec7940_1604_1_624 (ec7940_1604_1_1268 p)) (ec7940_1604_1_861 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1604_1_624 ec7940_1604_1_583) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1274 p ec7940_1604_1_583 (ec7940_1604_1_861 p) (ec7940_1604_1_1243 p) (ec7940_1604_1_1327 p)

private theorem ec7940_1604_1_1354 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1237935203508314842033813406720) ec7940_1604_1_624 (ec7940_1604_1_1268 p) ec7940_1604_1_583 (ec7940_1604_1_1243 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1275 p ec7940_1604_1_583 (ec7940_1604_1_861 p) (ec7940_1604_1_1243 p) (ec7940_1604_1_1327 p)

private theorem ec7940_1604_1_1355 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1237935203508314842033813406720) ec7940_1604_1_624 (ec7940_1604_1_1268 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec7940_1604_1_861 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1604_1_624 ec7940_1604_1_583) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1272 p ec7940_1604_1_583 (ec7940_1604_1_861 p) (ec7940_1604_1_1243 p) (ec7940_1604_1_1327 p)

private theorem ec7940_1604_1_1356 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 9301268) ec7940_1604_1_342 (Nat.add (Nat.add ec7940_1604_1_1145 ec7940_1604_1_1186) (Nat.mul (Nat.succ n) (Nat.add (ec7940_1604_1_355 (nat_lit 1)) (Nat.add ec7940_1604_1_560 ec7940_1604_1_458))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9301268) ec7940_1604_1_342 (ec7940_1604_1_1104 p)) (Nat.add ec7940_1604_1_1145 ec7940_1604_1_1186) Bool.true → @LT.lt Real Real.instLT (ec7940_1604_1_595 p) (ec7940_1604_1_360 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 9301268) ec7940_1604_1_342 (ec7940_1604_1_1104 p) (Nat.add ec7940_1604_1_1145 ec7940_1604_1_1186) (ec7940_1604_1_595 p) (ec7940_1604_1_360 p) (Nat.add ec7940_1604_1_560 ec7940_1604_1_458) (ec7940_1604_1_355 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec7940_1604_1_1121 p) (ec7940_1604_1_363 p) ec7940_1604_1_339 ec7940_1604_1_560 ec7940_1604_1_458 (ec7940_1604_1_1119 p ec7940_1604_1_321 (ec7940_1604_1_363 p) (ec7940_1604_1_1064 p) (ec7940_1604_1_1118 p)) (ec7940_1604_1_1144 p (nat_lit 1) (ec7940_1604_1_1310 p))) (ec7940_1604_1_1120 p (nat_lit 1) (ec7940_1604_1_360 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9301268)) (ec7940_1604_1_1316 p))

private theorem ec7940_1604_1_1357 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 9301268) ec7940_1604_1_342 (Nat.add (Nat.add ec7940_1604_1_1145 ec7940_1604_1_1186) (Nat.mul (Nat.succ (nat_lit 3199)) (Nat.add (ec7940_1604_1_355 (nat_lit 1)) (Nat.add ec7940_1604_1_560 ec7940_1604_1_458))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9301268) ec7940_1604_1_342 (ec7940_1604_1_1104 p)) (Nat.add ec7940_1604_1_1145 ec7940_1604_1_1186) Bool.true → @LT.lt Real Real.instLT (ec7940_1604_1_595 p) (ec7940_1604_1_360 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1356 p (nat_lit 3199)

private theorem ec7940_1604_1_1358 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9301268) ec7940_1604_1_342 (ec7940_1604_1_1104 p)) (Nat.add ec7940_1604_1_1145 ec7940_1604_1_1186) Bool.true → @LT.lt Real Real.instLT (ec7940_1604_1_595 p) (ec7940_1604_1_360 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1357 p ((by decide +kernel))

private theorem ec7940_1604_1_1359 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1148 p) ec7940_1604_1_805 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1148 p) (Nat.add ec7940_1604_1_782 ec7940_1604_1_805) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1159 p ec7940_1604_1_782 ec7940_1604_1_805 Bool.false Bool.false (ec7940_1604_1_1351 p)

private theorem ec7940_1604_1_1360 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec7940_1604_1_575 (Nat.add ec7940_1604_1_223 ec7940_1604_1_241) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec7940_1604_1_575 ec7940_1604_1_130 ec7940_1604_1_80 ec7940_1604_1_223 ec7940_1604_1_241 (ec7940_1604_1_582 ec7940_1604_1_69 ec7940_1604_1_161 (nat_lit 3519) (ec7940_1604_1_578 (nat_lit 1) ec7940_1604_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) ec7940_1604_1_1043)) (ec7940_1604_1_581 ec7940_1604_1_38 ec7940_1604_1_216 (nat_lit 256) (ec7940_1604_1_576 ec7940_1604_1_17 ec7940_1604_1_38 ec7940_1604_1_219 ec7940_1604_1_937)) ec7940_1604_1_1350

private theorem ec7940_1604_1_1361 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (ec7940_1604_1_466 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_1604_1_113 p) ec7940_1604_1_37) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1148 p) (Nat.add ec7940_1604_1_596 ec7940_1604_1_819) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1154 p (ec7940_1604_1_466 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_1604_1_113 p) ec7940_1604_1_37) ec7940_1604_1_596 ec7940_1604_1_819 (ec7940_1604_1_1150 p ec7940_1604_1_325 (ec7940_1604_1_466 p) (ec7940_1604_1_1042 p) (ec7940_1604_1_1270 p)) (ec7940_1604_1_1160 p (ec7940_1604_1_113 p) ec7940_1604_1_37 ec7940_1604_1_585 ec7940_1604_1_474 (ec7940_1604_1_1299 p) (ec7940_1604_1_1151 p ec7940_1604_1_110 ec7940_1604_1_37 ec7940_1604_1_587 (ec7940_1604_1_1320 p)))

private theorem ec7940_1604_1_1362 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real ec7940_1604_1_38 ec7940_1604_1_204 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1121 p) (Nat.add ec7940_1604_1_754 ec7940_1604_1_411) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1125 p ec7940_1604_1_204 ec7940_1604_1_38 ec7940_1604_1_754 ec7940_1604_1_411 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec7940_1604_1_1121 p) ec7940_1604_1_67 ec7940_1604_1_32 ec7940_1604_1_481 ec7940_1604_1_478 (ec7940_1604_1_1127 p ec7940_1604_1_34 ec7940_1604_1_453 (nat_lit 6) (ec7940_1604_1_1120 p ec7940_1604_1_143 ec7940_1604_1_34 (ec7940_1604_1_804 p) (ec7940_1604_1_1304 p))) (ec7940_1604_1_1120 p ec7940_1604_1_215 ec7940_1604_1_32 (ec7940_1604_1_878 p) (ec7940_1604_1_1295 p))) (ec7940_1604_1_1119 p ec7940_1604_1_52 ec7940_1604_1_38 (ec7940_1604_1_531 p) (ec7940_1604_1_1308 p))

private theorem ec7940_1604_1_1363 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1121 p) (Nat.add ec7940_1604_1_754 ec7940_1604_1_411) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1362 p ec7940_1604_1_231

private theorem ec7940_1604_1_1364 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec7940_1604_1_575 ec7940_1604_1_395 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec7940_1604_1_575 (Nat.add ec7940_1604_1_374 ec7940_1604_1_395) (Bool.or Bool.true Bool.false) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec7940_1604_1_575 ec7940_1604_1_374 ec7940_1604_1_395 Bool.true Bool.false ec7940_1604_1_1360

private theorem ec7940_1604_1_1365 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1255 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec7940_1604_1_129 p))) (Nat.mul (nat_lit 65536) ec7940_1604_1_867) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1261 p (ec7940_1604_1_129 p) ec7940_1604_1_867 (nat_lit 65536) (ec7940_1604_1_1336 p)

private theorem ec7940_1604_1_1366 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LE.le Real Real.instLE ec7940_1604_1_334 ec7940_1604_1_82 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1148 p) (Nat.add ec7940_1604_1_465 ec7940_1604_1_542) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1157 p ec7940_1604_1_334 ec7940_1604_1_82 ec7940_1604_1_465 ec7940_1604_1_542 (ec7940_1604_1_1155 p ec7940_1604_1_327 ec7940_1604_1_424 (nat_lit 594) (ec7940_1604_1_1324 p)) (ec7940_1604_1_1169 p (nat_lit 256) (ec7940_1604_1_1314 p))

private theorem ec7940_1604_1_1367 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1148 p) (Nat.add ec7940_1604_1_465 ec7940_1604_1_542) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1366 p ec7940_1604_1_233

private theorem ec7940_1604_1_1368 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1255 p) (ec7940_1604_1_562 p) ec7940_1604_1_875 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1255 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_1604_1_129 p) (ec7940_1604_1_562 p)) (Nat.add ec7940_1604_1_865 ec7940_1604_1_875) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1264 p (ec7940_1604_1_129 p) (ec7940_1604_1_562 p) ec7940_1604_1_865 ec7940_1604_1_875 (ec7940_1604_1_1338 p)

private theorem ec7940_1604_1_1369 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1121 p) (Nat.mul (Nat.succ (nat_lit 44799)) ec7940_1604_1_901) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1126 p ec7940_1604_1_901 Bool.false (nat_lit 44799) (ec7940_1604_1_1363 p)

private theorem ec7940_1604_1_1370 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1121 p) (Nat.add ec7940_1604_1_796 ec7940_1604_1_831) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1124 p ec7940_1604_1_796 ec7940_1604_1_831 Bool.false Bool.false (ec7940_1604_1_1126 p ec7940_1604_1_777 Bool.false (nat_lit 44799) (ec7940_1604_1_1129 p ec7940_1604_1_181 (ec7940_1604_1_113 p) ec7940_1604_1_491 ec7940_1604_1_504 (ec7940_1604_1_1120 p ec7940_1604_1_249 ec7940_1604_1_181 (ec7940_1604_1_921 p) (ec7940_1604_1_1290 p)) (ec7940_1604_1_1119 p ec7940_1604_1_282 (ec7940_1604_1_113 p) (ec7940_1604_1_947 p) (ec7940_1604_1_1286 p)) (ec7940_1604_1_1219 p))) (ec7940_1604_1_1126 p ec7940_1604_1_817 Bool.false (nat_lit 44799) (ec7940_1604_1_1129 p (ec7940_1604_1_113 p) (ec7940_1604_1_129 p) ec7940_1604_1_503 ec7940_1604_1_543 (ec7940_1604_1_1120 p ec7940_1604_1_282 (ec7940_1604_1_113 p) (ec7940_1604_1_947 p) (ec7940_1604_1_1286 p)) (ec7940_1604_1_1244 p) (ec7940_1604_1_1223 p)))

private theorem ec7940_1604_1_1371 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec7940_1604_1_575 (Nat.add ec7940_1604_1_374 ec7940_1604_1_395) (Bool.or Bool.true Bool.false) :=
  ec7940_1604_1_1364 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec7940_1604_1_575 ec7940_1604_1_362 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec7940_1604_1_575 ec7940_1604_1_38 ec7940_1604_1_181 ec7940_1604_1_206 ec7940_1604_1_243 (ec7940_1604_1_578 ec7940_1604_1_17 ec7940_1604_1_38 ec7940_1604_1_219 ec7940_1604_1_937) (ec7940_1604_1_576 ec7940_1604_1_54 ec7940_1604_1_181 ec7940_1604_1_320 ec7940_1604_1_573) ec7940_1604_1_306))

private theorem ec7940_1604_1_1372 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 38075676) ec7940_1604_1_390 (Nat.add (Nat.add ec7940_1604_1_1178 ec7940_1604_1_1209) (Nat.mul (Nat.succ n) (Nat.add (ec7940_1604_1_396 ec7940_1604_1_367) (Nat.add ec7940_1604_1_598 ec7940_1604_1_460))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 38075676) ec7940_1604_1_390 (ec7940_1604_1_1143 p)) (Nat.add ec7940_1604_1_1178 ec7940_1604_1_1209) Bool.true → @LT.lt Real Real.instLT (ec7940_1604_1_688 p) (ec7940_1604_1_363 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1352 p (ec7940_1604_1_1150 p ec7940_1604_1_367 (ec7940_1604_1_363 p) (ec7940_1604_1_1115 p) (ec7940_1604_1_1147 p))

private theorem ec7940_1604_1_1373 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 38075676) ec7940_1604_1_390 (Nat.add (Nat.add ec7940_1604_1_1178 ec7940_1604_1_1209) (Nat.mul (Nat.succ (nat_lit 12799)) (Nat.add (ec7940_1604_1_396 ec7940_1604_1_367) (Nat.add ec7940_1604_1_598 ec7940_1604_1_460))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 38075676) ec7940_1604_1_390 (ec7940_1604_1_1143 p)) (Nat.add ec7940_1604_1_1178 ec7940_1604_1_1209) Bool.true → @LT.lt Real Real.instLT (ec7940_1604_1_688 p) (ec7940_1604_1_363 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1372 p (nat_lit 12799)

private theorem ec7940_1604_1_1374 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 38075676) ec7940_1604_1_390 (ec7940_1604_1_1143 p)) (Nat.add ec7940_1604_1_1178 ec7940_1604_1_1209) Bool.true → @LT.lt Real Real.instLT (ec7940_1604_1_688 p) (ec7940_1604_1_363 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1373 p ((by decide +kernel))

private theorem ec7940_1604_1_1375 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1148 p) (Nat.mul (Nat.succ (nat_lit 4349)) ec7940_1604_1_776) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1153 p ec7940_1604_1_776 Bool.false (nat_lit 4349) (ec7940_1604_1_1367 p)

private theorem ec7940_1604_1_1376 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1148 p) (Nat.add ec7940_1604_1_596 ec7940_1604_1_819) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1361 p ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec7940_1604_1_449 p) (ec7940_1604_1_81 p) Bool.false (nat_lit 1000) (nat_lit 1) (ec7940_1604_1_438 p) ((by decide +kernel))).1 (ec7940_1604_1_1218 p))

private theorem ec7940_1604_1_1377 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1121 p) (Nat.add ec7940_1604_1_794 ec7940_1604_1_448) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1124 p ec7940_1604_1_794 ec7940_1604_1_448 Bool.false Bool.true (ec7940_1604_1_1126 p ec7940_1604_1_774 Bool.false (nat_lit 1049) (ec7940_1604_1_1129 p ec7940_1604_1_334 ec7940_1604_1_82 ec7940_1604_1_464 ec7940_1604_1_538 (ec7940_1604_1_1127 p ec7940_1604_1_327 ec7940_1604_1_435 (nat_lit 594) (ec7940_1604_1_1309 p)) (ec7940_1604_1_1123 p ec7940_1604_1_35 ec7940_1604_1_517 (nat_lit 256) (ec7940_1604_1_1119 p ec7940_1604_1_297 ec7940_1604_1_35 (ec7940_1604_1_994 p) (ec7940_1604_1_1245 p))) ec7940_1604_1_233)) (ec7940_1604_1_1126 p ec7940_1604_1_408 Bool.true (nat_lit 613616) (ec7940_1604_1_1128 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec7940_1604_1_69 (nat_lit 0) ec7940_1604_1_384 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec7940_1604_1_1121 p)) (ec7940_1604_1_1119 p ec7940_1604_1_6 ec7940_1604_1_69 (ec7940_1604_1_418 p) (ec7940_1604_1_1313 p)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

private theorem ec7940_1604_1_1378 :
    @LT.lt Real Real.instLT ec7940_1604_1_130 ec7940_1604_1_232 :=
  ec7940_1604_1_151 ec7940_1604_1_492 ec7940_1604_1_640 ec7940_1604_1_130 ec7940_1604_1_232 ec7940_1604_1_188 ec7940_1604_1_280 (ec7940_1604_1_581 ec7940_1604_1_69 ec7940_1604_1_173 (nat_lit 3519) (ec7940_1604_1_576 (nat_lit 1) ec7940_1604_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) ec7940_1604_1_1043)) (ec7940_1604_1_582 ec7940_1604_1_181 ec7940_1604_1_247 (nat_lit 256) (ec7940_1604_1_578 ec7940_1604_1_54 ec7940_1604_1_181 ec7940_1604_1_320 ec7940_1604_1_573)) (nat_lit 0) ((by decide +kernel)) ec7940_1604_1_1371

private theorem ec7940_1604_1_1379 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1148 p) ec7940_1604_1_907 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1148 p) (Nat.add ec7940_1604_1_793 ec7940_1604_1_907) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1159 p ec7940_1604_1_793 ec7940_1604_1_907 Bool.false Bool.true (ec7940_1604_1_1375 p)

private theorem ec7940_1604_1_1380 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 30827606555498636631028556800) ec7940_1604_1_602 (ec7940_1604_1_1251 p)) (ec7940_1604_1_330 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1604_1_602 ec7940_1604_1_525) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1257 p ec7940_1604_1_525 (ec7940_1604_1_330 p) (ec7940_1604_1_1238 p) (ec7940_1604_1_1337 p)

private theorem ec7940_1604_1_1381 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 30827606555498636631028556800) ec7940_1604_1_602 (ec7940_1604_1_1251 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec7940_1604_1_330 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1604_1_602 ec7940_1604_1_525) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1254 p ec7940_1604_1_525 (ec7940_1604_1_330 p) (ec7940_1604_1_1238 p) (ec7940_1604_1_1337 p)

private theorem ec7940_1604_1_1382 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30827606555498636631028556800) ec7940_1604_1_602 (ec7940_1604_1_1251 p) ec7940_1604_1_525 (ec7940_1604_1_1238 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1253 p ec7940_1604_1_525 (ec7940_1604_1_330 p) (ec7940_1604_1_1238 p) (ec7940_1604_1_1337 p)

private theorem ec7940_1604_1_1383 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1148 p) (Nat.mul (Nat.succ (nat_lit 12799)) ec7940_1604_1_940) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1153 p ec7940_1604_1_940 Bool.false (nat_lit 12799) (ec7940_1604_1_1376 p)

private theorem ec7940_1604_1_1384 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1121 p) ec7940_1604_1_1078 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1121 p) (Nat.add ec7940_1604_1_919 ec7940_1604_1_1078) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1124 p ec7940_1604_1_919 ec7940_1604_1_1078 Bool.true Bool.true (ec7940_1604_1_1377 p)

private theorem ec7940_1604_1_1385 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1271 p) (ec7940_1604_1_840 p) ec7940_1604_1_1054 → @Eq Real (ec7940_1604_1_861 p) (ec7940_1604_1_840 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1271 p) (Nat.add ec7940_1604_1_900 ec7940_1604_1_1054) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1277 p (ec7940_1604_1_861 p) (ec7940_1604_1_840 p) ec7940_1604_1_900 ec7940_1604_1_1054 (ec7940_1604_1_1355 p)

private theorem ec7940_1604_1_1386 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_609 p) (Nat.add ec7940_1604_1_223 ec7940_1604_1_241) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec7940_1604_1_609 p) ec7940_1604_1_130 ec7940_1604_1_232 ec7940_1604_1_223 ec7940_1604_1_241 (ec7940_1604_1_613 p ec7940_1604_1_69 ec7940_1604_1_161 (nat_lit 3519) (ec7940_1604_1_610 p (nat_lit 1) ec7940_1604_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) (ec7940_1604_1_1060 p))) (ec7940_1604_1_616 p ec7940_1604_1_181 ec7940_1604_1_216 (nat_lit 256) (ec7940_1604_1_606 p ec7940_1604_1_17 ec7940_1604_1_181 ec7940_1604_1_219 (ec7940_1604_1_946 p))) ec7940_1604_1_1378

private theorem ec7940_1604_1_1387 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1255 p) (ec7940_1604_1_275 p) ec7940_1604_1_925 → @LT.lt Real Real.instLT (ec7940_1604_1_177 p) (ec7940_1604_1_275 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1255 p) (Nat.add ec7940_1604_1_874 ec7940_1604_1_925) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1258 p (ec7940_1604_1_177 p) (ec7940_1604_1_275 p) ec7940_1604_1_874 ec7940_1604_1_925 (ec7940_1604_1_1365 p)

private theorem ec7940_1604_1_1388 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_609 p) ec7940_1604_1_395 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_609 p) (Nat.add ec7940_1604_1_374 ec7940_1604_1_395) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec7940_1604_1_609 p) ec7940_1604_1_374 ec7940_1604_1_395 Bool.true Bool.false (ec7940_1604_1_1386 p)

private theorem ec7940_1604_1_1389 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1237935203508314842033813406720) ec7940_1604_1_624 (ec7940_1604_1_1268 p) ec7940_1604_1_559 (ec7940_1604_1_1240 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1275 p ec7940_1604_1_559 (ec7940_1604_1_844 p) (ec7940_1604_1_1240 p) (ec7940_1604_1_1354 p)

private theorem ec7940_1604_1_1390 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1237935203508314842033813406720) ec7940_1604_1_624 (ec7940_1604_1_1268 p)) (ec7940_1604_1_844 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1604_1_624 ec7940_1604_1_559) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1274 p ec7940_1604_1_559 (ec7940_1604_1_844 p) (ec7940_1604_1_1240 p) (ec7940_1604_1_1354 p)

private theorem ec7940_1604_1_1391 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1237935203508314842033813406720) ec7940_1604_1_624 (ec7940_1604_1_1268 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec7940_1604_1_844 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1604_1_624 ec7940_1604_1_559) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1272 p ec7940_1604_1_559 (ec7940_1604_1_844 p) (ec7940_1604_1_1240 p) (ec7940_1604_1_1354 p)

private theorem ec7940_1604_1_1392 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LT.lt Real Real.instLT ec7940_1604_1_116 ec7940_1604_1_338 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1148 p) (Nat.add ec7940_1604_1_430 ec7940_1604_1_461) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1156 p ec7940_1604_1_116 ec7940_1604_1_338 ec7940_1604_1_430 ec7940_1604_1_461 (ec7940_1604_1_1155 p ec7940_1604_1_69 ec7940_1604_1_410 (nat_lit 69) (ec7940_1604_1_1150 p (nat_lit 1) ec7940_1604_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 38075676)) (ec7940_1604_1_1325 p))) (ec7940_1604_1_1170 p (nat_lit 100) (ec7940_1604_1_1323 p))

private theorem ec7940_1604_1_1393 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1148 p) (Nat.add ec7940_1604_1_430 ec7940_1604_1_461) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1392 p OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1

private theorem ec7940_1604_1_1394 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1255 p) (ec7940_1604_1_380 p) ec7940_1604_1_846 → @Eq Real (ec7940_1604_1_380 p) (ec7940_1604_1_330 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1255 p) (Nat.add ec7940_1604_1_855 ec7940_1604_1_846) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1260 p (ec7940_1604_1_330 p) (ec7940_1604_1_380 p) ec7940_1604_1_855 ec7940_1604_1_846 (ec7940_1604_1_1381 p)

private theorem ec7940_1604_1_1395 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1148 p) (Nat.mul (Nat.succ (nat_lit 35950)) ec7940_1604_1_723) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1153 p ec7940_1604_1_723 Bool.true (nat_lit 35950) (ec7940_1604_1_1393 p)

private theorem ec7940_1604_1_1396 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1082 p) (Nat.add ec7940_1604_1_860 ec7940_1604_1_763) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1331 p (ec7940_1604_1_1094 p ec7940_1604_1_749 Bool.false (nat_lit 95999) (ec7940_1604_1_1088 p ec7940_1604_1_74 ec7940_1604_1_32 ec7940_1604_1_501 ec7940_1604_1_429 (ec7940_1604_1_1091 p ec7940_1604_1_35 ec7940_1604_1_498 (nat_lit 6) (ec7940_1604_1_1083 p ec7940_1604_1_281 ec7940_1604_1_35 (ec7940_1604_1_933 p) (ec7940_1604_1_1235 p))) (ec7940_1604_1_1081 p ec7940_1604_1_144 ec7940_1604_1_32 ec7940_1604_1_703 (ec7940_1604_1_1289 p)) ec7940_1604_1_117))

private theorem ec7940_1604_1_1397 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_609 p) (Nat.add ec7940_1604_1_374 ec7940_1604_1_395) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1388 p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec7940_1604_1_609 p) ec7940_1604_1_362 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec7940_1604_1_609 p) ec7940_1604_1_181 (ec7940_1604_1_113 p) ec7940_1604_1_206 ec7940_1604_1_243 (ec7940_1604_1_610 p ec7940_1604_1_17 ec7940_1604_1_181 ec7940_1604_1_219 (ec7940_1604_1_946 p)) (ec7940_1604_1_606 p ec7940_1604_1_54 (ec7940_1604_1_113 p) ec7940_1604_1_382 (ec7940_1604_1_607 p)) (ec7940_1604_1_1219 p)))

private theorem ec7940_1604_1_1398 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1271 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_1604_1_571 p) (ec7940_1604_1_533 p)) (Nat.add ec7940_1604_1_909 ec7940_1604_1_912) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1334 p (ec7940_1604_1_1274 p ec7940_1604_1_619 (ec7940_1604_1_533 p) (ec7940_1604_1_1252 p) (ec7940_1604_1_1273 p))

private theorem ec7940_1604_1_1399 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real ec7940_1604_1_37 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec7940_1604_1_66 ec7940_1604_1_33) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1148 p) (Nat.add ec7940_1604_1_476 ec7940_1604_1_824) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1154 p ec7940_1604_1_37 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec7940_1604_1_66 ec7940_1604_1_33) ec7940_1604_1_476 ec7940_1604_1_824 (ec7940_1604_1_1150 p ec7940_1604_1_110 ec7940_1604_1_37 ec7940_1604_1_587 (ec7940_1604_1_1320 p)) (ec7940_1604_1_1160 p ec7940_1604_1_66 ec7940_1604_1_33 ec7940_1604_1_561 ec7940_1604_1_500 (ec7940_1604_1_1158 p ec7940_1604_1_34 ec7940_1604_1_539 (nat_lit 3) (ec7940_1604_1_1311 p)) (ec7940_1604_1_1151 p ec7940_1604_1_226 ec7940_1604_1_33 ec7940_1604_1_773 (ec7940_1604_1_1315 p)))

private theorem ec7940_1604_1_1400 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1148 p) (Nat.add ec7940_1604_1_476 ec7940_1604_1_824) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1399 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 1000) (nat_lit 3) (nat_lit 2) (nat_lit 125) ((by decide +kernel)) ((by decide +kernel)))

private theorem ec7940_1604_1_1401 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 30827606555498636631028556800) ec7940_1604_1_602 (ec7940_1604_1_1251 p)) (ec7940_1604_1_380 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1604_1_602 ec7940_1604_1_505) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1257 p ec7940_1604_1_505 (ec7940_1604_1_380 p) (ec7940_1604_1_1234 p) (ec7940_1604_1_1382 p)

private theorem ec7940_1604_1_1402 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30827606555498636631028556800) ec7940_1604_1_602 (ec7940_1604_1_1251 p) ec7940_1604_1_505 (ec7940_1604_1_1234 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1253 p ec7940_1604_1_505 (ec7940_1604_1_380 p) (ec7940_1604_1_1234 p) (ec7940_1604_1_1382 p)

private theorem ec7940_1604_1_1403 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 30827606555498636631028556800) ec7940_1604_1_602 (ec7940_1604_1_1251 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec7940_1604_1_380 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1604_1_602 ec7940_1604_1_505) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1254 p ec7940_1604_1_505 (ec7940_1604_1_380 p) (ec7940_1604_1_1234 p) (ec7940_1604_1_1382 p)

private theorem ec7940_1604_1_1404 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LT.lt Real Real.instLT ec7940_1604_1_130 (ec7940_1604_1_182 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_151 (ec7940_1604_1_532 p) ec7940_1604_1_640 ec7940_1604_1_130 (ec7940_1604_1_182 p) ec7940_1604_1_188 ec7940_1604_1_280 (ec7940_1604_1_616 p ec7940_1604_1_69 ec7940_1604_1_173 (nat_lit 3519) (ec7940_1604_1_606 p (nat_lit 1) ec7940_1604_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) (ec7940_1604_1_1060 p))) (ec7940_1604_1_613 p (ec7940_1604_1_113 p) ec7940_1604_1_247 (nat_lit 256) (ec7940_1604_1_610 p ec7940_1604_1_54 (ec7940_1604_1_113 p) ec7940_1604_1_382 (ec7940_1604_1_607 p))) (nat_lit 0) ((by decide +kernel)) (ec7940_1604_1_1397 p)

private theorem ec7940_1604_1_1405 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1148 p) (Nat.mul (Nat.succ (nat_lit 12799)) ec7940_1604_1_932) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1153 p ec7940_1604_1_932 Bool.false (nat_lit 12799) (ec7940_1604_1_1400 p)

private theorem ec7940_1604_1_1406 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real ec7940_1604_1_38 ec7940_1604_1_204 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1148 p) (Nat.add ec7940_1604_1_812 ec7940_1604_1_456) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1342 p (ec7940_1604_1_1151 p ec7940_1604_1_45 ec7940_1604_1_38 ec7940_1604_1_488 (ec7940_1604_1_1321 p))

private theorem ec7940_1604_1_1407 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1148 p) (Nat.add ec7940_1604_1_812 ec7940_1604_1_456) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1406 p ec7940_1604_1_231

private theorem ec7940_1604_1_1408 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1271 p) (ec7940_1604_1_861 p) ec7940_1604_1_903 → @Eq Real (ec7940_1604_1_844 p) (ec7940_1604_1_861 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1271 p) (Nat.add ec7940_1604_1_896 ec7940_1604_1_903) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1277 p (ec7940_1604_1_844 p) (ec7940_1604_1_861 p) ec7940_1604_1_896 ec7940_1604_1_903 (ec7940_1604_1_1391 p)

private theorem ec7940_1604_1_1409 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_593 p) (Nat.add ec7940_1604_1_223 ec7940_1604_1_241) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec7940_1604_1_593 p) ec7940_1604_1_130 (ec7940_1604_1_182 p) ec7940_1604_1_223 ec7940_1604_1_241 (ec7940_1604_1_599 p ec7940_1604_1_69 ec7940_1604_1_161 (nat_lit 3519) (ec7940_1604_1_591 p (nat_lit 1) ec7940_1604_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) (ec7940_1604_1_1050 p))) (ec7940_1604_1_600 p (ec7940_1604_1_113 p) ec7940_1604_1_216 (nat_lit 256) (ec7940_1604_1_594 p ec7940_1604_1_17 (ec7940_1604_1_113 p) ec7940_1604_1_219 (ec7940_1604_1_942 p))) (ec7940_1604_1_1404 p)

private theorem ec7940_1604_1_1410 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1148 p) ec7940_1604_1_820 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1148 p) (Nat.add ec7940_1604_1_935 ec7940_1604_1_820) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1159 p ec7940_1604_1_935 ec7940_1604_1_820 Bool.false Bool.false (ec7940_1604_1_1405 p)

private theorem ec7940_1604_1_1411 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_593 p) ec7940_1604_1_395 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_593 p) (Nat.add ec7940_1604_1_374 ec7940_1604_1_395) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec7940_1604_1_593 p) ec7940_1604_1_374 ec7940_1604_1_395 Bool.true Bool.false (ec7940_1604_1_1409 p)

private theorem ec7940_1604_1_1412 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1148 p) (Nat.mul (Nat.succ (nat_lit 191999)) ec7940_1604_1_927) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1153 p ec7940_1604_1_927 Bool.false (nat_lit 191999) (ec7940_1604_1_1407 p)

private theorem ec7940_1604_1_1413 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1237935203508314842033813406720) ec7940_1604_1_624 (ec7940_1604_1_1268 p)) (ec7940_1604_1_562 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1604_1_624 ec7940_1604_1_545) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1274 p ec7940_1604_1_545 (ec7940_1604_1_562 p) (ec7940_1604_1_1233 p) (ec7940_1604_1_1389 p)

private theorem ec7940_1604_1_1414 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1237935203508314842033813406720) ec7940_1604_1_624 (ec7940_1604_1_1268 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec7940_1604_1_562 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1604_1_624 ec7940_1604_1_545) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1272 p ec7940_1604_1_545 (ec7940_1604_1_562 p) (ec7940_1604_1_1233 p) (ec7940_1604_1_1389 p)

private theorem ec7940_1604_1_1415 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1237935203508314842033813406720) ec7940_1604_1_624 (ec7940_1604_1_1268 p) ec7940_1604_1_545 (ec7940_1604_1_1233 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1275 p ec7940_1604_1_545 (ec7940_1604_1_562 p) (ec7940_1604_1_1233 p) (ec7940_1604_1_1389 p)

private theorem ec7940_1604_1_1416 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1148 p) ec7940_1604_1_1055 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1148 p) (Nat.add ec7940_1604_1_929 ec7940_1604_1_1055) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1159 p ec7940_1604_1_929 ec7940_1604_1_1055 Bool.false Bool.false (ec7940_1604_1_1412 p)

private theorem ec7940_1604_1_1417 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1255 p) (ec7940_1604_1_844 p) ec7940_1604_1_880 → @LT.lt Real Real.instLT (ec7940_1604_1_380 p) (ec7940_1604_1_844 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1255 p) (Nat.add ec7940_1604_1_847 ec7940_1604_1_880) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1258 p (ec7940_1604_1_380 p) (ec7940_1604_1_844 p) ec7940_1604_1_847 ec7940_1604_1_880 (ec7940_1604_1_1403 p)

private theorem ec7940_1604_1_1418 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1082 p) (Nat.add ec7940_1604_1_683 ec7940_1604_1_964) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1089 p ec7940_1604_1_683 ec7940_1604_1_964 Bool.true Bool.false (ec7940_1604_1_1094 p ec7940_1604_1_646 Bool.true (nat_lit 18612) (ec7940_1604_1_1090 p ec7940_1604_1_116 ec7940_1604_1_338 ec7940_1604_1_373 ec7940_1604_1_409 (ec7940_1604_1_1091 p ec7940_1604_1_69 ec7940_1604_1_332 (nat_lit 69) (ec7940_1604_1_1083 p (nat_lit 1) ec7940_1604_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 19366388)) (ec7940_1604_1_1305 p))) (ec7940_1604_1_1117 p (nat_lit 100) (ec7940_1604_1_1302 p)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1)) (ec7940_1604_1_1089 p ec7940_1604_1_833 ec7940_1604_1_698 Bool.false Bool.false (ec7940_1604_1_1094 p ec7940_1604_1_815 Bool.false (nat_lit 6399) (ec7940_1604_1_1088 p (ec7940_1604_1_180 p) (ec7940_1604_1_363 p) ec7940_1604_1_519 ec7940_1604_1_528 (ec7940_1604_1_1091 p (ec7940_1604_1_129 p) ec7940_1604_1_499 (nat_lit 16) (ec7940_1604_1_1083 p ec7940_1604_1_295 (ec7940_1604_1_129 p) (ec7940_1604_1_954 p) (ec7940_1604_1_1204 p))) (ec7940_1604_1_1081 p ec7940_1604_1_308 (ec7940_1604_1_363 p) (ec7940_1604_1_1001 p) (ec7940_1604_1_1085 p)) (ec7940_1604_1_299 p))) (ec7940_1604_1_1094 p ec7940_1604_1_664 Bool.false (nat_lit 575999) (ec7940_1604_1_1088 p ec7940_1604_1_327 ec7940_1604_1_34 ec7940_1604_1_388 ec7940_1604_1_414 (ec7940_1604_1_1303 p) (ec7940_1604_1_1081 p ec7940_1604_1_100 ec7940_1604_1_34 ec7940_1604_1_590 (ec7940_1604_1_1293 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false))))

private theorem ec7940_1604_1_1419 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_593 p) (Nat.add ec7940_1604_1_374 ec7940_1604_1_395) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1411 p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec7940_1604_1_593 p) ec7940_1604_1_362 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec7940_1604_1_593 p) (ec7940_1604_1_113 p) (ec7940_1604_1_129 p) ec7940_1604_1_206 ec7940_1604_1_243 (ec7940_1604_1_591 p ec7940_1604_1_17 (ec7940_1604_1_113 p) ec7940_1604_1_219 (ec7940_1604_1_942 p)) (ec7940_1604_1_594 p ec7940_1604_1_54 (ec7940_1604_1_129 p) (ec7940_1604_1_345 p) (ec7940_1604_1_586 p)) (ec7940_1604_1_1223 p)))

private theorem ec7940_1604_1_1420 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 30827606555498636631028556800) ec7940_1604_1_602 (ec7940_1604_1_1251 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec7940_1604_1_333 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1604_1_602 ec7940_1604_1_493) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1254 p ec7940_1604_1_493 (ec7940_1604_1_333 p) (ec7940_1604_1_1229 p) (ec7940_1604_1_1402 p)

private theorem ec7940_1604_1_1421 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30827606555498636631028556800) ec7940_1604_1_602 (ec7940_1604_1_1251 p) ec7940_1604_1_493 (ec7940_1604_1_1229 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1253 p ec7940_1604_1_493 (ec7940_1604_1_333 p) (ec7940_1604_1_1229 p) (ec7940_1604_1_1402 p)

private theorem ec7940_1604_1_1422 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 30827606555498636631028556800) ec7940_1604_1_602 (ec7940_1604_1_1251 p)) (ec7940_1604_1_333 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1604_1_602 ec7940_1604_1_493) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1257 p ec7940_1604_1_493 (ec7940_1604_1_333 p) (ec7940_1604_1_1229 p) (ec7940_1604_1_1402 p)

private theorem ec7940_1604_1_1423 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LT.lt Real Real.instLT ec7940_1604_1_130 (ec7940_1604_1_183 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_151 (ec7940_1604_1_507 p) ec7940_1604_1_640 ec7940_1604_1_130 (ec7940_1604_1_183 p) ec7940_1604_1_188 ec7940_1604_1_280 (ec7940_1604_1_600 p ec7940_1604_1_69 ec7940_1604_1_173 (nat_lit 3519) (ec7940_1604_1_594 p (nat_lit 1) ec7940_1604_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) (ec7940_1604_1_1050 p))) (ec7940_1604_1_599 p (ec7940_1604_1_129 p) ec7940_1604_1_247 (nat_lit 256) (ec7940_1604_1_591 p ec7940_1604_1_54 (ec7940_1604_1_129 p) (ec7940_1604_1_345 p) (ec7940_1604_1_586 p))) (nat_lit 0) ((by decide +kernel)) (ec7940_1604_1_1419 p)

private theorem ec7940_1604_1_1424 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1121 p) (Nat.add ec7940_1604_1_807 ec7940_1604_1_999) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1124 p ec7940_1604_1_807 ec7940_1604_1_999 Bool.false Bool.false (ec7940_1604_1_1126 p ec7940_1604_1_791 Bool.false (nat_lit 44799) (ec7940_1604_1_1125 p ec7940_1604_1_74 ec7940_1604_1_32 ec7940_1604_1_535 ec7940_1604_1_480 (ec7940_1604_1_1127 p ec7940_1604_1_35 ec7940_1604_1_521 (nat_lit 6) (ec7940_1604_1_1120 p ec7940_1604_1_297 ec7940_1604_1_35 (ec7940_1604_1_994 p) (ec7940_1604_1_1245 p))) (ec7940_1604_1_1119 p ec7940_1604_1_215 ec7940_1604_1_32 (ec7940_1604_1_878 p) (ec7940_1604_1_1295 p)) ec7940_1604_1_117)) (ec7940_1604_1_1370 p)

private theorem ec7940_1604_1_1425 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1148 p) (Nat.add ec7940_1604_1_830 ec7940_1604_1_877) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1347 p (ec7940_1604_1_1153 p ec7940_1604_1_866 Bool.false (nat_lit 191999) (ec7940_1604_1_1157 p ec7940_1604_1_181 (ec7940_1604_1_113 p) ec7940_1604_1_567 ec7940_1604_1_585 (ec7940_1604_1_1150 p ec7940_1604_1_290 ec7940_1604_1_181 ec7940_1604_1_941 (ec7940_1604_1_1300 p)) (ec7940_1604_1_1299 p) (ec7940_1604_1_1219 p)))

private theorem ec7940_1604_1_1426 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1271 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec7940_1604_1_421 p)) ec7940_1604_1_757 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1271 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_1604_1_562 p) (ec7940_1604_1_421 p))) (Nat.add ec7940_1604_1_888 ec7940_1604_1_757) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec7940_1604_1_1271 p) (ec7940_1604_1_562 p) (ec7940_1604_1_421 p) ec7940_1604_1_888 ec7940_1604_1_757 (ec7940_1604_1_1414 p)

private theorem ec7940_1604_1_1427 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1255 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_1604_1_129 p) (ec7940_1604_1_562 p)) (Nat.add ec7940_1604_1_865 ec7940_1604_1_875) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1368 p (ec7940_1604_1_1257 p ec7940_1604_1_572 (ec7940_1604_1_562 p) (ec7940_1604_1_1242 p) (ec7940_1604_1_1317 p))

private theorem ec7940_1604_1_1428 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_717 p) (Nat.add ec7940_1604_1_207 ec7940_1604_1_245) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec7940_1604_1_717 p) ec7940_1604_1_130 (ec7940_1604_1_183 p) ec7940_1604_1_207 ec7940_1604_1_245 (ec7940_1604_1_727 p ec7940_1604_1_69 ec7940_1604_1_172 (nat_lit 3519) (ec7940_1604_1_719 p (nat_lit 1) ec7940_1604_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 242624)) (ec7940_1604_1_1108 p))) (ec7940_1604_1_725 p (ec7940_1604_1_129 p) ec7940_1604_1_224 (nat_lit 256) (ec7940_1604_1_714 p ec7940_1604_1_19 (ec7940_1604_1_129 p) ec7940_1604_1_208 (ec7940_1604_1_1024 p))) (ec7940_1604_1_1423 p)

private theorem ec7940_1604_1_1429 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_717 p) (Nat.mul (Nat.succ (nat_lit 15)) ec7940_1604_1_369) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_724 p ec7940_1604_1_369 Bool.true (nat_lit 15) (ec7940_1604_1_1428 p)

private theorem ec7940_1604_1_1430 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1148 p) ec7940_1604_1_1084 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1148 p) (Nat.add ec7940_1604_1_1023 ec7940_1604_1_1084) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1159 p ec7940_1604_1_1023 ec7940_1604_1_1084 Bool.false Bool.false (ec7940_1604_1_1425 p)

private theorem ec7940_1604_1_1431 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_717 p) ec7940_1604_1_419 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_717 p) (Nat.add ec7940_1604_1_399 ec7940_1604_1_419) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec7940_1604_1_717 p) ec7940_1604_1_399 ec7940_1604_1_419 Bool.true Bool.false (ec7940_1604_1_1429 p)

private theorem ec7940_1604_1_1432 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1237935203508314842033813406720) ec7940_1604_1_624 (ec7940_1604_1_1268 p) ec7940_1604_1_529 (ec7940_1604_1_1230 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1275 p ec7940_1604_1_529 (ec7940_1604_1_129 p) (ec7940_1604_1_1230 p) (ec7940_1604_1_1415 p)

private theorem ec7940_1604_1_1433 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1237935203508314842033813406720) ec7940_1604_1_624 (ec7940_1604_1_1268 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec7940_1604_1_129 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1604_1_624 ec7940_1604_1_529) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1272 p ec7940_1604_1_529 (ec7940_1604_1_129 p) (ec7940_1604_1_1230 p) (ec7940_1604_1_1415 p)

private theorem ec7940_1604_1_1434 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1237935203508314842033813406720) ec7940_1604_1_624 (ec7940_1604_1_1268 p)) (ec7940_1604_1_129 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1604_1_624 ec7940_1604_1_529) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1274 p ec7940_1604_1_529 (ec7940_1604_1_129 p) (ec7940_1604_1_1230 p) (ec7940_1604_1_1415 p)

private theorem ec7940_1604_1_1435 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1255 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec7940_1604_1_333 p))) (Nat.mul (nat_lit 2) ec7940_1604_1_835) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1261 p (ec7940_1604_1_333 p) ec7940_1604_1_835 (nat_lit 2) (ec7940_1604_1_1420 p)

private theorem ec7940_1604_1_1436 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1148 p) (Nat.add ec7940_1604_1_904 ec7940_1604_1_944) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1159 p ec7940_1604_1_904 ec7940_1604_1_944 Bool.false Bool.false (ec7940_1604_1_1153 p ec7940_1604_1_895 Bool.false (nat_lit 204799) (ec7940_1604_1_1157 p (ec7940_1604_1_113 p) (ec7940_1604_1_129 p) ec7940_1604_1_579 ec7940_1604_1_614 (ec7940_1604_1_1150 p ec7940_1604_1_303 (ec7940_1604_1_113 p) ec7940_1604_1_991 (ec7940_1604_1_1292 p)) (ec7940_1604_1_1151 p ec7940_1604_1_344 (ec7940_1604_1_129 p) (ec7940_1604_1_1099 p) (ec7940_1604_1_1232 p)) (ec7940_1604_1_1223 p))) (ec7940_1604_1_1383 p)

private theorem ec7940_1604_1_1437 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1121 p) (Nat.add ec7940_1604_1_746 ec7940_1604_1_910) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1124 p ec7940_1604_1_746 ec7940_1604_1_910 Bool.false Bool.false (ec7940_1604_1_1126 p ec7940_1604_1_729 Bool.false (nat_lit 44799) (ec7940_1604_1_1125 p ec7940_1604_1_38 ec7940_1604_1_181 ec7940_1604_1_413 ec7940_1604_1_485 (ec7940_1604_1_1120 p ec7940_1604_1_52 ec7940_1604_1_38 (ec7940_1604_1_531 p) (ec7940_1604_1_1308 p)) (ec7940_1604_1_1119 p ec7940_1604_1_249 ec7940_1604_1_181 (ec7940_1604_1_921 p) (ec7940_1604_1_1290 p)) ec7940_1604_1_306)) (ec7940_1604_1_1369 p)

private theorem ec7940_1604_1_1438 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_717 p) (Nat.add ec7940_1604_1_399 ec7940_1604_1_419) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1431 p (ec7940_1604_1_724 p ec7940_1604_1_391 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec7940_1604_1_717 p) (ec7940_1604_1_180 p) (ec7940_1604_1_363 p) ec7940_1604_1_255 ec7940_1604_1_258 (ec7940_1604_1_727 p (ec7940_1604_1_129 p) ec7940_1604_1_210 (nat_lit 16) (ec7940_1604_1_719 p ec7940_1604_1_19 (ec7940_1604_1_129 p) ec7940_1604_1_208 (ec7940_1604_1_1024 p))) (ec7940_1604_1_714 p ec7940_1604_1_44 (ec7940_1604_1_363 p) (ec7940_1604_1_347 p) (ec7940_1604_1_715 p)) (ec7940_1604_1_299 p)))

private theorem ec7940_1604_1_1439 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 30827606555498636631028556800) ec7940_1604_1_602 (ec7940_1604_1_1251 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec7940_1604_1_381 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1604_1_602 ec7940_1604_1_477) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1254 p ec7940_1604_1_477 (ec7940_1604_1_381 p) (ec7940_1604_1_1227 p) (ec7940_1604_1_1421 p)

private theorem ec7940_1604_1_1440 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 30827606555498636631028556800) ec7940_1604_1_602 (ec7940_1604_1_1251 p)) (ec7940_1604_1_381 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1604_1_602 ec7940_1604_1_477) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1257 p ec7940_1604_1_477 (ec7940_1604_1_381 p) (ec7940_1604_1_1227 p) (ec7940_1604_1_1421 p)

private theorem ec7940_1604_1_1441 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30827606555498636631028556800) ec7940_1604_1_602 (ec7940_1604_1_1251 p) ec7940_1604_1_477 (ec7940_1604_1_1227 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1253 p ec7940_1604_1_477 (ec7940_1604_1_381 p) (ec7940_1604_1_1227 p) (ec7940_1604_1_1421 p)

private theorem ec7940_1604_1_1442 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1121 p) (Nat.add ec7940_1604_1_726 ec7940_1604_1_1000) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1333 p (ec7940_1604_1_1349 p)

private theorem ec7940_1604_1_1443 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LT.lt Real Real.instLT ec7940_1604_1_130 (ec7940_1604_1_386 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 242624) ec7940_1604_1_98 (ec7940_1604_1_661 p) (Nat.add ec7940_1604_1_399 ec7940_1604_1_419) ec7940_1604_1_130 (ec7940_1604_1_386 p) (Nat.mul (nat_lit 3519) ec7940_1604_1_147) (Nat.mul (nat_lit 16) ec7940_1604_1_246) (ec7940_1604_1_725 p ec7940_1604_1_69 ec7940_1604_1_147 (nat_lit 3519) (ec7940_1604_1_714 p (nat_lit 1) ec7940_1604_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 242624)) (ec7940_1604_1_1108 p))) (ec7940_1604_1_727 p (ec7940_1604_1_363 p) ec7940_1604_1_246 (nat_lit 16) (ec7940_1604_1_719 p ec7940_1604_1_44 (ec7940_1604_1_363 p) (ec7940_1604_1_347 p) (ec7940_1604_1_715 p))) (nat_lit 15) ((by decide +kernel)) (ec7940_1604_1_1438 p)

private theorem ec7940_1604_1_1444 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1082 p) (Nat.add ec7940_1604_1_705 ec7940_1604_1_995) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1089 p ec7940_1604_1_705 ec7940_1604_1_995 Bool.false Bool.false (ec7940_1604_1_1094 p ec7940_1604_1_696 Bool.false (nat_lit 95999) (ec7940_1604_1_1088 p ec7940_1604_1_38 ec7940_1604_1_181 ec7940_1604_1_368 ec7940_1604_1_454 (ec7940_1604_1_1083 p ec7940_1604_1_27 ec7940_1604_1_38 ec7940_1604_1_202 (ec7940_1604_1_1301 p)) (ec7940_1604_1_1081 p ec7940_1604_1_201 ec7940_1604_1_181 ec7940_1604_1_772 (ec7940_1604_1_1287 p)) ec7940_1604_1_306)) (ec7940_1604_1_1396 p)

private theorem ec7940_1604_1_1445 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1271 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec7940_1604_1_129 p))) (Nat.mul (nat_lit 65536) ec7940_1604_1_873) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1276 p (ec7940_1604_1_129 p) ec7940_1604_1_873 (nat_lit 65536) (ec7940_1604_1_1433 p)

private theorem ec7940_1604_1_1446 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1255 p) (ec7940_1604_1_330 p) ec7940_1604_1_857 → @LT.lt Real Real.instLT (ec7940_1604_1_378 p) (ec7940_1604_1_330 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1255 p) (Nat.add ec7940_1604_1_850 ec7940_1604_1_857) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1258 p (ec7940_1604_1_378 p) (ec7940_1604_1_330 p) ec7940_1604_1_850 ec7940_1604_1_857 (ec7940_1604_1_1435 p)

private theorem ec7940_1604_1_1447 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1148 p) (Nat.add ec7940_1604_1_782 ec7940_1604_1_805) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1359 p (ec7940_1604_1_1335 p)

private theorem ec7940_1604_1_1448 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1271 p) (ec7940_1604_1_562 p) ec7940_1604_1_886 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1271 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_1604_1_129 p) (ec7940_1604_1_562 p)) (Nat.add ec7940_1604_1_872 ec7940_1604_1_886) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1278 p (ec7940_1604_1_129 p) (ec7940_1604_1_562 p) ec7940_1604_1_872 ec7940_1604_1_886 (ec7940_1604_1_1434 p)

private theorem ec7940_1604_1_1449 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LT.lt Real Real.instLT (ec7940_1604_1_380 p) (ec7940_1604_1_844 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1255 p) (Nat.add ec7940_1604_1_847 ec7940_1604_1_880) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1417 p (ec7940_1604_1_1257 p ec7940_1604_1_580 (ec7940_1604_1_844 p) (ec7940_1604_1_1247 p) (ec7940_1604_1_1256 p))

private theorem ec7940_1604_1_1450 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1082 p) ec7940_1604_1_1105 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1082 p) (Nat.add ec7940_1604_1_1077 ec7940_1604_1_1105) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1089 p ec7940_1604_1_1077 ec7940_1604_1_1105 Bool.false Bool.true (ec7940_1604_1_1444 p)

private theorem ec7940_1604_1_1451 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1255 p) (ec7940_1604_1_333 p) ec7940_1604_1_838 → @Eq Real (ec7940_1604_1_381 p) (ec7940_1604_1_333 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1255 p) (Nat.add ec7940_1604_1_825 ec7940_1604_1_838) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1262 p (ec7940_1604_1_381 p) (ec7940_1604_1_333 p) ec7940_1604_1_825 ec7940_1604_1_838 (ec7940_1604_1_1439 p)

private theorem ec7940_1604_1_1452 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1237935203508314842033813406720) ec7940_1604_1_624 (ec7940_1604_1_1268 p)) (ec7940_1604_1_330 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1604_1_624 ec7940_1604_1_508) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1274 p ec7940_1604_1_508 (ec7940_1604_1_330 p) (ec7940_1604_1_1228 p) (ec7940_1604_1_1432 p)

private theorem ec7940_1604_1_1453 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1237935203508314842033813406720) ec7940_1604_1_624 (ec7940_1604_1_1268 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec7940_1604_1_330 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1604_1_624 ec7940_1604_1_508) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1272 p ec7940_1604_1_508 (ec7940_1604_1_330 p) (ec7940_1604_1_1228 p) (ec7940_1604_1_1432 p)

private theorem ec7940_1604_1_1454 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1237935203508314842033813406720) ec7940_1604_1_624 (ec7940_1604_1_1268 p) ec7940_1604_1_508 (ec7940_1604_1_1228 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1275 p ec7940_1604_1_508 (ec7940_1604_1_330 p) (ec7940_1604_1_1228 p) (ec7940_1604_1_1432 p)

private theorem ec7940_1604_1_1455 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_881 p) (Nat.add ec7940_1604_1_265 ec7940_1604_1_310) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_894 p ec7940_1604_1_130 (ec7940_1604_1_386 p) ec7940_1604_1_265 ec7940_1604_1_310 (ec7940_1604_1_892 p ec7940_1604_1_69 ec7940_1604_1_214 (nat_lit 3519) (ec7940_1604_1_887 p (nat_lit 1) ec7940_1604_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 183000)) (ec7940_1604_1_1191 p))) (ec7940_1604_1_893 p (ec7940_1604_1_363 p) ec7940_1604_1_291 (nat_lit 16) (ec7940_1604_1_884 p ec7940_1604_1_104 (ec7940_1604_1_363 p) ec7940_1604_1_621 (ec7940_1604_1_885 p))) (ec7940_1604_1_1443 p)

private theorem ec7940_1604_1_1456 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_881 p) (Nat.mul (Nat.succ (nat_lit 9)) ec7940_1604_1_463) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_891 p ec7940_1604_1_463 Bool.true (nat_lit 9) (ec7940_1604_1_1455 p)

private theorem ec7940_1604_1_1457 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_881 p) ec7940_1604_1_284 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_881 p) (Nat.add ec7940_1604_1_482 ec7940_1604_1_284) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_889 p ec7940_1604_1_482 ec7940_1604_1_284 Bool.true Bool.true (ec7940_1604_1_1456 p)

private theorem ec7940_1604_1_1458 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1148 p) (Nat.add ec7940_1604_1_470 ec7940_1604_1_735) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1159 p ec7940_1604_1_470 ec7940_1604_1_735 Bool.true Bool.true (ec7940_1604_1_1153 p ec7940_1604_1_423 Bool.true (nat_lit 2480618) (ec7940_1604_1_1156 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec7940_1604_1_69 (nat_lit 0) ec7940_1604_1_407 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec7940_1604_1_1148 p)) (ec7940_1604_1_1151 p (nat_lit 1) ec7940_1604_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 38075676)) (ec7940_1604_1_1325 p)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec7940_1604_1_1395 p)

private theorem ec7940_1604_1_1459 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 30827606555498636631028556800) ec7940_1604_1_602 (ec7940_1604_1_1251 p)) ec7940_1604_1_34 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1604_1_602 ec7940_1604_1_450) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1257 p ec7940_1604_1_450 ec7940_1604_1_34 (ec7940_1604_1_1224 p) (ec7940_1604_1_1441 p)

private theorem ec7940_1604_1_1460 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30827606555498636631028556800) ec7940_1604_1_602 (ec7940_1604_1_1251 p) ec7940_1604_1_450 (ec7940_1604_1_1224 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1253 p ec7940_1604_1_450 ec7940_1604_1_34 (ec7940_1604_1_1224 p) (ec7940_1604_1_1441 p)

private theorem ec7940_1604_1_1461 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 30827606555498636631028556800) ec7940_1604_1_602 (ec7940_1604_1_1251 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec7940_1604_1_34) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1604_1_602 ec7940_1604_1_450) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1254 p ec7940_1604_1_450 ec7940_1604_1_34 (ec7940_1604_1_1224 p) (ec7940_1604_1_1441 p)

private theorem ec7940_1604_1_1462 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1271 p) (ec7940_1604_1_275 p) ec7940_1604_1_931 → @LT.lt Real Real.instLT (ec7940_1604_1_177 p) (ec7940_1604_1_275 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1271 p) (Nat.add ec7940_1604_1_883 ec7940_1604_1_931) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1281 p (ec7940_1604_1_177 p) (ec7940_1604_1_275 p) ec7940_1604_1_883 ec7940_1604_1_931 (ec7940_1604_1_1445 p)

private theorem ec7940_1604_1_1463 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 30827606555498636631028556800) ec7940_1604_1_602 (ec7940_1604_1_1251 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec7940_1604_1_76 p))) (Nat.mul (nat_lit 256) ec7940_1604_1_711) → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 30827606555498636631028556800) ec7940_1604_1_602 (Nat.add (Nat.add ec7940_1604_1_1269 ec7940_1604_1_1291) (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 256) ec7940_1604_1_711) ec7940_1604_1_838)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 30827606555498636631028556800) ec7940_1604_1_602 (ec7940_1604_1_1251 p)) (Nat.add ec7940_1604_1_1269 ec7940_1604_1_1291) s → @LE.le Real Real.instLE (ec7940_1604_1_333 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec7940_1604_1_76 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 30827606555498636631028556800) ec7940_1604_1_602 (ec7940_1604_1_1251 p) (Nat.add ec7940_1604_1_1269 ec7940_1604_1_1291) (ec7940_1604_1_333 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec7940_1604_1_76 p)) ec7940_1604_1_838 (Nat.mul (nat_lit 256) ec7940_1604_1_711) (ec7940_1604_1_1422 p)

private theorem ec7940_1604_1_1464 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_881 p) (Nat.add ec7940_1604_1_482 ec7940_1604_1_284) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1457 p (ec7940_1604_1_891 p ec7940_1604_1_235 Bool.true (nat_lit 28021) (ec7940_1604_1_894 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec7940_1604_1_69 (nat_lit 0) ec7940_1604_1_189 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec7940_1604_1_881 p)) (ec7940_1604_1_1200 p) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

private theorem ec7940_1604_1_1465 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1271 p) (ec7940_1604_1_380 p) ec7940_1604_1_856 → @Eq Real (ec7940_1604_1_380 p) (ec7940_1604_1_330 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1271 p) (Nat.add ec7940_1604_1_864 ec7940_1604_1_856) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1279 p (ec7940_1604_1_330 p) (ec7940_1604_1_380 p) ec7940_1604_1_864 ec7940_1604_1_856 (ec7940_1604_1_1453 p)

private theorem ec7940_1604_1_1466 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1255 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec7940_1604_1_34) (Nat.mul (nat_lit 2) ec7940_1604_1_814) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1263 p ec7940_1604_1_34 ec7940_1604_1_814 (nat_lit 2) (ec7940_1604_1_1459 p)

private theorem ec7940_1604_1_1467 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1255 p) ec7940_1604_1_327 ec7940_1604_1_667 → @Eq Real ec7940_1604_1_34 ec7940_1604_1_327 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1255 p) (Nat.add ec7940_1604_1_811 ec7940_1604_1_667) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1262 p ec7940_1604_1_34 ec7940_1604_1_327 ec7940_1604_1_811 ec7940_1604_1_667 (ec7940_1604_1_1461 p)

private theorem ec7940_1604_1_1468 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1237935203508314842033813406720) ec7940_1604_1_624 (ec7940_1604_1_1268 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec7940_1604_1_380 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1604_1_624 ec7940_1604_1_495) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1272 p ec7940_1604_1_495 (ec7940_1604_1_380 p) (ec7940_1604_1_1221 p) (ec7940_1604_1_1454 p)

private theorem ec7940_1604_1_1469 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1237935203508314842033813406720) ec7940_1604_1_624 (ec7940_1604_1_1268 p) ec7940_1604_1_495 (ec7940_1604_1_1221 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1275 p ec7940_1604_1_495 (ec7940_1604_1_380 p) (ec7940_1604_1_1221 p) (ec7940_1604_1_1454 p)

private theorem ec7940_1604_1_1470 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1237935203508314842033813406720) ec7940_1604_1_624 (ec7940_1604_1_1268 p)) (ec7940_1604_1_380 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1604_1_624 ec7940_1604_1_495) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1274 p ec7940_1604_1_495 (ec7940_1604_1_380 p) (ec7940_1604_1_1221 p) (ec7940_1604_1_1454 p)

private theorem ec7940_1604_1_1471 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30827606555498636631028556800) ec7940_1604_1_602 (ec7940_1604_1_1251 p) ec7940_1604_1_443 (ec7940_1604_1_1220 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1253 p ec7940_1604_1_443 ec7940_1604_1_36 (ec7940_1604_1_1220 p) (ec7940_1604_1_1460 p)

private theorem ec7940_1604_1_1472 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 30827606555498636631028556800) ec7940_1604_1_602 (ec7940_1604_1_1251 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec7940_1604_1_36) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1604_1_602 ec7940_1604_1_443) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1254 p ec7940_1604_1_443 ec7940_1604_1_36 (ec7940_1604_1_1220 p) (ec7940_1604_1_1460 p)

private theorem ec7940_1604_1_1473 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 30827606555498636631028556800) ec7940_1604_1_602 (ec7940_1604_1_1251 p)) ec7940_1604_1_36 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1604_1_602 ec7940_1604_1_443) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1257 p ec7940_1604_1_443 ec7940_1604_1_36 (ec7940_1604_1_1220 p) (ec7940_1604_1_1460 p)

private theorem ec7940_1604_1_1474 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1148 p) (Nat.add ec7940_1604_1_916 ec7940_1604_1_990) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1159 p ec7940_1604_1_916 ec7940_1604_1_990 Bool.false Bool.false (ec7940_1604_1_1153 p ec7940_1604_1_913 Bool.false (nat_lit 12799) (ec7940_1604_1_1161 p (ec7940_1604_1_180 p) (ec7940_1604_1_363 p) ec7940_1604_1_631 ec7940_1604_1_629 (ec7940_1604_1_1155 p (ec7940_1604_1_129 p) ec7940_1604_1_617 (nat_lit 16) (ec7940_1604_1_1150 p ec7940_1604_1_344 (ec7940_1604_1_129 p) (ec7940_1604_1_1099 p) (ec7940_1604_1_1232 p))) (ec7940_1604_1_1151 p ec7940_1604_1_367 (ec7940_1604_1_363 p) (ec7940_1604_1_1115 p) (ec7940_1604_1_1147 p)) (ec7940_1604_1_299 p))) (ec7940_1604_1_1447 p)

private theorem ec7940_1604_1_1475 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1271 p) (ec7940_1604_1_844 p) ec7940_1604_1_897 → @LT.lt Real Real.instLT (ec7940_1604_1_380 p) (ec7940_1604_1_844 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1271 p) (Nat.add ec7940_1604_1_854 ec7940_1604_1_897) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1281 p (ec7940_1604_1_380 p) (ec7940_1604_1_844 p) ec7940_1604_1_854 ec7940_1604_1_897 (ec7940_1604_1_1468 p)

private theorem ec7940_1604_1_1476 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1148 p) (Nat.add ec7940_1604_1_935 ec7940_1604_1_820) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1410 p (ec7940_1604_1_1346 p)

private theorem ec7940_1604_1_1477 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1255 p) ec7940_1604_1_84 ec7940_1604_1_828 → @Eq Real ec7940_1604_1_36 ec7940_1604_1_84 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1255 p) (Nat.add ec7940_1604_1_802 ec7940_1604_1_828) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1262 p ec7940_1604_1_36 ec7940_1604_1_84 ec7940_1604_1_802 ec7940_1604_1_828 (ec7940_1604_1_1472 p)

private theorem ec7940_1604_1_1478 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (ec7940_1604_1_844 p) (ec7940_1604_1_861 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1271 p) (Nat.add ec7940_1604_1_896 ec7940_1604_1_903) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1408 p (ec7940_1604_1_1353 p)

private theorem ec7940_1604_1_1479 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_881 p) (Nat.add ec7940_1604_1_626 ec7940_1604_1_623) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_889 p ec7940_1604_1_626 ec7940_1604_1_623 Bool.true Bool.true (ec7940_1604_1_889 p ec7940_1604_1_300 ec7940_1604_1_467 Bool.false Bool.true (ec7940_1604_1_891 p ec7940_1604_1_269 Bool.false (nat_lit 159) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec7940_1604_1_881 p) ec7940_1604_1_133 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec7940_1604_1_252 (nat_lit 0) (ec7940_1604_1_887 p ec7940_1604_1_1 ec7940_1604_1_133 ec7940_1604_1_198 (ec7940_1604_1_1173 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec7940_1604_1_881 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec7940_1604_1_133 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)))) (ec7940_1604_1_891 p ec7940_1604_1_437 Bool.true (nat_lit 1023) (ec7940_1604_1_894 p ec7940_1604_1_343 ec7940_1604_1_127 ec7940_1604_1_294 ec7940_1604_1_260 (ec7940_1604_1_892 p ec7940_1604_1_327 ec7940_1604_1_271 (nat_lit 10) (ec7940_1604_1_887 p ec7940_1604_1_43 ec7940_1604_1_327 ec7940_1604_1_351 (ec7940_1604_1_1113 p))) (ec7940_1604_1_893 p ec7940_1604_1_69 ec7940_1604_1_189 (nat_lit 7) (ec7940_1604_1_1200 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 680) ec7940_1604_1_58 ec7940_1604_1_496 (Nat.add ec7940_1604_1_212 ec7940_1604_1_145) ec7940_1604_1_343 ec7940_1604_1_127 (Nat.mul (nat_lit 10) ec7940_1604_1_165) (Nat.mul (nat_lit 7) ec7940_1604_1_101) (ec7940_1604_1_563 ec7940_1604_1_327 ec7940_1604_1_165 (nat_lit 10) (ec7940_1604_1_552 ec7940_1604_1_28 ec7940_1604_1_327 ec7940_1604_1_199 ec7940_1604_1_556)) (ec7940_1604_1_569 ec7940_1604_1_69 ec7940_1604_1_101 (nat_lit 7) (ec7940_1604_1_548 (nat_lit 1) ec7940_1604_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec7940_1604_1_934)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec7940_1604_1_551 ec7940_1604_1_338 ec7940_1604_1_131 ec7940_1604_1_212 ec7940_1604_1_145 (ec7940_1604_1_569 ec7940_1604_1_327 ec7940_1604_1_174 (nat_lit 100) (ec7940_1604_1_548 ec7940_1604_1_28 ec7940_1604_1_327 ec7940_1604_1_199 ec7940_1604_1_556)) (ec7940_1604_1_563 ec7940_1604_1_69 ec7940_1604_1_109 (nat_lit 70) (ec7940_1604_1_552 (nat_lit 1) ec7940_1604_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec7940_1604_1_934)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2))))) (ec7940_1604_1_1464 p)

private theorem ec7940_1604_1_1480 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1237935203508314842033813406720) ec7940_1604_1_624 (ec7940_1604_1_1268 p)) (ec7940_1604_1_333 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1604_1_624 ec7940_1604_1_471) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1274 p ec7940_1604_1_471 (ec7940_1604_1_333 p) (ec7940_1604_1_1216 p) (ec7940_1604_1_1469 p)

private theorem ec7940_1604_1_1481 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1237935203508314842033813406720) ec7940_1604_1_624 (ec7940_1604_1_1268 p) ec7940_1604_1_471 (ec7940_1604_1_1216 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1275 p ec7940_1604_1_471 (ec7940_1604_1_333 p) (ec7940_1604_1_1216 p) (ec7940_1604_1_1469 p)

private theorem ec7940_1604_1_1482 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1237935203508314842033813406720) ec7940_1604_1_624 (ec7940_1604_1_1268 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec7940_1604_1_333 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1604_1_624 ec7940_1604_1_471) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1272 p ec7940_1604_1_471 (ec7940_1604_1_333 p) (ec7940_1604_1_1216 p) (ec7940_1604_1_1469 p)

private theorem ec7940_1604_1_1483 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1271 p) (Nat.add ec7940_1604_1_896 ec7940_1604_1_903) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1478 p (ec7940_1604_1_1103 p)

private theorem ec7940_1604_1_1484 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 30827606555498636631028556800) ec7940_1604_1_602 (ec7940_1604_1_1251 p)) (ec7940_1604_1_159 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1604_1_602 ec7940_1604_1_415) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1257 p ec7940_1604_1_415 (ec7940_1604_1_159 p) (ec7940_1604_1_1215 p) (ec7940_1604_1_1471 p)

private theorem ec7940_1604_1_1485 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30827606555498636631028556800) ec7940_1604_1_602 (ec7940_1604_1_1251 p) ec7940_1604_1_415 (ec7940_1604_1_1215 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1253 p ec7940_1604_1_415 (ec7940_1604_1_159 p) (ec7940_1604_1_1215 p) (ec7940_1604_1_1471 p)

private theorem ec7940_1604_1_1486 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 30827606555498636631028556800) ec7940_1604_1_602 (ec7940_1604_1_1251 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec7940_1604_1_159 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1604_1_602 ec7940_1604_1_415) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1254 p ec7940_1604_1_415 (ec7940_1604_1_159 p) (ec7940_1604_1_1215 p) (ec7940_1604_1_1471 p)

private theorem ec7940_1604_1_1487 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1082 p) (Nat.add ec7940_1604_1_902 ec7940_1604_1_1053) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1348 p (ec7940_1604_1_1418 p)

private theorem ec7940_1604_1_1488 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1121 p) (Nat.add ec7940_1604_1_734 ec7940_1604_1_1015) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1124 p ec7940_1604_1_734 ec7940_1604_1_1015 Bool.false Bool.false (ec7940_1604_1_1126 p ec7940_1604_1_720 Bool.false (nat_lit 268799) (ec7940_1604_1_1125 p ec7940_1604_1_327 ec7940_1604_1_34 ec7940_1604_1_435 ec7940_1604_1_462 (ec7940_1604_1_1309 p) (ec7940_1604_1_1119 p ec7940_1604_1_143 ec7940_1604_1_34 (ec7940_1604_1_804 p) (ec7940_1604_1_1304 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false))) (ec7940_1604_1_1437 p)

private theorem ec7940_1604_1_1489 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (ec7940_1604_1_861 p) (ec7940_1604_1_840 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1271 p) (Nat.add ec7940_1604_1_900 ec7940_1604_1_1054) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1385 p (ec7940_1604_1_1398 p)

private theorem ec7940_1604_1_1490 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1121 p) ec7940_1604_1_1100 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1121 p) (Nat.add ec7940_1604_1_1096 ec7940_1604_1_1100) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1124 p ec7940_1604_1_1096 ec7940_1604_1_1100 Bool.false Bool.false (ec7940_1604_1_1488 p)

private theorem ec7940_1604_1_1491 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1082 p) ec7940_1604_1_1187 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1082 p) (Nat.add ec7940_1604_1_1132 ec7940_1604_1_1187) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1089 p ec7940_1604_1_1132 ec7940_1604_1_1187 Bool.true Bool.true (ec7940_1604_1_1487 p)

private theorem ec7940_1604_1_1492 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1271 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec7940_1604_1_333 p))) (Nat.mul (nat_lit 2) ec7940_1604_1_843) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1276 p (ec7940_1604_1_333 p) ec7940_1604_1_843 (nat_lit 2) (ec7940_1604_1_1482 p)

private theorem ec7940_1604_1_1493 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LT.lt Real Real.instLT ec7940_1604_1_447 (ec7940_1604_1_363 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 183000) ec7940_1604_1_167 (ec7940_1604_1_834 p) (Nat.add ec7940_1604_1_626 ec7940_1604_1_623) ec7940_1604_1_447 (ec7940_1604_1_363 p) (Nat.add ec7940_1604_1_239 ec7940_1604_1_288) (ec7940_1604_1_178 ec7940_1604_1_104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec7940_1604_1_881 p) ec7940_1604_1_133 ec7940_1604_1_340 ec7940_1604_1_239 ec7940_1604_1_288 (ec7940_1604_1_884 p ec7940_1604_1_1 ec7940_1604_1_133 ec7940_1604_1_198 (ec7940_1604_1_1173 p)) (ec7940_1604_1_893 p ec7940_1604_1_327 ec7940_1604_1_272 (nat_lit 64) (ec7940_1604_1_884 p ec7940_1604_1_43 ec7940_1604_1_327 ec7940_1604_1_351 (ec7940_1604_1_1113 p)))) (ec7940_1604_1_887 p ec7940_1604_1_104 (ec7940_1604_1_363 p) ec7940_1604_1_621 (ec7940_1604_1_885 p)) (nat_lit 159) ((by decide +kernel)) (ec7940_1604_1_1479 p)

private theorem ec7940_1604_1_1494 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1271 p) (Nat.mul (Nat.succ (nat_lit 16777215999)) ec7940_1604_1_1049) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1280 p ec7940_1604_1_1049 Bool.false (nat_lit 16777215999) (ec7940_1604_1_1483 p)

private theorem ec7940_1604_1_1495 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1255 p) (ec7940_1604_1_76 p) ec7940_1604_1_706 → @Eq Real (ec7940_1604_1_159 p) (ec7940_1604_1_76 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1255 p) (Nat.add ec7940_1604_1_787 ec7940_1604_1_706) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1262 p (ec7940_1604_1_159 p) (ec7940_1604_1_76 p) ec7940_1604_1_787 ec7940_1604_1_706 (ec7940_1604_1_1486 p)

private theorem ec7940_1604_1_1496 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1237935203508314842033813406720) ec7940_1604_1_624 (ec7940_1604_1_1268 p) ec7940_1604_1_459 (ec7940_1604_1_1212 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1275 p ec7940_1604_1_459 ec7940_1604_1_34 (ec7940_1604_1_1212 p) (ec7940_1604_1_1481 p)

private theorem ec7940_1604_1_1497 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1237935203508314842033813406720) ec7940_1604_1_624 (ec7940_1604_1_1268 p)) ec7940_1604_1_34 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1604_1_624 ec7940_1604_1_459) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1274 p ec7940_1604_1_459 ec7940_1604_1_34 (ec7940_1604_1_1212 p) (ec7940_1604_1_1481 p)

private theorem ec7940_1604_1_1498 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1237935203508314842033813406720) ec7940_1604_1_624 (ec7940_1604_1_1268 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec7940_1604_1_34) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1604_1_624 ec7940_1604_1_459) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1272 p ec7940_1604_1_459 ec7940_1604_1_34 (ec7940_1604_1_1212 p) (ec7940_1604_1_1481 p)

private theorem ec7940_1604_1_1499 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (ec7940_1604_1_380 p) (ec7940_1604_1_330 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1255 p) (Nat.add ec7940_1604_1_855 ec7940_1604_1_846) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1394 p (ec7940_1604_1_1401 p)

private theorem ec7940_1604_1_1500 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1255 p) (Nat.add ec7940_1604_1_855 ec7940_1604_1_846) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1499 p (ec7940_1604_1_357 p)

private theorem ec7940_1604_1_1501 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 30827606555498636631028556800) ec7940_1604_1_602 (ec7940_1604_1_1251 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec7940_1604_1_684 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1604_1_602 ec7940_1604_1_385) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1254 p ec7940_1604_1_385 (ec7940_1604_1_684 p) (ec7940_1604_1_1210 p) (ec7940_1604_1_1485 p)

private theorem ec7940_1604_1_1502 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30827606555498636631028556800) ec7940_1604_1_602 (ec7940_1604_1_1251 p) ec7940_1604_1_385 (ec7940_1604_1_1210 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1253 p ec7940_1604_1_385 (ec7940_1604_1_684 p) (ec7940_1604_1_1210 p) (ec7940_1604_1_1485 p)

private theorem ec7940_1604_1_1503 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 30827606555498636631028556800) ec7940_1604_1_602 (ec7940_1604_1_1251 p)) (ec7940_1604_1_684 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1604_1_602 ec7940_1604_1_385) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1257 p ec7940_1604_1_385 (ec7940_1604_1_684 p) (ec7940_1604_1_1210 p) (ec7940_1604_1_1485 p)

private theorem ec7940_1604_1_1504 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), ec7940_1604_1_350 p ec7940_1604_1_118 → False :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (ec7940_1604_1_350 p ec7940_1604_1_118) (ec7940_1604_1_363 p) ec7940_1604_1_447 (ec7940_1604_1_53 (nat_lit 64) (ec7940_1604_1_333 p) ec7940_1604_1_69 (ec7940_1604_1_1225 p)) (ec7940_1604_1_1493 p)

private theorem ec7940_1604_1_1505 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LT.lt Real Real.instLT ec7940_1604_1_118 (ec7940_1604_1_333 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_353 p ec7940_1604_1_118 (ec7940_1604_1_1504 p)

private theorem ec7940_1604_1_1506 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1271 p) (ec7940_1604_1_330 p) ec7940_1604_1_863 → @LT.lt Real Real.instLT (ec7940_1604_1_378 p) (ec7940_1604_1_330 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1271 p) (Nat.add ec7940_1604_1_859 ec7940_1604_1_863) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1281 p (ec7940_1604_1_378 p) (ec7940_1604_1_330 p) ec7940_1604_1_859 ec7940_1604_1_863 (ec7940_1604_1_1492 p)

private theorem ec7940_1604_1_1507 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1271 p) ec7940_1604_1_1013 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1271 p) (Nat.add ec7940_1604_1_1051 ec7940_1604_1_1013) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1284 p ec7940_1604_1_1051 ec7940_1604_1_1013 Bool.false Bool.false (ec7940_1604_1_1494 p)

private theorem ec7940_1604_1_1508 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1271 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec7940_1604_1_34) (Nat.mul (nat_lit 2) ec7940_1604_1_839) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1282 p ec7940_1604_1_34 ec7940_1604_1_839 (nat_lit 2) (ec7940_1604_1_1497 p)

private theorem ec7940_1604_1_1509 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1255 p) (Nat.mul (Nat.succ (nat_lit 419430399)) ec7940_1604_1_1019) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1266 p ec7940_1604_1_1019 Bool.false (nat_lit 419430399) (ec7940_1604_1_1500 p)

private theorem ec7940_1604_1_1510 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1271 p) ec7940_1604_1_327 ec7940_1604_1_663 → @Eq Real ec7940_1604_1_34 ec7940_1604_1_327 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1271 p) (Nat.add ec7940_1604_1_837 ec7940_1604_1_663) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1277 p ec7940_1604_1_34 ec7940_1604_1_327 ec7940_1604_1_837 ec7940_1604_1_663 (ec7940_1604_1_1498 p)

private theorem ec7940_1604_1_1511 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1255 p) (ec7940_1604_1_337 p) ec7940_1604_1_695 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1255 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_1604_1_684 p) (ec7940_1604_1_337 p)) (Nat.add ec7940_1604_1_779 ec7940_1604_1_695) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1264 p (ec7940_1604_1_684 p) (ec7940_1604_1_337 p) ec7940_1604_1_779 ec7940_1604_1_695 (ec7940_1604_1_1503 p)

private theorem ec7940_1604_1_1512 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1255 p) (ec7940_1604_1_639 p) ec7940_1604_1_1038 → @Eq Real (ec7940_1604_1_684 p) (ec7940_1604_1_639 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1255 p) (Nat.add ec7940_1604_1_780 ec7940_1604_1_1038) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1262 p (ec7940_1604_1_684 p) (ec7940_1604_1_639 p) ec7940_1604_1_780 ec7940_1604_1_1038 (ec7940_1604_1_1501 p)

private theorem ec7940_1604_1_1513 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1237935203508314842033813406720) ec7940_1604_1_624 (ec7940_1604_1_1268 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec7940_1604_1_381 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1604_1_624 ec7940_1604_1_436) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1272 p ec7940_1604_1_436 (ec7940_1604_1_381 p) (ec7940_1604_1_1208 p) (ec7940_1604_1_1496 p)

private theorem ec7940_1604_1_1514 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1237935203508314842033813406720) ec7940_1604_1_624 (ec7940_1604_1_1268 p) ec7940_1604_1_436 (ec7940_1604_1_1208 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1275 p ec7940_1604_1_436 (ec7940_1604_1_381 p) (ec7940_1604_1_1208 p) (ec7940_1604_1_1496 p)

private theorem ec7940_1604_1_1515 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1237935203508314842033813406720) ec7940_1604_1_624 (ec7940_1604_1_1268 p)) (ec7940_1604_1_381 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1604_1_624 ec7940_1604_1_436) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1274 p ec7940_1604_1_436 (ec7940_1604_1_381 p) (ec7940_1604_1_1208 p) (ec7940_1604_1_1496 p)

private theorem ec7940_1604_1_1516 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 30827606555498636631028556800) ec7940_1604_1_602 (ec7940_1604_1_1251 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec7940_1604_1_832 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1604_1_602 ec7940_1604_1_376) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1254 p ec7940_1604_1_376 (ec7940_1604_1_832 p) (ec7940_1604_1_1201 p) (ec7940_1604_1_1502 p)

private theorem ec7940_1604_1_1517 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30827606555498636631028556800) ec7940_1604_1_602 (ec7940_1604_1_1251 p) ec7940_1604_1_376 (ec7940_1604_1_1201 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1253 p ec7940_1604_1_376 (ec7940_1604_1_832 p) (ec7940_1604_1_1201 p) (ec7940_1604_1_1502 p)

private theorem ec7940_1604_1_1518 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 30827606555498636631028556800) ec7940_1604_1_602 (ec7940_1604_1_1251 p)) (ec7940_1604_1_832 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1604_1_602 ec7940_1604_1_376) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1257 p ec7940_1604_1_376 (ec7940_1604_1_832 p) (ec7940_1604_1_1201 p) (ec7940_1604_1_1502 p)

private theorem ec7940_1604_1_1519 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1255 p) ec7940_1604_1_1116 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1255 p) (Nat.add ec7940_1604_1_1027 ec7940_1604_1_1116) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1265 p ec7940_1604_1_1027 ec7940_1604_1_1116 Bool.false Bool.false (ec7940_1604_1_1509 p)

private theorem ec7940_1604_1_1520 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1121 p) (Nat.add ec7940_1604_1_919 ec7940_1604_1_1078) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1384 p (ec7940_1604_1_1442 p)

private theorem ec7940_1604_1_1521 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LT.lt Real Real.instLT (ec7940_1604_1_378 p) (ec7940_1604_1_330 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1255 p) (Nat.add ec7940_1604_1_850 ec7940_1604_1_857) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1446 p (ec7940_1604_1_1380 p)

private theorem ec7940_1604_1_1522 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1271 p) (ec7940_1604_1_333 p) ec7940_1604_1_849 → @Eq Real (ec7940_1604_1_381 p) (ec7940_1604_1_333 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1271 p) (Nat.add ec7940_1604_1_823 ec7940_1604_1_849) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1277 p (ec7940_1604_1_381 p) (ec7940_1604_1_333 p) ec7940_1604_1_823 ec7940_1604_1_849 (ec7940_1604_1_1513 p)

private theorem ec7940_1604_1_1523 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1255 p) (ec7940_1604_1_806 p) ec7940_1604_1_945 → @Eq Real (ec7940_1604_1_832 p) (ec7940_1604_1_806 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1255 p) (Nat.add ec7940_1604_1_769 ec7940_1604_1_945) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1262 p (ec7940_1604_1_832 p) (ec7940_1604_1_806 p) ec7940_1604_1_769 ec7940_1604_1_945 (ec7940_1604_1_1516 p)

private theorem ec7940_1604_1_1524 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 30827606555498636631028556800) ec7940_1604_1_602 (ec7940_1604_1_1251 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec7940_1604_1_818 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1604_1_602 ec7940_1604_1_331) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1254 p ec7940_1604_1_331 (ec7940_1604_1_818 p) (ec7940_1604_1_1190 p) (ec7940_1604_1_1517 p)

private theorem ec7940_1604_1_1525 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30827606555498636631028556800) ec7940_1604_1_602 (ec7940_1604_1_1251 p) ec7940_1604_1_331 (ec7940_1604_1_1190 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1253 p ec7940_1604_1_331 (ec7940_1604_1_818 p) (ec7940_1604_1_1190 p) (ec7940_1604_1_1517 p)

private theorem ec7940_1604_1_1526 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 30827606555498636631028556800) ec7940_1604_1_602 (ec7940_1604_1_1251 p)) (ec7940_1604_1_818 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1604_1_602 ec7940_1604_1_331) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1257 p ec7940_1604_1_331 (ec7940_1604_1_818 p) (ec7940_1604_1_1190 p) (ec7940_1604_1_1517 p)

private theorem ec7940_1604_1_1527 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1237935203508314842033813406720) ec7940_1604_1_624 (ec7940_1604_1_1268 p)) ec7940_1604_1_36 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1604_1_624 ec7940_1604_1_406) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1274 p ec7940_1604_1_406 ec7940_1604_1_36 (ec7940_1604_1_1206 p) (ec7940_1604_1_1514 p)

private theorem ec7940_1604_1_1528 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1237935203508314842033813406720) ec7940_1604_1_624 (ec7940_1604_1_1268 p) ec7940_1604_1_406 (ec7940_1604_1_1206 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1275 p ec7940_1604_1_406 ec7940_1604_1_36 (ec7940_1604_1_1206 p) (ec7940_1604_1_1514 p)

private theorem ec7940_1604_1_1529 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1237935203508314842033813406720) ec7940_1604_1_624 (ec7940_1604_1_1268 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec7940_1604_1_36) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1604_1_624 ec7940_1604_1_406) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1272 p ec7940_1604_1_406 ec7940_1604_1_36 (ec7940_1604_1_1206 p) (ec7940_1604_1_1514 p)

private theorem ec7940_1604_1_1530 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1121 p) ec7940_1604_1_1186 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1121 p) (Nat.add ec7940_1604_1_1145 ec7940_1604_1_1186) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1124 p ec7940_1604_1_1145 ec7940_1604_1_1186 Bool.true Bool.false (ec7940_1604_1_1520 p)

private theorem ec7940_1604_1_1531 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1148 p) (Nat.add ec7940_1604_1_793 ec7940_1604_1_907) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1379 p (ec7940_1604_1_1458 p)

private theorem ec7940_1604_1_1532 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1148 p) ec7940_1604_1_1109 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1148 p) (Nat.add ec7940_1604_1_1026 ec7940_1604_1_1109) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1159 p ec7940_1604_1_1026 ec7940_1604_1_1109 Bool.true Bool.false (ec7940_1604_1_1531 p)

private theorem ec7940_1604_1_1533 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1255 p) (ec7940_1604_1_832 p) ec7940_1604_1_766 → @Eq Real (ec7940_1604_1_818 p) (ec7940_1604_1_832 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1255 p) (Nat.add ec7940_1604_1_760 ec7940_1604_1_766) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1262 p (ec7940_1604_1_818 p) (ec7940_1604_1_832 p) ec7940_1604_1_760 ec7940_1604_1_766 (ec7940_1604_1_1524 p)

private theorem ec7940_1604_1_1534 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 30827606555498636631028556800) ec7940_1604_1_602 (ec7940_1604_1_1251 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec7940_1604_1_421 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1604_1_602 ec7940_1604_1_322) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1254 p ec7940_1604_1_322 (ec7940_1604_1_421 p) (ec7940_1604_1_1185 p) (ec7940_1604_1_1525 p)

private theorem ec7940_1604_1_1535 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 30827606555498636631028556800) ec7940_1604_1_602 (ec7940_1604_1_1251 p)) (ec7940_1604_1_421 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1604_1_602 ec7940_1604_1_322) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1257 p ec7940_1604_1_322 (ec7940_1604_1_421 p) (ec7940_1604_1_1185 p) (ec7940_1604_1_1525 p)

private theorem ec7940_1604_1_1536 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30827606555498636631028556800) ec7940_1604_1_602 (ec7940_1604_1_1251 p) ec7940_1604_1_322 (ec7940_1604_1_1185 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1253 p ec7940_1604_1_322 (ec7940_1604_1_421 p) (ec7940_1604_1_1185 p) (ec7940_1604_1_1525 p)

private theorem ec7940_1604_1_1537 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1271 p) ec7940_1604_1_84 ec7940_1604_1_848 → @Eq Real ec7940_1604_1_36 ec7940_1604_1_84 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1271 p) (Nat.add ec7940_1604_1_816 ec7940_1604_1_848) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1277 p ec7940_1604_1_36 ec7940_1604_1_84 ec7940_1604_1_816 ec7940_1604_1_848 (ec7940_1604_1_1529 p)

private theorem ec7940_1604_1_1538 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1237935203508314842033813406720) ec7940_1604_1_624 (ec7940_1604_1_1268 p) ec7940_1604_1_389 (ec7940_1604_1_1203 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1275 p ec7940_1604_1_389 (ec7940_1604_1_159 p) (ec7940_1604_1_1203 p) (ec7940_1604_1_1528 p)

private theorem ec7940_1604_1_1539 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1237935203508314842033813406720) ec7940_1604_1_624 (ec7940_1604_1_1268 p)) (ec7940_1604_1_159 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1604_1_624 ec7940_1604_1_389) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1274 p ec7940_1604_1_389 (ec7940_1604_1_159 p) (ec7940_1604_1_1203 p) (ec7940_1604_1_1528 p)

private theorem ec7940_1604_1_1540 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1237935203508314842033813406720) ec7940_1604_1_624 (ec7940_1604_1_1268 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec7940_1604_1_159 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1604_1_624 ec7940_1604_1_389) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1272 p ec7940_1604_1_389 (ec7940_1604_1_159 p) (ec7940_1604_1_1203 p) (ec7940_1604_1_1528 p)

private theorem ec7940_1604_1_1541 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1255 p) ec7940_1604_1_34 ec7940_1604_1_814 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1255 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_1604_1_421 p) ec7940_1604_1_34) (Nat.add ec7940_1604_1_747 ec7940_1604_1_814) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1264 p (ec7940_1604_1_421 p) ec7940_1604_1_34 ec7940_1604_1_747 ec7940_1604_1_814 (ec7940_1604_1_1535 p)

private theorem ec7940_1604_1_1542 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1271 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_1604_1_129 p) (ec7940_1604_1_562 p)) (Nat.add ec7940_1604_1_872 ec7940_1604_1_886) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1448 p (ec7940_1604_1_1413 p)

private theorem ec7940_1604_1_1543 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30827606555498636631028556800) ec7940_1604_1_602 (ec7940_1604_1_1251 p) ec7940_1604_1_305 (ec7940_1604_1_1168 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1253 p ec7940_1604_1_305 (ec7940_1604_1_795 p) (ec7940_1604_1_1168 p) (ec7940_1604_1_1536 p)

private theorem ec7940_1604_1_1544 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 30827606555498636631028556800) ec7940_1604_1_602 (ec7940_1604_1_1251 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec7940_1604_1_795 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1604_1_602 ec7940_1604_1_305) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1254 p ec7940_1604_1_305 (ec7940_1604_1_795 p) (ec7940_1604_1_1168 p) (ec7940_1604_1_1536 p)

private theorem ec7940_1604_1_1545 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 30827606555498636631028556800) ec7940_1604_1_602 (ec7940_1604_1_1251 p)) (ec7940_1604_1_795 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1604_1_602 ec7940_1604_1_305) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1257 p ec7940_1604_1_305 (ec7940_1604_1_795 p) (ec7940_1604_1_1168 p) (ec7940_1604_1_1536 p)

private theorem ec7940_1604_1_1546 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1271 p) (ec7940_1604_1_76 p) ec7940_1604_1_709 → @Eq Real (ec7940_1604_1_159 p) (ec7940_1604_1_76 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1271 p) (Nat.add ec7940_1604_1_798 ec7940_1604_1_709) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1277 p (ec7940_1604_1_159 p) (ec7940_1604_1_76 p) ec7940_1604_1_798 ec7940_1604_1_709 (ec7940_1604_1_1540 p)

private theorem ec7940_1604_1_1547 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1148 p) (Nat.add ec7940_1604_1_1023 ec7940_1604_1_1084) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1430 p (ec7940_1604_1_1436 p)

private theorem ec7940_1604_1_1548 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1237935203508314842033813406720) ec7940_1604_1_624 (ec7940_1604_1_1268 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec7940_1604_1_684 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1604_1_624 ec7940_1604_1_377) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1272 p ec7940_1604_1_377 (ec7940_1604_1_684 p) (ec7940_1604_1_1197 p) (ec7940_1604_1_1538 p)

private theorem ec7940_1604_1_1549 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1237935203508314842033813406720) ec7940_1604_1_624 (ec7940_1604_1_1268 p)) (ec7940_1604_1_684 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1604_1_624 ec7940_1604_1_377) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1274 p ec7940_1604_1_377 (ec7940_1604_1_684 p) (ec7940_1604_1_1197 p) (ec7940_1604_1_1538 p)

private theorem ec7940_1604_1_1550 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1237935203508314842033813406720) ec7940_1604_1_624 (ec7940_1604_1_1268 p) ec7940_1604_1_377 (ec7940_1604_1_1197 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1275 p ec7940_1604_1_377 (ec7940_1604_1_684 p) (ec7940_1604_1_1197 p) (ec7940_1604_1_1538 p)

private theorem ec7940_1604_1_1551 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (ec7940_1604_1_381 p) (ec7940_1604_1_333 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1255 p) (Nat.add ec7940_1604_1_825 ec7940_1604_1_838) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1451 p (ec7940_1604_1_1422 p)

private theorem ec7940_1604_1_1552 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1255 p) (Nat.add ec7940_1604_1_825 ec7940_1604_1_838) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1551 p (ec7940_1604_1_359 p)

private theorem ec7940_1604_1_1553 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1255 p) (ec7940_1604_1_818 p) ec7940_1604_1_758 → @Eq Real (ec7940_1604_1_795 p) (ec7940_1604_1_818 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1255 p) (Nat.add ec7940_1604_1_745 ec7940_1604_1_758) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1262 p (ec7940_1604_1_795 p) (ec7940_1604_1_818 p) ec7940_1604_1_745 ec7940_1604_1_758 (ec7940_1604_1_1544 p)

private theorem ec7940_1604_1_1554 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 30827606555498636631028556800) ec7940_1604_1_602 (ec7940_1604_1_1251 p)) (ec7940_1604_1_136 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1604_1_602 ec7940_1604_1_289) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1257 p ec7940_1604_1_289 (ec7940_1604_1_136 p) (ec7940_1604_1_1152 p) (ec7940_1604_1_1543 p)

private theorem ec7940_1604_1_1555 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 30827606555498636631028556800) ec7940_1604_1_602 (ec7940_1604_1_1251 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec7940_1604_1_136 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1604_1_602 ec7940_1604_1_289) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1254 p ec7940_1604_1_289 (ec7940_1604_1_136 p) (ec7940_1604_1_1152 p) (ec7940_1604_1_1543 p)

private theorem ec7940_1604_1_1556 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30827606555498636631028556800) ec7940_1604_1_602 (ec7940_1604_1_1251 p) ec7940_1604_1_289 (ec7940_1604_1_1152 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1253 p ec7940_1604_1_289 (ec7940_1604_1_136 p) (ec7940_1604_1_1152 p) (ec7940_1604_1_1543 p)

private theorem ec7940_1604_1_1557 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LT.lt Real Real.instLT (ec7940_1604_1_380 p) (ec7940_1604_1_844 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1271 p) (Nat.add ec7940_1604_1_854 ec7940_1604_1_897) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1475 p (ec7940_1604_1_1390 p)

private theorem ec7940_1604_1_1558 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1271 p) (ec7940_1604_1_337 p) ec7940_1604_1_697 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1271 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_1604_1_684 p) (ec7940_1604_1_337 p)) (Nat.add ec7940_1604_1_785 ec7940_1604_1_697) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1278 p (ec7940_1604_1_684 p) (ec7940_1604_1_337 p) ec7940_1604_1_785 ec7940_1604_1_697 (ec7940_1604_1_1549 p)

private theorem ec7940_1604_1_1559 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1271 p) (ec7940_1604_1_639 p) ec7940_1604_1_1047 → @Eq Real (ec7940_1604_1_684 p) (ec7940_1604_1_639 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1271 p) (Nat.add ec7940_1604_1_790 ec7940_1604_1_1047) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1277 p (ec7940_1604_1_684 p) (ec7940_1604_1_639 p) ec7940_1604_1_790 ec7940_1604_1_1047 (ec7940_1604_1_1548 p)

private theorem ec7940_1604_1_1560 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1237935203508314842033813406720) ec7940_1604_1_624 (ec7940_1604_1_1268 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec7940_1604_1_832 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1604_1_624 ec7940_1604_1_336) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1272 p ec7940_1604_1_336 (ec7940_1604_1_832 p) (ec7940_1604_1_1184 p) (ec7940_1604_1_1550 p)

private theorem ec7940_1604_1_1561 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1237935203508314842033813406720) ec7940_1604_1_624 (ec7940_1604_1_1268 p) ec7940_1604_1_336 (ec7940_1604_1_1184 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1275 p ec7940_1604_1_336 (ec7940_1604_1_832 p) (ec7940_1604_1_1184 p) (ec7940_1604_1_1550 p)

private theorem ec7940_1604_1_1562 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1237935203508314842033813406720) ec7940_1604_1_624 (ec7940_1604_1_1268 p)) (ec7940_1604_1_832 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1604_1_624 ec7940_1604_1_336) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1274 p ec7940_1604_1_336 (ec7940_1604_1_832 p) (ec7940_1604_1_1184 p) (ec7940_1604_1_1550 p)

private theorem ec7940_1604_1_1563 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1255 p) (Nat.mul (Nat.succ (nat_lit 419430399)) ec7940_1604_1_1011) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1266 p ec7940_1604_1_1011 Bool.false (nat_lit 419430399) (ec7940_1604_1_1552 p)

private theorem ec7940_1604_1_1564 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1255 p) ec7940_1604_1_36 ec7940_1604_1_797 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1255 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_1604_1_136 p) ec7940_1604_1_36) (Nat.add ec7940_1604_1_728 ec7940_1604_1_797) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1264 p (ec7940_1604_1_136 p) ec7940_1604_1_36 ec7940_1604_1_728 ec7940_1604_1_797 (ec7940_1604_1_1554 p)

private theorem ec7940_1604_1_1565 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1255 p) (ec7940_1604_1_159 p) ec7940_1604_1_789 → @LE.le Real Real.instLE (ec7940_1604_1_136 p) (ec7940_1604_1_159 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1255 p) (Nat.add ec7940_1604_1_731 ec7940_1604_1_789) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1259 p (ec7940_1604_1_136 p) (ec7940_1604_1_159 p) ec7940_1604_1_731 ec7940_1604_1_789 (ec7940_1604_1_1555 p)

private theorem ec7940_1604_1_1566 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30827606555498636631028556800) ec7940_1604_1_602 (ec7940_1604_1_1251 p) ec7940_1604_1_278 (ec7940_1604_1_1131 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1253 p ec7940_1604_1_278 (ec7940_1604_1_558 p) (ec7940_1604_1_1131 p) (ec7940_1604_1_1556 p)

private theorem ec7940_1604_1_1567 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 30827606555498636631028556800) ec7940_1604_1_602 (ec7940_1604_1_1251 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec7940_1604_1_558 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1604_1_602 ec7940_1604_1_278) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1254 p ec7940_1604_1_278 (ec7940_1604_1_558 p) (ec7940_1604_1_1131 p) (ec7940_1604_1_1556 p)

private theorem ec7940_1604_1_1568 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 30827606555498636631028556800) ec7940_1604_1_602 (ec7940_1604_1_1251 p)) (ec7940_1604_1_558 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1604_1_602 ec7940_1604_1_278) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1257 p ec7940_1604_1_278 (ec7940_1604_1_558 p) (ec7940_1604_1_1131 p) (ec7940_1604_1_1556 p)

private theorem ec7940_1604_1_1569 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LE.le Real Real.instLE (ec7940_1604_1_571 p) (ec7940_1604_1_381 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1271 p) (Nat.add ec7940_1604_1_905 ec7940_1604_1_827) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1332 p (ec7940_1604_1_1515 p)

private theorem ec7940_1604_1_1570 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1271 p) (ec7940_1604_1_806 p) ec7940_1604_1_948 → @Eq Real (ec7940_1604_1_832 p) (ec7940_1604_1_806 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1271 p) (Nat.add ec7940_1604_1_778 ec7940_1604_1_948) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1277 p (ec7940_1604_1_832 p) (ec7940_1604_1_806 p) ec7940_1604_1_778 ec7940_1604_1_948 (ec7940_1604_1_1560 p)

private theorem ec7940_1604_1_1571 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1237935203508314842033813406720) ec7940_1604_1_624 (ec7940_1604_1_1268 p)) (ec7940_1604_1_818 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1604_1_624 ec7940_1604_1_324) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1274 p ec7940_1604_1_324 (ec7940_1604_1_818 p) (ec7940_1604_1_1165 p) (ec7940_1604_1_1561 p)

private theorem ec7940_1604_1_1572 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1237935203508314842033813406720) ec7940_1604_1_624 (ec7940_1604_1_1268 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec7940_1604_1_818 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1604_1_624 ec7940_1604_1_324) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1272 p ec7940_1604_1_324 (ec7940_1604_1_818 p) (ec7940_1604_1_1165 p) (ec7940_1604_1_1561 p)

private theorem ec7940_1604_1_1573 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1237935203508314842033813406720) ec7940_1604_1_624 (ec7940_1604_1_1268 p) ec7940_1604_1_324 (ec7940_1604_1_1165 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1275 p ec7940_1604_1_324 (ec7940_1604_1_818 p) (ec7940_1604_1_1165 p) (ec7940_1604_1_1561 p)

private theorem ec7940_1604_1_1574 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1148 p) (Nat.add ec7940_1604_1_929 ec7940_1604_1_1055) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1416 p (ec7940_1604_1_1476 p)

private theorem ec7940_1604_1_1575 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 30827606555498636631028556800) ec7940_1604_1_602 (ec7940_1604_1_1251 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec7940_1604_1_76 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1604_1_602 ec7940_1604_1_259) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1254 p ec7940_1604_1_259 (ec7940_1604_1_76 p) (ec7940_1604_1_1114 p) (ec7940_1604_1_1566 p)

private theorem ec7940_1604_1_1576 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30827606555498636631028556800) ec7940_1604_1_602 (ec7940_1604_1_1251 p) ec7940_1604_1_259 (ec7940_1604_1_1114 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1253 p ec7940_1604_1_259 (ec7940_1604_1_76 p) (ec7940_1604_1_1114 p) (ec7940_1604_1_1566 p)

private theorem ec7940_1604_1_1577 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 30827606555498636631028556800) ec7940_1604_1_602 (ec7940_1604_1_1251 p)) (ec7940_1604_1_76 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1604_1_602 ec7940_1604_1_259) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1257 p ec7940_1604_1_259 (ec7940_1604_1_76 p) (ec7940_1604_1_1114 p) (ec7940_1604_1_1566 p)

private theorem ec7940_1604_1_1578 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1255 p) (ec7940_1604_1_472 p) ec7940_1604_1_982 → @Eq Real (ec7940_1604_1_558 p) (ec7940_1604_1_472 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1255 p) (Nat.add ec7940_1604_1_721 ec7940_1604_1_982) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1262 p (ec7940_1604_1_558 p) (ec7940_1604_1_472 p) ec7940_1604_1_721 ec7940_1604_1_982 (ec7940_1604_1_1567 p)

private theorem ec7940_1604_1_1579 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1148 p) ec7940_1604_1_1172 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1148 p) (Nat.add ec7940_1604_1_1141 ec7940_1604_1_1172) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1159 p ec7940_1604_1_1141 ec7940_1604_1_1172 Bool.false Bool.false (ec7940_1604_1_1574 p)

private theorem ec7940_1604_1_1580 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1255 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_1604_1_562 p) (ec7940_1604_1_421 p))) (Nat.add ec7940_1604_1_876 ec7940_1604_1_748) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec7940_1604_1_1255 p) (ec7940_1604_1_562 p) (ec7940_1604_1_421 p) ec7940_1604_1_876 ec7940_1604_1_748 (ec7940_1604_1_1254 p ec7940_1604_1_572 (ec7940_1604_1_562 p) (ec7940_1604_1_1242 p) (ec7940_1604_1_1317 p)) (ec7940_1604_1_1534 p)

private theorem ec7940_1604_1_1581 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1255 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec7940_1604_1_76 p))) (Nat.mul (nat_lit 256) ec7940_1604_1_711) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1261 p (ec7940_1604_1_76 p) ec7940_1604_1_711 (nat_lit 256) (ec7940_1604_1_1575 p)

private theorem ec7940_1604_1_1582 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1271 p) (ec7940_1604_1_832 p) ec7940_1604_1_775 → @Eq Real (ec7940_1604_1_818 p) (ec7940_1604_1_832 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1271 p) (Nat.add ec7940_1604_1_765 ec7940_1604_1_775) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1277 p (ec7940_1604_1_818 p) (ec7940_1604_1_832 p) ec7940_1604_1_765 ec7940_1604_1_775 (ec7940_1604_1_1572 p)

private theorem ec7940_1604_1_1583 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1255 p) ec7940_1604_1_124 ec7940_1604_1_634 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1255 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_1604_1_76 p) ec7940_1604_1_124) (Nat.add ec7940_1604_1_706 ec7940_1604_1_634) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1264 p (ec7940_1604_1_76 p) ec7940_1604_1_124 ec7940_1604_1_706 ec7940_1604_1_634 (ec7940_1604_1_1577 p)

private theorem ec7940_1604_1_1584 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1237935203508314842033813406720) ec7940_1604_1_624 (ec7940_1604_1_1268 p) ec7940_1604_1_315 (ec7940_1604_1_1139 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1275 p ec7940_1604_1_315 (ec7940_1604_1_421 p) (ec7940_1604_1_1139 p) (ec7940_1604_1_1573 p)

private theorem ec7940_1604_1_1585 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1237935203508314842033813406720) ec7940_1604_1_624 (ec7940_1604_1_1268 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec7940_1604_1_421 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1604_1_624 ec7940_1604_1_315) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1272 p ec7940_1604_1_315 (ec7940_1604_1_421 p) (ec7940_1604_1_1139 p) (ec7940_1604_1_1573 p)

private theorem ec7940_1604_1_1586 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1237935203508314842033813406720) ec7940_1604_1_624 (ec7940_1604_1_1268 p)) (ec7940_1604_1_421 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1604_1_624 ec7940_1604_1_315) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1274 p ec7940_1604_1_315 (ec7940_1604_1_421 p) (ec7940_1604_1_1139 p) (ec7940_1604_1_1573 p)

private theorem ec7940_1604_1_1587 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30827606555498636631028556800) ec7940_1604_1_602 (ec7940_1604_1_1251 p) ec7940_1604_1_192 (ec7940_1604_1_1072 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1253 p ec7940_1604_1_192 (ec7940_1604_1_533 p) (ec7940_1604_1_1072 p) (ec7940_1604_1_1576 p)

private theorem ec7940_1604_1_1588 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 30827606555498636631028556800) ec7940_1604_1_602 (ec7940_1604_1_1251 p)) (ec7940_1604_1_533 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1604_1_602 ec7940_1604_1_192) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1257 p ec7940_1604_1_192 (ec7940_1604_1_533 p) (ec7940_1604_1_1072 p) (ec7940_1604_1_1576 p)

private theorem ec7940_1604_1_1589 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 30827606555498636631028556800) ec7940_1604_1_602 (ec7940_1604_1_1251 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec7940_1604_1_533 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1604_1_602 ec7940_1604_1_192) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1254 p ec7940_1604_1_192 (ec7940_1604_1_533 p) (ec7940_1604_1_1072 p) (ec7940_1604_1_1576 p)

private theorem ec7940_1604_1_1590 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1121 p) (Nat.add ec7940_1604_1_1096 ec7940_1604_1_1100) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1490 p (ec7940_1604_1_1424 p)

private theorem ec7940_1604_1_1591 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1255 p) (ec7940_1604_1_795 p) ec7940_1604_1_738 → @Eq Real (ec7940_1604_1_795 p) (ec7940_1604_1_771 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1255 p) (Nat.add ec7940_1604_1_997 ec7940_1604_1_738) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1260 p (ec7940_1604_1_771 p) (ec7940_1604_1_795 p) ec7940_1604_1_997 ec7940_1604_1_738 (ec7940_1604_1_1580 p)

private theorem ec7940_1604_1_1592 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1255 p) (ec7940_1604_1_558 p) ec7940_1604_1_716 → @Eq Real (ec7940_1604_1_533 p) (ec7940_1604_1_558 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1255 p) (Nat.add ec7940_1604_1_702 ec7940_1604_1_716) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1262 p (ec7940_1604_1_533 p) (ec7940_1604_1_558 p) ec7940_1604_1_702 ec7940_1604_1_716 (ec7940_1604_1_1589 p)

private theorem ec7940_1604_1_1593 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 30827606555498636631028556800) ec7940_1604_1_602 (ec7940_1604_1_1251 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec7940_1604_1_337 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1604_1_602 ec7940_1604_1_176) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1254 p ec7940_1604_1_176 (ec7940_1604_1_337 p) (ec7940_1604_1_1041 p) (ec7940_1604_1_1587 p)

private theorem ec7940_1604_1_1594 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30827606555498636631028556800) ec7940_1604_1_602 (ec7940_1604_1_1251 p) ec7940_1604_1_176 (ec7940_1604_1_1041 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1253 p ec7940_1604_1_176 (ec7940_1604_1_337 p) (ec7940_1604_1_1041 p) (ec7940_1604_1_1587 p)

private theorem ec7940_1604_1_1595 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 30827606555498636631028556800) ec7940_1604_1_602 (ec7940_1604_1_1251 p)) (ec7940_1604_1_337 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1604_1_602 ec7940_1604_1_176) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1257 p ec7940_1604_1_176 (ec7940_1604_1_337 p) (ec7940_1604_1_1041 p) (ec7940_1604_1_1587 p)

private theorem ec7940_1604_1_1596 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1271 p) ec7940_1604_1_34 ec7940_1604_1_839 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1271 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_1604_1_421 p) ec7940_1604_1_34) (Nat.add ec7940_1604_1_761 ec7940_1604_1_839) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1278 p (ec7940_1604_1_421 p) ec7940_1604_1_34 ec7940_1604_1_761 ec7940_1604_1_839 (ec7940_1604_1_1586 p)

private theorem ec7940_1604_1_1597 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1237935203508314842033813406720) ec7940_1604_1_624 (ec7940_1604_1_1268 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec7940_1604_1_795 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1604_1_624 ec7940_1604_1_298) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1272 p ec7940_1604_1_298 (ec7940_1604_1_795 p) (ec7940_1604_1_1075 p) (ec7940_1604_1_1584 p)

private theorem ec7940_1604_1_1598 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1237935203508314842033813406720) ec7940_1604_1_624 (ec7940_1604_1_1268 p) ec7940_1604_1_298 (ec7940_1604_1_1075 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1275 p ec7940_1604_1_298 (ec7940_1604_1_795 p) (ec7940_1604_1_1075 p) (ec7940_1604_1_1584 p)

private theorem ec7940_1604_1_1599 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1237935203508314842033813406720) ec7940_1604_1_624 (ec7940_1604_1_1268 p)) (ec7940_1604_1_795 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1604_1_624 ec7940_1604_1_298) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1274 p ec7940_1604_1_298 (ec7940_1604_1_795 p) (ec7940_1604_1_1075 p) (ec7940_1604_1_1584 p)

private theorem ec7940_1604_1_1600 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (ec7940_1604_1_380 p) (ec7940_1604_1_330 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1271 p) (Nat.add ec7940_1604_1_864 ec7940_1604_1_856) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1465 p (ec7940_1604_1_1470 p)

private theorem ec7940_1604_1_1601 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1271 p) (Nat.add ec7940_1604_1_864 ec7940_1604_1_856) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1600 p (ec7940_1604_1_357 p)

private theorem ec7940_1604_1_1602 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30827606555498636631028556800) ec7940_1604_1_602 (ec7940_1604_1_1251 p) ec7940_1604_1_96 (ec7940_1604_1_987 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1253 p ec7940_1604_1_96 ec7940_1604_1_327 (ec7940_1604_1_987 p) (ec7940_1604_1_1594 p)

private theorem ec7940_1604_1_1603 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 30827606555498636631028556800) ec7940_1604_1_602 (ec7940_1604_1_1251 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec7940_1604_1_327) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1604_1_602 ec7940_1604_1_96) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1254 p ec7940_1604_1_96 ec7940_1604_1_327 (ec7940_1604_1_987 p) (ec7940_1604_1_1594 p)

private theorem ec7940_1604_1_1604 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 30827606555498636631028556800) ec7940_1604_1_602 (ec7940_1604_1_1251 p)) ec7940_1604_1_327 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1604_1_602 ec7940_1604_1_96) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1257 p ec7940_1604_1_96 ec7940_1604_1_327 (ec7940_1604_1_987 p) (ec7940_1604_1_1594 p)

private theorem ec7940_1604_1_1605 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1255 p) (ec7940_1604_1_261 p) ec7940_1604_1_969 → @Eq Real (ec7940_1604_1_337 p) (ec7940_1604_1_261 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1255 p) (Nat.add ec7940_1604_1_693 ec7940_1604_1_969) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1262 p (ec7940_1604_1_337 p) (ec7940_1604_1_261 p) ec7940_1604_1_693 ec7940_1604_1_969 (ec7940_1604_1_1593 p)

private theorem ec7940_1604_1_1606 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1237935203508314842033813406720) ec7940_1604_1_624 (ec7940_1604_1_1268 p) ec7940_1604_1_273 (ec7940_1604_1_1052 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1275 p ec7940_1604_1_273 (ec7940_1604_1_136 p) (ec7940_1604_1_1052 p) (ec7940_1604_1_1598 p)

private theorem ec7940_1604_1_1607 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1237935203508314842033813406720) ec7940_1604_1_624 (ec7940_1604_1_1268 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec7940_1604_1_136 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1604_1_624 ec7940_1604_1_273) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1272 p ec7940_1604_1_273 (ec7940_1604_1_136 p) (ec7940_1604_1_1052 p) (ec7940_1604_1_1598 p)

private theorem ec7940_1604_1_1608 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1237935203508314842033813406720) ec7940_1604_1_624 (ec7940_1604_1_1268 p)) (ec7940_1604_1_136 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1604_1_624 ec7940_1604_1_273) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1274 p ec7940_1604_1_273 (ec7940_1604_1_136 p) (ec7940_1604_1_1052 p) (ec7940_1604_1_1598 p)

private theorem ec7940_1604_1_1609 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1271 p) (ec7940_1604_1_818 p) ec7940_1604_1_767 → @Eq Real (ec7940_1604_1_795 p) (ec7940_1604_1_818 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1271 p) (Nat.add ec7940_1604_1_753 ec7940_1604_1_767) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1277 p (ec7940_1604_1_795 p) (ec7940_1604_1_818 p) ec7940_1604_1_753 ec7940_1604_1_767 (ec7940_1604_1_1597 p)

private theorem ec7940_1604_1_1610 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1271 p) (Nat.mul (Nat.succ (nat_lit 16777215999)) ec7940_1604_1_1028) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1280 p ec7940_1604_1_1028 Bool.false (nat_lit 16777215999) (ec7940_1604_1_1601 p)

private theorem ec7940_1604_1_1611 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1255 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec7940_1604_1_327)) (Nat.mul (nat_lit 100) ec7940_1604_1_671) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1261 p ec7940_1604_1_327 ec7940_1604_1_671 (nat_lit 100) (ec7940_1604_1_1603 p)

private theorem ec7940_1604_1_1612 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30827606555498636631028556800) ec7940_1604_1_602 (ec7940_1604_1_1251 p) ec7940_1604_1_59 (ec7940_1604_1_914 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1253 p ec7940_1604_1_59 (ec7940_1604_1_571 p) (ec7940_1604_1_914 p) (ec7940_1604_1_1602 p)

private theorem ec7940_1604_1_1613 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 30827606555498636631028556800) ec7940_1604_1_602 (ec7940_1604_1_1251 p)) (ec7940_1604_1_571 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1604_1_602 ec7940_1604_1_59) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1257 p ec7940_1604_1_59 (ec7940_1604_1_571 p) (ec7940_1604_1_914 p) (ec7940_1604_1_1602 p)

private theorem ec7940_1604_1_1614 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 30827606555498636631028556800) ec7940_1604_1_602 (ec7940_1604_1_1251 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec7940_1604_1_571 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1604_1_602 ec7940_1604_1_59) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1254 p ec7940_1604_1_59 (ec7940_1604_1_571 p) (ec7940_1604_1_914 p) (ec7940_1604_1_1602 p)

private theorem ec7940_1604_1_1615 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (ec7940_1604_1_684 p) (ec7940_1604_1_639 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1255 p) (Nat.add ec7940_1604_1_780 ec7940_1604_1_1038) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1512 p (ec7940_1604_1_1427 p)

private theorem ec7940_1604_1_1616 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1271 p) ec7940_1604_1_36 ec7940_1604_1_810 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1271 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_1604_1_136 p) ec7940_1604_1_36) (Nat.add ec7940_1604_1_736 ec7940_1604_1_810) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1278 p (ec7940_1604_1_136 p) ec7940_1604_1_36 ec7940_1604_1_736 ec7940_1604_1_810 (ec7940_1604_1_1608 p)

private theorem ec7940_1604_1_1617 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1271 p) (ec7940_1604_1_159 p) ec7940_1604_1_800 → @LE.le Real Real.instLE (ec7940_1604_1_136 p) (ec7940_1604_1_159 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1271 p) (Nat.add ec7940_1604_1_740 ec7940_1604_1_800) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1283 p (ec7940_1604_1_136 p) (ec7940_1604_1_159 p) ec7940_1604_1_740 ec7940_1604_1_800 (ec7940_1604_1_1607 p)

private theorem ec7940_1604_1_1618 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1237935203508314842033813406720) ec7940_1604_1_624 (ec7940_1604_1_1268 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec7940_1604_1_449 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1604_1_624 ec7940_1604_1_262) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1272 p ec7940_1604_1_262 (ec7940_1604_1_449 p) (ec7940_1604_1_984 p) (ec7940_1604_1_1606 p)

private theorem ec7940_1604_1_1619 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1237935203508314842033813406720) ec7940_1604_1_624 (ec7940_1604_1_1268 p) ec7940_1604_1_262 (ec7940_1604_1_984 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1275 p ec7940_1604_1_262 (ec7940_1604_1_449 p) (ec7940_1604_1_984 p) (ec7940_1604_1_1606 p)

private theorem ec7940_1604_1_1620 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1237935203508314842033813406720) ec7940_1604_1_624 (ec7940_1604_1_1268 p)) (ec7940_1604_1_449 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1604_1_624 ec7940_1604_1_262) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1274 p ec7940_1604_1_262 (ec7940_1604_1_449 p) (ec7940_1604_1_984 p) (ec7940_1604_1_1606 p)

private theorem ec7940_1604_1_1621 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real ec7940_1604_1_36 ec7940_1604_1_84 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1255 p) (Nat.add ec7940_1604_1_802 ec7940_1604_1_828) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1477 p (ec7940_1604_1_1466 p)

private theorem ec7940_1604_1_1622 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1255 p) (Nat.add ec7940_1604_1_802 ec7940_1604_1_828) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1621 p ec7940_1604_1_135

private theorem ec7940_1604_1_1623 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1255 p) ec7940_1604_1_131 ec7940_1604_1_627 → @LT.lt Real Real.instLT ec7940_1604_1_338 ec7940_1604_1_131 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1255 p) (Nat.add ec7940_1604_1_692 ec7940_1604_1_627) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1258 p ec7940_1604_1_338 ec7940_1604_1_131 ec7940_1604_1_692 ec7940_1604_1_627 (ec7940_1604_1_1611 p)

private theorem ec7940_1604_1_1624 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 30827606555498636631028556800) ec7940_1604_1_602 (ec7940_1604_1_1251 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec7940_1604_1_861 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1604_1_602 ec7940_1604_1_29) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1254 p ec7940_1604_1_29 (ec7940_1604_1_861 p) ec7940_1604_1_225 (ec7940_1604_1_1612 p)

private theorem ec7940_1604_1_1625 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30827606555498636631028556800) ec7940_1604_1_602 (ec7940_1604_1_1251 p) ec7940_1604_1_29 ec7940_1604_1_225 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1253 p ec7940_1604_1_29 (ec7940_1604_1_861 p) ec7940_1604_1_225 (ec7940_1604_1_1612 p)

private theorem ec7940_1604_1_1626 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 30827606555498636631028556800) ec7940_1604_1_602 (ec7940_1604_1_1251 p)) (ec7940_1604_1_861 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1604_1_602 ec7940_1604_1_29) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1257 p ec7940_1604_1_29 (ec7940_1604_1_861 p) ec7940_1604_1_225 (ec7940_1604_1_1612 p)

private theorem ec7940_1604_1_1627 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1255 p) (ec7940_1604_1_533 p) ec7940_1604_1_704 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1255 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_1604_1_571 p) (ec7940_1604_1_533 p)) (Nat.add ec7940_1604_1_642 ec7940_1604_1_704) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1264 p (ec7940_1604_1_571 p) (ec7940_1604_1_533 p) ec7940_1604_1_642 ec7940_1604_1_704 (ec7940_1604_1_1613 p)

private theorem ec7940_1604_1_1628 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1255 p) (ec7940_1604_1_381 p) ec7940_1604_1_826 → @LE.le Real Real.instLE (ec7940_1604_1_571 p) (ec7940_1604_1_381 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1255 p) (Nat.add ec7940_1604_1_644 ec7940_1604_1_826) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1259 p (ec7940_1604_1_571 p) (ec7940_1604_1_381 p) ec7940_1604_1_644 ec7940_1604_1_826 (ec7940_1604_1_1614 p)

private theorem ec7940_1604_1_1629 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1271 p) ec7940_1604_1_1166 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1271 p) (Nat.add ec7940_1604_1_1037 ec7940_1604_1_1166) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1284 p ec7940_1604_1_1037 ec7940_1604_1_1166 Bool.false Bool.false (ec7940_1604_1_1610 p)

private theorem ec7940_1604_1_1630 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1271 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec7940_1604_1_449 p))) (Nat.mul (nat_lit 256) ec7940_1604_1_730) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1276 p (ec7940_1604_1_449 p) ec7940_1604_1_730 (nat_lit 256) (ec7940_1604_1_1618 p)

private theorem ec7940_1604_1_1631 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1237935203508314842033813406720) ec7940_1604_1_624 (ec7940_1604_1_1268 p) ec7940_1604_1_218 (ec7940_1604_1_899 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1275 p ec7940_1604_1_218 (ec7940_1604_1_558 p) (ec7940_1604_1_899 p) (ec7940_1604_1_1619 p)

private theorem ec7940_1604_1_1632 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1237935203508314842033813406720) ec7940_1604_1_624 (ec7940_1604_1_1268 p)) (ec7940_1604_1_558 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1604_1_624 ec7940_1604_1_218) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1274 p ec7940_1604_1_218 (ec7940_1604_1_558 p) (ec7940_1604_1_899 p) (ec7940_1604_1_1619 p)

private theorem ec7940_1604_1_1633 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1237935203508314842033813406720) ec7940_1604_1_624 (ec7940_1604_1_1268 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec7940_1604_1_558 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1604_1_624 ec7940_1604_1_218) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1272 p ec7940_1604_1_218 (ec7940_1604_1_558 p) (ec7940_1604_1_899 p) (ec7940_1604_1_1619 p)

private theorem ec7940_1604_1_1634 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1255 p) (Nat.mul (Nat.succ (nat_lit 419430399)) ec7940_1604_1_998) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1266 p ec7940_1604_1_998 Bool.false (nat_lit 419430399) (ec7940_1604_1_1622 p)

private theorem ec7940_1604_1_1635 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LT.lt Real Real.instLT (ec7940_1604_1_378 p) (ec7940_1604_1_330 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1271 p) (Nat.add ec7940_1604_1_859 ec7940_1604_1_863) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1506 p (ec7940_1604_1_1452 p)

private theorem ec7940_1604_1_1636 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 30827606555498636631028556800) ec7940_1604_1_602 (ec7940_1604_1_1251 p)) ec7940_1604_1_69 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1604_1_602 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1257 p (nat_lit 1) ec7940_1604_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 30827606555498636631028556800)) (ec7940_1604_1_1625 p)

private theorem ec7940_1604_1_1637 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 30827606555498636631028556800) ec7940_1604_1_602 (ec7940_1604_1_1251 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec7940_1604_1_69) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1604_1_602 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1254 p (nat_lit 1) ec7940_1604_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 30827606555498636631028556800)) (ec7940_1604_1_1625 p)

private theorem ec7940_1604_1_1638 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1255 p) (ec7940_1604_1_840 p) ec7940_1604_1_926 → @Eq Real (ec7940_1604_1_861 p) (ec7940_1604_1_840 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1255 p) (Nat.add ec7940_1604_1_628 ec7940_1604_1_926) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1262 p (ec7940_1604_1_861 p) (ec7940_1604_1_840 p) ec7940_1604_1_628 ec7940_1604_1_926 (ec7940_1604_1_1624 p)

private theorem ec7940_1604_1_1639 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1237935203508314842033813406720) ec7940_1604_1_624 (ec7940_1604_1_1268 p) ec7940_1604_1_156 (ec7940_1604_1_809 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1275 p ec7940_1604_1_156 (ec7940_1604_1_76 p) (ec7940_1604_1_809 p) (ec7940_1604_1_1631 p)

private theorem ec7940_1604_1_1640 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1237935203508314842033813406720) ec7940_1604_1_624 (ec7940_1604_1_1268 p)) (ec7940_1604_1_76 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1604_1_624 ec7940_1604_1_156) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1274 p ec7940_1604_1_156 (ec7940_1604_1_76 p) (ec7940_1604_1_809 p) (ec7940_1604_1_1631 p)

private theorem ec7940_1604_1_1641 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1237935203508314842033813406720) ec7940_1604_1_624 (ec7940_1604_1_1268 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec7940_1604_1_76 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1604_1_624 ec7940_1604_1_156) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1272 p ec7940_1604_1_156 (ec7940_1604_1_76 p) (ec7940_1604_1_809 p) (ec7940_1604_1_1631 p)

private theorem ec7940_1604_1_1642 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1271 p) (ec7940_1604_1_333 p) ec7940_1604_1_849 → @LT.lt Real Real.instLT (ec7940_1604_1_469 p) (ec7940_1604_1_333 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1271 p) (Nat.add ec7940_1604_1_743 ec7940_1604_1_849) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1281 p (ec7940_1604_1_469 p) (ec7940_1604_1_333 p) ec7940_1604_1_743 ec7940_1604_1_849 (ec7940_1604_1_1630 p)

private theorem ec7940_1604_1_1643 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1271 p) (ec7940_1604_1_472 p) ec7940_1604_1_989 → @Eq Real (ec7940_1604_1_558 p) (ec7940_1604_1_472 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1271 p) (Nat.add ec7940_1604_1_718 ec7940_1604_1_989) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1277 p (ec7940_1604_1_558 p) (ec7940_1604_1_472 p) ec7940_1604_1_718 ec7940_1604_1_989 (ec7940_1604_1_1633 p)

private theorem ec7940_1604_1_1644 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1255 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec7940_1604_1_69)) (Nat.mul (nat_lit 18446744073709551616) ec7940_1604_1_618) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1261 p ec7940_1604_1_69 ec7940_1604_1_618 (nat_lit 18446744073709551616) (ec7940_1604_1_1637 p)

private theorem ec7940_1604_1_1645 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1255 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec7940_1604_1_69) (Nat.mul (nat_lit 1048576) ec7940_1604_1_615) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1267 p (nat_lit 1048576) (ec7940_1604_1_1636 p)

private theorem ec7940_1604_1_1646 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1255 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec7940_1604_1_69) (Nat.mul (nat_lit 70) ec7940_1604_1_615) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1267 p (nat_lit 70) (ec7940_1604_1_1636 p)

private theorem ec7940_1604_1_1647 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1237935203508314842033813406720) ec7940_1604_1_624 (ec7940_1604_1_1268 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec7940_1604_1_81 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1604_1_624 ec7940_1604_1_106) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1272 p ec7940_1604_1_106 (ec7940_1604_1_81 p) (ec7940_1604_1_732 p) (ec7940_1604_1_1639 p)

private theorem ec7940_1604_1_1648 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1237935203508314842033813406720) ec7940_1604_1_624 (ec7940_1604_1_1268 p)) (ec7940_1604_1_81 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1604_1_624 ec7940_1604_1_106) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1274 p ec7940_1604_1_106 (ec7940_1604_1_81 p) (ec7940_1604_1_732 p) (ec7940_1604_1_1639 p)

private theorem ec7940_1604_1_1649 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1237935203508314842033813406720) ec7940_1604_1_624 (ec7940_1604_1_1268 p) ec7940_1604_1_106 (ec7940_1604_1_732 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1275 p ec7940_1604_1_106 (ec7940_1604_1_81 p) (ec7940_1604_1_732 p) (ec7940_1604_1_1639 p)

private theorem ec7940_1604_1_1650 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1271 p) ec7940_1604_1_124 ec7940_1604_1_679 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1271 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_1604_1_76 p) ec7940_1604_1_124) (Nat.add ec7940_1604_1_709 ec7940_1604_1_679) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1278 p (ec7940_1604_1_76 p) ec7940_1604_1_124 ec7940_1604_1_709 ec7940_1604_1_679 (ec7940_1604_1_1640 p)

private theorem ec7940_1604_1_1651 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec7940_1604_1_69 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1255 p) (Nat.add (nat_lit 0) ec7940_1604_1_615) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1258 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec7940_1604_1_69 (nat_lit 0) ec7940_1604_1_615 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec7940_1604_1_1255 p)) (ec7940_1604_1_1636 p)

private theorem ec7940_1604_1_1652 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1255 p) (Nat.add (nat_lit 0) ec7940_1604_1_615) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1651 p OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

private theorem ec7940_1604_1_1653 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1255 p) (ec7940_1604_1_333 p) ec7940_1604_1_838 → @LT.lt Real Real.instLT ec7940_1604_1_118 (ec7940_1604_1_333 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1255 p) (Nat.add ec7940_1604_1_625 ec7940_1604_1_838) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1258 p ec7940_1604_1_118 (ec7940_1604_1_333 p) ec7940_1604_1_625 ec7940_1604_1_838 (ec7940_1604_1_1644 p)

private theorem ec7940_1604_1_1654 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1237935203508314842033813406720) ec7940_1604_1_624 (ec7940_1604_1_1268 p)) (ec7940_1604_1_337 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1604_1_624 ec7940_1604_1_56) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1274 p ec7940_1604_1_56 (ec7940_1604_1_337 p) ec7940_1604_1_494 (ec7940_1604_1_1649 p)

private theorem ec7940_1604_1_1655 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1237935203508314842033813406720) ec7940_1604_1_624 (ec7940_1604_1_1268 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec7940_1604_1_337 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1604_1_624 ec7940_1604_1_56) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1272 p ec7940_1604_1_56 (ec7940_1604_1_337 p) ec7940_1604_1_494 (ec7940_1604_1_1649 p)

private theorem ec7940_1604_1_1656 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1237935203508314842033813406720) ec7940_1604_1_624 (ec7940_1604_1_1268 p) ec7940_1604_1_56 ec7940_1604_1_494 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1275 p ec7940_1604_1_56 (ec7940_1604_1_337 p) ec7940_1604_1_494 (ec7940_1604_1_1649 p)

private theorem ec7940_1604_1_1657 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1271 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec7940_1604_1_81 p))) (Nat.mul (nat_lit 1000) ec7940_1604_1_701) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1276 p (ec7940_1604_1_81 p) ec7940_1604_1_701 (nat_lit 1000) (ec7940_1604_1_1647 p)

private theorem ec7940_1604_1_1658 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1255 p) (Nat.mul (Nat.succ (nat_lit 7706901638874659138421391359)) ec7940_1604_1_630) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1266 p ec7940_1604_1_630 Bool.true (nat_lit 7706901638874659138421391359) (ec7940_1604_1_1652 p)

private theorem ec7940_1604_1_1659 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (ec7940_1604_1_844 p) (ec7940_1604_1_861 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1255 p) (Nat.add ec7940_1604_1_882 ec7940_1604_1_632) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1262 p (ec7940_1604_1_844 p) (ec7940_1604_1_861 p) ec7940_1604_1_882 ec7940_1604_1_632 (ec7940_1604_1_1254 p ec7940_1604_1_580 (ec7940_1604_1_844 p) (ec7940_1604_1_1247 p) (ec7940_1604_1_1256 p)) (ec7940_1604_1_1626 p)

private theorem ec7940_1604_1_1660 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1255 p) (Nat.add ec7940_1604_1_882 ec7940_1604_1_632) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1659 p (ec7940_1604_1_1103 p)

private theorem ec7940_1604_1_1661 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (ec7940_1604_1_533 p) (ec7940_1604_1_558 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1271 p) (Nat.add ec7940_1604_1_911 ec7940_1604_1_722) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1277 p (ec7940_1604_1_533 p) (ec7940_1604_1_558 p) ec7940_1604_1_911 ec7940_1604_1_722 (ec7940_1604_1_1272 p ec7940_1604_1_619 (ec7940_1604_1_533 p) (ec7940_1604_1_1252 p) (ec7940_1604_1_1273 p)) (ec7940_1604_1_1632 p)

private theorem ec7940_1604_1_1662 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1237935203508314842033813406720) ec7940_1604_1_624 (ec7940_1604_1_1268 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec7940_1604_1_327) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1604_1_624 ec7940_1604_1_10) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1272 p ec7940_1604_1_10 ec7940_1604_1_327 ec7940_1604_1_197 (ec7940_1604_1_1656 p)

private theorem ec7940_1604_1_1663 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1237935203508314842033813406720) ec7940_1604_1_624 (ec7940_1604_1_1268 p) ec7940_1604_1_10 ec7940_1604_1_197 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1275 p ec7940_1604_1_10 ec7940_1604_1_327 ec7940_1604_1_197 (ec7940_1604_1_1656 p)

private theorem ec7940_1604_1_1664 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1237935203508314842033813406720) ec7940_1604_1_624 (ec7940_1604_1_1268 p)) ec7940_1604_1_327 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1604_1_624 ec7940_1604_1_10) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1274 p ec7940_1604_1_10 ec7940_1604_1_327 ec7940_1604_1_197 (ec7940_1604_1_1656 p)

private theorem ec7940_1604_1_1665 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1271 p) (Nat.add ec7940_1604_1_911 ec7940_1604_1_722) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1661 p (ec7940_1604_1_923 p)

private theorem ec7940_1604_1_1666 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1271 p) (ec7940_1604_1_449 p) ec7940_1604_1_733 → @Eq Real (ec7940_1604_1_449 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec7940_1604_1_81 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1271 p) (Nat.add ec7940_1604_1_708 ec7940_1604_1_733) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1279 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec7940_1604_1_81 p)) (ec7940_1604_1_449 p) ec7940_1604_1_708 ec7940_1604_1_733 (ec7940_1604_1_1657 p)

private theorem ec7940_1604_1_1667 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1271 p) (ec7940_1604_1_261 p) ec7940_1604_1_978 → @Eq Real (ec7940_1604_1_337 p) (ec7940_1604_1_261 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1271 p) (Nat.add ec7940_1604_1_694 ec7940_1604_1_978) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1277 p (ec7940_1604_1_337 p) (ec7940_1604_1_261 p) ec7940_1604_1_694 ec7940_1604_1_978 (ec7940_1604_1_1655 p)

private theorem ec7940_1604_1_1668 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1255 p) (Nat.mul (Nat.succ (nat_lit 419430399)) ec7940_1604_1_974) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1266 p ec7940_1604_1_974 Bool.false (nat_lit 419430399) (ec7940_1604_1_1660 p)

private theorem ec7940_1604_1_1669 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1255 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_1604_1_421 p) ec7940_1604_1_34) (Nat.add ec7940_1604_1_747 ec7940_1604_1_814) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1541 p (ec7940_1604_1_1459 p)

private theorem ec7940_1604_1_1670 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (ec7940_1604_1_381 p) (ec7940_1604_1_333 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1271 p) (Nat.add ec7940_1604_1_823 ec7940_1604_1_849) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1522 p (ec7940_1604_1_1480 p)

private theorem ec7940_1604_1_1671 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1271 p) (Nat.add ec7940_1604_1_823 ec7940_1604_1_849) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1670 p (ec7940_1604_1_359 p)

private theorem ec7940_1604_1_1672 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1237935203508314842033813406720) ec7940_1604_1_624 (ec7940_1604_1_1268 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec7940_1604_1_69) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1604_1_624 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1272 p (nat_lit 1) ec7940_1604_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1237935203508314842033813406720)) (ec7940_1604_1_1663 p)

private theorem ec7940_1604_1_1673 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1237935203508314842033813406720) ec7940_1604_1_624 (ec7940_1604_1_1268 p)) ec7940_1604_1_69 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1604_1_624 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1274 p (nat_lit 1) ec7940_1604_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1237935203508314842033813406720)) (ec7940_1604_1_1663 p)

private theorem ec7940_1604_1_1674 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1271 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec7940_1604_1_327)) (Nat.mul (nat_lit 100) ec7940_1604_1_665) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1276 p ec7940_1604_1_327 ec7940_1604_1_665 (nat_lit 100) (ec7940_1604_1_1662 p)

private theorem ec7940_1604_1_1675 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1271 p) (Nat.mul (Nat.succ (nat_lit 16777215999)) ec7940_1604_1_1007) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1280 p ec7940_1604_1_1007 Bool.false (nat_lit 16777215999) (ec7940_1604_1_1665 p)

private theorem ec7940_1604_1_1676 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1148 p) (Nat.add ec7940_1604_1_1026 ec7940_1604_1_1109) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1532 p (ec7940_1604_1_1474 p)

private theorem ec7940_1604_1_1677 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1255 p) ec7940_1604_1_938 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1255 p) (Nat.add ec7940_1604_1_981 ec7940_1604_1_938) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1265 p ec7940_1604_1_981 ec7940_1604_1_938 Bool.false Bool.false (ec7940_1604_1_1668 p)

private theorem ec7940_1604_1_1678 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1237935203508314842033813406720) ec7940_1604_1_624 (ec7940_1604_1_1268 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec7940_1604_1_76 p)) (ec7940_1604_1_638 ec7940_1604_1_156) → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 1237935203508314842033813406720) ec7940_1604_1_624 (Nat.add (Nat.add ec7940_1604_1_1288 ec7940_1604_1_1297) (Nat.mul (Nat.succ n) (Nat.add (ec7940_1604_1_638 ec7940_1604_1_156) (ec7940_1604_1_636 ec7940_1604_1_106))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1237935203508314842033813406720) ec7940_1604_1_624 (ec7940_1604_1_1268 p)) (Nat.add ec7940_1604_1_1288 ec7940_1604_1_1297) Bool.true → @LT.lt Real Real.instLT (ec7940_1604_1_81 p) (ec7940_1604_1_76 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1237935203508314842033813406720) ec7940_1604_1_624 (ec7940_1604_1_1268 p) (Nat.add ec7940_1604_1_1288 ec7940_1604_1_1297) (ec7940_1604_1_81 p) (ec7940_1604_1_76 p) (ec7940_1604_1_636 ec7940_1604_1_106) (ec7940_1604_1_638 ec7940_1604_1_156) (ec7940_1604_1_1648 p)

private theorem ec7940_1604_1_1679 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1271 p) (Nat.mul (Nat.succ (nat_lit 16777215999)) ec7940_1604_1_1014) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1280 p ec7940_1604_1_1014 Bool.false (nat_lit 16777215999) (ec7940_1604_1_1671 p)

private theorem ec7940_1604_1_1680 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1271 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec7940_1604_1_69)) (Nat.mul (nat_lit 18446744073709551616) ec7940_1604_1_650) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1276 p ec7940_1604_1_69 ec7940_1604_1_650 (nat_lit 18446744073709551616) (ec7940_1604_1_1672 p)

private theorem ec7940_1604_1_1681 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1271 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec7940_1604_1_69) (Nat.mul (nat_lit 1048576) ec7940_1604_1_651) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1285 p (nat_lit 1048576) (ec7940_1604_1_1673 p)

private theorem ec7940_1604_1_1682 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1271 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec7940_1604_1_69) (Nat.mul (nat_lit 70) ec7940_1604_1_651) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1285 p (nat_lit 70) (ec7940_1604_1_1673 p)

private theorem ec7940_1604_1_1683 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1271 p) ec7940_1604_1_131 ec7940_1604_1_662 → @LT.lt Real Real.instLT ec7940_1604_1_338 ec7940_1604_1_131 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1271 p) (Nat.add ec7940_1604_1_691 ec7940_1604_1_662) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1281 p ec7940_1604_1_338 ec7940_1604_1_131 ec7940_1604_1_691 ec7940_1604_1_662 (ec7940_1604_1_1674 p)

private theorem ec7940_1604_1_1684 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1148 p) ec7940_1604_1_1209 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1148 p) (Nat.add ec7940_1604_1_1178 ec7940_1604_1_1209) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1159 p ec7940_1604_1_1178 ec7940_1604_1_1209 Bool.true Bool.false (ec7940_1604_1_1676 p)

private theorem ec7940_1604_1_1685 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1271 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_1604_1_562 p) (ec7940_1604_1_421 p))) (Nat.add ec7940_1604_1_888 ec7940_1604_1_757) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1426 p (ec7940_1604_1_1585 p)

private theorem ec7940_1604_1_1686 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec7940_1604_1_69 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1271 p) (Nat.add (nat_lit 0) ec7940_1604_1_651) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1281 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec7940_1604_1_69 (nat_lit 0) ec7940_1604_1_651 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec7940_1604_1_1271 p)) (ec7940_1604_1_1673 p)

private theorem ec7940_1604_1_1687 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1271 p) (Nat.add (nat_lit 0) ec7940_1604_1_651) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1686 p OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

private theorem ec7940_1604_1_1688 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1271 p) (ec7940_1604_1_333 p) ec7940_1604_1_849 → @LT.lt Real Real.instLT ec7940_1604_1_118 (ec7940_1604_1_333 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1271 p) (Nat.add ec7940_1604_1_678 ec7940_1604_1_849) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1281 p ec7940_1604_1_118 (ec7940_1604_1_333 p) ec7940_1604_1_678 ec7940_1604_1_849 (ec7940_1604_1_1680 p)

private theorem ec7940_1604_1_1689 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1271 p) (ec7940_1604_1_795 p) ec7940_1604_1_751 → @Eq Real (ec7940_1604_1_795 p) (ec7940_1604_1_771 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1271 p) (Nat.add ec7940_1604_1_1009 ec7940_1604_1_751) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1279 p (ec7940_1604_1_771 p) (ec7940_1604_1_795 p) ec7940_1604_1_1009 ec7940_1604_1_751 (ec7940_1604_1_1685 p)

private theorem ec7940_1604_1_1690 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1271 p) (Nat.mul (Nat.succ (nat_lit 309483800877078709718229188607)) ec7940_1604_1_675) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1280 p ec7940_1604_1_675 Bool.true (nat_lit 309483800877078709718229188607) (ec7940_1604_1_1687 p)

private theorem ec7940_1604_1_1691 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1255 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_1604_1_136 p) ec7940_1604_1_36) (Nat.add ec7940_1604_1_728 ec7940_1604_1_797) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1564 p (ec7940_1604_1_1473 p)

private theorem ec7940_1604_1_1692 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real ec7940_1604_1_36 ec7940_1604_1_84 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1271 p) (Nat.add ec7940_1604_1_816 ec7940_1604_1_848) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1537 p (ec7940_1604_1_1508 p)

private theorem ec7940_1604_1_1693 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1271 p) (Nat.add ec7940_1604_1_816 ec7940_1604_1_848) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1692 p ec7940_1604_1_135

private theorem ec7940_1604_1_1694 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (ec7940_1604_1_818 p) (ec7940_1604_1_832 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1255 p) (Nat.add ec7940_1604_1_760 ec7940_1604_1_766) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1533 p (ec7940_1604_1_1518 p)

private theorem ec7940_1604_1_1695 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1271 p) ec7940_1604_1_930 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1271 p) (Nat.add ec7940_1604_1_699 ec7940_1604_1_930) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1284 p ec7940_1604_1_699 ec7940_1604_1_930 Bool.true Bool.true (ec7940_1604_1_1690 p)

private theorem ec7940_1604_1_1696 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 30827606555498636631028556800) ec7940_1604_1_602 (Nat.add (Nat.add ec7940_1604_1_1269 ec7940_1604_1_1291) (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 256) ec7940_1604_1_711) ec7940_1604_1_838)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 30827606555498636631028556800) ec7940_1604_1_602 (ec7940_1604_1_1251 p)) (Nat.add ec7940_1604_1_1269 ec7940_1604_1_1291) s → @LE.le Real Real.instLE (ec7940_1604_1_333 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec7940_1604_1_76 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1463 p (ec7940_1604_1_1581 p)

private theorem ec7940_1604_1_1697 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 30827606555498636631028556800) ec7940_1604_1_602 (Nat.add (Nat.add ec7940_1604_1_1269 ec7940_1604_1_1291) (Nat.mul (Nat.succ (nat_lit 1638424)) (Nat.add (Nat.mul (nat_lit 256) ec7940_1604_1_711) ec7940_1604_1_838)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 30827606555498636631028556800) ec7940_1604_1_602 (ec7940_1604_1_1251 p)) (Nat.add ec7940_1604_1_1269 ec7940_1604_1_1291) s → @LE.le Real Real.instLE (ec7940_1604_1_333 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec7940_1604_1_76 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1696 p (nat_lit 1638424)

private theorem ec7940_1604_1_1698 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 30827606555498636631028556800) ec7940_1604_1_602 (ec7940_1604_1_1251 p)) (Nat.add ec7940_1604_1_1269 ec7940_1604_1_1291) s → @LE.le Real Real.instLE (ec7940_1604_1_333 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec7940_1604_1_76 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1697 p ((by decide +kernel))

private theorem ec7940_1604_1_1699 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 30827606555498636631028556800) ec7940_1604_1_602 (ec7940_1604_1_1251 p)) (Nat.add ec7940_1604_1_1269 ec7940_1604_1_1291) Bool.true → @LE.le Real Real.instLE (ec7940_1604_1_333 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec7940_1604_1_76 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1698 p Bool.true

private theorem ec7940_1604_1_1700 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LE.le Real Real.instLE (ec7940_1604_1_136 p) (ec7940_1604_1_159 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1255 p) (Nat.add ec7940_1604_1_731 ec7940_1604_1_789) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1565 p (ec7940_1604_1_1484 p)

private theorem ec7940_1604_1_1701 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1271 p) (Nat.mul (Nat.succ (nat_lit 16777215999)) ec7940_1604_1_1010) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1280 p ec7940_1604_1_1010 Bool.false (nat_lit 16777215999) (ec7940_1604_1_1693 p)

private theorem ec7940_1604_1_1702 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1255 p) (Nat.add ec7940_1604_1_760 ec7940_1604_1_766) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1694 p (ec7940_1604_1_1296 p)

private theorem ec7940_1604_1_1703 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1255 p) (Nat.mul (Nat.succ (nat_lit 419430399)) ec7940_1604_1_970) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1266 p ec7940_1604_1_970 Bool.false (nat_lit 419430399) (ec7940_1604_1_1702 p)

private theorem ec7940_1604_1_1704 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LE.le Real Real.instLE (ec7940_1604_1_571 p) (ec7940_1604_1_381 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1255 p) (Nat.add ec7940_1604_1_644 ec7940_1604_1_826) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1628 p (ec7940_1604_1_1440 p)

private theorem ec7940_1604_1_1705 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (ec7940_1604_1_159 p) (ec7940_1604_1_76 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1255 p) (Nat.add ec7940_1604_1_787 ec7940_1604_1_706) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1495 p (ec7940_1604_1_1577 p)

private theorem ec7940_1604_1_1706 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1255 p) (Nat.add ec7940_1604_1_787 ec7940_1604_1_706) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1705 p (ec7940_1604_1_112 p)

private theorem ec7940_1604_1_1707 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real ec7940_1604_1_34 ec7940_1604_1_327 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1255 p) (Nat.add ec7940_1604_1_811 ec7940_1604_1_667) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1467 p (ec7940_1604_1_1604 p)

private theorem ec7940_1604_1_1708 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1255 p) (Nat.add ec7940_1604_1_811 ec7940_1604_1_667) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1707 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)

private theorem ec7940_1604_1_1709 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1255 p) ec7940_1604_1_1006 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1255 p) (Nat.add ec7940_1604_1_977 ec7940_1604_1_1006) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1265 p ec7940_1604_1_977 ec7940_1604_1_1006 Bool.false Bool.false (ec7940_1604_1_1703 p)

private theorem ec7940_1604_1_1710 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (ec7940_1604_1_795 p) (ec7940_1604_1_818 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1255 p) (Nat.add ec7940_1604_1_745 ec7940_1604_1_758) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1553 p (ec7940_1604_1_1526 p)

private theorem ec7940_1604_1_1711 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1255 p) (Nat.mul (Nat.succ (nat_lit 419430399)) ec7940_1604_1_952) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1266 p ec7940_1604_1_952 Bool.false (nat_lit 419430399) (ec7940_1604_1_1706 p)

private theorem ec7940_1604_1_1712 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LT.lt Real Real.instLT ec7940_1604_1_118 (ec7940_1604_1_333 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1255 p) (Nat.add ec7940_1604_1_625 ec7940_1604_1_838) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1653 p (ec7940_1604_1_1422 p)

private theorem ec7940_1604_1_1713 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1255 p) (Nat.add ec7940_1604_1_745 ec7940_1604_1_758) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1710 p (ec7940_1604_1_1198 p)

private theorem ec7940_1604_1_1714 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1255 p) (Nat.mul (Nat.succ (nat_lit 1258291199)) ec7940_1604_1_951) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1266 p ec7940_1604_1_951 Bool.false (nat_lit 1258291199) (ec7940_1604_1_1708 p)

private theorem ec7940_1604_1_1715 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1255 p) ec7940_1604_1_1016 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1255 p) (Nat.add ec7940_1604_1_961 ec7940_1604_1_1016) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1265 p ec7940_1604_1_961 ec7940_1604_1_1016 Bool.false Bool.false (ec7940_1604_1_1711 p)

private theorem ec7940_1604_1_1716 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1255 p) (Nat.mul (Nat.succ (nat_lit 419430399)) ec7940_1604_1_953) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1266 p ec7940_1604_1_953 Bool.false (nat_lit 419430399) (ec7940_1604_1_1713 p)

private theorem ec7940_1604_1_1717 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1271 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_1604_1_421 p) ec7940_1604_1_34) (Nat.add ec7940_1604_1_761 ec7940_1604_1_839) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1596 p (ec7940_1604_1_1497 p)

private theorem ec7940_1604_1_1718 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1255 p) ec7940_1604_1_1162 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1255 p) (Nat.add ec7940_1604_1_958 ec7940_1604_1_1162) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1265 p ec7940_1604_1_958 ec7940_1604_1_1162 Bool.false Bool.true (ec7940_1604_1_1714 p)

private theorem ec7940_1604_1_1719 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1255 p) ec7940_1604_1_1136 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1255 p) (Nat.add ec7940_1604_1_962 ec7940_1604_1_1136) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1265 p ec7940_1604_1_962 ec7940_1604_1_1136 Bool.false Bool.false (ec7940_1604_1_1716 p)

private theorem ec7940_1604_1_1720 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1255 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_1604_1_684 p) (ec7940_1604_1_337 p)) (Nat.add ec7940_1604_1_779 ec7940_1604_1_695) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1511 p (ec7940_1604_1_1595 p)

private theorem ec7940_1604_1_1721 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (ec7940_1604_1_684 p) (ec7940_1604_1_639 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1271 p) (Nat.add ec7940_1604_1_790 ec7940_1604_1_1047) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1559 p (ec7940_1604_1_1542 p)

private theorem ec7940_1604_1_1722 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1121 p) (Nat.add ec7940_1604_1_1145 ec7940_1604_1_1186) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1530 p (ec7940_1604_1_1590 p)

private theorem ec7940_1604_1_1723 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LT.lt Real Real.instLT (ec7940_1604_1_469 p) (ec7940_1604_1_333 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1271 p) (Nat.add ec7940_1604_1_743 ec7940_1604_1_849) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1642 p (ec7940_1604_1_1480 p)

private theorem ec7940_1604_1_1724 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1148 p) (Nat.add ec7940_1604_1_1141 ec7940_1604_1_1172) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1579 p (ec7940_1604_1_1547 p)

private theorem ec7940_1604_1_1725 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (ec7940_1604_1_795 p) (ec7940_1604_1_771 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1255 p) (Nat.add ec7940_1604_1_997 ec7940_1604_1_738) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1591 p (ec7940_1604_1_1545 p)

private theorem ec7940_1604_1_1726 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1271 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_1604_1_136 p) ec7940_1604_1_36) (Nat.add ec7940_1604_1_736 ec7940_1604_1_810) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1616 p (ec7940_1604_1_1527 p)

private theorem ec7940_1604_1_1727 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (ec7940_1604_1_818 p) (ec7940_1604_1_832 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1271 p) (Nat.add ec7940_1604_1_765 ec7940_1604_1_775) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1582 p (ec7940_1604_1_1562 p)

private theorem ec7940_1604_1_1728 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LE.le Real Real.instLE (ec7940_1604_1_136 p) (ec7940_1604_1_159 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1271 p) (Nat.add ec7940_1604_1_740 ec7940_1604_1_800) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1617 p (ec7940_1604_1_1539 p)

private theorem ec7940_1604_1_1729 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (ec7940_1604_1_533 p) (ec7940_1604_1_558 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1255 p) (Nat.add ec7940_1604_1_702 ec7940_1604_1_716) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1592 p (ec7940_1604_1_1568 p)

private theorem ec7940_1604_1_1730 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1271 p) (Nat.add ec7940_1604_1_765 ec7940_1604_1_775) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1727 p (ec7940_1604_1_1296 p)

private theorem ec7940_1604_1_1731 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1255 p) (Nat.add ec7940_1604_1_702 ec7940_1604_1_716) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1729 p (ec7940_1604_1_923 p)

private theorem ec7940_1604_1_1732 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1255 p) (Nat.mul (Nat.succ (nat_lit 419430399)) ec7940_1604_1_936) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1266 p ec7940_1604_1_936 Bool.false (nat_lit 419430399) (ec7940_1604_1_1731 p)

private theorem ec7940_1604_1_1733 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1271 p) (Nat.mul (Nat.succ (nat_lit 16777215999)) ec7940_1604_1_979) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1280 p ec7940_1604_1_979 Bool.false (nat_lit 16777215999) (ec7940_1604_1_1730 p)

private theorem ec7940_1604_1_1734 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real ec7940_1604_1_34 ec7940_1604_1_327 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1271 p) (Nat.add ec7940_1604_1_837 ec7940_1604_1_663) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1510 p (ec7940_1604_1_1664 p)

private theorem ec7940_1604_1_1735 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1271 p) (Nat.add ec7940_1604_1_837 ec7940_1604_1_663) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1734 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)

private theorem ec7940_1604_1_1736 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LT.lt Real Real.instLT ec7940_1604_1_118 (ec7940_1604_1_333 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1271 p) (Nat.add ec7940_1604_1_678 ec7940_1604_1_849) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1688 p (ec7940_1604_1_1480 p)

private theorem ec7940_1604_1_1737 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1271 p) (Nat.add ec7940_1604_1_1051 ec7940_1604_1_1013) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1507 p (ec7940_1604_1_1675 p)

private theorem ec7940_1604_1_1738 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (ec7940_1604_1_795 p) (ec7940_1604_1_818 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1271 p) (Nat.add ec7940_1604_1_753 ec7940_1604_1_767) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1609 p (ec7940_1604_1_1571 p)

private theorem ec7940_1604_1_1739 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LT.lt Real Real.instLT (ec7940_1604_1_595 p) (ec7940_1604_1_360 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1358 p (ec7940_1604_1_1722 p)

private theorem ec7940_1604_1_1740 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1271 p) (Nat.mul (Nat.succ (nat_lit 50331647999)) ec7940_1604_1_960) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1280 p ec7940_1604_1_960 Bool.false (nat_lit 50331647999) (ec7940_1604_1_1735 p)

private theorem ec7940_1604_1_1741 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1271 p) ec7940_1604_1_1017 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1271 p) (Nat.add ec7940_1604_1_983 ec7940_1604_1_1017) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1284 p ec7940_1604_1_983 ec7940_1604_1_1017 Bool.false Bool.false (ec7940_1604_1_1733 p)

private theorem ec7940_1604_1_1742 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (ec7940_1604_1_159 p) (ec7940_1604_1_76 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1271 p) (Nat.add ec7940_1604_1_798 ec7940_1604_1_709) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1546 p (ec7940_1604_1_1640 p)

private theorem ec7940_1604_1_1743 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1271 p) (Nat.add ec7940_1604_1_798 ec7940_1604_1_709) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1742 p (ec7940_1604_1_112 p)

private theorem ec7940_1604_1_1744 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1271 p) (Nat.add ec7940_1604_1_753 ec7940_1604_1_767) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1738 p (ec7940_1604_1_1198 p)

private theorem ec7940_1604_1_1745 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec7940_1604_1_330 p) (ec7940_1604_1_378 p) → False :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec7940_1604_1_330 p) (ec7940_1604_1_378 p)) (ec7940_1604_1_360 p) (ec7940_1604_1_595 p) (ec7940_1604_1_53 (nat_lit 1) (ec7940_1604_1_330 p) (ec7940_1604_1_333 p) ((ec7940_1604_1_286 p).1 (ec7940_1604_1_1222 p))) (ec7940_1604_1_1739 p)

private theorem ec7940_1604_1_1746 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LT.lt Real Real.instLT (ec7940_1604_1_378 p) (ec7940_1604_1_330 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec7940_1604_1_330 p) (ec7940_1604_1_378 p) (ec7940_1604_1_1745 p)

private theorem ec7940_1604_1_1747 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1271 p) (Nat.mul (Nat.succ (nat_lit 16777215999)) ec7940_1604_1_959) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1280 p ec7940_1604_1_959 Bool.false (nat_lit 16777215999) (ec7940_1604_1_1743 p)

private theorem ec7940_1604_1_1748 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1271 p) (Nat.mul (Nat.succ (nat_lit 16777215999)) ec7940_1604_1_966) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1280 p ec7940_1604_1_966 Bool.false (nat_lit 16777215999) (ec7940_1604_1_1744 p)

private theorem ec7940_1604_1_1749 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1271 p) ec7940_1604_1_1171 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1271 p) (Nat.add ec7940_1604_1_967 ec7940_1604_1_1171) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1284 p ec7940_1604_1_967 ec7940_1604_1_1171 Bool.false Bool.true (ec7940_1604_1_1740 p)

private theorem ec7940_1604_1_1750 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1271 p) ec7940_1604_1_1018 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1271 p) (Nat.add ec7940_1604_1_968 ec7940_1604_1_1018) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1284 p ec7940_1604_1_968 ec7940_1604_1_1018 Bool.false Bool.false (ec7940_1604_1_1747 p)

private theorem ec7940_1604_1_1751 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1271 p) ec7940_1604_1_1142 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1271 p) (Nat.add ec7940_1604_1_971 ec7940_1604_1_1142) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1284 p ec7940_1604_1_971 ec7940_1604_1_1142 Bool.false Bool.false (ec7940_1604_1_1748 p)

private theorem ec7940_1604_1_1752 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1255 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_1604_1_571 p) (ec7940_1604_1_533 p)) (Nat.add ec7940_1604_1_642 ec7940_1604_1_704) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1627 p (ec7940_1604_1_1588 p)

private theorem ec7940_1604_1_1753 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1271 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_1604_1_684 p) (ec7940_1604_1_337 p)) (Nat.add ec7940_1604_1_785 ec7940_1604_1_697) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1558 p (ec7940_1604_1_1654 p)

private theorem ec7940_1604_1_1754 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1255 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_1604_1_76 p) ec7940_1604_1_124) (Nat.add ec7940_1604_1_706 ec7940_1604_1_634) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1583 p (ec7940_1604_1_1645 p)

private theorem ec7940_1604_1_1755 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (ec7940_1604_1_558 p) (ec7940_1604_1_472 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1255 p) (Nat.add ec7940_1604_1_721 ec7940_1604_1_982) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1578 p (ec7940_1604_1_1669 p)

private theorem ec7940_1604_1_1756 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1255 p) (Nat.add ec7940_1604_1_625 ec7940_1604_1_838) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1712 p (ec7940_1604_1_1505 p)

private theorem ec7940_1604_1_1757 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1255 p) (Nat.mul (Nat.succ (nat_lit 417791974)) ec7940_1604_1_949) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1266 p ec7940_1604_1_949 Bool.true (nat_lit 417791974) (ec7940_1604_1_1756 p)

private theorem ec7940_1604_1_1758 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LT.lt Real Real.instLT ec7940_1604_1_338 ec7940_1604_1_131 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1255 p) (Nat.add ec7940_1604_1_692 ec7940_1604_1_627) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1623 p (ec7940_1604_1_1646 p)

private theorem ec7940_1604_1_1759 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1255 p) (Nat.add ec7940_1604_1_692 ec7940_1604_1_627) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1758 p OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2

private theorem ec7940_1604_1_1760 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1255 p) ec7940_1604_1_1025 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1255 p) (Nat.add ec7940_1604_1_957 ec7940_1604_1_1025) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1265 p ec7940_1604_1_957 ec7940_1604_1_1025 Bool.true Bool.true (ec7940_1604_1_1757 p)

private theorem ec7940_1604_1_1761 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1255 p) (Nat.mul (Nat.succ (nat_lit 12582911)) ec7940_1604_1_920) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1266 p ec7940_1604_1_920 Bool.true (nat_lit 12582911) (ec7940_1604_1_1759 p)

private theorem ec7940_1604_1_1762 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (ec7940_1604_1_449 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec7940_1604_1_81 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1271 p) (Nat.add ec7940_1604_1_708 ec7940_1604_1_733) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1666 p (ec7940_1604_1_1620 p)

private theorem ec7940_1604_1_1763 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1255 p) ec7940_1604_1_1137 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1255 p) (Nat.add ec7940_1604_1_924 ec7940_1604_1_1137) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1265 p ec7940_1604_1_924 ec7940_1604_1_1137 Bool.true Bool.false (ec7940_1604_1_1761 p)

private theorem ec7940_1604_1_1764 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1271 p) (Nat.add ec7940_1604_1_708 ec7940_1604_1_733) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1762 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec7940_1604_1_449 p) (ec7940_1604_1_81 p) Bool.false (nat_lit 1000) (nat_lit 0) (ec7940_1604_1_438 p))

private theorem ec7940_1604_1_1765 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1271 p) (Nat.mul (Nat.succ (nat_lit 16777471)) ec7940_1604_1_939) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1280 p ec7940_1604_1_939 Bool.false (nat_lit 16777471) (ec7940_1604_1_1764 p)

private theorem ec7940_1604_1_1766 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (ec7940_1604_1_832 p) (ec7940_1604_1_806 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1255 p) (Nat.add ec7940_1604_1_769 ec7940_1604_1_945) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1523 p (ec7940_1604_1_1720 p)

private theorem ec7940_1604_1_1767 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (ec7940_1604_1_795 p) (ec7940_1604_1_771 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1271 p) (Nat.add ec7940_1604_1_1009 ec7940_1604_1_751) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1689 p (ec7940_1604_1_1599 p)

private theorem ec7940_1604_1_1768 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LT.lt Real Real.instLT (ec7940_1604_1_177 p) (ec7940_1604_1_275 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1255 p) (Nat.add ec7940_1604_1_874 ec7940_1604_1_925) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1387 p (ec7940_1604_1_1754 p)

private theorem ec7940_1604_1_1769 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1255 p) (Nat.add ec7940_1604_1_874 ec7940_1604_1_925) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1768 p (ec7940_1604_1_267 p)

private theorem ec7940_1604_1_1770 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1271 p) ec7940_1604_1_1138 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1271 p) (Nat.add ec7940_1604_1_943 ec7940_1604_1_1138) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1284 p ec7940_1604_1_943 ec7940_1604_1_1138 Bool.false Bool.false (ec7940_1604_1_1765 p)

private theorem ec7940_1604_1_1771 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1255 p) (Nat.mul (Nat.succ (nat_lit 6399)) ec7940_1604_1_1059) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1266 p ec7940_1604_1_1059 Bool.true (nat_lit 6399) (ec7940_1604_1_1769 p)

private theorem ec7940_1604_1_1772 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (ec7940_1604_1_337 p) (ec7940_1604_1_261 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1255 p) (Nat.add ec7940_1604_1_693 ec7940_1604_1_969) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1605 p (ec7940_1604_1_1691 p)

private theorem ec7940_1604_1_1773 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 1237935203508314842033813406720) ec7940_1604_1_624 (Nat.add (Nat.add ec7940_1604_1_1288 ec7940_1604_1_1297) (Nat.mul (Nat.succ n) (Nat.add (ec7940_1604_1_638 ec7940_1604_1_156) (ec7940_1604_1_636 ec7940_1604_1_106))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1237935203508314842033813406720) ec7940_1604_1_624 (ec7940_1604_1_1268 p)) (Nat.add ec7940_1604_1_1288 ec7940_1604_1_1297) Bool.true → @LT.lt Real Real.instLT (ec7940_1604_1_81 p) (ec7940_1604_1_76 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1678 p (ec7940_1604_1_1641 p)

private theorem ec7940_1604_1_1774 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 1237935203508314842033813406720) ec7940_1604_1_624 (Nat.add (Nat.add ec7940_1604_1_1288 ec7940_1604_1_1297) (Nat.mul (Nat.succ (nat_lit 16777471999)) (Nat.add (ec7940_1604_1_638 ec7940_1604_1_156) (ec7940_1604_1_636 ec7940_1604_1_106))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1237935203508314842033813406720) ec7940_1604_1_624 (ec7940_1604_1_1268 p)) (Nat.add ec7940_1604_1_1288 ec7940_1604_1_1297) Bool.true → @LT.lt Real Real.instLT (ec7940_1604_1_81 p) (ec7940_1604_1_76 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1773 p (nat_lit 16777471999)

private theorem ec7940_1604_1_1775 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1237935203508314842033813406720) ec7940_1604_1_624 (ec7940_1604_1_1268 p)) (Nat.add ec7940_1604_1_1288 ec7940_1604_1_1297) Bool.true → @LT.lt Real Real.instLT (ec7940_1604_1_81 p) (ec7940_1604_1_76 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1774 p ((by decide +kernel))

private theorem ec7940_1604_1_1776 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1255 p) ec7940_1604_1_652 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1255 p) (Nat.add ec7940_1604_1_1062 ec7940_1604_1_652) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1265 p ec7940_1604_1_1062 ec7940_1604_1_652 Bool.true Bool.true (ec7940_1604_1_1771 p)

private theorem ec7940_1604_1_1777 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1255 p) (Nat.add ec7940_1604_1_961 ec7940_1604_1_1016) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1715 p (ec7940_1604_1_1563 p)

private theorem ec7940_1604_1_1778 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1604_1_1271 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_1604_1_76 p) ec7940_1604_1_124) (Nat.add ec7940_1604_1_709 ec7940_1604_1_679) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1650 p (ec7940_1604_1_1681 p)

private theorem ec7940_1604_1_1779 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1271 p) (Nat.add ec7940_1604_1_678 ec7940_1604_1_849) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1736 p (ec7940_1604_1_1505 p)

private theorem ec7940_1604_1_1780 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1271 p) (Nat.mul (Nat.succ (nat_lit 16777150462)) ec7940_1604_1_965) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1280 p ec7940_1604_1_965 Bool.true (nat_lit 16777150462) (ec7940_1604_1_1779 p)

private theorem ec7940_1604_1_1781 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LT.lt Real Real.instLT ec7940_1604_1_338 ec7940_1604_1_131 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1271 p) (Nat.add ec7940_1604_1_691 ec7940_1604_1_662) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1683 p (ec7940_1604_1_1682 p)

private theorem ec7940_1604_1_1782 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1271 p) (Nat.add ec7940_1604_1_691 ec7940_1604_1_662) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1781 p OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2

private theorem ec7940_1604_1_1783 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1255 p) (Nat.add ec7940_1604_1_977 ec7940_1604_1_1006) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1709 p (ec7940_1604_1_1634 p)

private theorem ec7940_1604_1_1784 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1255 p) (Nat.add ec7940_1604_1_850 ec7940_1604_1_857) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1521 p (ec7940_1604_1_1746 p)

private theorem ec7940_1604_1_1785 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1271 p) (Nat.mul (Nat.succ (nat_lit 503316479)) ec7940_1604_1_928) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1280 p ec7940_1604_1_928 Bool.true (nat_lit 503316479) (ec7940_1604_1_1782 p)

private theorem ec7940_1604_1_1786 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1255 p) (Nat.mul (Nat.succ (nat_lit 419430399)) ec7940_1604_1_1022) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1266 p ec7940_1604_1_1022 Bool.true (nat_lit 419430399) (ec7940_1604_1_1784 p)

private theorem ec7940_1604_1_1787 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (ec7940_1604_1_558 p) (ec7940_1604_1_472 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1271 p) (Nat.add ec7940_1604_1_718 ec7940_1604_1_989) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1643 p (ec7940_1604_1_1717 p)

private theorem ec7940_1604_1_1788 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (ec7940_1604_1_832 p) (ec7940_1604_1_806 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1271 p) (Nat.add ec7940_1604_1_778 ec7940_1604_1_948) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1570 p (ec7940_1604_1_1753 p)

private theorem ec7940_1604_1_1789 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LT.lt Real Real.instLT (ec7940_1604_1_177 p) (ec7940_1604_1_275 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1271 p) (Nat.add ec7940_1604_1_883 ec7940_1604_1_931) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1462 p (ec7940_1604_1_1778 p)

private theorem ec7940_1604_1_1790 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1271 p) (Nat.add ec7940_1604_1_883 ec7940_1604_1_931) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1789 p (ec7940_1604_1_267 p)

private theorem ec7940_1604_1_1791 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1271 p) (Nat.mul (Nat.succ (nat_lit 255999)) ec7940_1604_1_1068) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1280 p ec7940_1604_1_1068 Bool.true (nat_lit 255999) (ec7940_1604_1_1790 p)

private theorem ec7940_1604_1_1792 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1271 p) (Nat.add ec7940_1604_1_1037 ec7940_1604_1_1166) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1629 p (ec7940_1604_1_1737 p)

private theorem ec7940_1604_1_1793 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (ec7940_1604_1_337 p) (ec7940_1604_1_261 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1271 p) (Nat.add ec7940_1604_1_694 ec7940_1604_1_978) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1667 p (ec7940_1604_1_1726 p)

private theorem ec7940_1604_1_1794 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1271 p) (Nat.add ec7940_1604_1_859 ec7940_1604_1_863) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1635 p (ec7940_1604_1_1746 p)

private theorem ec7940_1604_1_1795 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1148 p) (Nat.add ec7940_1604_1_1178 ec7940_1604_1_1209) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1684 p (ec7940_1604_1_1724 p)

private theorem ec7940_1604_1_1796 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1271 p) ec7940_1604_1_1183 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1271 p) (Nat.add ec7940_1604_1_1196 ec7940_1604_1_1183) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1284 p ec7940_1604_1_1196 ec7940_1604_1_1183 Bool.false Bool.false (ec7940_1604_1_1792 p)

private theorem ec7940_1604_1_1797 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1271 p) (Nat.mul (Nat.succ (nat_lit 16777215999)) ec7940_1604_1_1029) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1280 p ec7940_1604_1_1029 Bool.true (nat_lit 16777215999) (ec7940_1604_1_1794 p)

private theorem ec7940_1604_1_1798 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1271 p) ec7940_1604_1_992 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1271 p) (Nat.add ec7940_1604_1_1036 ec7940_1604_1_992) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1284 p ec7940_1604_1_1036 ec7940_1604_1_992 Bool.true Bool.true (ec7940_1604_1_1797 p)

private theorem ec7940_1604_1_1799 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (ec7940_1604_1_861 p) (ec7940_1604_1_840 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1255 p) (Nat.add ec7940_1604_1_628 ec7940_1604_1_926) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1638 p (ec7940_1604_1_1752 p)

private theorem ec7940_1604_1_1800 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1255 p) (Nat.add ec7940_1604_1_981 ec7940_1604_1_938) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1677 p (ec7940_1604_1_1732 p)

private theorem ec7940_1604_1_1801 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LT.lt Real Real.instLT (ec7940_1604_1_688 p) (ec7940_1604_1_363 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1374 p (ec7940_1604_1_1795 p)

private theorem ec7940_1604_1_1802 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1271 p) (Nat.add ec7940_1604_1_968 ec7940_1604_1_1018) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1750 p (ec7940_1604_1_1679 p)

private theorem ec7940_1604_1_1803 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), ec7940_1604_1_350 p (ec7940_1604_1_469 p) → False :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (ec7940_1604_1_350 p (ec7940_1604_1_469 p)) (ec7940_1604_1_363 p) (ec7940_1604_1_688 p) (ec7940_1604_1_405 p (ec7940_1604_1_449 p) (ec7940_1604_1_1225 p)) (ec7940_1604_1_1801 p)

private theorem ec7940_1604_1_1804 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LT.lt Real Real.instLT (ec7940_1604_1_469 p) (ec7940_1604_1_333 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_353 p (ec7940_1604_1_469 p) (ec7940_1604_1_1803 p)

private theorem ec7940_1604_1_1805 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1271 p) (Nat.add ec7940_1604_1_983 ec7940_1604_1_1017) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1741 p (ec7940_1604_1_1701 p)

private theorem ec7940_1604_1_1806 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1255 p) (Nat.add ec7940_1604_1_1062 ec7940_1604_1_652) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1776 p (ec7940_1604_1_1658 p)

private theorem ec7940_1604_1_1807 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1255 p) ec7940_1604_1_1176 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1255 p) (Nat.add ec7940_1604_1_1110 ec7940_1604_1_1176) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1265 p ec7940_1604_1_1110 ec7940_1604_1_1176 Bool.true Bool.true (ec7940_1604_1_1806 p)

private theorem ec7940_1604_1_1808 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1255 p) (Nat.add ec7940_1604_1_1027 ec7940_1604_1_1116) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1519 p (ec7940_1604_1_1800 p)

private theorem ec7940_1604_1_1809 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1255 p) ec7940_1604_1_1181 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1255 p) (Nat.add ec7940_1604_1_1182 ec7940_1604_1_1181) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1265 p ec7940_1604_1_1182 ec7940_1604_1_1181 Bool.false Bool.false (ec7940_1604_1_1808 p)

private theorem ec7940_1604_1_1810 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1271 p) (Nat.add ec7940_1604_1_699 ec7940_1604_1_930) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1695 p (ec7940_1604_1_1785 p)

private theorem ec7940_1604_1_1811 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1255 p) (Nat.add ec7940_1604_1_962 ec7940_1604_1_1136) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1719 p (ec7940_1604_1_1783 p)

private theorem ec7940_1604_1_1812 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1255 p) (Nat.add ec7940_1604_1_924 ec7940_1604_1_1137) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1763 p (ec7940_1604_1_1777 p)

private theorem ec7940_1604_1_1813 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1255 p) (Nat.add ec7940_1604_1_957 ec7940_1604_1_1025) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1760 p (ec7940_1604_1_1786 p)

private theorem ec7940_1604_1_1814 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1271 p) (Nat.add ec7940_1604_1_743 ec7940_1604_1_849) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1723 p (ec7940_1604_1_1804 p)

private theorem ec7940_1604_1_1815 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1271 p) (Nat.mul (Nat.succ (nat_lit 65536)) ec7940_1604_1_985) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1280 p ec7940_1604_1_985 Bool.true (nat_lit 65536) (ec7940_1604_1_1814 p)

private theorem ec7940_1604_1_1816 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1271 p) (Nat.add ec7940_1604_1_971 ec7940_1604_1_1142) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1751 p (ec7940_1604_1_1805 p)

private theorem ec7940_1604_1_1817 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1271 p) (Nat.add ec7940_1604_1_943 ec7940_1604_1_1138) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1770 p (ec7940_1604_1_1802 p)

private theorem ec7940_1604_1_1818 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1255 p) (Nat.add ec7940_1604_1_1182 ec7940_1604_1_1181) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1809 p (ec7940_1604_1_1811 p)

private theorem ec7940_1604_1_1819 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1271 p) (Nat.add ec7940_1604_1_1036 ec7940_1604_1_992) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1798 p (ec7940_1604_1_1815 p)

private theorem ec7940_1604_1_1820 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1255 p) (Nat.add ec7940_1604_1_1110 ec7940_1604_1_1176) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1807 p (ec7940_1604_1_1812 p)

private theorem ec7940_1604_1_1821 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1271 p) (Nat.add ec7940_1604_1_1196 ec7940_1604_1_1183) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1796 p (ec7940_1604_1_1816 p)

private theorem ec7940_1604_1_1822 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1255 p) ec7940_1604_1_1226 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1255 p) (Nat.add ec7940_1604_1_1205 ec7940_1604_1_1226) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1265 p ec7940_1604_1_1205 ec7940_1604_1_1226 Bool.true Bool.false (ec7940_1604_1_1820 p)

private theorem ec7940_1604_1_1823 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1255 p) (Nat.add ec7940_1604_1_1205 ec7940_1604_1_1226) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1822 p (ec7940_1604_1_1818 p)

private theorem ec7940_1604_1_1824 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1255 p) ec7940_1604_1_1291 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1604_1_1255 p) (Nat.add ec7940_1604_1_1269 ec7940_1604_1_1291) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_1265 p ec7940_1604_1_1269 ec7940_1604_1_1291 Bool.true Bool.true (ec7940_1604_1_1823 p)

private theorem ec7940_1604_1_1825 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), Not (@LE.le Real Real.instLE (ec7940_1604_1_836 p) (ec7940_1604_1_348 p)) → @LT.lt Real Real.instLT (ec7940_1604_1_348 p) (ec7940_1604_1_836 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (h : Not (@LE.le Real Real.instLE (ec7940_1604_1_836 p) (ec7940_1604_1_348 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec7940_1604_1_836 p) (ec7940_1604_1_348 p) h

private theorem ec7940_1604_1_1826 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), Not (@LE.le Real Real.instLE (ec7940_1604_1_836 p) (ec7940_1604_1_348 p)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1604_1_348 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1604_1_836 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (h : Not (@LE.le Real Real.instLE (ec7940_1604_1_836 p) (ec7940_1604_1_348 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec7940_1604_1_348 p) (ec7940_1604_1_836 p) (ec7940_1604_1_1825 p h) (ec7940_1604_1_358 p)

private theorem ec7940_1604_1_1827 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), Not (@LE.le Real Real.instLE (ec7940_1604_1_836 p) (ec7940_1604_1_348 p)) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec7940_1604_1_852 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (h : Not (@LE.le Real Real.instLE (ec7940_1604_1_836 p) (ec7940_1604_1_348 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec7940_1604_1_836 p) (ec7940_1604_1_852 p) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec7940_1604_1_348 p) (ec7940_1604_1_836 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec7940_1604_1_348 p) (ec7940_1604_1_358 p)) (ec7940_1604_1_1825 p h)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe (ec7940_1604_1_836 p) (ec7940_1604_1_852 p) (ec7940_1604_1_783 p))

private theorem ec7940_1604_1_1828 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), Not (@LE.le Real Real.instLE (ec7940_1604_1_836 p) (ec7940_1604_1_348 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1604_1_547 p) (ec7940_1604_1_512 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1604_1_547 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1604_1_512 p))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (h : Not (@LE.le Real Real.instLE (ec7940_1604_1_836 p) (ec7940_1604_1_348 p))) ↦ (ec7940_1604_1_841 p).2.2.2.2.1 (ec7940_1604_1_1827 p h)

private theorem ec7940_1604_1_1830 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), Not (@LE.le Real Real.instLE (ec7940_1604_1_836 p) (ec7940_1604_1_348 p)) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec7940_1604_1_781 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (h : Not (@LE.le Real Real.instLE (ec7940_1604_1_836 p) (ec7940_1604_1_348 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec7940_1604_1_50 (ec7940_1604_1_1020 p) (Nat.add ec7940_1604_1_153 ec7940_1604_1_314) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec7940_1604_1_781 p) (nat_lit 0) (ec7940_1604_1_64 ec7940_1604_1_13) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec7940_1604_1_1032 p)) (ec7940_1604_1_1033 p ec7940_1604_1_13 (ec7940_1604_1_781 p) (ec7940_1604_1_890 p) (ec7940_1604_1_1035 p)) (nat_lit 1) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec7940_1604_1_1032 p) ec7940_1604_1_153 ec7940_1604_1_314 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec7940_1604_1_1032 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec7940_1604_1_862 p) (nat_lit 0) ec7940_1604_1_88 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec7940_1604_1_1032 p)) (ec7940_1604_1_1034 p (nat_lit 1) (ec7940_1604_1_862 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec7940_1604_1_1193 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec7940_1604_1_853 p) (ec7940_1604_1_862 p) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec7940_1604_1_852 p) (ec7940_1604_1_853 p) (ec7940_1604_1_1827 p h) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe (ec7940_1604_1_852 p) (ec7940_1604_1_853 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec7940_1604_1_512 p) (ec7940_1604_1_547 p) (ec7940_1604_1_536 p) (ec7940_1604_1_852 p) (ec7940_1604_1_853 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec7940_1604_1_584 p (ec7940_1604_1_547 p)) (ec7940_1604_1_852 p) (ec7940_1604_1_906 p) (ec7940_1604_1_518 p (ec7940_1604_1_547 p) (ec7940_1604_1_633 p) (ec7940_1604_1_657 p) (ec7940_1604_1_906 p) (ec7940_1604_1_520 p) (ec7940_1604_1_553 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec7940_1604_1_547 p) (ec7940_1604_1_633 p) ec7940_1604_1_69 (ec7940_1604_1_633 p) (ec7940_1604_1_637 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec7940_1604_1_547 p) (ec7940_1604_1_512 p) (ec7940_1604_1_657 p) (ec7940_1604_1_633 p) (ec7940_1604_1_906 p) (ec7940_1604_1_553 p) (ec7940_1604_1_520 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec7940_1604_1_547 p) ec7940_1604_1_69 (ec7940_1604_1_633 p) (ec7940_1604_1_633 p) (ec7940_1604_1_641 p)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec7940_1604_1_853 p)) (ec7940_1604_1_404 p)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe (ec7940_1604_1_853 p) (ec7940_1604_1_862 p) (ec7940_1604_1_555 p (ec7940_1604_1_512 p) (ec7940_1604_1_540 p) (ec7940_1604_1_853 p) (ec7940_1604_1_862 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec7940_1604_1_605 p (ec7940_1604_1_512 p)) (ec7940_1604_1_853 p) (ec7940_1604_1_908 p) (ec7940_1604_1_550 p (ec7940_1604_1_512 p) (ec7940_1604_1_658 p) (ec7940_1604_1_633 p) (ec7940_1604_1_908 p) (ec7940_1604_1_549 p) (ec7940_1604_1_520 p) (ec7940_1604_1_611 p (ec7940_1604_1_633 p) (ec7940_1604_1_633 p) (ec7940_1604_1_641 p))) (ec7940_1604_1_518 p (ec7940_1604_1_536 p) (ec7940_1604_1_633 p) (ec7940_1604_1_658 p) (ec7940_1604_1_908 p) (ec7940_1604_1_520 p) (ec7940_1604_1_549 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec7940_1604_1_536 p) (ec7940_1604_1_633 p) ec7940_1604_1_69 (ec7940_1604_1_633 p) (ec7940_1604_1_637 p)))) (ec7940_1604_1_871 p) (ec7940_1604_1_440 p))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec7940_1604_1_1032 p) (ec7940_1604_1_862 p) (ec7940_1604_1_792 p) ec7940_1604_1_90 ec7940_1604_1_187 (ec7940_1604_1_1033 p (nat_lit 1) (ec7940_1604_1_862 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec7940_1604_1_1193 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec7940_1604_1_1032 p) (ec7940_1604_1_781 p) ec7940_1604_1_166 (nat_lit 2) (ec7940_1604_1_1034 p ec7940_1604_1_13 (ec7940_1604_1_781 p) (ec7940_1604_1_890 p) (ec7940_1604_1_1035 p))) (ec7940_1604_1_555 p (ec7940_1604_1_540 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec7940_1604_1_400 p)) (ec7940_1604_1_862 p) (ec7940_1604_1_792 p) (ec7940_1604_1_871 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.scale (ec7940_1604_1_536 p) (nat_lit 2) (ec7940_1604_1_400 p) (ec7940_1604_1_781 p) (ec7940_1604_1_786 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec7940_1604_1_540 p) (ec7940_1604_1_400 p) Bool.false (nat_lit 2) (nat_lit 0) (ec7940_1604_1_577 p)))))

private theorem ec7940_1604_1_1831 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), Not (@LE.le Real Real.instLE (ec7940_1604_1_836 p) (ec7940_1604_1_348 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1604_1_536 p) (ec7940_1604_1_400 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1604_1_536 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1604_1_400 p))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (h : Not (@LE.le Real Real.instLE (ec7940_1604_1_836 p) (ec7940_1604_1_348 p))) ↦ (ec7940_1604_1_770 p).2.2.2.2.2.1 (ec7940_1604_1_1830 p h)

private theorem ec7940_1604_1_1832 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), Not (@LE.le Real Real.instLE (ec7940_1604_1_836 p) (ec7940_1604_1_348 p)) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec7940_1604_1_822 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (h : Not (@LE.le Real Real.instLE (ec7940_1604_1_836 p) (ec7940_1604_1_348 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec7940_1604_1_799 p) (ec7940_1604_1_822 p) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec7940_1604_1_781 p) (ec7940_1604_1_799 p) (ec7940_1604_1_1830 p h) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe (ec7940_1604_1_781 p) (ec7940_1604_1_799 p) (ec7940_1604_1_1177 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe (ec7940_1604_1_799 p) (ec7940_1604_1_822 p) (ec7940_1604_1_1294 p))

private theorem ec7940_1604_1_1833 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), Not (@LE.le Real Real.instLE (ec7940_1604_1_836 p) (ec7940_1604_1_348 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1604_1_655 p) (ec7940_1604_1_326 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1604_1_655 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1604_1_326 p))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (h : Not (@LE.le Real Real.instLE (ec7940_1604_1_836 p) (ec7940_1604_1_348 p))) ↦ (ec7940_1604_1_808 p).2.2.2.2.1 (ec7940_1604_1_1832 p h)

private theorem ec7940_1604_1_1835 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), Not (@LE.le Real Real.instLE (ec7940_1604_1_836 p) (ec7940_1604_1_348 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1604_1_76 p) (ec7940_1604_1_536 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1604_1_76 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1604_1_536 p))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (h : Not (@LE.le Real Real.instLE (ec7940_1604_1_836 p) (ec7940_1604_1_348 p))) ↦ (ec7940_1604_1_635 p).2.2.2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec7940_1604_1_655 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec7940_1604_1_655 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec7940_1604_1_822 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.skipGuard (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec7940_1604_1_655 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec7940_1604_1_326 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec7940_1604_1_822 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec7940_1604_1_808 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec7940_1604_1_301 p) (ec7940_1604_1_326 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec7940_1604_1_276 p)).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe (ec7940_1604_1_301 p) (ec7940_1604_1_326 p) (ec7940_1604_1_152 p)))) (ec7940_1604_1_1832 p h)))

private theorem ec7940_1604_1_1836 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), Not (@LE.le Real Real.instLE (ec7940_1604_1_836 p) (ec7940_1604_1_348 p)) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec7940_1604_1_65 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (h : Not (@LE.le Real Real.instLE (ec7940_1604_1_836 p) (ec7940_1604_1_348 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec7940_1604_1_65 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec7940_1604_1_65 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec7940_1604_1_742 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ((ec7940_1604_1_689 p (ec7940_1604_1_65 p)).2.2.2.2.2.1 ((ec7940_1604_1_635 p).1 (ec7940_1604_1_39 p) (ec7940_1604_1_1097 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 20) ec7940_1604_1_42 (ec7940_1604_1_993 p) (Nat.add ec7940_1604_1_154 ec7940_1604_1_304) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec7940_1604_1_742 p) (nat_lit 0) (ec7940_1604_1_63 ec7940_1604_1_24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec7940_1604_1_1002 p)) (ec7940_1604_1_1003 p ec7940_1604_1_24 (ec7940_1604_1_742 p) (ec7940_1604_1_842 p) (ec7940_1604_1_1005 p)) (nat_lit 3) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec7940_1604_1_1002 p) ec7940_1604_1_154 ec7940_1604_1_304 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec7940_1604_1_1002 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec7940_1604_1_822 p) (nat_lit 0) ec7940_1604_1_85 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec7940_1604_1_1002 p)) (ec7940_1604_1_1004 p (nat_lit 1) (ec7940_1604_1_822 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec7940_1604_1_1188 p)) (ec7940_1604_1_1832 p h)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec7940_1604_1_1002 p) (ec7940_1604_1_822 p) (ec7940_1604_1_752 p) ec7940_1604_1_102 ec7940_1604_1_190 (ec7940_1604_1_1003 p (nat_lit 1) (ec7940_1604_1_822 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec7940_1604_1_1188 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec7940_1604_1_1002 p) (ec7940_1604_1_742 p) ec7940_1604_1_155 (nat_lit 4) (ec7940_1604_1_1004 p ec7940_1604_1_24 (ec7940_1604_1_742 p) (ec7940_1604_1_842 p) (ec7940_1604_1_1005 p))) (ec7940_1604_1_668 p (ec7940_1604_1_326 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec7940_1604_1_65 p)) (ec7940_1604_1_822 p) (ec7940_1604_1_752 p) (ec7940_1604_1_829 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.scale (ec7940_1604_1_655 p) (nat_lit 4) (ec7940_1604_1_65 p) (ec7940_1604_1_742 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec7940_1604_1_742 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec7940_1604_1_326 p) (ec7940_1604_1_65 p) Bool.false (nat_lit 4) (nat_lit 0) (ec7940_1604_1_356 p)))))))

private theorem ec7940_1604_1_1837 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), Not (@LE.le Real Real.instLE (ec7940_1604_1_836 p) (ec7940_1604_1_348 p)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1604_1_65 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1604_1_105 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (h : Not (@LE.le Real Real.instLE (ec7940_1604_1_836 p) (ec7940_1604_1_348 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec7940_1604_1_65 p) (ec7940_1604_1_105 p) (ec7940_1604_1_26 p).2.1 (ec7940_1604_1_1836 p h)

private theorem ec7940_1604_1_1838 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), Not (@LE.le Real Real.instLE (ec7940_1604_1_836 p) (ec7940_1604_1_348 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1604_1_326 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1604_1_65 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 4) (nat_lit 1))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (h : Not (@LE.le Real Real.instLE (ec7940_1604_1_836 p) (ec7940_1604_1_348 p))) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec7940_1604_1_326 p) (ec7940_1604_1_65 p) Bool.false (nat_lit 4) (nat_lit 1) (ec7940_1604_1_356 p) ((by decide +kernel))).1 (ec7940_1604_1_1836 p h)

private theorem ec7940_1604_1_1839 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), Not (@LE.le Real Real.instLE (ec7940_1604_1_836 p) (ec7940_1604_1_348 p)) → False :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (h : Not (@LE.le Real Real.instLE (ec7940_1604_1_836 p) (ec7940_1604_1_348 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 19366388) ec7940_1604_1_323 (ec7940_1604_1_1066 p) (Nat.add ec7940_1604_1_1132 ec7940_1604_1_1187) (ec7940_1604_1_1491 p (ec7940_1604_1_1450 p (ec7940_1604_1_1089 p ec7940_1604_1_755 ec7940_1604_1_1046 Bool.false Bool.true (ec7940_1604_1_1094 p ec7940_1604_1_744 Bool.false (nat_lit 95999) (ec7940_1604_1_1087 p ec7940_1604_1_181 (ec7940_1604_1_113 p) ec7940_1604_1_457 ec7940_1604_1_473 (ec7940_1604_1_1083 p ec7940_1604_1_201 ec7940_1604_1_181 ec7940_1604_1_772 (ec7940_1604_1_1287 p)) (ec7940_1604_1_1081 p ec7940_1604_1_263 (ec7940_1604_1_113 p) ec7940_1604_1_898 (ec7940_1604_1_1250 p)) (ec7940_1604_1_1219 p))) (ec7940_1604_1_1089 p ec7940_1604_1_784 ec7940_1604_1_922 Bool.true Bool.false (ec7940_1604_1_1094 p ec7940_1604_1_768 Bool.true (nat_lit 95999) (ec7940_1604_1_1090 p (ec7940_1604_1_113 p) (ec7940_1604_1_129 p) ec7940_1604_1_479 ec7940_1604_1_509 (ec7940_1604_1_1083 p ec7940_1604_1_263 (ec7940_1604_1_113 p) ec7940_1604_1_898 (ec7940_1604_1_1250 p)) (ec7940_1604_1_1236 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLt Bool.false Bool.false Bool.false (nat_lit 0) (nat_lit 0) (ec7940_1604_1_81 p) (ec7940_1604_1_76 p) (ec7940_1604_1_1218 p) (ec7940_1604_1_1775 p (ec7940_1604_1_1284 p ec7940_1604_1_1288 ec7940_1604_1_1297 Bool.true Bool.true (ec7940_1604_1_1284 p ec7940_1604_1_1213 ec7940_1604_1_1231 Bool.true Bool.false (ec7940_1604_1_1284 p ec7940_1604_1_1164 ec7940_1604_1_1179 Bool.true Bool.false (ec7940_1604_1_1284 p ec7940_1604_1_1045 ec7940_1604_1_1021 Bool.false Bool.true (ec7940_1604_1_1280 p ec7940_1604_1_1039 Bool.false (nat_lit 16777215999) (ec7940_1604_1_1569 p (ec7940_1604_1_1829_q846 p h))) (ec7940_1604_1_1810 p)) (ec7940_1604_1_1817 p)) (ec7940_1604_1_1821 p)) (ec7940_1604_1_1284 p ec7940_1604_1_1246 ec7940_1604_1_1248 Bool.true Bool.true (ec7940_1604_1_1284 p ec7940_1604_1_1195 ec7940_1604_1_1211 Bool.true Bool.false (ec7940_1604_1_1749 p (ec7940_1604_1_1284 p ec7940_1604_1_1048 ec7940_1604_1_1071 Bool.true Bool.true (ec7940_1604_1_1280 p ec7940_1604_1_1044 Bool.true (nat_lit 16777215999) (ec7940_1604_1_1557 p (ec7940_1604_1_1826 p h))) (ec7940_1604_1_1791 p))) (ec7940_1604_1_1284 p ec7940_1604_1_1135 ec7940_1604_1_1180 Bool.false Bool.false (ec7940_1604_1_1280 p ec7940_1604_1_1134 Bool.false (nat_lit 16777215999) (ec7940_1604_1_1489 p (ec7940_1604_1_1828 p h))) (ec7940_1604_1_1284 p ec7940_1604_1_1098 ec7940_1604_1_1069 Bool.false Bool.false (ec7940_1604_1_1280 p ec7940_1604_1_1095 Bool.false (nat_lit 16777215999) (ec7940_1604_1_1767 p (ec7940_1604_1_1831 p h))) (ec7940_1604_1_1280 p ec7940_1604_1_1067 Bool.false (nat_lit 16777215999) (ec7940_1604_1_1788 p (ec7940_1604_1_1833 p h)))))) (ec7940_1604_1_1284 p ec7940_1604_1_1199 ec7940_1604_1_1207 Bool.false Bool.true (ec7940_1604_1_1284 p ec7940_1604_1_1063 ec7940_1604_1_1175 Bool.false Bool.false (ec7940_1604_1_1280 p ec7940_1604_1_1058 Bool.false (nat_lit 16777215999) (ec7940_1604_1_1793 p (ec7940_1604_1_1838 p h))) (ec7940_1604_1_1284 p ec7940_1604_1_1112 ec7940_1604_1_980 Bool.false Bool.false (ec7940_1604_1_1280 p ec7940_1604_1_1111 Bool.false (nat_lit 16777215999) (ec7940_1604_1_1721 p (ec7940_1604_1_1835 p h))) (ec7940_1604_1_1280 p ec7940_1604_1_975 Bool.false (nat_lit 16777215999) (ec7940_1604_1_1728 p (ec7940_1604_1_1837 p h))))) (ec7940_1604_1_1284 p ec7940_1604_1_1167 ec7940_1604_1_1146 Bool.true Bool.true (ec7940_1604_1_1284 p ec7940_1604_1_1076 ec7940_1604_1_973 Bool.false Bool.true (ec7940_1604_1_1280 p ec7940_1604_1_1074 Bool.false (nat_lit 16777215999) (ec7940_1604_1_1787 p (ec7940_1604_1_1834_q846 p h))) (ec7940_1604_1_1780 p)) (ec7940_1604_1_1819 p))))))))) (ec7940_1604_1_1094 p ec7940_1604_1_917 Bool.false (nat_lit 6399) (ec7940_1604_1_1087 p (ec7940_1604_1_363 p) (ec7940_1604_1_149 p ec7940_1604_1_335) ec7940_1604_1_523 ec7940_1604_1_741 (ec7940_1604_1_1083 p ec7940_1604_1_308 (ec7940_1604_1_363 p) (ec7940_1604_1_1001 p) (ec7940_1604_1_1085 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec7940_1604_1_1082 p) (ec7940_1604_1_129 p) ec7940_1604_1_335 ec7940_1604_1_509 ec7940_1604_1_417 (ec7940_1604_1_1236 p) (ec7940_1604_1_1117 p (nat_lit 8) (ec7940_1604_1_1302 p))) (ec7940_1604_1_405 p (ec7940_1604_1_76 p) (ec7940_1604_1_1225 p) (ec7940_1604_1_1699 p (ec7940_1604_1_1824 p (ec7940_1604_1_1265 p ec7940_1604_1_1239 ec7940_1604_1_1237 Bool.true Bool.true (ec7940_1604_1_1265 p ec7940_1604_1_1189 ec7940_1604_1_1202 Bool.true Bool.false (ec7940_1604_1_1718 p (ec7940_1604_1_1265 p ec7940_1604_1_1040 ec7940_1604_1_1012 Bool.true Bool.false (ec7940_1604_1_1266 p ec7940_1604_1_1031 Bool.true (nat_lit 419430399) (ec7940_1604_1_1449 p (ec7940_1604_1_1826 p h))) (ec7940_1604_1_1266 p ec7940_1604_1_1008 Bool.false (nat_lit 419430399) (ec7940_1604_1_1799 p (ec7940_1604_1_1828 p h))))) (ec7940_1604_1_1265 p ec7940_1604_1_1093 ec7940_1604_1_1174 Bool.false Bool.false (ec7940_1604_1_1266 p ec7940_1604_1_1080 Bool.false (nat_lit 419430399) (ec7940_1604_1_1725 p (ec7940_1604_1_1831 p h))) (ec7940_1604_1_1265 p ec7940_1604_1_1065 ec7940_1604_1_1057 Bool.false Bool.false (ec7940_1604_1_1266 p ec7940_1604_1_1061 Bool.false (nat_lit 419430399) (ec7940_1604_1_1766 p (ec7940_1604_1_1833 p h))) (ec7940_1604_1_1266 p ec7940_1604_1_1056 Bool.false (nat_lit 419430399) (ec7940_1604_1_1772 p (ec7940_1604_1_1838 p h)))))) (ec7940_1604_1_1265 p ec7940_1604_1_1194 ec7940_1604_1_1192 Bool.false Bool.true (ec7940_1604_1_1265 p ec7940_1604_1_1107 ec7940_1604_1_1130 Bool.false Bool.false (ec7940_1604_1_1266 p ec7940_1604_1_1106 Bool.false (nat_lit 419430399) (ec7940_1604_1_1615 p (ec7940_1604_1_1835 p h))) (ec7940_1604_1_1265 p ec7940_1604_1_972 ec7940_1604_1_955 Bool.false Bool.false (ec7940_1604_1_1266 p ec7940_1604_1_963 Bool.false (nat_lit 419430399) (ec7940_1604_1_1700 p (ec7940_1604_1_1837 p h))) (ec7940_1604_1_1266 p ec7940_1604_1_950 Bool.false (nat_lit 419430399) (ec7940_1604_1_1704 p (ec7940_1604_1_1829_q846 p h))))) (ec7940_1604_1_1265 p ec7940_1604_1_1073 ec7940_1604_1_1140 Bool.false Bool.true (ec7940_1604_1_1266 p ec7940_1604_1_1070 Bool.false (nat_lit 419430399) (ec7940_1604_1_1755 p (ec7940_1604_1_1834_q846 p h))) (ec7940_1604_1_1813 p))))))))))))) ((by decide +kernel))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
private theorem leaves_bound_q846_oai :
    ((p.base ^ (7 * rounds p + 13) * (total p).deg : ℕ) : ℝ) ≤ Real.exp ((p.B : ℝ) ^ 30) := by
  change ((p.base ^ (7 * rounds p + 13) * (2 * p.k) : ℕ) : ℝ) ≤ _
  exact (@Classical.byContradiction (@LE.le Real Real.instLE (ec7940_1604_1_836 p) (ec7940_1604_1_348 p)) (ec7940_1604_1_1839 p))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula
end
end

theorem solution : type_of% @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.leaves_bound_q846_oai := @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.leaves_bound_q846_oai
