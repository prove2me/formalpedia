-- Prove2me | solution 1 for OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.ec7940_4806_1_509_q846
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T15:52:04.66161+00:00
-- url     : https://prove2.me/submissions/b1a99c96-9b02-4cdd-9630-714f358d8628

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
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

theorem pow_rules (b : Bool) (x : ℝ) (n : ℕ) :
    (0 ≤ x → 0 ≤ x ^ n) ∧ (0 < x → 0 < x ^ n) ∧
    L b (x ^ n) = (n : ℝ) * L b x ∧
    ((n : ℝ) ≤ 0 → x ^ n = 1) ∧
    (0 ≤ x → x ≤ 0 → 0 < (n : ℝ) → x ^ n = 0) := by
  refine ⟨fun h => pow_nonneg h _, fun h => pow_pos h _, ?_, ?_, ?_⟩
  · rw [L_eq, L_eq, Real.log_pow, mul_div_assoc]
  · simp +contextual
  · intro h k l
    rw [le_antisymm k h, zero_pow (Nat.cast_pos.mp l).ne']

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

noncomputable section
section
namespace OAI.NumberTheory.Transcendence.Arith.Scl.Asym
open Filter Asymptotics

universe u v w

variable (b : Bool) (t : ℝ) (n : ℕ)

theorem realNLt (a b : ℝ) (h : ¬a < b) : b ≤ a := le_of_not_gt h
theorem natNLt (a b : ℕ) (h : ¬a < b) : (b : ℝ) ≤ a := natLe b a (le_of_not_gt h)

end OAI.NumberTheory.Transcendence.Arith.Scl.Asym
end
end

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

private theorem ec7940_839_1_53 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec7940_839_1_28) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec7940_839_1_28 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec7940_839_1_28 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_839_1_28 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec7940_839_1_28

private theorem ec7940_839_1_54 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec7940_839_1_28) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec7940_839_1_28 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec7940_839_1_28 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec7940_839_1_28 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec7940_839_1_28 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec7940_839_1_28

private theorem ec7940_839_1_55 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec7940_839_1_28), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec7940_839_1_28 s ec7940_839_1_28 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec7940_839_1_28

private theorem ec7940_839_1_64 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec7940_839_1_28) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec7940_839_1_28 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec7940_839_1_28 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_839_1_28 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec7940_839_1_28

private theorem ec7940_839_1_66 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec7940_839_1_28) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec7940_839_1_28 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec7940_839_1_28 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec7940_839_1_28

private theorem ec7940_839_1_68 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_839_1_42 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec7940_839_1_42 p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_839_1_42 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec7940_839_1_42 p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec7940_839_1_42 p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_839_1_42 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_839_1_42 p) → @LE.le Real Real.instLE (ec7940_839_1_42 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec7940_839_1_42 p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec7940_839_1_42 p)

private theorem ec7940_839_1_107 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (ec7940_839_1_11 p)) (@Nat.cast Real Real.instNatCast (ec7940_839_1_14 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (ec7940_839_1_11 p) (ec7940_839_1_14 p) (ec7940_839_1_23 p).1

private theorem ec7940_839_1_114 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast ec7940_839_1_26) (@Nat.cast Real Real.instNatCast (ec7940_839_1_11 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe ec7940_839_1_26 (ec7940_839_1_11 p) (ec7940_839_1_16 p).1

private theorem ec7940_839_1_121 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_839_1_42 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec7940_839_1_42 p) ec7940_839_1_30)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec7940_839_1_42 p) ec7940_839_1_30)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec7940_839_1_30 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_839_1_42 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_839_1_42 p) → @LE.le Real Real.instLE (ec7940_839_1_42 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec7940_839_1_42 p) ec7940_839_1_30) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ (ec7940_839_1_68 p ec7940_839_1_30 ((by decide +kernel))).2

private theorem ec7940_839_1_126 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (ec7940_839_1_120 p) (ec7940_839_1_14 p))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec7940_839_1_120 p)) (@Nat.cast Real Real.instNatCast (ec7940_839_1_14 p))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul (ec7940_839_1_120 p) (ec7940_839_1_14 p)

private theorem ec7940_839_1_142 :
    @Eq Real ec7940_839_1_137 (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec7940_839_1_137 (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single ec7940_839_1_137

private theorem ec7940_839_1_156 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec7940_839_1_75) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1000000) ec7940_839_1_46)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec7940_839_1_75 ec7940_839_1_46 Bool.false (nat_lit 1000000) (nat_lit 0) ec7940_839_1_37

private theorem ec7940_839_1_157 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (ec7940_839_1_149 p) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_839_1_149 p) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec7940_839_1_149 p)

private theorem ec7940_839_1_165 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) ec7940_839_1_30 (ec7940_839_1_135 p))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast ec7940_839_1_30) (ec7940_839_1_135 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow ec7940_839_1_30 (ec7940_839_1_135 p)

private theorem ec7940_839_1_176 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec7940_839_1_69 → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec7940_839_1_69 (ec7940_839_1_135 p))) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec7940_839_1_69 (ec7940_839_1_135 p))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec7940_839_1_135 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec7940_839_1_69))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (ec7940_839_1_135 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec7940_839_1_69 (ec7940_839_1_135 p)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec7940_839_1_69 → @LE.le Real Real.instLE ec7940_839_1_69 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec7940_839_1_135 p)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec7940_839_1_69 (ec7940_839_1_135 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.pow_rules Bool.false ec7940_839_1_69 (ec7940_839_1_135 p)).2

private theorem ec7940_839_1_177 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec7940_839_1_34 ec7940_839_1_154 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec7940_839_1_34 ec7940_839_1_154) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_839_1_34 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4000004) ec7940_839_1_34 ec7940_839_1_154

private theorem ec7940_839_1_181 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec7940_839_1_34 ec7940_839_1_154 ec7940_839_1_34 ec7940_839_1_154 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000004) ec7940_839_1_34 ec7940_839_1_154

private theorem ec7940_839_1_184 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec7940_839_1_34 ec7940_839_1_154 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec7940_839_1_34 ec7940_839_1_154) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_839_1_34 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4000004) ec7940_839_1_34 ec7940_839_1_154

private theorem ec7940_839_1_185 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) ec7940_839_1_30 (ec7940_839_1_163 p))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast ec7940_839_1_30) (@Nat.cast Real Real.instNatCast (ec7940_839_1_163 p))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul ec7940_839_1_30 (ec7940_839_1_163 p)

private theorem ec7940_839_1_230 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec7940_839_1_28 ec7940_839_1_197 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec7940_839_1_28 ec7940_839_1_197) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_839_1_28 d) :=
  ec7940_839_1_53 ec7940_839_1_197

private theorem ec7940_839_1_232 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec7940_839_1_28 ec7940_839_1_197 ec7940_839_1_28 ec7940_839_1_197 :=
  ec7940_839_1_55 ec7940_839_1_197

private theorem ec7940_839_1_234 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec7940_839_1_28 ec7940_839_1_197 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec7940_839_1_28 ec7940_839_1_197) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_839_1_28 d) :=
  ec7940_839_1_64 ec7940_839_1_197

private theorem ec7940_839_1_241 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec7940_839_1_33 ec7940_839_1_203 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676) ec7940_839_1_33 ec7940_839_1_203) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_839_1_33 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 676) ec7940_839_1_33 ec7940_839_1_203

private theorem ec7940_839_1_242 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec7940_839_1_33 ec7940_839_1_203 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676) ec7940_839_1_33 ec7940_839_1_203) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_839_1_33 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 676) ec7940_839_1_33 ec7940_839_1_203

private theorem ec7940_839_1_244 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1352) ec7940_839_1_31 ec7940_839_1_204 ec7940_839_1_31 ec7940_839_1_204 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1352) ec7940_839_1_31 ec7940_839_1_204

private theorem ec7940_839_1_245 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1352) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1352) ec7940_839_1_31 ec7940_839_1_204 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1352) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1352) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1352) ec7940_839_1_31 ec7940_839_1_204) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_839_1_31 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1352) ec7940_839_1_31 ec7940_839_1_204

private theorem ec7940_839_1_246 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1352) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1352) ec7940_839_1_31 ec7940_839_1_204 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1352) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1352) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1352) ec7940_839_1_31 ec7940_839_1_204) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_839_1_31 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1352) ec7940_839_1_31 ec7940_839_1_204

private theorem ec7940_839_1_247 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec7940_839_1_33 ec7940_839_1_203 ec7940_839_1_33 ec7940_839_1_203 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 676) ec7940_839_1_33 ec7940_839_1_203

private theorem ec7940_839_1_249 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec7940_839_1_240 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec7940_839_1_240 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec7940_839_1_240

private theorem ec7940_839_1_251 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec7940_839_1_240 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec7940_839_1_240 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec7940_839_1_240

private theorem ec7940_839_1_255 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec7940_839_1_240 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec7940_839_1_240 y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec7940_839_1_240 (Nat.add k l) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec7940_839_1_240

private theorem ec7940_839_1_260 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec7940_839_1_69 (ec7940_839_1_169 p)) (ec7940_839_1_169 p) Bool.false (nat_lit 2) (nat_lit 1) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec7940_839_1_69 (ec7940_839_1_169 p) Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec7940_839_1_30)

private theorem ec7940_839_1_261 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec7940_839_1_137 → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_839_1_153 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec7940_839_1_137 (ec7940_839_1_153 p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec7940_839_1_137 → @LT.lt Real Real.instLT (ec7940_839_1_153 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec7940_839_1_137 (ec7940_839_1_153 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT ec7940_839_1_137 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_839_1_153 p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec7940_839_1_137 (ec7940_839_1_153 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT ec7940_839_1_137 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec7940_839_1_153 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec7940_839_1_137 (ec7940_839_1_153 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec7940_839_1_137 → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_839_1_153 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec7940_839_1_137 (ec7940_839_1_153 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec7940_839_1_137 → @LE.le Real Real.instLE (ec7940_839_1_153 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec7940_839_1_137 (ec7940_839_1_153 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE ec7940_839_1_137 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_839_1_153 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec7940_839_1_137 (ec7940_839_1_153 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE ec7940_839_1_137 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec7940_839_1_153 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec7940_839_1_137 (ec7940_839_1_153 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec7940_839_1_137 → @LE.le Real Real.instLE ec7940_839_1_137 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec7940_839_1_137 (ec7940_839_1_153 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_839_1_153 p) → @LE.le Real Real.instLE (ec7940_839_1_153 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec7940_839_1_137 (ec7940_839_1_153 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec7940_839_1_137 (ec7940_839_1_153 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec7940_839_1_137 (ec7940_839_1_153 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec7940_839_1_137) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_839_1_153 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec7940_839_1_137 (ec7940_839_1_153 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec7940_839_1_137 (ec7940_839_1_153 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec7940_839_1_137) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_839_1_153 p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false ec7940_839_1_137 (ec7940_839_1_153 p)

private theorem ec7940_839_1_326 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec7940_839_1_34 ec7940_839_1_154 ec7940_839_1_7 ec7940_839_1_98 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000004) ec7940_839_1_34 ec7940_839_1_154 ec7940_839_1_7 ec7940_839_1_75 ec7940_839_1_98 ec7940_839_1_181

private theorem ec7940_839_1_329 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec7940_839_1_28 (ec7940_839_1_323 p) ec7940_839_1_28 (ec7940_839_1_323 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_55 (ec7940_839_1_323 p)

private theorem ec7940_839_1_330 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec7940_839_1_28 (ec7940_839_1_323 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec7940_839_1_28 (ec7940_839_1_323 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_839_1_28 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_64 (ec7940_839_1_323 p)

private theorem ec7940_839_1_332 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec7940_839_1_28 (ec7940_839_1_323 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec7940_839_1_28 (ec7940_839_1_323 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_839_1_28 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_53 (ec7940_839_1_323 p)

private theorem ec7940_839_1_369 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec7940_839_1_28 ec7940_839_1_197 ec7940_839_1_12 ec7940_839_1_104 :=
  ec7940_839_1_66 ec7940_839_1_197 ec7940_839_1_12 ec7940_839_1_129 ec7940_839_1_104 ec7940_839_1_232

private theorem ec7940_839_1_373 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec7940_839_1_33 ec7940_839_1_203 ec7940_839_1_8 ec7940_839_1_99 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 676) ec7940_839_1_33 ec7940_839_1_203 ec7940_839_1_8 ec7940_839_1_137 ec7940_839_1_99 ec7940_839_1_247

private theorem ec7940_839_1_374 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1352) ec7940_839_1_31 ec7940_839_1_204 ec7940_839_1_2 ec7940_839_1_101 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1352) ec7940_839_1_31 ec7940_839_1_204 ec7940_839_1_2 ec7940_839_1_137 ec7940_839_1_101 ec7940_839_1_244

private theorem ec7940_839_1_405 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1352) ec7940_839_1_31 ec7940_839_1_204) ec7940_839_1_46 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_839_1_31 (nat_lit 1)) :=
  ec7940_839_1_245 (nat_lit 1) ec7940_839_1_46 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1352)) ec7940_839_1_374

private theorem ec7940_839_1_423 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec7940_839_1_28 (ec7940_839_1_323 p) ec7940_839_1_12 (ec7940_839_1_269 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_66 (ec7940_839_1_323 p) ec7940_839_1_12 (ec7940_839_1_169 p) (ec7940_839_1_269 p) (ec7940_839_1_329 p)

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

private theorem ec7940_839_1_450 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_839_1_446 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_839_1_446 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_446 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec7940_839_1_446 p)

private theorem ec7940_839_1_451 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_839_1_446 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_839_1_446 p) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_446 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec7940_839_1_446 p)

private theorem ec7940_839_1_452 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_839_1_446 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec7940_839_1_446 p)

private theorem ec7940_839_1_453 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_839_1_446 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_839_1_446 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_839_1_446 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec7940_839_1_446 p)

private theorem ec7940_839_1_454 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_839_1_446 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_839_1_446 p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_446 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec7940_839_1_446 p)

private theorem ec7940_839_1_455 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_839_1_446 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_839_1_446 p) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_839_1_446 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec7940_839_1_446 p)

private theorem ec7940_839_1_456 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_839_1_446 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_839_1_446 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec7940_839_1_446 p)

private theorem ec7940_839_1_460 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_839_1_446 p) ec7940_839_1_137 ec7940_839_1_196 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_839_1_446 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec7940_839_1_137) (Nat.mul n ec7940_839_1_196) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_456 p ec7940_839_1_137 ec7940_839_1_196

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

private theorem ec7940_839_1_474 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_839_1_470 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_839_1_470 p) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_470 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec7940_839_1_470 p)

private theorem ec7940_839_1_475 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_839_1_470 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_839_1_470 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec7940_839_1_470 p)

private theorem ec7940_839_1_476 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_839_1_470 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_839_1_470 p) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_839_1_470 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec7940_839_1_470 p)

private theorem ec7940_839_1_477 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_839_1_470 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_839_1_470 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_470 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec7940_839_1_470 p)

private theorem ec7940_839_1_478 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_470 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_470 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec7940_839_1_470 p)

private theorem ec7940_839_1_479 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_839_1_470 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_839_1_470 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec7940_839_1_470 p)

private theorem ec7940_839_1_480 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_839_1_470 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_839_1_470 p) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_470 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec7940_839_1_470 p)

private theorem ec7940_839_1_481 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_839_1_470 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_839_1_470 p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_470 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec7940_839_1_470 p)

private theorem ec7940_839_1_482 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_470 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_470 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_470 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec7940_839_1_470 p)

private theorem ec7940_839_1_483 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec7940_839_1_75 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4000004) ec7940_839_1_34 ec7940_839_1_154 (Nat.add ec7940_839_1_112 ec7940_839_1_132) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec7940_839_1_75 (nat_lit 0) (ec7940_839_1_38 ec7940_839_1_7) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec7940_839_1_178) (ec7940_839_1_184 ec7940_839_1_7 ec7940_839_1_75 ec7940_839_1_98 ec7940_839_1_181) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec7940_839_1_178 ec7940_839_1_112 ec7940_839_1_132 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec7940_839_1_178 ec7940_839_1_81 Bool.true (nat_lit 999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec7940_839_1_178 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec7940_839_1_46 (nat_lit 0) ec7940_839_1_49 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec7940_839_1_178) (ec7940_839_1_177 (nat_lit 1) ec7940_839_1_46 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec7940_839_1_326) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec7940_839_1_178 ec7940_839_1_73 ec7940_839_1_75 ec7940_839_1_80 ec7940_839_1_94 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec7940_839_1_178 ec7940_839_1_46 ec7940_839_1_61 (nat_lit 1000000) (ec7940_839_1_184 (nat_lit 1) ec7940_839_1_46 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec7940_839_1_326)) (ec7940_839_1_177 ec7940_839_1_7 ec7940_839_1_75 ec7940_839_1_98 ec7940_839_1_181) ec7940_839_1_156))

private theorem ec7940_839_1_484 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec7940_839_1_45 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec7940_839_1_75 (ec7940_839_1_45 p) ec7940_839_1_483 (ec7940_839_1_114 p)

private theorem ec7940_839_1_485 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_839_1_470 p) ec7940_839_1_46 ec7940_839_1_237 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_839_1_470 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec7940_839_1_46) (Nat.mul n ec7940_839_1_237) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_479 p ec7940_839_1_46 ec7940_839_1_237

private theorem ec7940_839_1_486 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec7940_839_1_42 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec7940_839_1_45 p) (ec7940_839_1_42 p) (ec7940_839_1_484 p) (ec7940_839_1_107 p)

private theorem ec7940_839_1_489 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec7940_839_1_39 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec7940_839_1_150 p) (ec7940_839_1_39 p) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec7940_839_1_151 p) (ec7940_839_1_150 p) ((ec7940_839_1_68 p ec7940_839_1_27 ((by decide +kernel))).2.1 (ec7940_839_1_486 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec7940_839_1_150 p) (ec7940_839_1_151 p) (ec7940_839_1_18 p ec7940_839_1_27))) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (ec7940_839_1_133 p) (ec7940_839_1_5 p) (ec7940_839_1_23 p).2.1)

private theorem ec7940_839_1_490 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (ec7940_839_1_218 p) (ec7940_839_1_276 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist ec7940_839_1_137 (ec7940_839_1_149 p) (ec7940_839_1_153 p) (ec7940_839_1_218 p) (ec7940_839_1_276 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec7940_839_1_168 (ec7940_839_1_149 p)) (ec7940_839_1_218 p) (ec7940_839_1_303 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge ec7940_839_1_137 (ec7940_839_1_149 p) ec7940_839_1_192 (ec7940_839_1_200 p) (ec7940_839_1_303 p) ec7940_839_1_142 (ec7940_839_1_157 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL ec7940_839_1_137 ec7940_839_1_46 (ec7940_839_1_200 p) (ec7940_839_1_200 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec7940_839_1_200 p)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec7940_839_1_149 p) ec7940_839_1_137 (ec7940_839_1_200 p) ec7940_839_1_192 (ec7940_839_1_303 p) (ec7940_839_1_157 p) ec7940_839_1_142 (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR ec7940_839_1_137 (ec7940_839_1_200 p) ec7940_839_1_46 (ec7940_839_1_200 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec7940_839_1_200 p))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec7940_839_1_276 p)) (ec7940_839_1_18 p ec7940_839_1_30)

private theorem ec7940_839_1_491 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec7940_839_1_221 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec7940_839_1_220 p) (ec7940_839_1_221 p) ((ec7940_839_1_176 p).1 (ec7940_839_1_54 ec7940_839_1_197 (Nat.add ec7940_839_1_110 ec7940_839_1_130) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec7940_839_1_129 (nat_lit 0) ec7940_839_1_92 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec7940_839_1_229) (ec7940_839_1_234 ec7940_839_1_12 ec7940_839_1_129 ec7940_839_1_104 ec7940_839_1_232) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec7940_839_1_229 ec7940_839_1_110 ec7940_839_1_130 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec7940_839_1_229 ec7940_839_1_86 Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec7940_839_1_229 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec7940_839_1_46 (nat_lit 0) ec7940_839_1_58 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec7940_839_1_229) (ec7940_839_1_230 (nat_lit 1) ec7940_839_1_46 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) ec7940_839_1_369) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec7940_839_1_229 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec7940_839_1_46) ec7940_839_1_129 ec7940_839_1_93 ec7940_839_1_95 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec7940_839_1_229 ec7940_839_1_46 ec7940_839_1_60 (nat_lit 2) (ec7940_839_1_234 (nat_lit 1) ec7940_839_1_46 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) ec7940_839_1_369)) (ec7940_839_1_230 ec7940_839_1_12 ec7940_839_1_129 ec7940_839_1_104 ec7940_839_1_232) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec7940_839_1_129 ec7940_839_1_46 Bool.false (nat_lit 2) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec7940_839_1_221 p) (ec7940_839_1_220 p) (ec7940_839_1_165 p))

private theorem ec7940_839_1_492 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1397708) ec7940_839_1_171 (ec7940_839_1_441 p) ec7940_839_1_166 (ec7940_839_1_434 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_444 p ec7940_839_1_166 (ec7940_839_1_160 p) (ec7940_839_1_434 p) (ec7940_839_1_442 p)

private theorem ec7940_839_1_494 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec7940_839_1_137 (ec7940_839_1_153 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ (ec7940_839_1_261 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 676) ec7940_839_1_33 ec7940_839_1_203 (Nat.add ec7940_839_1_113 ec7940_839_1_136) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec7940_839_1_137 (nat_lit 0) (ec7940_839_1_41 ec7940_839_1_8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec7940_839_1_243) (ec7940_839_1_241 ec7940_839_1_8 ec7940_839_1_137 ec7940_839_1_99 ec7940_839_1_247) (nat_lit 99) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec7940_839_1_243 ec7940_839_1_113 ec7940_839_1_136 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec7940_839_1_243 ec7940_839_1_85 Bool.false (nat_lit 68) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec7940_839_1_243 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec7940_839_1_46 (nat_lit 0) ec7940_839_1_52 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec7940_839_1_243) (ec7940_839_1_242 (nat_lit 1) ec7940_839_1_46 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676)) ec7940_839_1_373) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec7940_839_1_46 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec7940_839_1_243 ec7940_839_1_77 ec7940_839_1_148 ec7940_839_1_83 ec7940_839_1_102 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec7940_839_1_243 ec7940_839_1_46 ec7940_839_1_50 (nat_lit 69) (ec7940_839_1_241 (nat_lit 1) ec7940_839_1_46 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676)) ec7940_839_1_373)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec7940_839_1_243 ec7940_839_1_137 ec7940_839_1_91 (nat_lit 100) (ec7940_839_1_242 ec7940_839_1_8 ec7940_839_1_137 ec7940_839_1_99 ec7940_839_1_247)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1))) ((ec7940_839_1_121 p).1 (ec7940_839_1_486 p))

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

private theorem ec7940_839_1_503 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1397708) ec7940_839_1_171 (ec7940_839_1_441 p)) (ec7940_839_1_71 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_839_1_171 ec7940_839_1_117) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_443 p ec7940_839_1_117 (ec7940_839_1_71 p) (ec7940_839_1_404 p) (ec7940_839_1_501 p)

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

private theorem ec7940_839_1_512 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1397708) ec7940_839_1_171 (ec7940_839_1_441 p) ec7940_839_1_24 ec7940_839_1_159 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_444 p ec7940_839_1_24 ec7940_839_1_137 ec7940_839_1_159 (ec7940_839_1_510 p)

private theorem ec7940_839_1_513 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1397708) ec7940_839_1_171 (ec7940_839_1_441 p)) ec7940_839_1_137 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_839_1_171 ec7940_839_1_24) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_443 p ec7940_839_1_24 ec7940_839_1_137 ec7940_839_1_159 (ec7940_839_1_510 p)

private theorem ec7940_839_1_514 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1397708) ec7940_839_1_171 (ec7940_839_1_441 p) ec7940_839_1_13 ec7940_839_1_106 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_444 p ec7940_839_1_13 ec7940_839_1_76 ec7940_839_1_106 (ec7940_839_1_512 p)

private theorem ec7940_839_1_515 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19660890054200) ec7940_839_1_214 (ec7940_839_1_467 p) ec7940_839_1_167 (ec7940_839_1_435 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_472 p ec7940_839_1_167 (ec7940_839_1_71 p) (ec7940_839_1_435 p) (ec7940_839_1_509 p)

private theorem ec7940_839_1_516 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1397708) ec7940_839_1_171 (ec7940_839_1_441 p)) ec7940_839_1_46 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_839_1_171 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_443 p (nat_lit 1) ec7940_839_1_46 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1397708)) (ec7940_839_1_514 p)

private theorem ec7940_839_1_517 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1397708) ec7940_839_1_171 (ec7940_839_1_441 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec7940_839_1_46) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_839_1_171 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_445 p (nat_lit 1) ec7940_839_1_46 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1397708)) (ec7940_839_1_514 p)

private theorem ec7940_839_1_518 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_470 p) (Nat.mul (Nat.succ (nat_lit 1638399)) ec7940_839_1_393) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_478 p ec7940_839_1_393 Bool.false (nat_lit 1638399) (ec7940_839_1_480 p (ec7940_839_1_174 p) (ec7940_839_1_187 p) ec7940_839_1_314 ec7940_839_1_321 (ec7940_839_1_469 p ec7940_839_1_191 (ec7940_839_1_174 p) (ec7940_839_1_462 p) (ec7940_839_1_499 p)) (ec7940_839_1_471 p ec7940_839_1_206 (ec7940_839_1_187 p) (ec7940_839_1_466 p) (ec7940_839_1_473 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec7940_839_1_169 p) (ec7940_839_1_179 p) (ec7940_839_1_126 p)))

private theorem ec7940_839_1_519 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_839_1_446 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec7940_839_1_21) ec7940_839_1_290 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec7940_839_1_137) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec7940_839_1_21) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_446 p) (Nat.add ec7940_839_1_207 ec7940_839_1_290) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_454 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec7940_839_1_137) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec7940_839_1_21) ec7940_839_1_207 ec7940_839_1_290 (ec7940_839_1_447 p ec7940_839_1_137 ec7940_839_1_195 (nat_lit 594) (ec7940_839_1_511 p))

private theorem ec7940_839_1_520 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_839_1_446 p) (ec7940_839_1_158 ec7940_839_1_152) ec7940_839_1_337 → @LT.lt Real Real.instLT ec7940_839_1_76 (ec7940_839_1_158 ec7940_839_1_152) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_446 p) (Nat.add ec7940_839_1_190 ec7940_839_1_337) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_450 p ec7940_839_1_76 (ec7940_839_1_158 ec7940_839_1_152) ec7940_839_1_190 ec7940_839_1_337 (ec7940_839_1_445 p ec7940_839_1_13 ec7940_839_1_76 ec7940_839_1_106 (ec7940_839_1_512 p))

private theorem ec7940_839_1_521 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_839_1_470 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec7940_839_1_71 p))) (Nat.mul (nat_lit 65536) ec7940_839_1_307) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_475 p (ec7940_839_1_71 p) ec7940_839_1_307 (nat_lit 65536) (ec7940_839_1_469 p ec7940_839_1_167 (ec7940_839_1_71 p) (ec7940_839_1_435 p) (ec7940_839_1_509 p))

private theorem ec7940_839_1_522 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real ec7940_839_1_76 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_446 p) (Nat.add (nat_lit 0) ec7940_839_1_188) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_451 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec7940_839_1_76 (nat_lit 0) ec7940_839_1_188 (ec7940_839_1_452 p) (ec7940_839_1_443 p ec7940_839_1_13 ec7940_839_1_76 ec7940_839_1_106 (ec7940_839_1_512 p))

private theorem ec7940_839_1_523 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_446 p) (Nat.add (nat_lit 0) ec7940_839_1_188) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_522 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)

private theorem ec7940_839_1_524 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_839_1_446 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec7940_839_1_46)) (Nat.mul (nat_lit 69) ec7940_839_1_183) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_447 p ec7940_839_1_46 ec7940_839_1_183 (nat_lit 69) (ec7940_839_1_517 p)

private theorem ec7940_839_1_525 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19660890054200) ec7940_839_1_214 (ec7940_839_1_467 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec7940_839_1_228 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_839_1_214 ec7940_839_1_162) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_469 p ec7940_839_1_162 (ec7940_839_1_228 p) (ec7940_839_1_430 p) (ec7940_839_1_515 p)

private theorem ec7940_839_1_526 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19660890054200) ec7940_839_1_214 (ec7940_839_1_467 p)) (ec7940_839_1_228 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_839_1_214 ec7940_839_1_162) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_471 p ec7940_839_1_162 (ec7940_839_1_228 p) (ec7940_839_1_430 p) (ec7940_839_1_515 p)

private theorem ec7940_839_1_527 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19660890054200) ec7940_839_1_214 (ec7940_839_1_467 p) ec7940_839_1_162 (ec7940_839_1_430 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_472 p ec7940_839_1_162 (ec7940_839_1_228 p) (ec7940_839_1_430 p) (ec7940_839_1_515 p)

private theorem ec7940_839_1_528 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec7940_839_1_46 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_446 p) (Nat.add (nat_lit 0) ec7940_839_1_182) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_450 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec7940_839_1_46 (nat_lit 0) ec7940_839_1_182 (ec7940_839_1_452 p) (ec7940_839_1_516 p)

private theorem ec7940_839_1_529 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_446 p) (Nat.add (nat_lit 0) ec7940_839_1_182) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_528 p OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

private theorem ec7940_839_1_530 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_446 p) (Nat.mul (Nat.succ (nat_lit 6399)) ec7940_839_1_193) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_449 p ec7940_839_1_193 Bool.false (nat_lit 6399) (ec7940_839_1_523 p)

private theorem ec7940_839_1_531 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_839_1_446 p) ec7940_839_1_148 ec7940_839_1_205 → @LT.lt Real Real.instLT ec7940_839_1_77 ec7940_839_1_148 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_446 p) (Nat.add ec7940_839_1_186 ec7940_839_1_205) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_450 p ec7940_839_1_77 ec7940_839_1_148 ec7940_839_1_186 ec7940_839_1_205 (ec7940_839_1_524 p)

private theorem ec7940_839_1_532 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_470 p) ec7940_839_1_349 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_470 p) (Nat.add ec7940_839_1_396 ec7940_839_1_349) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_482 p ec7940_839_1_396 ec7940_839_1_349 Bool.false Bool.false (ec7940_839_1_518 p)

private theorem ec7940_839_1_533 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_839_1_470 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_839_1_42 p) ec7940_839_1_72) ec7940_839_1_347 → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec7940_839_1_71 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_839_1_42 p) ec7940_839_1_72) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_470 p) (Nat.add ec7940_839_1_308 ec7940_839_1_347) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_477 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec7940_839_1_71 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_839_1_42 p) ec7940_839_1_72) ec7940_839_1_308 ec7940_839_1_347 (ec7940_839_1_521 p)

private theorem ec7940_839_1_534 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_446 p) (Nat.mul (Nat.succ (nat_lit 74726)) ec7940_839_1_189) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_449 p ec7940_839_1_189 Bool.true (nat_lit 74726) (ec7940_839_1_529 p)

private theorem ec7940_839_1_535 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_839_1_470 p) (ec7940_839_1_257 p) ec7940_839_1_309 → @Eq Real (ec7940_839_1_228 p) (ec7940_839_1_257 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_470 p) (Nat.add ec7940_839_1_305 ec7940_839_1_309) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_480 p (ec7940_839_1_228 p) (ec7940_839_1_257 p) ec7940_839_1_305 ec7940_839_1_309 (ec7940_839_1_525 p)

private theorem ec7940_839_1_536 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19660890054200) ec7940_839_1_214 (ec7940_839_1_467 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec7940_839_1_233 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_839_1_214 ec7940_839_1_147) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_469 p ec7940_839_1_147 (ec7940_839_1_233 p) (ec7940_839_1_424 p) (ec7940_839_1_527 p)

private theorem ec7940_839_1_537 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19660890054200) ec7940_839_1_214 (ec7940_839_1_467 p) ec7940_839_1_147 (ec7940_839_1_424 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_472 p ec7940_839_1_147 (ec7940_839_1_233 p) (ec7940_839_1_424 p) (ec7940_839_1_527 p)

private theorem ec7940_839_1_538 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19660890054200) ec7940_839_1_214 (ec7940_839_1_467 p)) (ec7940_839_1_233 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_839_1_214 ec7940_839_1_147) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_471 p ec7940_839_1_147 (ec7940_839_1_233 p) (ec7940_839_1_424 p) (ec7940_839_1_527 p)

private theorem ec7940_839_1_539 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (ec7940_839_1_231 p) (ec7940_839_1_218 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_470 p) (Nat.add ec7940_839_1_317 ec7940_839_1_312) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_474 p (ec7940_839_1_218 p) (ec7940_839_1_231 p) ec7940_839_1_317 ec7940_839_1_312 (ec7940_839_1_469 p ec7940_839_1_194 (ec7940_839_1_218 p) (ec7940_839_1_464 p) (ec7940_839_1_496 p)) (ec7940_839_1_471 p ec7940_839_1_180 (ec7940_839_1_231 p) (ec7940_839_1_457 p) (ec7940_839_1_502 p))

private theorem ec7940_839_1_540 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_446 p) ec7940_839_1_212 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_446 p) (Nat.add ec7940_839_1_198 ec7940_839_1_212) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_448 p ec7940_839_1_198 ec7940_839_1_212 Bool.true Bool.false (ec7940_839_1_534 p)

private theorem ec7940_839_1_541 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_470 p) (Nat.add ec7940_839_1_317 ec7940_839_1_312) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_539 p (ec7940_839_1_176 p).2.1

private theorem ec7940_839_1_542 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_839_1_446 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec7940_839_1_40 ec7940_839_1_22)) (Nat.add ec7940_839_1_222 ec7940_839_1_277) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_453 p ec7940_839_1_40 ec7940_839_1_22 ec7940_839_1_222 ec7940_839_1_277 (ec7940_839_1_447 p ec7940_839_1_17 ec7940_839_1_215 (nat_lit 6) (ec7940_839_1_445 p ec7940_839_1_89 ec7940_839_1_17 (ec7940_839_1_365 p) (ec7940_839_1_507 p))) (ec7940_839_1_445 p ec7940_839_1_141 ec7940_839_1_22 (ec7940_839_1_427 p) (ec7940_839_1_497 p))

private theorem ec7940_839_1_543 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec7940_839_1_137) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec7940_839_1_21) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_446 p) (Nat.add ec7940_839_1_207 ec7940_839_1_290) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_519 p (ec7940_839_1_456 p ec7940_839_1_21 ec7940_839_1_285 (nat_lit 256) (ec7940_839_1_443 p ec7940_839_1_164 ec7940_839_1_21 (ec7940_839_1_433 p) (ec7940_839_1_492 p)))

private theorem ec7940_839_1_544 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_446 p) (Nat.add ec7940_839_1_207 ec7940_839_1_290) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_543 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).1

private theorem ec7940_839_1_545 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_839_1_470 p) (ec7940_839_1_228 p) ec7940_839_1_304 → @LE.le Real Real.instLE (ec7940_839_1_233 p) (ec7940_839_1_228 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_470 p) (Nat.add ec7940_839_1_300 ec7940_839_1_304) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_481 p (ec7940_839_1_233 p) (ec7940_839_1_228 p) ec7940_839_1_300 ec7940_839_1_304 (ec7940_839_1_536 p)

private theorem ec7940_839_1_546 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19660890054200) ec7940_839_1_214 (ec7940_839_1_467 p)) (ec7940_839_1_84 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_839_1_214 ec7940_839_1_139) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_471 p ec7940_839_1_139 (ec7940_839_1_84 p) (ec7940_839_1_418 p) (ec7940_839_1_537 p)

private theorem ec7940_839_1_547 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19660890054200) ec7940_839_1_214 (ec7940_839_1_467 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec7940_839_1_84 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_839_1_214 ec7940_839_1_139) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_469 p ec7940_839_1_139 (ec7940_839_1_84 p) (ec7940_839_1_418 p) (ec7940_839_1_537 p)

private theorem ec7940_839_1_548 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19660890054200) ec7940_839_1_214 (ec7940_839_1_467 p) ec7940_839_1_139 (ec7940_839_1_418 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_472 p ec7940_839_1_139 (ec7940_839_1_84 p) (ec7940_839_1_418 p) (ec7940_839_1_537 p)

private theorem ec7940_839_1_549 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_470 p) (Nat.mul (Nat.succ (nat_lit 1638399)) ec7940_839_1_390) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_478 p ec7940_839_1_390 Bool.false (nat_lit 1638399) (ec7940_839_1_541 p)

private theorem ec7940_839_1_550 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real ec7940_839_1_96 ec7940_839_1_20 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_446 p) (Nat.add ec7940_839_1_266 ec7940_839_1_224) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_451 p ec7940_839_1_20 ec7940_839_1_96 ec7940_839_1_266 ec7940_839_1_224 (ec7940_839_1_445 p ec7940_839_1_122 ec7940_839_1_20 (ec7940_839_1_410 p) (ec7940_839_1_500 p)) (ec7940_839_1_443 p ec7940_839_1_103 ec7940_839_1_96 (ec7940_839_1_378 p) (ec7940_839_1_505 p))

private theorem ec7940_839_1_551 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_446 p) (Nat.add ec7940_839_1_266 ec7940_839_1_224) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_550 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.false ec7940_839_1_75 Bool.false (nat_lit 1000000) (nat_lit 1) ec7940_839_1_37)

private theorem ec7940_839_1_552 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_839_1_446 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec7940_839_1_143 ec7940_839_1_152) (Nat.add ec7940_839_1_282 ec7940_839_1_208) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_455 p ec7940_839_1_143 ec7940_839_1_152 ec7940_839_1_282 ec7940_839_1_208 (ec7940_839_1_443 p ec7940_839_1_144 ec7940_839_1_143 (ec7940_839_1_429 p) (ec7940_839_1_495 p)) (ec7940_839_1_460 p (nat_lit 1) (ec7940_839_1_513 p))

private theorem ec7940_839_1_553 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LE.le Real Real.instLE (ec7940_839_1_70 p) (ec7940_839_1_71 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_446 p) (Nat.add ec7940_839_1_235 ec7940_839_1_259) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_454 p (ec7940_839_1_70 p) (ec7940_839_1_71 p) ec7940_839_1_235 ec7940_839_1_259 (ec7940_839_1_445 p ec7940_839_1_116 (ec7940_839_1_70 p) (ec7940_839_1_394 p) (ec7940_839_1_504 p)) (ec7940_839_1_503 p)

private theorem ec7940_839_1_554 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_839_1_446 p) ec7940_839_1_20 ec7940_839_1_262 → @Eq Real ec7940_839_1_20 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec7940_839_1_40 ec7940_839_1_22) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_446 p) (Nat.add ec7940_839_1_340 ec7940_839_1_262) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_451 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec7940_839_1_40 ec7940_839_1_22) ec7940_839_1_20 ec7940_839_1_340 ec7940_839_1_262 (ec7940_839_1_542 p)

private theorem ec7940_839_1_555 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_446 p) (Nat.mul (Nat.succ (nat_lit 149)) ec7940_839_1_344) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_449 p ec7940_839_1_344 Bool.false (nat_lit 149) (ec7940_839_1_544 p)

private theorem ec7940_839_1_556 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (ec7940_839_1_227 p) (ec7940_839_1_284 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_446 p) (Nat.add ec7940_839_1_202 ec7940_839_1_271) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_451 p (ec7940_839_1_284 p) (ec7940_839_1_227 p) ec7940_839_1_202 ec7940_839_1_271 (ec7940_839_1_445 p ec7940_839_1_67 (ec7940_839_1_284 p) ec7940_839_1_279 (ec7940_839_1_508 p)) (ec7940_839_1_443 p ec7940_839_1_127 (ec7940_839_1_227 p) (ec7940_839_1_417 p) (ec7940_839_1_498 p))

private theorem ec7940_839_1_557 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_446 p) (Nat.mul (Nat.succ (nat_lit 6399)) ec7940_839_1_334) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_449 p ec7940_839_1_334 Bool.false (nat_lit 6399) (ec7940_839_1_551 p)

private theorem ec7940_839_1_558 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_839_1_470 p) (ec7940_839_1_42 p) ec7940_839_1_278 → @Eq Real (ec7940_839_1_84 p) (ec7940_839_1_42 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_470 p) (Nat.add ec7940_839_1_298 ec7940_839_1_278) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_480 p (ec7940_839_1_84 p) (ec7940_839_1_42 p) ec7940_839_1_298 ec7940_839_1_278 (ec7940_839_1_547 p)

private theorem ec7940_839_1_559 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19660890054200) ec7940_839_1_214 (ec7940_839_1_467 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec7940_839_1_17) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_839_1_214 ec7940_839_1_131) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_469 p ec7940_839_1_131 ec7940_839_1_17 (ec7940_839_1_413 p) (ec7940_839_1_548 p)

private theorem ec7940_839_1_560 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19660890054200) ec7940_839_1_214 (ec7940_839_1_467 p)) ec7940_839_1_17 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_839_1_214 ec7940_839_1_131) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_471 p ec7940_839_1_131 ec7940_839_1_17 (ec7940_839_1_413 p) (ec7940_839_1_548 p)

private theorem ec7940_839_1_561 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19660890054200) ec7940_839_1_214 (ec7940_839_1_467 p) ec7940_839_1_131 (ec7940_839_1_413 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_472 p ec7940_839_1_131 ec7940_839_1_17 (ec7940_839_1_413 p) (ec7940_839_1_548 p)

private theorem ec7940_839_1_562 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_446 p) (Nat.add ec7940_839_1_235 ec7940_839_1_259) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_553 p (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec7940_839_1_45 p) (ec7940_839_1_42 p) (ec7940_839_1_107 p) (ec7940_839_1_484 p))

private theorem ec7940_839_1_563 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_446 p) ec7940_839_1_318 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_446 p) (Nat.add ec7940_839_1_350 ec7940_839_1_318) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_448 p ec7940_839_1_350 ec7940_839_1_318 Bool.false Bool.true (ec7940_839_1_555 p)

private theorem ec7940_839_1_564 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (ec7940_839_1_284 p) (ec7940_839_1_158 (ec7940_839_1_160 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_446 p) (Nat.add ec7940_839_1_361 ec7940_839_1_201) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_451 p (ec7940_839_1_158 (ec7940_839_1_160 p)) (ec7940_839_1_284 p) ec7940_839_1_361 ec7940_839_1_201 (ec7940_839_1_453 p ec7940_839_1_143 (ec7940_839_1_160 p) ec7940_839_1_280 ec7940_839_1_292 (ec7940_839_1_445 p ec7940_839_1_144 ec7940_839_1_143 (ec7940_839_1_429 p) (ec7940_839_1_495 p)) (ec7940_839_1_445 p ec7940_839_1_166 (ec7940_839_1_160 p) (ec7940_839_1_434 p) (ec7940_839_1_442 p))) (ec7940_839_1_443 p ec7940_839_1_67 (ec7940_839_1_284 p) ec7940_839_1_279 (ec7940_839_1_508 p))

private theorem ec7940_839_1_565 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_446 p) ec7940_839_1_388 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_446 p) (Nat.add ec7940_839_1_338 ec7940_839_1_388) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_448 p ec7940_839_1_338 ec7940_839_1_388 Bool.false Bool.false (ec7940_839_1_557 p)

private theorem ec7940_839_1_566 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LE.le Real Real.instLE ec7940_839_1_96 (ec7940_839_1_70 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_446 p) (Nat.add ec7940_839_1_223 ec7940_839_1_236) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_454 p ec7940_839_1_96 (ec7940_839_1_70 p) ec7940_839_1_223 ec7940_839_1_236 (ec7940_839_1_445 p ec7940_839_1_103 ec7940_839_1_96 (ec7940_839_1_378 p) (ec7940_839_1_505 p)) (ec7940_839_1_443 p ec7940_839_1_116 (ec7940_839_1_70 p) (ec7940_839_1_394 p) (ec7940_839_1_504 p))

private theorem ec7940_839_1_567 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_446 p) (Nat.mul (Nat.succ (nat_lit 6399)) ec7940_839_1_335) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_449 p ec7940_839_1_335 Bool.false (nat_lit 6399) (ec7940_839_1_562 p)

private theorem ec7940_839_1_568 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_446 p) (Nat.add ec7940_839_1_202 ec7940_839_1_271) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_556 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec7940_839_1_218 p) (ec7940_839_1_276 p) (ec7940_839_1_490 p))

private theorem ec7940_839_1_569 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_839_1_470 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec7940_839_1_17) (Nat.mul (nat_lit 2) ec7940_839_1_296) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_479 p ec7940_839_1_17 ec7940_839_1_296 (nat_lit 2) (ec7940_839_1_560 p)

private theorem ec7940_839_1_570 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_839_1_470 p) ec7940_839_1_137 ec7940_839_1_253 → @Eq Real ec7940_839_1_17 ec7940_839_1_137 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_470 p) (Nat.add ec7940_839_1_295 ec7940_839_1_253) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_480 p ec7940_839_1_17 ec7940_839_1_137 ec7940_839_1_295 ec7940_839_1_253 (ec7940_839_1_559 p)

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

private theorem ec7940_839_1_575 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_446 p) ec7940_839_1_395 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_446 p) (Nat.add ec7940_839_1_339 ec7940_839_1_395) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_448 p ec7940_839_1_339 ec7940_839_1_395 Bool.false Bool.false (ec7940_839_1_567 p)

private theorem ec7940_839_1_576 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_446 p) (Nat.mul (Nat.succ (nat_lit 6399)) ec7940_839_1_328) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_449 p ec7940_839_1_328 Bool.false (nat_lit 6399) (ec7940_839_1_568 p)

private theorem ec7940_839_1_577 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_446 p) (Nat.mul (Nat.succ (nat_lit 6399)) ec7940_839_1_327) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_449 p ec7940_839_1_327 Bool.false (nat_lit 6399) (ec7940_839_1_574 p)

private theorem ec7940_839_1_578 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_839_1_470 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec7940_839_1_17) ec7940_839_1_299 → @Eq Real ec7940_839_1_19 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec7940_839_1_17) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_470 p) (Nat.add ec7940_839_1_289 ec7940_839_1_299) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_480 p ec7940_839_1_19 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec7940_839_1_17) ec7940_839_1_289 ec7940_839_1_299 (ec7940_839_1_571 p)

private theorem ec7940_839_1_579 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_839_1_446 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_839_1_71 p) ec7940_839_1_145) (Nat.add ec7940_839_1_259 ec7940_839_1_209) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_455 p (ec7940_839_1_71 p) ec7940_839_1_145 ec7940_839_1_259 ec7940_839_1_209 (ec7940_839_1_503 p) (ec7940_839_1_460 p (nat_lit 2) (ec7940_839_1_513 p))

private theorem ec7940_839_1_580 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19660890054200) ec7940_839_1_214 (ec7940_839_1_467 p)) (ec7940_839_1_78 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_839_1_214 ec7940_839_1_118) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_471 p ec7940_839_1_118 (ec7940_839_1_78 p) (ec7940_839_1_397 p) (ec7940_839_1_573 p)

private theorem ec7940_839_1_581 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19660890054200) ec7940_839_1_214 (ec7940_839_1_467 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec7940_839_1_78 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_839_1_214 ec7940_839_1_118) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_469 p ec7940_839_1_118 (ec7940_839_1_78 p) (ec7940_839_1_397 p) (ec7940_839_1_573 p)

private theorem ec7940_839_1_582 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19660890054200) ec7940_839_1_214 (ec7940_839_1_467 p) ec7940_839_1_118 (ec7940_839_1_397 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_472 p ec7940_839_1_118 (ec7940_839_1_78 p) (ec7940_839_1_397 p) (ec7940_839_1_573 p)

private theorem ec7940_839_1_583 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_446 p) ec7940_839_1_322 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_446 p) (Nat.add ec7940_839_1_336 ec7940_839_1_322) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_448 p ec7940_839_1_336 ec7940_839_1_322 Bool.false Bool.false (ec7940_839_1_576 p)

private theorem ec7940_839_1_584 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_446 p) (Nat.add ec7940_839_1_361 ec7940_839_1_201) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_564 p ((ec7940_839_1_261 p).2.2.2.2.2.2.2.2.2.2.1 (ec7940_839_1_494 p))

private theorem ec7940_839_1_585 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_839_1_470 p) ec7940_839_1_19 ec7940_839_1_291 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_839_1_470 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_839_1_78 p) ec7940_839_1_19) (Nat.add ec7940_839_1_288 ec7940_839_1_291) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_476 p (ec7940_839_1_78 p) ec7940_839_1_19 ec7940_839_1_288 ec7940_839_1_291 (ec7940_839_1_580 p)

private theorem ec7940_839_1_586 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_839_1_470 p) (ec7940_839_1_84 p) ec7940_839_1_297 → @LE.le Real Real.instLE (ec7940_839_1_78 p) (ec7940_839_1_84 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_470 p) (Nat.add ec7940_839_1_287 ec7940_839_1_297) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_481 p (ec7940_839_1_78 p) (ec7940_839_1_84 p) ec7940_839_1_287 ec7940_839_1_297 (ec7940_839_1_581 p)

private theorem ec7940_839_1_587 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19660890054200) ec7940_839_1_214 (ec7940_839_1_467 p) ec7940_839_1_115 (ec7940_839_1_367 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_472 p ec7940_839_1_115 (ec7940_839_1_146 p) (ec7940_839_1_367 p) (ec7940_839_1_582 p)

private theorem ec7940_839_1_588 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19660890054200) ec7940_839_1_214 (ec7940_839_1_467 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec7940_839_1_146 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_839_1_214 ec7940_839_1_115) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_469 p ec7940_839_1_115 (ec7940_839_1_146 p) (ec7940_839_1_367 p) (ec7940_839_1_582 p)

private theorem ec7940_839_1_589 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19660890054200) ec7940_839_1_214 (ec7940_839_1_467 p)) (ec7940_839_1_146 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_839_1_214 ec7940_839_1_115) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_471 p ec7940_839_1_115 (ec7940_839_1_146 p) (ec7940_839_1_367 p) (ec7940_839_1_582 p)

private theorem ec7940_839_1_590 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_446 p) (Nat.mul (Nat.succ (nat_lit 6399)) ec7940_839_1_391) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_449 p ec7940_839_1_391 Bool.false (nat_lit 6399) (ec7940_839_1_584 p)

private theorem ec7940_839_1_591 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real ec7940_839_1_17 ec7940_839_1_137 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_446 p) (Nat.add ec7940_839_1_195 ec7940_839_1_213) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_451 p ec7940_839_1_137 ec7940_839_1_17 ec7940_839_1_195 ec7940_839_1_213 (ec7940_839_1_511 p) (ec7940_839_1_443 p ec7940_839_1_89 ec7940_839_1_17 (ec7940_839_1_365 p) (ec7940_839_1_507 p))

private theorem ec7940_839_1_592 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_446 p) (Nat.add ec7940_839_1_195 ec7940_839_1_213) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_591 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)

private theorem ec7940_839_1_593 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_446 p) (Nat.mul (Nat.succ (nat_lit 38399)) ec7940_839_1_319) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_449 p ec7940_839_1_319 Bool.false (nat_lit 38399) (ec7940_839_1_592 p)

private theorem ec7940_839_1_594 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19660890054200) ec7940_839_1_214 (ec7940_839_1_467 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec7940_839_1_42 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_839_1_214 ec7940_839_1_100) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_469 p ec7940_839_1_100 (ec7940_839_1_42 p) (ec7940_839_1_351 p) (ec7940_839_1_587 p)

private theorem ec7940_839_1_595 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19660890054200) ec7940_839_1_214 (ec7940_839_1_467 p) ec7940_839_1_100 (ec7940_839_1_351 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_472 p ec7940_839_1_100 (ec7940_839_1_42 p) (ec7940_839_1_351 p) (ec7940_839_1_587 p)

private theorem ec7940_839_1_596 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19660890054200) ec7940_839_1_214 (ec7940_839_1_467 p)) (ec7940_839_1_42 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_839_1_214 ec7940_839_1_100) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_471 p ec7940_839_1_100 (ec7940_839_1_42 p) (ec7940_839_1_351 p) (ec7940_839_1_587 p)

private theorem ec7940_839_1_597 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_839_1_470 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_839_1_78 p) ec7940_839_1_19) ec7940_839_1_363 → @Eq Real (ec7940_839_1_146 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_839_1_78 p) ec7940_839_1_19) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_470 p) (Nat.add ec7940_839_1_283 ec7940_839_1_363) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_480 p (ec7940_839_1_146 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_839_1_78 p) ec7940_839_1_19) ec7940_839_1_283 ec7940_839_1_363 (ec7940_839_1_588 p)

private theorem ec7940_839_1_598 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real ec7940_839_1_20 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec7940_839_1_40 ec7940_839_1_22) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_446 p) (Nat.add ec7940_839_1_340 ec7940_839_1_262) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_554 p (ec7940_839_1_443 p ec7940_839_1_122 ec7940_839_1_20 (ec7940_839_1_410 p) (ec7940_839_1_500 p))

private theorem ec7940_839_1_599 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_446 p) (Nat.add ec7940_839_1_340 ec7940_839_1_262) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_598 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 1000000) (nat_lit 6) (nat_lit 2) (nat_lit 15625) ((by decide +kernel)) ((by decide +kernel)))

private theorem ec7940_839_1_600 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_839_1_470 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec7940_839_1_42 p))) (Nat.mul (nat_lit 4) ec7940_839_1_275) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_475 p (ec7940_839_1_42 p) ec7940_839_1_275 (nat_lit 4) (ec7940_839_1_594 p)

private theorem ec7940_839_1_601 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19660890054200) ec7940_839_1_214 (ec7940_839_1_467 p)) (ec7940_839_1_45 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_839_1_214 ec7940_839_1_82) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_471 p ec7940_839_1_82 (ec7940_839_1_45 p) (ec7940_839_1_324 p) (ec7940_839_1_595 p)

private theorem ec7940_839_1_602 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19660890054200) ec7940_839_1_214 (ec7940_839_1_467 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec7940_839_1_45 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_839_1_214 ec7940_839_1_82) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_469 p ec7940_839_1_82 (ec7940_839_1_45 p) (ec7940_839_1_324 p) (ec7940_839_1_595 p)

private theorem ec7940_839_1_603 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19660890054200) ec7940_839_1_214 (ec7940_839_1_467 p) ec7940_839_1_82 (ec7940_839_1_324 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_472 p ec7940_839_1_82 (ec7940_839_1_45 p) (ec7940_839_1_324 p) (ec7940_839_1_595 p)

private theorem ec7940_839_1_604 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_839_1_470 p) ec7940_839_1_72 ec7940_839_1_258 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_839_1_470 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_839_1_42 p) ec7940_839_1_72) (Nat.add ec7940_839_1_278 ec7940_839_1_258) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_476 p (ec7940_839_1_42 p) ec7940_839_1_72 ec7940_839_1_278 ec7940_839_1_258 (ec7940_839_1_596 p)

private theorem ec7940_839_1_605 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_446 p) (Nat.mul (Nat.succ (nat_lit 6399)) ec7940_839_1_387) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_449 p ec7940_839_1_387 Bool.false (nat_lit 6399) (ec7940_839_1_599 p)

private theorem ec7940_839_1_606 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (ec7940_839_1_233 p) (ec7940_839_1_231 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_470 p) (Nat.add ec7940_839_1_311 ec7940_839_1_301) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_474 p (ec7940_839_1_231 p) (ec7940_839_1_233 p) ec7940_839_1_311 ec7940_839_1_301 (ec7940_839_1_469 p ec7940_839_1_180 (ec7940_839_1_231 p) (ec7940_839_1_457 p) (ec7940_839_1_502 p)) (ec7940_839_1_538 p)

private theorem ec7940_839_1_607 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19660890054200) ec7940_839_1_214 (ec7940_839_1_467 p) ec7940_839_1_62 (ec7940_839_1_302 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_472 p ec7940_839_1_62 ec7940_839_1_75 (ec7940_839_1_302 p) (ec7940_839_1_603 p)

private theorem ec7940_839_1_608 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19660890054200) ec7940_839_1_214 (ec7940_839_1_467 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec7940_839_1_75) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_839_1_214 ec7940_839_1_62) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_469 p ec7940_839_1_62 ec7940_839_1_75 (ec7940_839_1_302 p) (ec7940_839_1_603 p)

private theorem ec7940_839_1_609 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19660890054200) ec7940_839_1_214 (ec7940_839_1_467 p)) ec7940_839_1_75 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_839_1_214 ec7940_839_1_62) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_471 p ec7940_839_1_62 ec7940_839_1_75 (ec7940_839_1_302 p) (ec7940_839_1_603 p)

private theorem ec7940_839_1_610 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_839_1_470 p) (ec7940_839_1_42 p) ec7940_839_1_278 → @LE.le Real Real.instLE (ec7940_839_1_45 p) (ec7940_839_1_42 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_470 p) (Nat.add ec7940_839_1_270 ec7940_839_1_278) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_481 p (ec7940_839_1_45 p) (ec7940_839_1_42 p) ec7940_839_1_270 ec7940_839_1_278 (ec7940_839_1_602 p)

private theorem ec7940_839_1_611 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_470 p) (Nat.add ec7940_839_1_311 ec7940_839_1_301) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_606 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec7940_839_1_221 p) (ec7940_839_1_220 p) (ec7940_839_1_165 p))

private theorem ec7940_839_1_612 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (ec7940_839_1_228 p) (ec7940_839_1_257 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_470 p) (Nat.add ec7940_839_1_305 ec7940_839_1_309) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_535 p (ec7940_839_1_471 p ec7940_839_1_170 (ec7940_839_1_257 p) (ec7940_839_1_439 p) (ec7940_839_1_506 p))

private theorem ec7940_839_1_613 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_470 p) (Nat.add ec7940_839_1_305 ec7940_839_1_309) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_612 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec7940_839_1_216 p) (ec7940_839_1_238 p) (ec7940_839_1_185 p))

private theorem ec7940_839_1_614 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_839_1_470 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_839_1_174 p) ec7940_839_1_17) (Nat.add ec7940_839_1_315 ec7940_839_1_296) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_476 p (ec7940_839_1_174 p) ec7940_839_1_17 ec7940_839_1_315 ec7940_839_1_296 (ec7940_839_1_471 p ec7940_839_1_191 (ec7940_839_1_174 p) (ec7940_839_1_462 p) (ec7940_839_1_499 p)) (ec7940_839_1_560 p)

private theorem ec7940_839_1_615 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LT.lt Real Real.instLT ec7940_839_1_77 ec7940_839_1_148 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_446 p) (Nat.add ec7940_839_1_186 ec7940_839_1_205) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_531 p (ec7940_839_1_460 p (nat_lit 100) (ec7940_839_1_513 p))

private theorem ec7940_839_1_616 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_446 p) (Nat.add ec7940_839_1_186 ec7940_839_1_205) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_615 p OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1

private theorem ec7940_839_1_617 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19660890054200) ec7940_839_1_214 (ec7940_839_1_467 p) ec7940_839_1_25 (ec7940_839_1_199 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_472 p ec7940_839_1_25 ec7940_839_1_137 (ec7940_839_1_199 p) (ec7940_839_1_607 p)

private theorem ec7940_839_1_618 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19660890054200) ec7940_839_1_214 (ec7940_839_1_467 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec7940_839_1_137) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_839_1_214 ec7940_839_1_25) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_469 p ec7940_839_1_25 ec7940_839_1_137 (ec7940_839_1_199 p) (ec7940_839_1_607 p)

private theorem ec7940_839_1_619 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19660890054200) ec7940_839_1_214 (ec7940_839_1_467 p)) ec7940_839_1_137 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_839_1_214 ec7940_839_1_25) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_471 p ec7940_839_1_25 ec7940_839_1_137 (ec7940_839_1_199 p) (ec7940_839_1_607 p)

private theorem ec7940_839_1_620 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_839_1_470 p) (ec7940_839_1_45 p) ec7940_839_1_272 → @LE.le Real Real.instLE ec7940_839_1_75 (ec7940_839_1_45 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_470 p) (Nat.add ec7940_839_1_265 ec7940_839_1_272) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_481 p ec7940_839_1_75 (ec7940_839_1_45 p) ec7940_839_1_265 ec7940_839_1_272 (ec7940_839_1_608 p)

private theorem ec7940_839_1_621 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_470 p) (Nat.mul (Nat.succ (nat_lit 1638399)) ec7940_839_1_382) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_478 p ec7940_839_1_382 Bool.false (nat_lit 1638399) (ec7940_839_1_611 p)

private theorem ec7940_839_1_622 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_446 p) (Nat.mul (Nat.succ (nat_lit 1082)) ec7940_839_1_313) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_449 p ec7940_839_1_313 Bool.true (nat_lit 1082) (ec7940_839_1_616 p)

private theorem ec7940_839_1_623 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_470 p) (Nat.mul (Nat.succ (nat_lit 1638399)) ec7940_839_1_383) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_478 p ec7940_839_1_383 Bool.false (nat_lit 1638399) (ec7940_839_1_613 p)

private theorem ec7940_839_1_624 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LE.le Real Real.instLE (ec7940_839_1_227 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_839_1_71 p) ec7940_839_1_145) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_446 p) (Nat.add ec7940_839_1_273 ec7940_839_1_325) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_454 p (ec7940_839_1_227 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_839_1_71 p) ec7940_839_1_145) ec7940_839_1_273 ec7940_839_1_325 (ec7940_839_1_445 p ec7940_839_1_127 (ec7940_839_1_227 p) (ec7940_839_1_417 p) (ec7940_839_1_498 p)) (ec7940_839_1_579 p)

private theorem ec7940_839_1_625 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19660890054200) ec7940_839_1_214 (ec7940_839_1_467 p)) ec7940_839_1_46 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_839_1_214 ec7940_839_1_3) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_471 p ec7940_839_1_3 ec7940_839_1_46 (ec7940_839_1_161 p) (ec7940_839_1_617 p)

private theorem ec7940_839_1_626 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19660890054200) ec7940_839_1_214 (ec7940_839_1_467 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec7940_839_1_46) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_839_1_214 ec7940_839_1_3) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_469 p ec7940_839_1_3 ec7940_839_1_46 (ec7940_839_1_161 p) (ec7940_839_1_617 p)

private theorem ec7940_839_1_627 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19660890054200) ec7940_839_1_214 (ec7940_839_1_467 p) ec7940_839_1_3 (ec7940_839_1_161 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_472 p ec7940_839_1_3 ec7940_839_1_46 (ec7940_839_1_161 p) (ec7940_839_1_617 p)

private theorem ec7940_839_1_628 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_839_1_470 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec7940_839_1_137)) (Nat.mul (nat_lit 100) ec7940_839_1_254) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_475 p ec7940_839_1_137 ec7940_839_1_254 (nat_lit 100) (ec7940_839_1_618 p)

private theorem ec7940_839_1_629 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_446 p) ec7940_839_1_358 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_446 p) (Nat.add ec7940_839_1_316 ec7940_839_1_358) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_448 p ec7940_839_1_316 ec7940_839_1_358 Bool.true Bool.false (ec7940_839_1_622 p)

private theorem ec7940_839_1_630 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_470 p) ec7940_839_1_428 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_470 p) (Nat.add ec7940_839_1_385 ec7940_839_1_428) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_482 p ec7940_839_1_385 ec7940_839_1_428 Bool.false Bool.false (ec7940_839_1_621 p)

private theorem ec7940_839_1_631 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_470 p) ec7940_839_1_392 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_470 p) (Nat.add ec7940_839_1_386 ec7940_839_1_392) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_482 p ec7940_839_1_386 ec7940_839_1_392 Bool.false Bool.false (ec7940_839_1_623 p)

private theorem ec7940_839_1_632 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19660890054200) ec7940_839_1_214 (ec7940_839_1_467 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec7940_839_1_134 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_839_1_214 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_469 p (nat_lit 1) (ec7940_839_1_134 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 19660890054200)) (ec7940_839_1_627 p)

private theorem ec7940_839_1_633 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19660890054200) ec7940_839_1_214 (ec7940_839_1_467 p)) (ec7940_839_1_134 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_839_1_214 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_471 p (nat_lit 1) (ec7940_839_1_134 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 19660890054200)) (ec7940_839_1_627 p)

private theorem ec7940_839_1_634 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_839_1_470 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec7940_839_1_46) (Nat.mul (nat_lit 70) ec7940_839_1_237) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_485 p (nat_lit 70) (ec7940_839_1_625 p)

private theorem ec7940_839_1_635 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_839_1_470 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) ec7940_839_1_46)) (Nat.mul (nat_lit 1000000) ec7940_839_1_239) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_475 p ec7940_839_1_46 ec7940_839_1_239 (nat_lit 1000000) (ec7940_839_1_626 p)

private theorem ec7940_839_1_636 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_839_1_470 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec7940_839_1_46) (Nat.mul (nat_lit 1048576) ec7940_839_1_237) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_485 p (nat_lit 1048576) (ec7940_839_1_625 p)

private theorem ec7940_839_1_637 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_839_1_470 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec7940_839_1_46) ec7940_839_1_256 → @LT.lt Real Real.instLT ec7940_839_1_148 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec7940_839_1_46) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_470 p) (Nat.add ec7940_839_1_264 ec7940_839_1_256) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_477 p ec7940_839_1_148 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec7940_839_1_46) ec7940_839_1_264 ec7940_839_1_256 (ec7940_839_1_628 p)

private theorem ec7940_839_1_638 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_446 p) (Nat.add ec7940_839_1_198 ec7940_839_1_212) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_540 p (ec7940_839_1_530 p)

private theorem ec7940_839_1_639 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LT.lt Real Real.instLT ec7940_839_1_76 (ec7940_839_1_158 ec7940_839_1_152) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_446 p) (Nat.add ec7940_839_1_190 ec7940_839_1_337) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_520 p (ec7940_839_1_552 p)

private theorem ec7940_839_1_640 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec7940_839_1_46 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_470 p) (Nat.add (nat_lit 0) ec7940_839_1_237) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_477 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec7940_839_1_46 (nat_lit 0) ec7940_839_1_237 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec7940_839_1_470 p)) (ec7940_839_1_625 p)

private theorem ec7940_839_1_641 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_470 p) (Nat.add (nat_lit 0) ec7940_839_1_237) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_640 p OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

private theorem ec7940_839_1_642 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_839_1_470 p) ec7940_839_1_75 ec7940_839_1_263 → @Eq Real ec7940_839_1_75 ec7940_839_1_73 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_470 p) (Nat.add ec7940_839_1_252 ec7940_839_1_263) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_474 p ec7940_839_1_73 ec7940_839_1_75 ec7940_839_1_252 ec7940_839_1_263 (ec7940_839_1_635 p)

private theorem ec7940_839_1_643 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_839_1_470 p) (ec7940_839_1_71 p) ec7940_839_1_306 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_839_1_470 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_839_1_134 p) (ec7940_839_1_71 p)) (Nat.add ec7940_839_1_225 ec7940_839_1_306) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_476 p (ec7940_839_1_134 p) (ec7940_839_1_71 p) ec7940_839_1_225 ec7940_839_1_306 (ec7940_839_1_633 p)

private theorem ec7940_839_1_644 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_839_1_470 p) (ec7940_839_1_146 p) ec7940_839_1_281 → @Eq Real (ec7940_839_1_134 p) (ec7940_839_1_146 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_470 p) (Nat.add ec7940_839_1_226 ec7940_839_1_281) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_480 p (ec7940_839_1_134 p) (ec7940_839_1_146 p) ec7940_839_1_226 ec7940_839_1_281 (ec7940_839_1_632 p)

private theorem ec7940_839_1_645 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LE.le Real Real.instLE (ec7940_839_1_233 p) (ec7940_839_1_228 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_470 p) (Nat.add ec7940_839_1_300 ec7940_839_1_304) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_545 p (ec7940_839_1_526 p)

private theorem ec7940_839_1_646 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_470 p) (Nat.mul (Nat.succ (nat_lit 4915145344959)) ec7940_839_1_250) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_478 p ec7940_839_1_250 Bool.true (nat_lit 4915145344959) (ec7940_839_1_641 p)

private theorem ec7940_839_1_647 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_446 p) (Nat.add ec7940_839_1_362 ec7940_839_1_331) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_448 p ec7940_839_1_362 ec7940_839_1_331 Bool.false Bool.false (ec7940_839_1_449 p ec7940_839_1_359 Bool.false (nat_lit 6399) (ec7940_839_1_451 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec7940_839_1_21) ec7940_839_1_22 ec7940_839_1_294 ec7940_839_1_274 (ec7940_839_1_447 p ec7940_839_1_21 ec7940_839_1_286 (nat_lit 6) (ec7940_839_1_445 p ec7940_839_1_164 ec7940_839_1_21 (ec7940_839_1_433 p) (ec7940_839_1_492 p))) (ec7940_839_1_443 p ec7940_839_1_141 ec7940_839_1_22 (ec7940_839_1_427 p) (ec7940_839_1_497 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 15625) (nat_lit 6) (nat_lit 5) ((by decide +kernel))))) (ec7940_839_1_577 p)

private theorem ec7940_839_1_648 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_446 p) (Nat.add ec7940_839_1_190 ec7940_839_1_337) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_639 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLt Bool.false Bool.false Bool.false (nat_lit 0) (nat_lit 1) ec7940_839_1_46 ec7940_839_1_137 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1352) ec7940_839_1_31 ec7940_839_1_204 (Nat.add ec7940_839_1_155 ec7940_839_1_111) ec7940_839_1_46 ec7940_839_1_145 ec7940_839_1_57 (Nat.mul (nat_lit 2) ec7940_839_1_87) ec7940_839_1_405 (ec7940_839_1_249 ec7940_839_1_137 ec7940_839_1_87 (nat_lit 2) (ec7940_839_1_246 ec7940_839_1_2 ec7940_839_1_137 ec7940_839_1_101 ec7940_839_1_244)) (nat_lit 99) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec7940_839_1_240 ec7940_839_1_155 ec7940_839_1_111 Bool.true Bool.true (ec7940_839_1_251 ec7940_839_1_140 Bool.true (nat_lit 1) (ec7940_839_1_255 ec7940_839_1_77 ec7940_839_1_148 ec7940_839_1_90 ec7940_839_1_97 (ec7940_839_1_249 ec7940_839_1_46 ec7940_839_1_56 (nat_lit 69) (ec7940_839_1_246 (nat_lit 1) ec7940_839_1_46 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1352)) ec7940_839_1_374)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec7940_839_1_240 ec7940_839_1_137 ec7940_839_1_79 (nat_lit 100) (ec7940_839_1_245 ec7940_839_1_2 ec7940_839_1_137 ec7940_839_1_101 ec7940_839_1_244)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1)) (ec7940_839_1_251 ec7940_839_1_88 Bool.true (nat_lit 37) (ec7940_839_1_255 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec7940_839_1_46 (nat_lit 0) ec7940_839_1_57 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec7940_839_1_240) ec7940_839_1_405 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)))))

private theorem ec7940_839_1_649 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_446 p) (Nat.mul (Nat.succ (nat_lit 6399)) ec7940_839_1_375) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_449 p ec7940_839_1_375 Bool.true (nat_lit 6399) (ec7940_839_1_648 p)

private theorem ec7940_839_1_650 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_446 p) ec7940_839_1_384 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_446 p) (Nat.add ec7940_839_1_376 ec7940_839_1_384) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_448 p ec7940_839_1_376 ec7940_839_1_384 Bool.true Bool.false (ec7940_839_1_649 p)

private theorem ec7940_839_1_651 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 19660890054200) ec7940_839_1_214 (Nat.add (Nat.add ec7940_839_1_488 ec7940_839_1_493) (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 4) ec7940_839_1_275) (ec7940_839_1_219 ec7940_839_1_194))))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19660890054200) ec7940_839_1_214 (ec7940_839_1_467 p)) (Nat.add ec7940_839_1_488 ec7940_839_1_493) s → @LE.le Real Real.instLE (ec7940_839_1_218 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec7940_839_1_42 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 19660890054200) ec7940_839_1_214 (ec7940_839_1_467 p) (Nat.add ec7940_839_1_488 ec7940_839_1_493) (ec7940_839_1_218 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec7940_839_1_42 p)) (ec7940_839_1_219 ec7940_839_1_194) (Nat.mul (nat_lit 4) ec7940_839_1_275) (ec7940_839_1_471 p ec7940_839_1_194 (ec7940_839_1_218 p) (ec7940_839_1_464 p) (ec7940_839_1_496 p)) (ec7940_839_1_600 p)

private theorem ec7940_839_1_652 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 19660890054200) ec7940_839_1_214 (Nat.add (Nat.add ec7940_839_1_488 ec7940_839_1_493) (Nat.mul (Nat.succ (nat_lit 1638399)) (Nat.add (Nat.mul (nat_lit 4) ec7940_839_1_275) (ec7940_839_1_219 ec7940_839_1_194))))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19660890054200) ec7940_839_1_214 (ec7940_839_1_467 p)) (Nat.add ec7940_839_1_488 ec7940_839_1_493) s → @LE.le Real Real.instLE (ec7940_839_1_218 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec7940_839_1_42 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_651 p (nat_lit 1638399)

private theorem ec7940_839_1_653 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19660890054200) ec7940_839_1_214 (ec7940_839_1_467 p)) (Nat.add ec7940_839_1_488 ec7940_839_1_493) s → @LE.le Real Real.instLE (ec7940_839_1_218 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec7940_839_1_42 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_652 p ((by decide +kernel))

private theorem ec7940_839_1_654 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19660890054200) ec7940_839_1_214 (ec7940_839_1_467 p)) (Nat.add ec7940_839_1_488 ec7940_839_1_493) Bool.true → @LE.le Real Real.instLE (ec7940_839_1_218 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec7940_839_1_42 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_653 p Bool.true

private theorem ec7940_839_1_655 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (ec7940_839_1_257 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_839_1_174 p) ec7940_839_1_17) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_470 p) (Nat.add ec7940_839_1_310 ec7940_839_1_380) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_480 p (ec7940_839_1_257 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_839_1_174 p) ec7940_839_1_17) ec7940_839_1_310 ec7940_839_1_380 (ec7940_839_1_469 p ec7940_839_1_170 (ec7940_839_1_257 p) (ec7940_839_1_439 p) (ec7940_839_1_506 p)) (ec7940_839_1_614 p)

private theorem ec7940_839_1_656 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LE.le Real Real.instLE (ec7940_839_1_78 p) (ec7940_839_1_84 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_470 p) (Nat.add ec7940_839_1_287 ec7940_839_1_297) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_586 p (ec7940_839_1_546 p)

private theorem ec7940_839_1_657 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_446 p) (Nat.add ec7940_839_1_316 ec7940_839_1_358) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_629 p (ec7940_839_1_449 p ec7940_839_1_356 Bool.false (nat_lit 6399) (ec7940_839_1_451 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec7940_839_1_71 p)) (ec7940_839_1_160 p) ec7940_839_1_267 ec7940_839_1_293 (ec7940_839_1_447 p (ec7940_839_1_71 p) ec7940_839_1_248 (nat_lit 2) (ec7940_839_1_445 p ec7940_839_1_117 (ec7940_839_1_71 p) (ec7940_839_1_404 p) (ec7940_839_1_501 p))) (ec7940_839_1_443 p ec7940_839_1_166 (ec7940_839_1_160 p) (ec7940_839_1_434 p) (ec7940_839_1_442 p)) (ec7940_839_1_121 p).2.1))

private theorem ec7940_839_1_658 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real ec7940_839_1_19 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec7940_839_1_17) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_470 p) (Nat.add ec7940_839_1_289 ec7940_839_1_299) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_578 p (ec7940_839_1_569 p)

private theorem ec7940_839_1_659 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_470 p) (Nat.add ec7940_839_1_289 ec7940_839_1_299) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_658 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 4) (nat_lit 2) (nat_lit 2) ((by decide +kernel)))

private theorem ec7940_839_1_660 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_470 p) (Nat.add ec7940_839_1_287 ec7940_839_1_297) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_656 p (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec7940_839_1_39 p) (ec7940_839_1_65 p) (ec7940_839_1_10 p).2.1 (ec7940_839_1_489 p))

private theorem ec7940_839_1_661 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_446 p) ec7940_839_1_400 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_446 p) (Nat.add ec7940_839_1_407 ec7940_839_1_400) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_448 p ec7940_839_1_407 ec7940_839_1_400 Bool.true Bool.false (ec7940_839_1_657 p)

private theorem ec7940_839_1_662 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_470 p) (Nat.mul (Nat.succ (nat_lit 1638399)) ec7940_839_1_370) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_478 p ec7940_839_1_370 Bool.false (nat_lit 1638399) (ec7940_839_1_659 p)

private theorem ec7940_839_1_663 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (ec7940_839_1_84 p) (ec7940_839_1_42 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_470 p) (Nat.add ec7940_839_1_298 ec7940_839_1_278) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_558 p (ec7940_839_1_596 p)

private theorem ec7940_839_1_664 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_470 p) (Nat.add ec7940_839_1_298 ec7940_839_1_278) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_663 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec7940_839_1_42 p)).2

private theorem ec7940_839_1_665 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_470 p) (Nat.mul (Nat.succ (nat_lit 1638399)) ec7940_839_1_368) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_478 p ec7940_839_1_368 Bool.false (nat_lit 1638399) (ec7940_839_1_660 p)

private theorem ec7940_839_1_666 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_839_1_470 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_839_1_78 p) ec7940_839_1_19) (Nat.add ec7940_839_1_288 ec7940_839_1_291) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_585 p (ec7940_839_1_572 p)

private theorem ec7940_839_1_667 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_446 p) (Nat.add ec7940_839_1_339 ec7940_839_1_395) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_575 p (ec7940_839_1_590 p)

private theorem ec7940_839_1_668 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_470 p) (Nat.mul (Nat.succ (nat_lit 1638399)) ec7940_839_1_364) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_478 p ec7940_839_1_364 Bool.false (nat_lit 1638399) (ec7940_839_1_664 p)

private theorem ec7940_839_1_669 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_839_1_470 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_839_1_134 p) (ec7940_839_1_71 p)) (Nat.add ec7940_839_1_225 ec7940_839_1_306) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_643 p (ec7940_839_1_471 p ec7940_839_1_167 (ec7940_839_1_71 p) (ec7940_839_1_435 p) (ec7940_839_1_509 p))

private theorem ec7940_839_1_670 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_470 p) ec7940_839_1_426 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_470 p) (Nat.add ec7940_839_1_372 ec7940_839_1_426) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_482 p ec7940_839_1_372 ec7940_839_1_426 Bool.false Bool.true (ec7940_839_1_662 p)

private theorem ec7940_839_1_671 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_446 p) ec7940_839_1_425 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_446 p) (Nat.add ec7940_839_1_420 ec7940_839_1_425) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_448 p ec7940_839_1_420 ec7940_839_1_425 Bool.false Bool.true (ec7940_839_1_667 p)

private theorem ec7940_839_1_672 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_446 p) (Nat.add ec7940_839_1_338 ec7940_839_1_388) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_565 p (ec7940_839_1_605 p)

private theorem ec7940_839_1_673 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_446 p) (Nat.add ec7940_839_1_336 ec7940_839_1_322) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_583 p (ec7940_839_1_593 p)

private theorem ec7940_839_1_674 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_446 p) ec7940_839_1_411 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_446 p) (Nat.add ec7940_839_1_419 ec7940_839_1_411) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_448 p ec7940_839_1_419 ec7940_839_1_411 Bool.false Bool.false (ec7940_839_1_672 p)

private theorem ec7940_839_1_675 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_470 p) (Nat.add ec7940_839_1_386 ec7940_839_1_392) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_631 p (ec7940_839_1_549 p)

private theorem ec7940_839_1_676 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real ec7940_839_1_17 ec7940_839_1_137 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_470 p) (Nat.add ec7940_839_1_295 ec7940_839_1_253) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_570 p (ec7940_839_1_619 p)

private theorem ec7940_839_1_677 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_470 p) (Nat.add ec7940_839_1_295 ec7940_839_1_253) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_676 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)

private theorem ec7940_839_1_678 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (ec7940_839_1_187 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_839_1_134 p) (ec7940_839_1_71 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_470 p) (Nat.add ec7940_839_1_320 ec7940_839_1_360) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_480 p (ec7940_839_1_187 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_839_1_134 p) (ec7940_839_1_71 p)) ec7940_839_1_320 ec7940_839_1_360 (ec7940_839_1_469 p ec7940_839_1_206 (ec7940_839_1_187 p) (ec7940_839_1_466 p) (ec7940_839_1_473 p)) (ec7940_839_1_669 p)

private theorem ec7940_839_1_679 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_470 p) (Nat.mul (Nat.succ (nat_lit 4915199)) ec7940_839_1_355) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_478 p ec7940_839_1_355 Bool.false (nat_lit 4915199) (ec7940_839_1_677 p)

private theorem ec7940_839_1_680 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_446 p) (Nat.add ec7940_839_1_350 ec7940_839_1_318) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_563 p (ec7940_839_1_638 p)

private theorem ec7940_839_1_681 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_470 p) ec7940_839_1_401 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_470 p) (Nat.add ec7940_839_1_357 ec7940_839_1_401) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_482 p ec7940_839_1_357 ec7940_839_1_401 Bool.false Bool.true (ec7940_839_1_679 p)

private theorem ec7940_839_1_682 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LE.le Real Real.instLE (ec7940_839_1_45 p) (ec7940_839_1_42 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_470 p) (Nat.add ec7940_839_1_270 ec7940_839_1_278) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_610 p (ec7940_839_1_596 p)

private theorem ec7940_839_1_683 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_470 p) (Nat.add ec7940_839_1_270 ec7940_839_1_278) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_682 p (ec7940_839_1_107 p)

private theorem ec7940_839_1_684 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_446 p) ec7940_839_1_432 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_446 p) (Nat.add ec7940_839_1_403 ec7940_839_1_432) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_448 p ec7940_839_1_403 ec7940_839_1_432 Bool.true Bool.true (ec7940_839_1_680 p)

private theorem ec7940_839_1_685 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_470 p) (Nat.mul (Nat.succ (nat_lit 4915174)) ec7940_839_1_353) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_478 p ec7940_839_1_353 Bool.false (nat_lit 4915174) (ec7940_839_1_683 p)

private theorem ec7940_839_1_686 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LE.le Real Real.instLE ec7940_839_1_75 (ec7940_839_1_45 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_470 p) (Nat.add ec7940_839_1_265 ec7940_839_1_272) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_620 p (ec7940_839_1_601 p)

private theorem ec7940_839_1_687 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_470 p) (Nat.add ec7940_839_1_265 ec7940_839_1_272) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_686 p (ec7940_839_1_114 p)

private theorem ec7940_839_1_688 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (ec7940_839_1_134 p) (ec7940_839_1_146 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_470 p) (Nat.add ec7940_839_1_226 ec7940_839_1_281) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_644 p (ec7940_839_1_589 p)

private theorem ec7940_839_1_689 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_470 p) (Nat.add ec7940_839_1_226 ec7940_839_1_281) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_688 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec7940_839_1_125 p) (ec7940_839_1_138 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul ec7940_839_1_29 (ec7940_839_1_5 p)))

private theorem ec7940_839_1_690 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_470 p) (Nat.mul (Nat.succ (nat_lit 4915174)) ec7940_839_1_348) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_478 p ec7940_839_1_348 Bool.false (nat_lit 4915174) (ec7940_839_1_687 p)

private theorem ec7940_839_1_691 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_839_1_470 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_839_1_42 p) ec7940_839_1_72) (Nat.add ec7940_839_1_278 ec7940_839_1_258) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_604 p (ec7940_839_1_636 p)

private theorem ec7940_839_1_692 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_470 p) (Nat.mul (Nat.succ (nat_lit 1638399)) ec7940_839_1_343) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_478 p ec7940_839_1_343 Bool.false (nat_lit 1638399) (ec7940_839_1_689 p)

private theorem ec7940_839_1_693 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_470 p) ec7940_839_1_354 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_470 p) (Nat.add ec7940_839_1_352 ec7940_839_1_354) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_482 p ec7940_839_1_352 ec7940_839_1_354 Bool.false Bool.false (ec7940_839_1_690 p)

private theorem ec7940_839_1_694 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real ec7940_839_1_75 ec7940_839_1_73 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_470 p) (Nat.add ec7940_839_1_252 ec7940_839_1_263) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_642 p (ec7940_839_1_609 p)

private theorem ec7940_839_1_695 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_470 p) (Nat.add ec7940_839_1_252 ec7940_839_1_263) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_694 p ec7940_839_1_156

private theorem ec7940_839_1_696 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_470 p) (Nat.mul (Nat.succ (nat_lit 4915174)) ec7940_839_1_342) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_478 p ec7940_839_1_342 Bool.false (nat_lit 4915174) (ec7940_839_1_695 p)

private theorem ec7940_839_1_697 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LT.lt Real Real.instLT ec7940_839_1_148 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec7940_839_1_46) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_470 p) (Nat.add ec7940_839_1_264 ec7940_839_1_256) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_637 p (ec7940_839_1_634 p)

private theorem ec7940_839_1_698 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_470 p) (Nat.add ec7940_839_1_264 ec7940_839_1_256) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_697 p OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2

private theorem ec7940_839_1_699 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_470 p) ec7940_839_1_366 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_470 p) (Nat.add ec7940_839_1_345 ec7940_839_1_366) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_482 p ec7940_839_1_345 ec7940_839_1_366 Bool.false Bool.false (ec7940_839_1_696 p)

private theorem ec7940_839_1_700 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_470 p) (Nat.mul (Nat.succ (nat_lit 49151)) ec7940_839_1_341) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_478 p ec7940_839_1_341 Bool.true (nat_lit 49151) (ec7940_839_1_698 p)

private theorem ec7940_839_1_701 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_470 p) ec7940_839_1_268 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_470 p) (Nat.add ec7940_839_1_346 ec7940_839_1_268) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_482 p ec7940_839_1_346 ec7940_839_1_268 Bool.true Bool.true (ec7940_839_1_700 p)

private theorem ec7940_839_1_702 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (ec7940_839_1_146 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_839_1_78 p) ec7940_839_1_19) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_470 p) (Nat.add ec7940_839_1_283 ec7940_839_1_363) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_597 p (ec7940_839_1_666 p)

private theorem ec7940_839_1_703 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_470 p) (Nat.add ec7940_839_1_283 ec7940_839_1_363) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_702 p ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec7940_839_1_138 p) (ec7940_839_1_39 p) Bool.false (nat_lit 4) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec7940_839_1_74 (ec7940_839_1_39 p) Bool.false (nat_lit 4) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec7940_839_1_29)) ((by decide +kernel))).1 (ec7940_839_1_489 p))

private theorem ec7940_839_1_704 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_470 p) (Nat.mul (Nat.succ (nat_lit 1638399)) ec7940_839_1_399) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_478 p ec7940_839_1_399 Bool.false (nat_lit 1638399) (ec7940_839_1_703 p)

private theorem ec7940_839_1_705 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_470 p) (Nat.add ec7940_839_1_396 ec7940_839_1_349) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_532 p (ec7940_839_1_692 p)

private theorem ec7940_839_1_706 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec7940_839_1_71 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_839_1_42 p) ec7940_839_1_72) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_470 p) (Nat.add ec7940_839_1_308 ec7940_839_1_347) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_533 p (ec7940_839_1_691 p)

private theorem ec7940_839_1_707 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_470 p) (Nat.add ec7940_839_1_308 ec7940_839_1_347) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_706 p ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec7940_839_1_42 p)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec7940_839_1_14 p)).1)

private theorem ec7940_839_1_708 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_470 p) ec7940_839_1_436 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_470 p) (Nat.add ec7940_839_1_402 ec7940_839_1_436) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_482 p ec7940_839_1_402 ec7940_839_1_436 Bool.false Bool.false (ec7940_839_1_704 p)

private theorem ec7940_839_1_709 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_470 p) (Nat.mul (Nat.succ (nat_lit 24)) ec7940_839_1_398) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_478 p ec7940_839_1_398 Bool.true (nat_lit 24) (ec7940_839_1_707 p)

private theorem ec7940_839_1_710 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_470 p) ec7940_839_1_437 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_470 p) (Nat.add ec7940_839_1_421 ec7940_839_1_437) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_482 p ec7940_839_1_421 ec7940_839_1_437 Bool.false Bool.true (ec7940_839_1_705 p)

private theorem ec7940_839_1_711 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_470 p) (Nat.add ec7940_839_1_385 ec7940_839_1_428) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_630 p (ec7940_839_1_675 p)

private theorem ec7940_839_1_712 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_446 p) (Nat.add ec7940_839_1_419 ec7940_839_1_411) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_674 p (ec7940_839_1_647 p)

private theorem ec7940_839_1_713 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_446 p) ec7940_839_1_458 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_446 p) (Nat.add ec7940_839_1_440 ec7940_839_1_458) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_448 p ec7940_839_1_440 ec7940_839_1_458 Bool.false Bool.true (ec7940_839_1_712 p)

private theorem ec7940_839_1_714 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_446 p) (Nat.add ec7940_839_1_407 ec7940_839_1_400) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_661 p (ec7940_839_1_673 p)

private theorem ec7940_839_1_715 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_470 p) (Nat.add ec7940_839_1_346 ec7940_839_1_268) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_701 p (ec7940_839_1_646 p)

private theorem ec7940_839_1_716 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_470 p) ec7940_839_1_414 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_470 p) (Nat.add ec7940_839_1_389 ec7940_839_1_414) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_482 p ec7940_839_1_389 ec7940_839_1_414 Bool.true Bool.false (ec7940_839_1_715 p)

private theorem ec7940_839_1_717 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_470 p) (Nat.add ec7940_839_1_345 ec7940_839_1_366) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_699 p (ec7940_839_1_668 p)

private theorem ec7940_839_1_718 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_470 p) ec7940_839_1_438 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_470 p) (Nat.add ec7940_839_1_416 ec7940_839_1_438) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_482 p ec7940_839_1_416 ec7940_839_1_438 Bool.false Bool.false (ec7940_839_1_717 p)

private theorem ec7940_839_1_719 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_470 p) (Nat.add ec7940_839_1_352 ec7940_839_1_354) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_693 p (ec7940_839_1_685 p)

private theorem ec7940_839_1_720 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_470 p) (Nat.add ec7940_839_1_357 ec7940_839_1_401) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_681 p (ec7940_839_1_709 p)

private theorem ec7940_839_1_721 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_446 p) (Nat.add ec7940_839_1_403 ec7940_839_1_432) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_684 p (ec7940_839_1_714 p)

private theorem ec7940_839_1_722 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_446 p) ec7940_839_1_487 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_446 p) (Nat.add ec7940_839_1_459 ec7940_839_1_487) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_448 p ec7940_839_1_459 ec7940_839_1_487 Bool.true Bool.true (ec7940_839_1_721 p)

private theorem ec7940_839_1_723 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_470 p) (Nat.add ec7940_839_1_372 ec7940_839_1_426) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_670 p (ec7940_839_1_720 p)

private theorem ec7940_839_1_724 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_470 p) (Nat.add ec7940_839_1_416 ec7940_839_1_438) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_718 p (ec7940_839_1_711 p)

private theorem ec7940_839_1_725 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_470 p) (Nat.add ec7940_839_1_389 ec7940_839_1_414) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_716 p (ec7940_839_1_719 p)

private theorem ec7940_839_1_726 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_470 p) ec7940_839_1_463 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_470 p) (Nat.add ec7940_839_1_431 ec7940_839_1_463) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_482 p ec7940_839_1_431 ec7940_839_1_463 Bool.true Bool.false (ec7940_839_1_725 p)

private theorem ec7940_839_1_727 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_470 p) (Nat.add ec7940_839_1_421 ec7940_839_1_437) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_710 p (ec7940_839_1_723 p)

private theorem ec7940_839_1_728 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_470 p) ec7940_839_1_468 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_470 p) (Nat.add ec7940_839_1_465 ec7940_839_1_468) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_482 p ec7940_839_1_465 ec7940_839_1_468 Bool.true Bool.false (ec7940_839_1_727 p)

private theorem ec7940_839_1_729 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_470 p) (Nat.add ec7940_839_1_431 ec7940_839_1_463) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_726 p (ec7940_839_1_724 p)

private theorem ec7940_839_1_730 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_470 p) ec7940_839_1_493 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_470 p) (Nat.add ec7940_839_1_488 ec7940_839_1_493) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_482 p ec7940_839_1_488 ec7940_839_1_493 Bool.true Bool.true (ec7940_839_1_729 p)

private theorem ec7940_839_1_731 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), Not (@LT.lt Nat instLTNat (ec7940_839_1_211 p) (ec7940_839_1_210 p)) → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (ec7940_839_1_210 p)) (@Nat.cast Real Real.instNatCast (ec7940_839_1_211 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (h : Not (@LT.lt Nat instLTNat (ec7940_839_1_211 p) (ec7940_839_1_210 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natNLt (ec7940_839_1_211 p) (ec7940_839_1_210 p) h

private theorem ec7940_839_1_732 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), Not (@LT.lt Nat instLTNat (ec7940_839_1_211 p) (ec7940_839_1_210 p)) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec7940_839_1_169 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (h : Not (@LT.lt Nat instLTNat (ec7940_839_1_211 p) (ec7940_839_1_210 p))) ↦ ec7940_839_1_54 (ec7940_839_1_323 p) (Nat.add ec7940_839_1_86 ec7940_839_1_128) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec7940_839_1_169 p) (nat_lit 0) ec7940_839_1_92 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec7940_839_1_333 p)) (ec7940_839_1_330 p ec7940_839_1_12 (ec7940_839_1_169 p) (ec7940_839_1_269 p) (ec7940_839_1_329 p)) (nat_lit 1) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec7940_839_1_333 p) ec7940_839_1_86 ec7940_839_1_128 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec7940_839_1_333 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec7940_839_1_238 p) (nat_lit 0) ec7940_839_1_58 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec7940_839_1_333 p)) (ec7940_839_1_332 p (nat_lit 1) (ec7940_839_1_238 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec7940_839_1_423 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec7940_839_1_216 p) (ec7940_839_1_238 p) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec7940_839_1_221 p) (ec7940_839_1_216 p) (ec7940_839_1_491 p) (ec7940_839_1_731 p h)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe (ec7940_839_1_216 p) (ec7940_839_1_238 p) (ec7940_839_1_185 p)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec7940_839_1_333 p) (ec7940_839_1_238 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec7940_839_1_169 p)) ec7940_839_1_60 ec7940_839_1_105 (ec7940_839_1_330 p (nat_lit 1) (ec7940_839_1_238 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec7940_839_1_423 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec7940_839_1_333 p) (ec7940_839_1_169 p) ec7940_839_1_95 (nat_lit 2) (ec7940_839_1_332 p ec7940_839_1_12 (ec7940_839_1_169 p) (ec7940_839_1_269 p) (ec7940_839_1_329 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec7940_839_1_238 p) (ec7940_839_1_169 p) Bool.false (nat_lit 2) (nat_lit 0) (ec7940_839_1_260 p))))

private theorem ec7940_839_1_733 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), Not (@LT.lt Nat instLTNat (ec7940_839_1_211 p) (ec7940_839_1_210 p)) → False :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (h : Not (@LT.lt Nat instLTNat (ec7940_839_1_211 p) (ec7940_839_1_210 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 1397708) ec7940_839_1_171 (ec7940_839_1_441 p) (Nat.add ec7940_839_1_459 ec7940_839_1_487) (ec7940_839_1_722 p (ec7940_839_1_713 p (ec7940_839_1_671 p (ec7940_839_1_650 p (ec7940_839_1_449 p ec7940_839_1_381 Bool.false (nat_lit 6399) (ec7940_839_1_624 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false (nat_lit 0) (nat_lit 2) (ec7940_839_1_218 p) (ec7940_839_1_42 p) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec7940_839_1_276 p) (ec7940_839_1_218 p) (ec7940_839_1_494 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec7940_839_1_218 p) (ec7940_839_1_276 p) (ec7940_839_1_490 p))) (ec7940_839_1_654 p (ec7940_839_1_730 p (ec7940_839_1_728 p (ec7940_839_1_482 p ec7940_839_1_422 ec7940_839_1_461 Bool.false Bool.false (ec7940_839_1_482 p ec7940_839_1_379 ec7940_839_1_371 Bool.false Bool.false (ec7940_839_1_478 p ec7940_839_1_377 Bool.false (nat_lit 1638399) (ec7940_839_1_645 p (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec7940_839_1_221 p) (ec7940_839_1_216 p) (ec7940_839_1_731 p h) (ec7940_839_1_491 p)))) (ec7940_839_1_665 p)) (ec7940_839_1_708 p (ec7940_839_1_482 p ec7940_839_1_415 ec7940_839_1_409 Bool.false Bool.false (ec7940_839_1_478 p ec7940_839_1_412 Bool.false (nat_lit 1638399) (ec7940_839_1_655 p ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec7940_839_1_238 p) (ec7940_839_1_169 p) Bool.false (nat_lit 2) (nat_lit 1) (ec7940_839_1_260 p) ((by decide +kernel))).1 (ec7940_839_1_732 p h)))) (ec7940_839_1_478 p ec7940_839_1_408 Bool.false (nat_lit 1638399) (ec7940_839_1_678 p ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec7940_839_1_125 p) (ec7940_839_1_42 p)).2.2.2.2.2.2.2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec7940_839_1_169 p) (ec7940_839_1_179 p) (ec7940_839_1_732 p h) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe (ec7940_839_1_169 p) (ec7940_839_1_179 p) (ec7940_839_1_126 p))))))))))))))))))) ((by decide +kernel))

private theorem ec7940_4696_1_62 :
    ∀ (y : Real) (s : Bool) (n d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale ec7940_4696_1_58 (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) s n d → OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec7940_4696_1_58 y) y s n d :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec7940_4696_1_58

private theorem ec7940_4696_1_102 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec7940_4696_1_58 (ec7940_4696_1_20 p)) (ec7940_4696_1_20 p) Bool.false (nat_lit 10) (nat_lit 1) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_62 (ec7940_4696_1_20 p) Bool.false (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

private theorem ec7940_4696_1_130 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec7940_4696_1_25 ec7940_4696_1_118 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec7940_4696_1_25 ec7940_4696_1_118) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_4696_1_25 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4000004) ec7940_4696_1_25 ec7940_4696_1_118

private theorem ec7940_4696_1_133 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec7940_4696_1_25 ec7940_4696_1_118 ec7940_4696_1_25 ec7940_4696_1_118 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000004) ec7940_4696_1_25 ec7940_4696_1_118

private theorem ec7940_4696_1_135 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec7940_4696_1_25 ec7940_4696_1_118 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec7940_4696_1_25 ec7940_4696_1_118) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_4696_1_25 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4000004) ec7940_4696_1_25 ec7940_4696_1_118

private theorem ec7940_4696_1_232 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec7940_4696_1_25 ec7940_4696_1_118 ec7940_4696_1_3 ec7940_4696_1_77 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000004) ec7940_4696_1_25 ec7940_4696_1_118 ec7940_4696_1_3 ec7940_4696_1_55 ec7940_4696_1_77 ec7940_4696_1_133

private theorem ec7940_4696_1_322 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec7940_4696_1_20 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec7940_4696_1_55 (ec7940_4696_1_20 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4000004) ec7940_4696_1_25 ec7940_4696_1_118 (Nat.add ec7940_4696_1_85 ec7940_4696_1_100) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec7940_4696_1_55 (nat_lit 0) (ec7940_4696_1_30 ec7940_4696_1_3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec7940_4696_1_134) (ec7940_4696_1_135 ec7940_4696_1_3 ec7940_4696_1_55 ec7940_4696_1_77 ec7940_4696_1_133) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec7940_4696_1_134 ec7940_4696_1_85 ec7940_4696_1_100 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec7940_4696_1_134 ec7940_4696_1_65 Bool.true (nat_lit 999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec7940_4696_1_134 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec7940_4696_1_27 (nat_lit 0) ec7940_4696_1_45 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec7940_4696_1_134) (ec7940_4696_1_130 (nat_lit 1) ec7940_4696_1_27 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec7940_4696_1_232) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec7940_4696_1_134 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) ec7940_4696_1_27) ec7940_4696_1_55 ec7940_4696_1_68 ec7940_4696_1_66 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec7940_4696_1_134 ec7940_4696_1_27 ec7940_4696_1_51 (nat_lit 1000000) (ec7940_4696_1_135 (nat_lit 1) ec7940_4696_1_27 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec7940_4696_1_232)) (ec7940_4696_1_130 ec7940_4696_1_3 ec7940_4696_1_55 ec7940_4696_1_77 ec7940_4696_1_133) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec7940_4696_1_55 ec7940_4696_1_27 Bool.false (nat_lit 1000000) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec7940_4696_1_18))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe ec7940_4696_1_18 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.lower p).1)

private theorem ec7940_4696_1_329 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18064) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18064) ec7940_4696_1_163 (ec7940_4696_1_328 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18064) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18064) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18064) ec7940_4696_1_163 (ec7940_4696_1_328 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 18064) ec7940_4696_1_163 (ec7940_4696_1_328 p)

private theorem ec7940_4696_1_330 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18064) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18064) ec7940_4696_1_163 (ec7940_4696_1_328 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18064) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18064) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18064) ec7940_4696_1_163 (ec7940_4696_1_328 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_4696_1_163 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 18064) ec7940_4696_1_163 (ec7940_4696_1_328 p)

private theorem ec7940_4696_1_331 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18064) ec7940_4696_1_163 (ec7940_4696_1_328 p) ec7940_4696_1_163 (ec7940_4696_1_328 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 18064) ec7940_4696_1_163 (ec7940_4696_1_328 p)

private theorem ec7940_4696_1_333 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18064) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18064) ec7940_4696_1_163 (ec7940_4696_1_328 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18064) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18064) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18064) ec7940_4696_1_163 (ec7940_4696_1_328 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_4696_1_163 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 18064) ec7940_4696_1_163 (ec7940_4696_1_328 p)

private theorem ec7940_4696_1_336 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_4696_1_332 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_4696_1_332 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_4696_1_332 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec7940_4696_1_332 p)

private theorem ec7940_4696_1_338 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_4696_1_332 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_4696_1_332 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec7940_4696_1_332 p)

private theorem ec7940_4696_1_339 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_4696_1_332 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_4696_1_332 p) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4696_1_332 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec7940_4696_1_332 p)

private theorem ec7940_4696_1_347 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18064) ec7940_4696_1_163 (ec7940_4696_1_328 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec7940_4696_1_13) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_4696_1_163 ec7940_4696_1_153) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_333 p ec7940_4696_1_153 ec7940_4696_1_13 (ec7940_4696_1_327 p) (ec7940_4696_1_331 p)

private theorem ec7940_4696_1_348 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18064) ec7940_4696_1_163 (ec7940_4696_1_328 p) ec7940_4696_1_153 (ec7940_4696_1_327 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_329 p ec7940_4696_1_153 ec7940_4696_1_13 (ec7940_4696_1_327 p) (ec7940_4696_1_331 p)

private theorem ec7940_4696_1_349 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18064) ec7940_4696_1_163 (ec7940_4696_1_328 p) ec7940_4696_1_146 (ec7940_4696_1_325 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_329 p ec7940_4696_1_146 (ec7940_4696_1_113 p) (ec7940_4696_1_325 p) (ec7940_4696_1_348 p)

private theorem ec7940_4696_1_350 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18064) ec7940_4696_1_163 (ec7940_4696_1_328 p) ec7940_4696_1_144 (ec7940_4696_1_323 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_329 p ec7940_4696_1_144 (ec7940_4696_1_219 p) (ec7940_4696_1_323 p) (ec7940_4696_1_349 p)

private theorem ec7940_4696_1_351 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18064) ec7940_4696_1_163 (ec7940_4696_1_328 p) ec7940_4696_1_141 (ec7940_4696_1_321 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_329 p ec7940_4696_1_141 (ec7940_4696_1_125 p) (ec7940_4696_1_321 p) (ec7940_4696_1_350 p)

private theorem ec7940_4696_1_353 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18064) ec7940_4696_1_163 (ec7940_4696_1_328 p) ec7940_4696_1_137 (ec7940_4696_1_320 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_329 p ec7940_4696_1_137 (ec7940_4696_1_200 p) (ec7940_4696_1_320 p) (ec7940_4696_1_351 p)

private theorem ec7940_4696_1_356 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18064) ec7940_4696_1_163 (ec7940_4696_1_328 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec7940_4696_1_54 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_4696_1_163 ec7940_4696_1_132) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_333 p ec7940_4696_1_132 (ec7940_4696_1_54 p) (ec7940_4696_1_317 p) (ec7940_4696_1_353 p)

private theorem ec7940_4696_1_358 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18064) ec7940_4696_1_163 (ec7940_4696_1_328 p) ec7940_4696_1_132 (ec7940_4696_1_317 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_329 p ec7940_4696_1_132 (ec7940_4696_1_54 p) (ec7940_4696_1_317 p) (ec7940_4696_1_353 p)

private theorem ec7940_4696_1_360 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_4696_1_332 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec7940_4696_1_13) ec7940_4696_1_234 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_4696_1_332 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_4696_1_54 p) ec7940_4696_1_13)) (Nat.add ec7940_4696_1_223 ec7940_4696_1_234) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_336 p (ec7940_4696_1_54 p) ec7940_4696_1_13 ec7940_4696_1_223 ec7940_4696_1_234 (ec7940_4696_1_356 p)

private theorem ec7940_4696_1_361 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18064) ec7940_4696_1_163 (ec7940_4696_1_328 p) ec7940_4696_1_127 (ec7940_4696_1_315 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_329 p ec7940_4696_1_127 (ec7940_4696_1_189 p) (ec7940_4696_1_315 p) (ec7940_4696_1_358 p)

private theorem ec7940_4696_1_367 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18064) ec7940_4696_1_163 (ec7940_4696_1_328 p) ec7940_4696_1_123 (ec7940_4696_1_314 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_329 p ec7940_4696_1_123 (ec7940_4696_1_201 p) (ec7940_4696_1_314 p) (ec7940_4696_1_361 p)

private theorem ec7940_4696_1_369 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_4696_1_332 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_4696_1_54 p) ec7940_4696_1_13)) (Nat.add ec7940_4696_1_223 ec7940_4696_1_234) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_360 p (ec7940_4696_1_347 p)

private theorem ec7940_4696_1_372 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18064) ec7940_4696_1_163 (ec7940_4696_1_328 p) ec7940_4696_1_121 (ec7940_4696_1_310 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_329 p ec7940_4696_1_121 (ec7940_4696_1_148 p) (ec7940_4696_1_310 p) (ec7940_4696_1_367 p)

private theorem ec7940_4696_1_374 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_4696_1_332 p) (ec7940_4696_1_113 p) ec7940_4696_1_231 → @Eq Real (ec7940_4696_1_113 p) (ec7940_4696_1_57 p ec7940_4696_1_13) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4696_1_332 p) (Nat.add ec7940_4696_1_275 ec7940_4696_1_231) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_339 p (ec7940_4696_1_57 p ec7940_4696_1_13) (ec7940_4696_1_113 p) ec7940_4696_1_275 ec7940_4696_1_231 (ec7940_4696_1_369 p)

private theorem ec7940_4696_1_377 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18064) ec7940_4696_1_163 (ec7940_4696_1_328 p) ec7940_4696_1_115 (ec7940_4696_1_306 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_329 p ec7940_4696_1_115 (ec7940_4696_1_164 p) (ec7940_4696_1_306 p) (ec7940_4696_1_372 p)

private theorem ec7940_4696_1_384 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18064) ec7940_4696_1_163 (ec7940_4696_1_328 p) ec7940_4696_1_109 (ec7940_4696_1_304 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_329 p ec7940_4696_1_109 (ec7940_4696_1_47 p) (ec7940_4696_1_304 p) (ec7940_4696_1_377 p)

private theorem ec7940_4696_1_389 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18064) ec7940_4696_1_163 (ec7940_4696_1_328 p) ec7940_4696_1_103 (ec7940_4696_1_301 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_329 p ec7940_4696_1_103 (ec7940_4696_1_106 p) (ec7940_4696_1_301 p) (ec7940_4696_1_384 p)

private theorem ec7940_4696_1_394 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18064) ec7940_4696_1_163 (ec7940_4696_1_328 p) ec7940_4696_1_95 (ec7940_4696_1_296 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_329 p ec7940_4696_1_95 (ec7940_4696_1_171 p) (ec7940_4696_1_296 p) (ec7940_4696_1_389 p)

private theorem ec7940_4696_1_396 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec7940_4696_1_113 p) (ec7940_4696_1_57 p ec7940_4696_1_13) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4696_1_332 p) (Nat.add ec7940_4696_1_275 ec7940_4696_1_231) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_374 p (ec7940_4696_1_330 p ec7940_4696_1_146 (ec7940_4696_1_113 p) (ec7940_4696_1_325 p) (ec7940_4696_1_348 p))

private theorem ec7940_4696_1_397 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4696_1_332 p) (Nat.add ec7940_4696_1_275 ec7940_4696_1_231) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_396 p ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.true (ec7940_4696_1_108 p) (ec7940_4696_1_20 p) Bool.false (nat_lit 10) (nat_lit 1) (ec7940_4696_1_102 p) ((by decide +kernel))).1 (ec7940_4696_1_322 p))

private theorem ec7940_4696_1_400 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18064) ec7940_4696_1_163 (ec7940_4696_1_328 p) ec7940_4696_1_91 (ec7940_4696_1_286 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_329 p ec7940_4696_1_91 (ec7940_4696_1_111 p) (ec7940_4696_1_286 p) (ec7940_4696_1_394 p)

private theorem ec7940_4696_1_405 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18064) ec7940_4696_1_163 (ec7940_4696_1_328 p) ec7940_4696_1_86 (ec7940_4696_1_273 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_329 p ec7940_4696_1_86 (ec7940_4696_1_140 p) (ec7940_4696_1_273 p) (ec7940_4696_1_400 p)

private theorem ec7940_4696_1_412 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18064) ec7940_4696_1_163 (ec7940_4696_1_328 p) ec7940_4696_1_76 (ec7940_4696_1_239 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_329 p ec7940_4696_1_76 (ec7940_4696_1_165 p) (ec7940_4696_1_239 p) (ec7940_4696_1_405 p)

private theorem ec7940_4696_1_414 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18064) ec7940_4696_1_163 (ec7940_4696_1_328 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec7940_4696_1_12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_4696_1_163 ec7940_4696_1_69) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_333 p ec7940_4696_1_69 ec7940_4696_1_12 (ec7940_4696_1_235 p) (ec7940_4696_1_412 p)

private theorem ec7940_4696_1_416 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18064) ec7940_4696_1_163 (ec7940_4696_1_328 p) ec7940_4696_1_69 (ec7940_4696_1_235 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_329 p ec7940_4696_1_69 ec7940_4696_1_12 (ec7940_4696_1_235 p) (ec7940_4696_1_412 p)

private theorem ec7940_4696_1_419 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18064) ec7940_4696_1_163 (ec7940_4696_1_328 p) ec7940_4696_1_44 (ec7940_4696_1_199 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_329 p ec7940_4696_1_44 ec7940_4696_1_110 (ec7940_4696_1_199 p) (ec7940_4696_1_416 p)

private theorem ec7940_4696_1_422 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18064) ec7940_4696_1_163 (ec7940_4696_1_328 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec7940_4696_1_14) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_4696_1_163 ec7940_4696_1_16) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_333 p ec7940_4696_1_16 ec7940_4696_1_14 (ec7940_4696_1_172 p) (ec7940_4696_1_419 p)

private theorem ec7940_4696_1_431 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_4696_1_332 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec7940_4696_1_14)) (Nat.mul (nat_lit 1) ec7940_4696_1_177) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_338 p ec7940_4696_1_14 ec7940_4696_1_177 (nat_lit 1) (ec7940_4696_1_422 p)

private theorem ec7940_4696_1_437 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_4696_1_332 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec7940_4696_1_12) ec7940_4696_1_183 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_4696_1_332 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec7940_4696_1_35 ec7940_4696_1_12)) (Nat.add ec7940_4696_1_180 ec7940_4696_1_183) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_336 p ec7940_4696_1_35 ec7940_4696_1_12 ec7940_4696_1_180 ec7940_4696_1_183 (ec7940_4696_1_431 p)

private theorem ec7940_4696_1_470 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_4696_1_332 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec7940_4696_1_35 ec7940_4696_1_12)) (Nat.add ec7940_4696_1_180 ec7940_4696_1_183) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_437 p (ec7940_4696_1_414 p)

private theorem ec7940_4696_1_478 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_4696_1_332 p) ec7940_4696_1_13 ec7940_4696_1_233 → @Eq Real ec7940_4696_1_13 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec7940_4696_1_35 ec7940_4696_1_12) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4696_1_332 p) (Nat.add ec7940_4696_1_243 ec7940_4696_1_233) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_339 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec7940_4696_1_35 ec7940_4696_1_12) ec7940_4696_1_13 ec7940_4696_1_243 ec7940_4696_1_233 (ec7940_4696_1_470 p)

private theorem ec7940_4696_1_483 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real ec7940_4696_1_13 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec7940_4696_1_35 ec7940_4696_1_12) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4696_1_332 p) (Nat.add ec7940_4696_1_243 ec7940_4696_1_233) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_478 p (ec7940_4696_1_330 p ec7940_4696_1_153 ec7940_4696_1_13 (ec7940_4696_1_327 p) (ec7940_4696_1_331 p))

private theorem ec7940_4696_1_484 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4696_1_332 p) (Nat.add ec7940_4696_1_243 ec7940_4696_1_233) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_483 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 10) (nat_lit 1) (nat_lit 2) (nat_lit 5) ((by decide +kernel)) ((by decide +kernel)))

private theorem ec7940_4806_1_30 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec7940_4806_1_23 p) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4806_1_23 p) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec7940_4806_1_23 p)

private theorem ec7940_4806_1_31 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (y a b c : Real), @Eq Real (ec7940_4806_1_20 p) a → @Eq Real y b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4806_1_20 p) y) c :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec7940_4806_1_20 p)

private theorem ec7940_4806_1_34 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec7940_4806_1_20 p) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4806_1_20 p) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec7940_4806_1_20 p)

private theorem ec7940_4806_1_37 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (a b c : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4806_1_20 p) a) b) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4806_1_20 p) c) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec7940_4806_1_20 p)

private theorem ec7940_4806_1_40 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv Real Real.instInv (ec7940_4806_1_20 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec7940_4806_1_20 p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_4806_1_20 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec7940_4806_1_20 p))) (And (@LT.lt Real Real.instLT (ec7940_4806_1_20 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec7940_4806_1_20 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_4806_1_20 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec7940_4806_1_20 p))) (@LE.le Real Real.instLE (ec7940_4806_1_20 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec7940_4806_1_20 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.true (ec7940_4806_1_20 p)

private theorem ec7940_4806_1_80 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (b c : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec7940_4806_1_27 b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4806_1_20 p) ec7940_4806_1_27) b) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4806_1_20 p) c) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_37 p ec7940_4806_1_27

private theorem ec7940_4806_1_83 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_4806_1_20 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_4806_1_23 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4806_1_20 p) (ec7940_4806_1_23 p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_4806_1_20 p) → @LT.lt Real Real.instLT (ec7940_4806_1_23 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4806_1_20 p) (ec7940_4806_1_23 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec7940_4806_1_20 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_4806_1_23 p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4806_1_20 p) (ec7940_4806_1_23 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec7940_4806_1_20 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec7940_4806_1_23 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4806_1_20 p) (ec7940_4806_1_23 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_4806_1_20 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_4806_1_23 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4806_1_20 p) (ec7940_4806_1_23 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_4806_1_20 p) → @LE.le Real Real.instLE (ec7940_4806_1_23 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4806_1_20 p) (ec7940_4806_1_23 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec7940_4806_1_20 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_4806_1_23 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4806_1_20 p) (ec7940_4806_1_23 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec7940_4806_1_20 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec7940_4806_1_23 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4806_1_20 p) (ec7940_4806_1_23 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_4806_1_20 p) → @LE.le Real Real.instLE (ec7940_4806_1_20 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4806_1_20 p) (ec7940_4806_1_23 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_4806_1_23 p) → @LE.le Real Real.instLE (ec7940_4806_1_23 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4806_1_20 p) (ec7940_4806_1_23 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4806_1_20 p) (ec7940_4806_1_23 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4806_1_20 p) (ec7940_4806_1_23 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec7940_4806_1_20 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec7940_4806_1_23 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4806_1_20 p) (ec7940_4806_1_23 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4806_1_20 p) (ec7940_4806_1_23 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec7940_4806_1_20 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec7940_4806_1_23 p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec7940_4806_1_20 p) (ec7940_4806_1_23 p)

private theorem ec7940_4806_1_94 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec7940_4806_1_90 p) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4806_1_90 p) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec7940_4806_1_90 p)

private theorem ec7940_4806_1_111 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec7940_4806_1_55 (ec7940_4806_1_18 p)) (ec7940_4806_1_18 p) Bool.false (nat_lit 4) (nat_lit 1) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec7940_4806_1_55 (ec7940_4806_1_18 p) Bool.false (nat_lit 4) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec7940_4806_1_16)

private theorem ec7940_4806_1_123 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec7940_4806_1_95 (ec7940_4806_1_18 p)) (ec7940_4806_1_18 p) Bool.false (nat_lit 2) (nat_lit 1) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec7940_4806_1_95 (ec7940_4806_1_18 p) Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2))

private theorem ec7940_4806_1_126 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec7940_4806_1_24 ec7940_4806_1_113 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec7940_4806_1_24 ec7940_4806_1_113) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_4806_1_24 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4000004) ec7940_4806_1_24 ec7940_4806_1_113

private theorem ec7940_4806_1_128 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec7940_4806_1_24 ec7940_4806_1_113 ec7940_4806_1_24 ec7940_4806_1_113 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000004) ec7940_4806_1_24 ec7940_4806_1_113

private theorem ec7940_4806_1_130 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec7940_4806_1_24 ec7940_4806_1_113 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec7940_4806_1_24 ec7940_4806_1_113) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_4806_1_24 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4000004) ec7940_4806_1_24 ec7940_4806_1_113

private theorem ec7940_4806_1_139 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_4806_1_129 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_4806_1_23 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4806_1_129 p) (ec7940_4806_1_23 p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_4806_1_129 p) → @LT.lt Real Real.instLT (ec7940_4806_1_23 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4806_1_129 p) (ec7940_4806_1_23 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec7940_4806_1_129 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_4806_1_23 p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4806_1_129 p) (ec7940_4806_1_23 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec7940_4806_1_129 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec7940_4806_1_23 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4806_1_129 p) (ec7940_4806_1_23 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_4806_1_129 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_4806_1_23 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4806_1_129 p) (ec7940_4806_1_23 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_4806_1_129 p) → @LE.le Real Real.instLE (ec7940_4806_1_23 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4806_1_129 p) (ec7940_4806_1_23 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec7940_4806_1_129 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_4806_1_23 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4806_1_129 p) (ec7940_4806_1_23 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec7940_4806_1_129 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec7940_4806_1_23 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4806_1_129 p) (ec7940_4806_1_23 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_4806_1_129 p) → @LE.le Real Real.instLE (ec7940_4806_1_129 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4806_1_129 p) (ec7940_4806_1_23 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_4806_1_23 p) → @LE.le Real Real.instLE (ec7940_4806_1_23 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4806_1_129 p) (ec7940_4806_1_23 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4806_1_129 p) (ec7940_4806_1_23 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4806_1_129 p) (ec7940_4806_1_23 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec7940_4806_1_129 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec7940_4806_1_23 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4806_1_129 p) (ec7940_4806_1_23 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4806_1_129 p) (ec7940_4806_1_23 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec7940_4806_1_129 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec7940_4806_1_23 p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec7940_4806_1_129 p) (ec7940_4806_1_23 p)

private theorem ec7940_4806_1_140 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_4806_1_89 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_4806_1_103 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4806_1_89 p) (ec7940_4806_1_103 p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_4806_1_89 p) → @LT.lt Real Real.instLT (ec7940_4806_1_103 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4806_1_89 p) (ec7940_4806_1_103 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec7940_4806_1_89 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_4806_1_103 p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4806_1_89 p) (ec7940_4806_1_103 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec7940_4806_1_89 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec7940_4806_1_103 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4806_1_89 p) (ec7940_4806_1_103 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_4806_1_89 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_4806_1_103 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4806_1_89 p) (ec7940_4806_1_103 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_4806_1_89 p) → @LE.le Real Real.instLE (ec7940_4806_1_103 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4806_1_89 p) (ec7940_4806_1_103 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec7940_4806_1_89 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_4806_1_103 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4806_1_89 p) (ec7940_4806_1_103 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec7940_4806_1_89 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec7940_4806_1_103 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4806_1_89 p) (ec7940_4806_1_103 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_4806_1_89 p) → @LE.le Real Real.instLE (ec7940_4806_1_89 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4806_1_89 p) (ec7940_4806_1_103 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_4806_1_103 p) → @LE.le Real Real.instLE (ec7940_4806_1_103 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4806_1_89 p) (ec7940_4806_1_103 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4806_1_89 p) (ec7940_4806_1_103 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4806_1_89 p) (ec7940_4806_1_103 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec7940_4806_1_89 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec7940_4806_1_103 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4806_1_89 p) (ec7940_4806_1_103 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4806_1_89 p) (ec7940_4806_1_103 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec7940_4806_1_89 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec7940_4806_1_103 p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec7940_4806_1_89 p) (ec7940_4806_1_103 p)

private theorem ec7940_4806_1_142 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv Real Real.instInv (ec7940_4806_1_138 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec7940_4806_1_138 p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_4806_1_138 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec7940_4806_1_138 p))) (And (@LT.lt Real Real.instLT (ec7940_4806_1_138 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec7940_4806_1_138 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_4806_1_138 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec7940_4806_1_138 p))) (@LE.le Real Real.instLE (ec7940_4806_1_138 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec7940_4806_1_138 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.true (ec7940_4806_1_138 p)

private theorem ec7940_4806_1_148 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec7940_4806_1_14 (ec7940_4806_1_134 p) ec7940_4806_1_14 (ec7940_4806_1_134 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 20) ec7940_4806_1_14 (ec7940_4806_1_134 p)

private theorem ec7940_4806_1_149 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec7940_4806_1_14 (ec7940_4806_1_134 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec7940_4806_1_14 (ec7940_4806_1_134 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_4806_1_14 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 20) ec7940_4806_1_14 (ec7940_4806_1_134 p)

private theorem ec7940_4806_1_150 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec7940_4806_1_14 (ec7940_4806_1_134 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec7940_4806_1_14 (ec7940_4806_1_134 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_4806_1_14 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 20) ec7940_4806_1_14 (ec7940_4806_1_134 p)

private theorem ec7940_4806_1_175 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec7940_4806_1_19 (ec7940_4806_1_163 p) ec7940_4806_1_19 (ec7940_4806_1_163 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec7940_4806_1_19 (ec7940_4806_1_163 p)

private theorem ec7940_4806_1_176 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec7940_4806_1_19 (ec7940_4806_1_163 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec7940_4806_1_19 (ec7940_4806_1_163 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_4806_1_19 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec7940_4806_1_19 (ec7940_4806_1_163 p)

private theorem ec7940_4806_1_177 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec7940_4806_1_19 (ec7940_4806_1_163 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec7940_4806_1_19 (ec7940_4806_1_163 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_4806_1_19 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec7940_4806_1_19 (ec7940_4806_1_163 p)

private theorem ec7940_4806_1_185 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec7940_4806_1_53 (ec7940_4806_1_144 p)) (ec7940_4806_1_144 p) Bool.false (nat_lit 10) (nat_lit 1) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec7940_4806_1_53 (ec7940_4806_1_144 p) Bool.false (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

private theorem ec7940_4806_1_217 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec7940_4806_1_24 ec7940_4806_1_113 ec7940_4806_1_5 ec7940_4806_1_75 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000004) ec7940_4806_1_24 ec7940_4806_1_113 ec7940_4806_1_5 ec7940_4806_1_57 ec7940_4806_1_75 ec7940_4806_1_128

private theorem ec7940_4806_1_224 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_4806_1_155 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_4806_1_181 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4806_1_155 p) (ec7940_4806_1_181 p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_4806_1_155 p) → @LT.lt Real Real.instLT (ec7940_4806_1_181 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4806_1_155 p) (ec7940_4806_1_181 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec7940_4806_1_155 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_4806_1_181 p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4806_1_155 p) (ec7940_4806_1_181 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec7940_4806_1_155 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec7940_4806_1_181 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4806_1_155 p) (ec7940_4806_1_181 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_4806_1_155 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_4806_1_181 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4806_1_155 p) (ec7940_4806_1_181 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_4806_1_155 p) → @LE.le Real Real.instLE (ec7940_4806_1_181 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4806_1_155 p) (ec7940_4806_1_181 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec7940_4806_1_155 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_4806_1_181 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4806_1_155 p) (ec7940_4806_1_181 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec7940_4806_1_155 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec7940_4806_1_181 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4806_1_155 p) (ec7940_4806_1_181 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_4806_1_155 p) → @LE.le Real Real.instLE (ec7940_4806_1_155 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4806_1_155 p) (ec7940_4806_1_181 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_4806_1_181 p) → @LE.le Real Real.instLE (ec7940_4806_1_181 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4806_1_155 p) (ec7940_4806_1_181 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4806_1_155 p) (ec7940_4806_1_181 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4806_1_155 p) (ec7940_4806_1_181 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec7940_4806_1_155 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec7940_4806_1_181 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4806_1_155 p) (ec7940_4806_1_181 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4806_1_155 p) (ec7940_4806_1_181 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec7940_4806_1_155 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec7940_4806_1_181 p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec7940_4806_1_155 p) (ec7940_4806_1_181 p)

private theorem ec7940_4806_1_235 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec7940_4806_1_21 (ec7940_4806_1_230 p) ec7940_4806_1_21 (ec7940_4806_1_230 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 44) ec7940_4806_1_21 (ec7940_4806_1_230 p)

private theorem ec7940_4806_1_236 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec7940_4806_1_21 (ec7940_4806_1_230 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec7940_4806_1_21 (ec7940_4806_1_230 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_4806_1_21 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 44) ec7940_4806_1_21 (ec7940_4806_1_230 p)

private theorem ec7940_4806_1_237 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec7940_4806_1_21 (ec7940_4806_1_230 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec7940_4806_1_21 (ec7940_4806_1_230 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_4806_1_21 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 44) ec7940_4806_1_21 (ec7940_4806_1_230 p)

private theorem ec7940_4806_1_241 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec7940_4806_1_14 (ec7940_4806_1_134 p) ec7940_4806_1_6 (ec7940_4806_1_117 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 20) ec7940_4806_1_14 (ec7940_4806_1_134 p) ec7940_4806_1_6 (ec7940_4806_1_18 p) (ec7940_4806_1_117 p) (ec7940_4806_1_148 p)

private theorem ec7940_4806_1_253 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec7940_4806_1_19 (ec7940_4806_1_163 p) ec7940_4806_1_1 (ec7940_4806_1_136 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec7940_4806_1_19 (ec7940_4806_1_163 p) ec7940_4806_1_1 (ec7940_4806_1_18 p) (ec7940_4806_1_136 p) (ec7940_4806_1_175 p)

private theorem ec7940_4806_1_280 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec7940_4806_1_138 p) (ec7940_4806_1_146 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec7940_4806_1_20 p) (ec7940_4806_1_119 p) (ec7940_4806_1_122 p) (ec7940_4806_1_138 p) (ec7940_4806_1_146 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec7940_4806_1_138 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec7940_4806_1_146 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul (ec7940_4806_1_87 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))

private theorem ec7940_4806_1_286 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec7940_4806_1_21 (ec7940_4806_1_230 p) ec7940_4806_1_8 (ec7940_4806_1_162 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 44) ec7940_4806_1_21 (ec7940_4806_1_230 p) ec7940_4806_1_8 (ec7940_4806_1_187 p) (ec7940_4806_1_162 p) (ec7940_4806_1_235 p)

private theorem ec7940_4806_1_306 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec7940_4806_1_20 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec7940_4806_1_57 (ec7940_4806_1_20 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4000004) ec7940_4806_1_24 ec7940_4806_1_113 (Nat.add ec7940_4806_1_78 ec7940_4806_1_100) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec7940_4806_1_57 (nat_lit 0) (ec7940_4806_1_32 ec7940_4806_1_5) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec7940_4806_1_131) (ec7940_4806_1_130 ec7940_4806_1_5 ec7940_4806_1_57 ec7940_4806_1_75 ec7940_4806_1_128) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec7940_4806_1_131 ec7940_4806_1_78 ec7940_4806_1_100 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec7940_4806_1_131 ec7940_4806_1_61 Bool.true (nat_lit 999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec7940_4806_1_131 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec7940_4806_1_27 (nat_lit 0) ec7940_4806_1_48 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec7940_4806_1_131) (ec7940_4806_1_126 (nat_lit 1) ec7940_4806_1_27 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec7940_4806_1_217) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec7940_4806_1_131 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) ec7940_4806_1_27) ec7940_4806_1_57 ec7940_4806_1_63 ec7940_4806_1_64 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec7940_4806_1_131 ec7940_4806_1_27 ec7940_4806_1_41 (nat_lit 1000000) (ec7940_4806_1_130 (nat_lit 1) ec7940_4806_1_27 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec7940_4806_1_217)) (ec7940_4806_1_126 ec7940_4806_1_5 ec7940_4806_1_57 ec7940_4806_1_75 ec7940_4806_1_128) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec7940_4806_1_57 ec7940_4806_1_27 Bool.false (nat_lit 1000000) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec7940_4806_1_17))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe ec7940_4806_1_17 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.lower p).1)

private theorem ec7940_4806_1_308 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec7940_4806_1_23 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec7940_4806_1_20 p) (ec7940_4806_1_23 p) (ec7940_4806_1_306 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.lower p).2.1)

private theorem ec7940_4806_1_314 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec7940_4806_1_18 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec7940_4806_1_109 p) (ec7940_4806_1_18 p) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec7940_4806_1_108 p) (ec7940_4806_1_109 p) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (ec7940_4806_1_23 p) ec7940_4806_1_22 ((by decide +kernel))).2.1 (ec7940_4806_1_308 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec7940_4806_1_109 p) (ec7940_4806_1_108 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) ec7940_4806_1_22))) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (ec7940_4806_1_99 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.lower p).2.2.1)

private theorem ec7940_4806_1_315 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26256) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26256) ec7940_4806_1_152 (ec7940_4806_1_313 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26256) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26256) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26256) ec7940_4806_1_152 (ec7940_4806_1_313 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_4806_1_152 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 26256) ec7940_4806_1_152 (ec7940_4806_1_313 p)

private theorem ec7940_4806_1_317 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26256) ec7940_4806_1_152 (ec7940_4806_1_313 p) ec7940_4806_1_152 (ec7940_4806_1_313 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 26256) ec7940_4806_1_152 (ec7940_4806_1_313 p)

private theorem ec7940_4806_1_318 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26256) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26256) ec7940_4806_1_152 (ec7940_4806_1_313 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26256) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26256) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26256) ec7940_4806_1_152 (ec7940_4806_1_313 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 26256) ec7940_4806_1_152 (ec7940_4806_1_313 p)

private theorem ec7940_4806_1_319 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26256) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26256) ec7940_4806_1_152 (ec7940_4806_1_313 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26256) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26256) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26256) ec7940_4806_1_152 (ec7940_4806_1_313 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_4806_1_152 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 26256) ec7940_4806_1_152 (ec7940_4806_1_313 p)

private theorem ec7940_4806_1_320 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_4806_1_316 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_4806_1_316 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec7940_4806_1_316 p)

private theorem ec7940_4806_1_321 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_4806_1_316 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_4806_1_316 p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4806_1_316 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec7940_4806_1_316 p)

private theorem ec7940_4806_1_322 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_4806_1_316 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_4806_1_316 p) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_4806_1_316 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec7940_4806_1_316 p)

private theorem ec7940_4806_1_323 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_4806_1_316 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_4806_1_316 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec7940_4806_1_316 p)

private theorem ec7940_4806_1_324 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_4806_1_316 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_4806_1_316 p) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4806_1_316 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec7940_4806_1_316 p)

private theorem ec7940_4806_1_325 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4806_1_316 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4806_1_316 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec7940_4806_1_316 p)

private theorem ec7940_4806_1_326 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4806_1_316 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4806_1_316 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4806_1_316 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec7940_4806_1_316 p)

private theorem ec7940_4806_1_327 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_4806_1_316 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_4806_1_316 p) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4806_1_316 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec7940_4806_1_316 p)

private theorem ec7940_4806_1_328 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_4806_1_316 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_4806_1_316 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_4806_1_316 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec7940_4806_1_316 p)

private theorem ec7940_4806_1_330 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec7940_4806_1_146 p) (ec7940_4806_1_157 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec7940_4806_1_89 p) (ec7940_4806_1_90 p) (ec7940_4806_1_103 p) (ec7940_4806_1_146 p) (ec7940_4806_1_157 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec7940_4806_1_115 p (ec7940_4806_1_90 p)) (ec7940_4806_1_146 p) (ec7940_4806_1_180 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec7940_4806_1_89 p) (ec7940_4806_1_90 p) (ec7940_4806_1_124 p) (ec7940_4806_1_125 p) (ec7940_4806_1_180 p) (ec7940_4806_1_31 p (ec7940_4806_1_23 p) (ec7940_4806_1_93 p) (ec7940_4806_1_92 p) (ec7940_4806_1_124 p) (ec7940_4806_1_34 p) (ec7940_4806_1_30 p) (ec7940_4806_1_80 p (ec7940_4806_1_92 p) (ec7940_4806_1_92 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec7940_4806_1_92 p)))) (ec7940_4806_1_94 p) (ec7940_4806_1_37 p (ec7940_4806_1_92 p) (ec7940_4806_1_125 p) (ec7940_4806_1_147 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec7940_4806_1_23 p) ec7940_4806_1_27 (ec7940_4806_1_125 p) (ec7940_4806_1_125 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec7940_4806_1_125 p))))) (ec7940_4806_1_31 p (ec7940_4806_1_122 p) (ec7940_4806_1_93 p) (ec7940_4806_1_147 p) (ec7940_4806_1_180 p) (ec7940_4806_1_34 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec7940_4806_1_90 p) (ec7940_4806_1_23 p) (ec7940_4806_1_125 p) (ec7940_4806_1_92 p) (ec7940_4806_1_147 p) (ec7940_4806_1_94 p) (ec7940_4806_1_30 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec7940_4806_1_23 p) (ec7940_4806_1_125 p) ec7940_4806_1_27 (ec7940_4806_1_125 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec7940_4806_1_125 p)))) (ec7940_4806_1_80 p (ec7940_4806_1_147 p) (ec7940_4806_1_147 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec7940_4806_1_147 p))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec7940_4806_1_157 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul ec7940_4806_1_16 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))

private theorem ec7940_4806_1_331 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4806_1_20 p) (ec7940_4806_1_23 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (ec7940_4806_1_83 p).1 (ec7940_4806_1_306 p) (ec7940_4806_1_308 p)

private theorem ec7940_4806_1_333 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26256) ec7940_4806_1_152 (ec7940_4806_1_313 p) ec7940_4806_1_145 (ec7940_4806_1_311 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_318 p ec7940_4806_1_145 ec7940_4806_1_12 (ec7940_4806_1_311 p) (ec7940_4806_1_317 p)

private theorem ec7940_4806_1_334 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26256) ec7940_4806_1_152 (ec7940_4806_1_313 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec7940_4806_1_12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_4806_1_152 ec7940_4806_1_145) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_319 p ec7940_4806_1_145 ec7940_4806_1_12 (ec7940_4806_1_311 p) (ec7940_4806_1_317 p)

private theorem ec7940_4806_1_335 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4806_1_129 p) (ec7940_4806_1_23 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (ec7940_4806_1_139 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec7940_4806_1_19 (ec7940_4806_1_163 p) (Nat.add ec7940_4806_1_86 ec7940_4806_1_98) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec7940_4806_1_129 p) (nat_lit 0) (ec7940_4806_1_38 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec7940_4806_1_179 p)) (ec7940_4806_1_177 p (nat_lit 1) (ec7940_4806_1_129 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec7940_4806_1_253 p)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec7940_4806_1_179 p) ec7940_4806_1_86 ec7940_4806_1_98 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec7940_4806_1_179 p) ec7940_4806_1_74 Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec7940_4806_1_179 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec7940_4806_1_18 p) (nat_lit 0) ec7940_4806_1_60 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec7940_4806_1_179 p)) (ec7940_4806_1_176 p ec7940_4806_1_1 (ec7940_4806_1_18 p) (ec7940_4806_1_136 p) (ec7940_4806_1_175 p)) (ec7940_4806_1_314 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec7940_4806_1_179 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec7940_4806_1_18 p)) (ec7940_4806_1_129 p) ec7940_4806_1_72 ec7940_4806_1_44 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec7940_4806_1_179 p) (ec7940_4806_1_18 p) ec7940_4806_1_66 (nat_lit 2) (ec7940_4806_1_177 p ec7940_4806_1_1 (ec7940_4806_1_18 p) (ec7940_4806_1_136 p) (ec7940_4806_1_175 p))) (ec7940_4806_1_176 p (nat_lit 1) (ec7940_4806_1_129 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec7940_4806_1_253 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec7940_4806_1_129 p) (ec7940_4806_1_18 p) Bool.false (nat_lit 2) (nat_lit 0) (ec7940_4806_1_123 p))))) (ec7940_4806_1_308 p)

private theorem ec7940_4806_1_336 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4806_1_89 p) (ec7940_4806_1_103 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (ec7940_4806_1_140 p).1 (ec7940_4806_1_331 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 20) ec7940_4806_1_14 (ec7940_4806_1_134 p) (Nat.add ec7940_4806_1_85 ec7940_4806_1_101) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec7940_4806_1_103 p) (nat_lit 0) (ec7940_4806_1_33 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec7940_4806_1_151 p)) (ec7940_4806_1_149 p (nat_lit 1) (ec7940_4806_1_103 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec7940_4806_1_241 p)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec7940_4806_1_151 p) ec7940_4806_1_85 ec7940_4806_1_101 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec7940_4806_1_151 p) ec7940_4806_1_73 Bool.true (nat_lit 3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec7940_4806_1_151 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec7940_4806_1_18 p) (nat_lit 0) ec7940_4806_1_65 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec7940_4806_1_151 p)) (ec7940_4806_1_150 p ec7940_4806_1_6 (ec7940_4806_1_18 p) (ec7940_4806_1_117 p) (ec7940_4806_1_148 p)) (ec7940_4806_1_314 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec7940_4806_1_151 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec7940_4806_1_18 p)) (ec7940_4806_1_103 p) ec7940_4806_1_77 ec7940_4806_1_42 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec7940_4806_1_151 p) (ec7940_4806_1_18 p) ec7940_4806_1_68 (nat_lit 4) (ec7940_4806_1_149 p ec7940_4806_1_6 (ec7940_4806_1_18 p) (ec7940_4806_1_117 p) (ec7940_4806_1_148 p))) (ec7940_4806_1_150 p (nat_lit 1) (ec7940_4806_1_103 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec7940_4806_1_241 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec7940_4806_1_103 p) (ec7940_4806_1_18 p) Bool.false (nat_lit 4) (nat_lit 0) (ec7940_4806_1_111 p)))))

private theorem ec7940_4806_1_337 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26256) ec7940_4806_1_152 (ec7940_4806_1_313 p) ec7940_4806_1_141 (ec7940_4806_1_309 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_318 p ec7940_4806_1_141 (ec7940_4806_1_43 p) (ec7940_4806_1_309 p) (ec7940_4806_1_333 p)

private theorem ec7940_4806_1_338 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec7940_4806_1_138 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (ec7940_4806_1_142 p).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec7940_4806_1_146 p) (ec7940_4806_1_138 p) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec7940_4806_1_157 p) (ec7940_4806_1_146 p) (ec7940_4806_1_336 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec7940_4806_1_146 p) (ec7940_4806_1_157 p) (ec7940_4806_1_330 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec7940_4806_1_138 p) (ec7940_4806_1_146 p) (ec7940_4806_1_280 p)))

private theorem ec7940_4806_1_339 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26256) ec7940_4806_1_152 (ec7940_4806_1_313 p) ec7940_4806_1_137 (ec7940_4806_1_307 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_318 p ec7940_4806_1_137 (ec7940_4806_1_50 p) (ec7940_4806_1_307 p) (ec7940_4806_1_337 p)

private theorem ec7940_4806_1_340 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26256) ec7940_4806_1_152 (ec7940_4806_1_313 p) ec7940_4806_1_135 (ec7940_4806_1_305 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_318 p ec7940_4806_1_135 ec7940_4806_1_11 (ec7940_4806_1_305 p) (ec7940_4806_1_339 p)

private theorem ec7940_4806_1_341 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26256) ec7940_4806_1_152 (ec7940_4806_1_313 p)) ec7940_4806_1_11 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_4806_1_152 ec7940_4806_1_135) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_315 p ec7940_4806_1_135 ec7940_4806_1_11 (ec7940_4806_1_305 p) (ec7940_4806_1_339 p)

private theorem ec7940_4806_1_342 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_4806_1_316 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec7940_4806_1_12) ec7940_4806_1_221 → @Eq Real ec7940_4806_1_11 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec7940_4806_1_12) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4806_1_316 p) (Nat.add ec7940_4806_1_211 ec7940_4806_1_221) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_324 p ec7940_4806_1_11 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec7940_4806_1_12) ec7940_4806_1_211 ec7940_4806_1_221 (ec7940_4806_1_319 p ec7940_4806_1_135 ec7940_4806_1_11 (ec7940_4806_1_305 p) (ec7940_4806_1_339 p))

private theorem ec7940_4806_1_343 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_4806_1_316 p) (ec7940_4806_1_133 p) ec7940_4806_1_199 → @Eq Real (ec7940_4806_1_133 p) (ec7940_4806_1_52 p ec7940_4806_1_12) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4806_1_316 p) (Nat.add ec7940_4806_1_260 ec7940_4806_1_199) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_327 p (ec7940_4806_1_52 p ec7940_4806_1_12) (ec7940_4806_1_133 p) ec7940_4806_1_260 ec7940_4806_1_199 (ec7940_4806_1_328 p (ec7940_4806_1_43 p) ec7940_4806_1_12 ec7940_4806_1_215 ec7940_4806_1_218 (ec7940_4806_1_319 p ec7940_4806_1_141 (ec7940_4806_1_43 p) (ec7940_4806_1_309 p) (ec7940_4806_1_333 p)) (ec7940_4806_1_334 p))

private theorem ec7940_4806_1_344 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26256) ec7940_4806_1_152 (ec7940_4806_1_313 p)) (ec7940_4806_1_70 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_4806_1_152 ec7940_4806_1_132) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_315 p ec7940_4806_1_132 (ec7940_4806_1_70 p) (ec7940_4806_1_304 p) (ec7940_4806_1_340 p)

private theorem ec7940_4806_1_345 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26256) ec7940_4806_1_152 (ec7940_4806_1_313 p) ec7940_4806_1_132 (ec7940_4806_1_304 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_318 p ec7940_4806_1_132 (ec7940_4806_1_70 p) (ec7940_4806_1_304 p) (ec7940_4806_1_340 p)

private theorem ec7940_4806_1_346 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26256) ec7940_4806_1_152 (ec7940_4806_1_313 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec7940_4806_1_70 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_4806_1_152 ec7940_4806_1_132) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_319 p ec7940_4806_1_132 (ec7940_4806_1_70 p) (ec7940_4806_1_304 p) (ec7940_4806_1_340 p)

private theorem ec7940_4806_1_347 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_4806_1_316 p) ec7940_4806_1_11 ec7940_4806_1_212 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_4806_1_316 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_4806_1_70 p) ec7940_4806_1_11) (Nat.add ec7940_4806_1_209 ec7940_4806_1_212) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_322 p (ec7940_4806_1_70 p) ec7940_4806_1_11 ec7940_4806_1_209 ec7940_4806_1_212 (ec7940_4806_1_344 p)

private theorem ec7940_4806_1_348 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_4806_1_316 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec7940_4806_1_50 p)) ec7940_4806_1_213 → @Eq Real (ec7940_4806_1_70 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec7940_4806_1_50 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4806_1_316 p) (Nat.add ec7940_4806_1_210 ec7940_4806_1_213) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_324 p (ec7940_4806_1_70 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec7940_4806_1_50 p)) ec7940_4806_1_210 ec7940_4806_1_213 (ec7940_4806_1_346 p)

private theorem ec7940_4806_1_349 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4806_1_155 p) (ec7940_4806_1_181 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (ec7940_4806_1_224 p).1 (ec7940_4806_1_335 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 44) ec7940_4806_1_21 (ec7940_4806_1_230 p) (Nat.add ec7940_4806_1_81 ec7940_4806_1_96) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec7940_4806_1_187 p) (nat_lit 0) (ec7940_4806_1_35 ec7940_4806_1_8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec7940_4806_1_238 p)) (ec7940_4806_1_236 p ec7940_4806_1_8 (ec7940_4806_1_187 p) (ec7940_4806_1_162 p) (ec7940_4806_1_235 p)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec7940_4806_1_238 p) ec7940_4806_1_81 ec7940_4806_1_96 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec7940_4806_1_238 p) ec7940_4806_1_67 Bool.true (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec7940_4806_1_238 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec7940_4806_1_144 p) (nat_lit 0) ec7940_4806_1_46 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec7940_4806_1_238 p)) (ec7940_4806_1_237 p (nat_lit 1) (ec7940_4806_1_144 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) (ec7940_4806_1_286 p)) (ec7940_4806_1_338 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec7940_4806_1_238 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec7940_4806_1_144 p)) (ec7940_4806_1_187 p) ec7940_4806_1_62 ec7940_4806_1_69 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec7940_4806_1_238 p) (ec7940_4806_1_144 p) ec7940_4806_1_39 (nat_lit 10) (ec7940_4806_1_236 p (nat_lit 1) (ec7940_4806_1_144 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) (ec7940_4806_1_286 p))) (ec7940_4806_1_237 p ec7940_4806_1_8 (ec7940_4806_1_187 p) (ec7940_4806_1_162 p) (ec7940_4806_1_235 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec7940_4806_1_187 p) (ec7940_4806_1_144 p) Bool.false (nat_lit 10) (nat_lit 0) (ec7940_4806_1_185 p)))))

private theorem ec7940_4806_1_350 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4806_1_155 p) (ec7940_4806_1_181 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec7940_4806_1_155 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec7940_4806_1_181 p))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (ec7940_4806_1_224 p).2.2.2.2.2.2.2.2.2.2.1 (ec7940_4806_1_349 p)

private theorem ec7940_4806_1_351 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26256) ec7940_4806_1_152 (ec7940_4806_1_313 p)) ec7940_4806_1_13 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_4806_1_152 ec7940_4806_1_127) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_315 p ec7940_4806_1_127 ec7940_4806_1_13 (ec7940_4806_1_303 p) (ec7940_4806_1_345 p)

private theorem ec7940_4806_1_352 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26256) ec7940_4806_1_152 (ec7940_4806_1_313 p) ec7940_4806_1_127 (ec7940_4806_1_303 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_318 p ec7940_4806_1_127 ec7940_4806_1_13 (ec7940_4806_1_303 p) (ec7940_4806_1_345 p)

private theorem ec7940_4806_1_353 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26256) ec7940_4806_1_152 (ec7940_4806_1_313 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec7940_4806_1_13) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_4806_1_152 ec7940_4806_1_127) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_319 p ec7940_4806_1_127 ec7940_4806_1_13 (ec7940_4806_1_303 p) (ec7940_4806_1_345 p)

private theorem ec7940_4806_1_354 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real ec7940_4806_1_11 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec7940_4806_1_12) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4806_1_316 p) (Nat.add ec7940_4806_1_211 ec7940_4806_1_221) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_342 p (ec7940_4806_1_320 p ec7940_4806_1_12 ec7940_4806_1_219 (nat_lit 2) (ec7940_4806_1_315 p ec7940_4806_1_145 ec7940_4806_1_12 (ec7940_4806_1_311 p) (ec7940_4806_1_317 p)))

private theorem ec7940_4806_1_355 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4806_1_316 p) (Nat.add ec7940_4806_1_211 ec7940_4806_1_221) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_354 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 4) (nat_lit 2) (nat_lit 2) ((by decide +kernel)))

private theorem ec7940_4806_1_356 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26256) ec7940_4806_1_152 (ec7940_4806_1_313 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec7940_4806_1_102 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_4806_1_152 ec7940_4806_1_121) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_319 p ec7940_4806_1_121 (ec7940_4806_1_102 p) (ec7940_4806_1_302 p) (ec7940_4806_1_352 p)

private theorem ec7940_4806_1_357 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26256) ec7940_4806_1_152 (ec7940_4806_1_313 p) ec7940_4806_1_121 (ec7940_4806_1_302 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_318 p ec7940_4806_1_121 (ec7940_4806_1_102 p) (ec7940_4806_1_302 p) (ec7940_4806_1_352 p)

private theorem ec7940_4806_1_358 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26256) ec7940_4806_1_152 (ec7940_4806_1_313 p)) (ec7940_4806_1_102 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_4806_1_152 ec7940_4806_1_121) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_315 p ec7940_4806_1_121 (ec7940_4806_1_102 p) (ec7940_4806_1_302 p) (ec7940_4806_1_352 p)

private theorem ec7940_4806_1_359 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_4806_1_316 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_4806_1_43 p) ec7940_4806_1_11) (Nat.add ec7940_4806_1_216 ec7940_4806_1_212) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_322 p (ec7940_4806_1_43 p) ec7940_4806_1_11 ec7940_4806_1_216 ec7940_4806_1_212 (ec7940_4806_1_315 p ec7940_4806_1_141 (ec7940_4806_1_43 p) (ec7940_4806_1_309 p) (ec7940_4806_1_333 p)) (ec7940_4806_1_341 p)

private theorem ec7940_4806_1_360 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4806_1_316 p) (Nat.mul (Nat.succ (nat_lit 511)) ec7940_4806_1_259) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_325 p ec7940_4806_1_259 Bool.false (nat_lit 511) (ec7940_4806_1_355 p)

private theorem ec7940_4806_1_361 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_4806_1_316 p) (ec7940_4806_1_107 p) ec7940_4806_1_196 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_4806_1_316 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_4806_1_102 p) (ec7940_4806_1_107 p)) (Nat.add ec7940_4806_1_206 ec7940_4806_1_196) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_322 p (ec7940_4806_1_102 p) (ec7940_4806_1_107 p) ec7940_4806_1_206 ec7940_4806_1_196 (ec7940_4806_1_358 p)

private theorem ec7940_4806_1_362 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_4806_1_316 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_4806_1_50 p) (ec7940_4806_1_45 p)) ec7940_4806_1_252 → @Eq Real (ec7940_4806_1_102 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_4806_1_50 p) (ec7940_4806_1_45 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4806_1_316 p) (Nat.add ec7940_4806_1_205 ec7940_4806_1_252) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_324 p (ec7940_4806_1_102 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_4806_1_50 p) (ec7940_4806_1_45 p)) ec7940_4806_1_205 ec7940_4806_1_252 (ec7940_4806_1_356 p)

private theorem ec7940_4806_1_363 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26256) ec7940_4806_1_152 (ec7940_4806_1_313 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec7940_4806_1_164 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_4806_1_152 ec7940_4806_1_120) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_319 p ec7940_4806_1_120 (ec7940_4806_1_164 p) (ec7940_4806_1_299 p) (ec7940_4806_1_357 p)

private theorem ec7940_4806_1_364 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26256) ec7940_4806_1_152 (ec7940_4806_1_313 p)) (ec7940_4806_1_164 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_4806_1_152 ec7940_4806_1_120) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_315 p ec7940_4806_1_120 (ec7940_4806_1_164 p) (ec7940_4806_1_299 p) (ec7940_4806_1_357 p)

private theorem ec7940_4806_1_365 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26256) ec7940_4806_1_152 (ec7940_4806_1_313 p) ec7940_4806_1_120 (ec7940_4806_1_299 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_318 p ec7940_4806_1_120 (ec7940_4806_1_164 p) (ec7940_4806_1_299 p) (ec7940_4806_1_357 p)

private theorem ec7940_4806_1_366 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_4806_1_316 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_4806_1_102 p) (ec7940_4806_1_107 p)) ec7940_4806_1_247 → @Eq Real (ec7940_4806_1_164 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_4806_1_102 p) (ec7940_4806_1_107 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4806_1_316 p) (Nat.add ec7940_4806_1_203 ec7940_4806_1_247) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_324 p (ec7940_4806_1_164 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_4806_1_102 p) (ec7940_4806_1_107 p)) ec7940_4806_1_203 ec7940_4806_1_247 (ec7940_4806_1_363 p)

private theorem ec7940_4806_1_367 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26256) ec7940_4806_1_152 (ec7940_4806_1_313 p)) (ec7940_4806_1_153 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_4806_1_152 ec7940_4806_1_118) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_315 p ec7940_4806_1_118 (ec7940_4806_1_153 p) (ec7940_4806_1_297 p) (ec7940_4806_1_365 p)

private theorem ec7940_4806_1_368 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26256) ec7940_4806_1_152 (ec7940_4806_1_313 p) ec7940_4806_1_118 (ec7940_4806_1_297 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_318 p ec7940_4806_1_118 (ec7940_4806_1_153 p) (ec7940_4806_1_297 p) (ec7940_4806_1_365 p)

private theorem ec7940_4806_1_369 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26256) ec7940_4806_1_152 (ec7940_4806_1_313 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec7940_4806_1_153 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_4806_1_152 ec7940_4806_1_118) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_319 p ec7940_4806_1_118 (ec7940_4806_1_153 p) (ec7940_4806_1_297 p) (ec7940_4806_1_365 p)

private theorem ec7940_4806_1_370 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec7940_4806_1_70 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec7940_4806_1_50 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4806_1_316 p) (Nat.add ec7940_4806_1_210 ec7940_4806_1_213) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_348 p (ec7940_4806_1_319 p ec7940_4806_1_137 (ec7940_4806_1_50 p) (ec7940_4806_1_307 p) (ec7940_4806_1_337 p))

private theorem ec7940_4806_1_371 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_4806_1_316 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec7940_4806_1_13) ec7940_4806_1_207 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_4806_1_316 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_4806_1_153 p) ec7940_4806_1_13)) (Nat.add ec7940_4806_1_201 ec7940_4806_1_207) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_328 p (ec7940_4806_1_153 p) ec7940_4806_1_13 ec7940_4806_1_201 ec7940_4806_1_207 (ec7940_4806_1_369 p)

private theorem ec7940_4806_1_372 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4806_1_316 p) (Nat.add ec7940_4806_1_210 ec7940_4806_1_213) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_370 p (ec7940_4806_1_40 p).1

private theorem ec7940_4806_1_373 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26256) ec7940_4806_1_152 (ec7940_4806_1_313 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec7940_4806_1_133 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_4806_1_152 ec7940_4806_1_110) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_319 p ec7940_4806_1_110 (ec7940_4806_1_133 p) (ec7940_4806_1_296 p) (ec7940_4806_1_368 p)

private theorem ec7940_4806_1_374 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26256) ec7940_4806_1_152 (ec7940_4806_1_313 p)) (ec7940_4806_1_133 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_4806_1_152 ec7940_4806_1_110) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_315 p ec7940_4806_1_110 (ec7940_4806_1_133 p) (ec7940_4806_1_296 p) (ec7940_4806_1_368 p)

private theorem ec7940_4806_1_375 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26256) ec7940_4806_1_152 (ec7940_4806_1_313 p) ec7940_4806_1_110 (ec7940_4806_1_296 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_318 p ec7940_4806_1_110 (ec7940_4806_1_133 p) (ec7940_4806_1_296 p) (ec7940_4806_1_368 p)

private theorem ec7940_4806_1_376 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4806_1_316 p) (Nat.mul (Nat.succ (nat_lit 255)) ec7940_4806_1_256) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_325 p ec7940_4806_1_256 Bool.false (nat_lit 255) (ec7940_4806_1_372 p)

private theorem ec7940_4806_1_377 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_4806_1_316 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec7940_4806_1_45 p)) ec7940_4806_1_198 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_4806_1_316 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_4806_1_133 p) (ec7940_4806_1_45 p))) (Nat.add ec7940_4806_1_200 ec7940_4806_1_198) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_328 p (ec7940_4806_1_133 p) (ec7940_4806_1_45 p) ec7940_4806_1_200 ec7940_4806_1_198 (ec7940_4806_1_373 p)

private theorem ec7940_4806_1_378 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_4806_1_316 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_4806_1_70 p) ec7940_4806_1_11) (Nat.add ec7940_4806_1_209 ec7940_4806_1_212) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_347 p (ec7940_4806_1_341 p)

private theorem ec7940_4806_1_379 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26256) ec7940_4806_1_152 (ec7940_4806_1_313 p) ec7940_4806_1_105 (ec7940_4806_1_295 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_318 p ec7940_4806_1_105 (ec7940_4806_1_45 p) (ec7940_4806_1_295 p) (ec7940_4806_1_375 p)

private theorem ec7940_4806_1_380 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26256) ec7940_4806_1_152 (ec7940_4806_1_313 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec7940_4806_1_45 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_4806_1_152 ec7940_4806_1_105) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_319 p ec7940_4806_1_105 (ec7940_4806_1_45 p) (ec7940_4806_1_295 p) (ec7940_4806_1_375 p)

private theorem ec7940_4806_1_381 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26256) ec7940_4806_1_152 (ec7940_4806_1_313 p)) (ec7940_4806_1_45 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_4806_1_152 ec7940_4806_1_105) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_315 p ec7940_4806_1_105 (ec7940_4806_1_45 p) (ec7940_4806_1_295 p) (ec7940_4806_1_375 p)

private theorem ec7940_4806_1_382 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26256) ec7940_4806_1_152 (ec7940_4806_1_313 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec7940_4806_1_107 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_4806_1_152 ec7940_4806_1_97) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_319 p ec7940_4806_1_97 (ec7940_4806_1_107 p) (ec7940_4806_1_293 p) (ec7940_4806_1_379 p)

private theorem ec7940_4806_1_383 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26256) ec7940_4806_1_152 (ec7940_4806_1_313 p)) (ec7940_4806_1_107 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_4806_1_152 ec7940_4806_1_97) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_315 p ec7940_4806_1_97 (ec7940_4806_1_107 p) (ec7940_4806_1_293 p) (ec7940_4806_1_379 p)

private theorem ec7940_4806_1_384 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26256) ec7940_4806_1_152 (ec7940_4806_1_313 p) ec7940_4806_1_97 (ec7940_4806_1_293 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_318 p ec7940_4806_1_97 (ec7940_4806_1_107 p) (ec7940_4806_1_293 p) (ec7940_4806_1_379 p)

private theorem ec7940_4806_1_385 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_4806_1_316 p) (ec7940_4806_1_52 p ec7940_4806_1_11) ec7940_4806_1_258 → @Eq Real (ec7940_4806_1_107 p) (ec7940_4806_1_52 p ec7940_4806_1_11) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4806_1_316 p) (Nat.add ec7940_4806_1_195 ec7940_4806_1_258) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_324 p (ec7940_4806_1_107 p) (ec7940_4806_1_52 p ec7940_4806_1_11) ec7940_4806_1_195 ec7940_4806_1_258 (ec7940_4806_1_382 p)

private theorem ec7940_4806_1_386 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26256) ec7940_4806_1_152 (ec7940_4806_1_313 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec7940_4806_1_154 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_4806_1_152 ec7940_4806_1_91) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_319 p ec7940_4806_1_91 (ec7940_4806_1_154 p) (ec7940_4806_1_290 p) (ec7940_4806_1_384 p)

private theorem ec7940_4806_1_387 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26256) ec7940_4806_1_152 (ec7940_4806_1_313 p) ec7940_4806_1_91 (ec7940_4806_1_290 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_318 p ec7940_4806_1_91 (ec7940_4806_1_154 p) (ec7940_4806_1_290 p) (ec7940_4806_1_384 p)

private theorem ec7940_4806_1_388 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26256) ec7940_4806_1_152 (ec7940_4806_1_313 p)) (ec7940_4806_1_154 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_4806_1_152 ec7940_4806_1_91) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_315 p ec7940_4806_1_91 (ec7940_4806_1_154 p) (ec7940_4806_1_290 p) (ec7940_4806_1_384 p)

private theorem ec7940_4806_1_389 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_4806_1_316 p) (ec7940_4806_1_164 p) ec7940_4806_1_204 → @Eq Real (ec7940_4806_1_154 p) (ec7940_4806_1_164 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4806_1_316 p) (Nat.add ec7940_4806_1_194 ec7940_4806_1_204) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_324 p (ec7940_4806_1_154 p) (ec7940_4806_1_164 p) ec7940_4806_1_194 ec7940_4806_1_204 (ec7940_4806_1_386 p)

private theorem ec7940_4806_1_390 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26256) ec7940_4806_1_152 (ec7940_4806_1_313 p)) (ec7940_4806_1_190 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_4806_1_152 ec7940_4806_1_88) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_315 p ec7940_4806_1_88 (ec7940_4806_1_190 p) (ec7940_4806_1_285 p) (ec7940_4806_1_387 p)

private theorem ec7940_4806_1_391 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26256) ec7940_4806_1_152 (ec7940_4806_1_313 p) ec7940_4806_1_88 (ec7940_4806_1_285 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_318 p ec7940_4806_1_88 (ec7940_4806_1_190 p) (ec7940_4806_1_285 p) (ec7940_4806_1_387 p)

private theorem ec7940_4806_1_392 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26256) ec7940_4806_1_152 (ec7940_4806_1_313 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec7940_4806_1_190 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_4806_1_152 ec7940_4806_1_88) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_319 p ec7940_4806_1_88 (ec7940_4806_1_190 p) (ec7940_4806_1_285 p) (ec7940_4806_1_387 p)

private theorem ec7940_4806_1_393 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26256) ec7940_4806_1_152 (ec7940_4806_1_313 p) ec7940_4806_1_84 (ec7940_4806_1_282 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_318 p ec7940_4806_1_84 (ec7940_4806_1_160 p) (ec7940_4806_1_282 p) (ec7940_4806_1_391 p)

private theorem ec7940_4806_1_394 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26256) ec7940_4806_1_152 (ec7940_4806_1_313 p)) (ec7940_4806_1_160 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_4806_1_152 ec7940_4806_1_84) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_315 p ec7940_4806_1_84 (ec7940_4806_1_160 p) (ec7940_4806_1_282 p) (ec7940_4806_1_391 p)

private theorem ec7940_4806_1_395 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26256) ec7940_4806_1_152 (ec7940_4806_1_313 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec7940_4806_1_160 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_4806_1_152 ec7940_4806_1_84) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_319 p ec7940_4806_1_84 (ec7940_4806_1_160 p) (ec7940_4806_1_282 p) (ec7940_4806_1_391 p)

private theorem ec7940_4806_1_396 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_4806_1_316 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec7940_4806_1_190 p)) ec7940_4806_1_192 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_4806_1_316 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_4806_1_160 p) (ec7940_4806_1_190 p))) (Nat.add ec7940_4806_1_188 ec7940_4806_1_192) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_328 p (ec7940_4806_1_160 p) (ec7940_4806_1_190 p) ec7940_4806_1_188 ec7940_4806_1_192 (ec7940_4806_1_395 p)

private theorem ec7940_4806_1_397 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26256) ec7940_4806_1_152 (ec7940_4806_1_313 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec7940_4806_1_229 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_4806_1_152 ec7940_4806_1_71) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_319 p ec7940_4806_1_71 (ec7940_4806_1_229 p) (ec7940_4806_1_243 p) (ec7940_4806_1_393 p)

private theorem ec7940_4806_1_398 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26256) ec7940_4806_1_152 (ec7940_4806_1_313 p) ec7940_4806_1_71 (ec7940_4806_1_243 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_318 p ec7940_4806_1_71 (ec7940_4806_1_229 p) (ec7940_4806_1_243 p) (ec7940_4806_1_393 p)

private theorem ec7940_4806_1_399 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26256) ec7940_4806_1_152 (ec7940_4806_1_313 p)) (ec7940_4806_1_229 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_4806_1_152 ec7940_4806_1_71) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_315 p ec7940_4806_1_71 (ec7940_4806_1_229 p) (ec7940_4806_1_243 p) (ec7940_4806_1_393 p)

private theorem ec7940_4806_1_400 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26256) ec7940_4806_1_152 (ec7940_4806_1_313 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec7940_4806_1_104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_4806_1_152 ec7940_4806_1_58) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_319 p ec7940_4806_1_58 ec7940_4806_1_104 (ec7940_4806_1_225 p) (ec7940_4806_1_398 p)

private theorem ec7940_4806_1_401 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26256) ec7940_4806_1_152 (ec7940_4806_1_313 p)) ec7940_4806_1_104 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_4806_1_152 ec7940_4806_1_58) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_315 p ec7940_4806_1_58 ec7940_4806_1_104 (ec7940_4806_1_225 p) (ec7940_4806_1_398 p)

private theorem ec7940_4806_1_402 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26256) ec7940_4806_1_152 (ec7940_4806_1_313 p) ec7940_4806_1_58 (ec7940_4806_1_225 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_318 p ec7940_4806_1_58 ec7940_4806_1_104 (ec7940_4806_1_225 p) (ec7940_4806_1_398 p)

private theorem ec7940_4806_1_403 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_4806_1_316 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_4806_1_50 p) (ec7940_4806_1_45 p)) (Nat.add ec7940_4806_1_214 ec7940_4806_1_197) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_322 p (ec7940_4806_1_50 p) (ec7940_4806_1_45 p) ec7940_4806_1_214 ec7940_4806_1_197 (ec7940_4806_1_315 p ec7940_4806_1_137 (ec7940_4806_1_50 p) (ec7940_4806_1_307 p) (ec7940_4806_1_337 p)) (ec7940_4806_1_381 p)

private theorem ec7940_4806_1_404 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_4806_1_316 p) (ec7940_4806_1_116 p) ec7940_4806_1_168 → @LE.le Real Real.instLE (ec7940_4806_1_229 p) (ec7940_4806_1_116 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4806_1_316 p) (Nat.add ec7940_4806_1_183 ec7940_4806_1_168) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_321 p (ec7940_4806_1_229 p) (ec7940_4806_1_116 p) ec7940_4806_1_183 ec7940_4806_1_168 (ec7940_4806_1_397 p)

private theorem ec7940_4806_1_405 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec7940_4806_1_133 p) (ec7940_4806_1_52 p ec7940_4806_1_12) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4806_1_316 p) (Nat.add ec7940_4806_1_260 ec7940_4806_1_199) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_343 p (ec7940_4806_1_374 p)

private theorem ec7940_4806_1_406 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_4806_1_316 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec7940_4806_1_104)) (Nat.mul (nat_lit 594) ec7940_4806_1_173) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_323 p ec7940_4806_1_104 ec7940_4806_1_173 (nat_lit 594) (ec7940_4806_1_400 p)

private theorem ec7940_4806_1_407 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26256) ec7940_4806_1_152 (ec7940_4806_1_313 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec7940_4806_1_10) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_4806_1_152 ec7940_4806_1_51) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_319 p ec7940_4806_1_51 ec7940_4806_1_10 (ec7940_4806_1_222 p) (ec7940_4806_1_402 p)

private theorem ec7940_4806_1_408 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26256) ec7940_4806_1_152 (ec7940_4806_1_313 p) ec7940_4806_1_51 (ec7940_4806_1_222 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_318 p ec7940_4806_1_51 ec7940_4806_1_10 (ec7940_4806_1_222 p) (ec7940_4806_1_402 p)

private theorem ec7940_4806_1_409 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26256) ec7940_4806_1_152 (ec7940_4806_1_313 p)) ec7940_4806_1_10 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_4806_1_152 ec7940_4806_1_51) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_315 p ec7940_4806_1_51 ec7940_4806_1_10 (ec7940_4806_1_222 p) (ec7940_4806_1_402 p)

private theorem ec7940_4806_1_410 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4806_1_316 p) (Nat.add ec7940_4806_1_260 ec7940_4806_1_199) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_405 p ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.true (ec7940_4806_1_129 p) (ec7940_4806_1_18 p) Bool.false (nat_lit 2) (nat_lit 1) (ec7940_4806_1_123 p) ((by decide +kernel))).1 (ec7940_4806_1_314 p))

private theorem ec7940_4806_1_411 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_4806_1_316 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec7940_4806_1_10) (Nat.mul (nat_lit 256) ec7940_4806_1_171) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_320 p ec7940_4806_1_10 ec7940_4806_1_171 (nat_lit 256) (ec7940_4806_1_409 p)

private theorem ec7940_4806_1_412 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26256) ec7940_4806_1_152 (ec7940_4806_1_313 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec7940_4806_1_116 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_4806_1_152 ec7940_4806_1_15) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_319 p ec7940_4806_1_15 (ec7940_4806_1_116 p) (ec7940_4806_1_186 p) (ec7940_4806_1_408 p)

private theorem ec7940_4806_1_413 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26256) ec7940_4806_1_152 (ec7940_4806_1_313 p)) (ec7940_4806_1_116 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_4806_1_152 ec7940_4806_1_15) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_315 p ec7940_4806_1_15 (ec7940_4806_1_116 p) (ec7940_4806_1_186 p) (ec7940_4806_1_408 p)

private theorem ec7940_4806_1_414 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26256) ec7940_4806_1_152 (ec7940_4806_1_313 p) ec7940_4806_1_15 (ec7940_4806_1_186 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_318 p ec7940_4806_1_15 (ec7940_4806_1_116 p) (ec7940_4806_1_186 p) (ec7940_4806_1_408 p)

private theorem ec7940_4806_1_415 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_4806_1_316 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec7940_4806_1_10) ec7940_4806_1_178 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec7940_4806_1_104) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec7940_4806_1_10) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4806_1_316 p) (Nat.add ec7940_4806_1_184 ec7940_4806_1_178) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_321 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec7940_4806_1_104) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec7940_4806_1_10) ec7940_4806_1_184 ec7940_4806_1_178 (ec7940_4806_1_406 p)

private theorem ec7940_4806_1_416 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_4806_1_316 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_4806_1_153 p) ec7940_4806_1_13)) (Nat.add ec7940_4806_1_201 ec7940_4806_1_207) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_371 p (ec7940_4806_1_353 p)

private theorem ec7940_4806_1_417 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4806_1_316 p) (Nat.mul (Nat.succ (nat_lit 255)) ec7940_4806_1_279) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_325 p ec7940_4806_1_279 Bool.false (nat_lit 255) (ec7940_4806_1_410 p)

private theorem ec7940_4806_1_418 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26256) ec7940_4806_1_152 (ec7940_4806_1_313 p) ec7940_4806_1_4 ec7940_4806_1_76 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_318 p ec7940_4806_1_4 (ec7940_4806_1_143 p) ec7940_4806_1_76 (ec7940_4806_1_414 p)

private theorem ec7940_4806_1_419 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26256) ec7940_4806_1_152 (ec7940_4806_1_313 p)) (ec7940_4806_1_143 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_4806_1_152 ec7940_4806_1_4) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_315 p ec7940_4806_1_4 (ec7940_4806_1_143 p) ec7940_4806_1_76 (ec7940_4806_1_414 p)

private theorem ec7940_4806_1_420 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26256) ec7940_4806_1_152 (ec7940_4806_1_313 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec7940_4806_1_143 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_4806_1_152 ec7940_4806_1_4) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_319 p ec7940_4806_1_4 (ec7940_4806_1_143 p) ec7940_4806_1_76 (ec7940_4806_1_414 p)

private theorem ec7940_4806_1_421 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_4806_1_316 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_4806_1_70 p) ec7940_4806_1_11) ec7940_4806_1_254 → @Eq Real (ec7940_4806_1_116 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_4806_1_70 p) ec7940_4806_1_11) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4806_1_316 p) (Nat.add ec7940_4806_1_169 ec7940_4806_1_254) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_324 p (ec7940_4806_1_116 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_4806_1_70 p) ec7940_4806_1_11) ec7940_4806_1_169 ec7940_4806_1_254 (ec7940_4806_1_412 p)

private theorem ec7940_4806_1_422 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_4806_1_316 p) (ec7940_4806_1_190 p) ec7940_4806_1_191 → @Eq Real (ec7940_4806_1_190 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_4806_1_153 p) ec7940_4806_1_13) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4806_1_316 p) (Nat.add ec7940_4806_1_251 ec7940_4806_1_191) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_327 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_4806_1_153 p) ec7940_4806_1_13) (ec7940_4806_1_190 p) ec7940_4806_1_251 ec7940_4806_1_191 (ec7940_4806_1_416 p)

private theorem ec7940_4806_1_423 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real ec7940_4806_1_12 ec7940_4806_1_104 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4806_1_316 p) (Nat.add ec7940_4806_1_218 ec7940_4806_1_174) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_324 p ec7940_4806_1_12 ec7940_4806_1_104 ec7940_4806_1_218 ec7940_4806_1_174 (ec7940_4806_1_334 p) (ec7940_4806_1_401 p)

private theorem ec7940_4806_1_424 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4806_1_316 p) (Nat.add ec7940_4806_1_218 ec7940_4806_1_174) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_423 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)

private theorem ec7940_4806_1_425 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26256) ec7940_4806_1_152 (ec7940_4806_1_313 p)) ec7940_4806_1_27 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_4806_1_152 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_315 p (nat_lit 1) ec7940_4806_1_27 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 26256)) (ec7940_4806_1_418 p)

private theorem ec7940_4806_1_426 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26256) ec7940_4806_1_152 (ec7940_4806_1_313 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec7940_4806_1_27) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_4806_1_152 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_319 p (nat_lit 1) ec7940_4806_1_27 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 26256)) (ec7940_4806_1_418 p)

private theorem ec7940_4806_1_427 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_4806_1_316 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec7940_4806_1_143 p))) ec7940_4806_1_165 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec7940_4806_1_316 p) (ec7940_4806_1_143 p) ec7940_4806_1_165 (ec7940_4806_1_419 p)

private theorem ec7940_4806_1_428 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_4806_1_316 p) (ec7940_4806_1_154 p) ec7940_4806_1_193 → @Eq Real (ec7940_4806_1_143 p) (ec7940_4806_1_154 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4806_1_316 p) (Nat.add ec7940_4806_1_167 ec7940_4806_1_193) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_324 p (ec7940_4806_1_143 p) (ec7940_4806_1_154 p) ec7940_4806_1_167 ec7940_4806_1_193 (ec7940_4806_1_420 p)

private theorem ec7940_4806_1_429 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4806_1_316 p) (Nat.mul (Nat.succ (nat_lit 511)) ec7940_4806_1_249) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_325 p ec7940_4806_1_249 Bool.false (nat_lit 511) (ec7940_4806_1_424 p)

private theorem ec7940_4806_1_430 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_4806_1_316 p) ec7940_4806_1_104 ec7940_4806_1_174 → @Eq Real ec7940_4806_1_104 ec7940_4806_1_27 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4806_1_316 p) (Nat.add ec7940_4806_1_161 ec7940_4806_1_174) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_327 p ec7940_4806_1_27 ec7940_4806_1_104 ec7940_4806_1_161 ec7940_4806_1_174 (ec7940_4806_1_426 p)

private theorem ec7940_4806_1_431 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_4806_1_316 p) (ec7940_4806_1_153 p) ec7940_4806_1_202 → @Eq Real (ec7940_4806_1_153 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec7940_4806_1_143 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4806_1_316 p) (Nat.add ec7940_4806_1_165 ec7940_4806_1_202) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_327 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec7940_4806_1_143 p)) (ec7940_4806_1_153 p) ec7940_4806_1_165 ec7940_4806_1_202 (ec7940_4806_1_427 p)

private theorem ec7940_4806_1_432 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_4806_1_316 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec7940_4806_1_36 ec7940_4806_1_10)) (Nat.add ec7940_4806_1_220 ec7940_4806_1_172) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_328 p ec7940_4806_1_36 ec7940_4806_1_10 ec7940_4806_1_220 ec7940_4806_1_172 (ec7940_4806_1_323 p ec7940_4806_1_12 ec7940_4806_1_218 (nat_lit 1) (ec7940_4806_1_334 p)) (ec7940_4806_1_407 p)

private theorem ec7940_4806_1_433 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec7940_4806_1_27 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4806_1_316 p) (Nat.add (nat_lit 0) ec7940_4806_1_159) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec7940_4806_1_316 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec7940_4806_1_27 (nat_lit 0) ec7940_4806_1_159 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec7940_4806_1_316 p)) (ec7940_4806_1_425 p)

private theorem ec7940_4806_1_434 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4806_1_316 p) (Nat.add (nat_lit 0) ec7940_4806_1_159) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_433 p OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

private theorem ec7940_4806_1_435 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4806_1_316 p) ec7940_4806_1_275 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4806_1_316 p) (Nat.add ec7940_4806_1_250 ec7940_4806_1_275) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_326 p ec7940_4806_1_250 ec7940_4806_1_275 Bool.false Bool.false (ec7940_4806_1_429 p)

private theorem ec7940_4806_1_436 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4806_1_316 p) (Nat.mul (Nat.succ (nat_lit 81)) ec7940_4806_1_166) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_325 p ec7940_4806_1_166 Bool.true (nat_lit 81) (ec7940_4806_1_434 p)

private theorem ec7940_4806_1_437 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_4806_1_316 p) ec7940_4806_1_13 ec7940_4806_1_208 → @Eq Real ec7940_4806_1_13 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec7940_4806_1_36 ec7940_4806_1_10) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4806_1_316 p) (Nat.add ec7940_4806_1_248 ec7940_4806_1_208) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_327 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec7940_4806_1_36 ec7940_4806_1_10) ec7940_4806_1_13 ec7940_4806_1_248 ec7940_4806_1_208 (ec7940_4806_1_432 p)

private theorem ec7940_4806_1_438 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_4806_1_316 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_4806_1_102 p) (ec7940_4806_1_107 p)) (Nat.add ec7940_4806_1_206 ec7940_4806_1_196) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_361 p (ec7940_4806_1_383 p)

private theorem ec7940_4806_1_439 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec7940_4806_1_107 p) (ec7940_4806_1_52 p ec7940_4806_1_11) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4806_1_316 p) (Nat.add ec7940_4806_1_195 ec7940_4806_1_258) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_385 p (ec7940_4806_1_359 p)

private theorem ec7940_4806_1_440 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4806_1_316 p) (Nat.add ec7940_4806_1_195 ec7940_4806_1_258) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_439 p ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.true (ec7940_4806_1_103 p) (ec7940_4806_1_18 p) Bool.false (nat_lit 4) (nat_lit 1) (ec7940_4806_1_111 p) ((by decide +kernel))).1 (ec7940_4806_1_314 p))

private theorem ec7940_4806_1_441 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4806_1_316 p) (Nat.mul (Nat.succ (nat_lit 255)) ec7940_4806_1_277) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_325 p ec7940_4806_1_277 Bool.false (nat_lit 255) (ec7940_4806_1_440 p)

private theorem ec7940_4806_1_442 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec7940_4806_1_154 p) (ec7940_4806_1_164 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4806_1_316 p) (Nat.add ec7940_4806_1_194 ec7940_4806_1_204) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_389 p (ec7940_4806_1_364 p)

private theorem ec7940_4806_1_443 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_4806_1_316 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_4806_1_133 p) (ec7940_4806_1_45 p))) (Nat.add ec7940_4806_1_200 ec7940_4806_1_198) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_377 p (ec7940_4806_1_380 p)

private theorem ec7940_4806_1_444 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4806_1_316 p) (Nat.add ec7940_4806_1_194 ec7940_4806_1_204) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_442 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true (ec7940_4806_1_146 p) (ec7940_4806_1_157 p) (ec7940_4806_1_330 p))

private theorem ec7940_4806_1_445 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4806_1_316 p) ec7940_4806_1_265 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4806_1_316 p) (Nat.add ec7940_4806_1_278 ec7940_4806_1_265) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_326 p ec7940_4806_1_278 ec7940_4806_1_265 Bool.false Bool.false (ec7940_4806_1_441 p)

private theorem ec7940_4806_1_446 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_4806_1_316 p) (ec7940_4806_1_160 p) ec7940_4806_1_189 → @Eq Real (ec7940_4806_1_160 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_4806_1_133 p) (ec7940_4806_1_45 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4806_1_316 p) (Nat.add ec7940_4806_1_244 ec7940_4806_1_189) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_327 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_4806_1_133 p) (ec7940_4806_1_45 p)) (ec7940_4806_1_160 p) ec7940_4806_1_244 ec7940_4806_1_189 (ec7940_4806_1_443 p)

private theorem ec7940_4806_1_447 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4806_1_316 p) (Nat.mul (Nat.succ (nat_lit 255)) ec7940_4806_1_245) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_325 p ec7940_4806_1_245 Bool.false (nat_lit 255) (ec7940_4806_1_444 p)

private theorem ec7940_4806_1_448 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec7940_4806_1_102 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_4806_1_50 p) (ec7940_4806_1_45 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4806_1_316 p) (Nat.add ec7940_4806_1_205 ec7940_4806_1_252) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_362 p (ec7940_4806_1_403 p)

private theorem ec7940_4806_1_449 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4806_1_316 p) ec7940_4806_1_261 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4806_1_316 p) (Nat.add ec7940_4806_1_246 ec7940_4806_1_261) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_326 p ec7940_4806_1_246 ec7940_4806_1_261 Bool.false Bool.false (ec7940_4806_1_447 p)

private theorem ec7940_4806_1_450 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4806_1_316 p) (Nat.add ec7940_4806_1_205 ec7940_4806_1_252) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_448 p ((ec7940_4806_1_83 p).2.2.2.2.2.2.2.2.2.2.1 (ec7940_4806_1_331 p))

private theorem ec7940_4806_1_451 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4806_1_316 p) (Nat.mul (Nat.succ (nat_lit 255)) ec7940_4806_1_274) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_325 p ec7940_4806_1_274 Bool.false (nat_lit 255) (ec7940_4806_1_450 p)

private theorem ec7940_4806_1_452 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real ec7940_4806_1_13 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec7940_4806_1_36 ec7940_4806_1_10) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4806_1_316 p) (Nat.add ec7940_4806_1_248 ec7940_4806_1_208) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_437 p (ec7940_4806_1_351 p)

private theorem ec7940_4806_1_453 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4806_1_316 p) ec7940_4806_1_294 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4806_1_316 p) (Nat.add ec7940_4806_1_276 ec7940_4806_1_294) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_326 p ec7940_4806_1_276 ec7940_4806_1_294 Bool.false Bool.false (ec7940_4806_1_451 p)

private theorem ec7940_4806_1_454 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4806_1_316 p) (Nat.add ec7940_4806_1_248 ec7940_4806_1_208) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_452 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 10) (nat_lit 1) (nat_lit 2) (nat_lit 5) ((by decide +kernel)) ((by decide +kernel)))

private theorem ec7940_4806_1_455 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4806_1_316 p) (Nat.mul (Nat.succ (nat_lit 255)) ec7940_4806_1_272) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_325 p ec7940_4806_1_272 Bool.false (nat_lit 255) (ec7940_4806_1_454 p)

private theorem ec7940_4806_1_456 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec7940_4806_1_153 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec7940_4806_1_143 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4806_1_316 p) (Nat.add ec7940_4806_1_165 ec7940_4806_1_202) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_431 p (ec7940_4806_1_367 p)

private theorem ec7940_4806_1_457 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4806_1_316 p) (Nat.add ec7940_4806_1_165 ec7940_4806_1_202) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_456 p (ec7940_4806_1_142 p).1

private theorem ec7940_4806_1_458 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_4806_1_316 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_4806_1_160 p) (ec7940_4806_1_190 p))) (Nat.add ec7940_4806_1_188 ec7940_4806_1_192) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_396 p (ec7940_4806_1_392 p)

private theorem ec7940_4806_1_459 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec7940_4806_1_116 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_4806_1_70 p) ec7940_4806_1_11) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4806_1_316 p) (Nat.add ec7940_4806_1_169 ec7940_4806_1_254) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_421 p (ec7940_4806_1_378 p)

private theorem ec7940_4806_1_460 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4806_1_316 p) (Nat.mul (Nat.succ (nat_lit 255)) ec7940_4806_1_240) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_325 p ec7940_4806_1_240 Bool.false (nat_lit 255) (ec7940_4806_1_457 p)

private theorem ec7940_4806_1_461 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4806_1_316 p) (Nat.add ec7940_4806_1_169 ec7940_4806_1_254) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_459 p ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.true (ec7940_4806_1_112 p) (ec7940_4806_1_56 p) Bool.false (nat_lit 4) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec7940_4806_1_54 (ec7940_4806_1_56 p) Bool.false (nat_lit 4) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 4))) ((by decide +kernel))).1 ((ec7940_4806_1_40 p).2.1 (ec7940_4806_1_306 p)))

private theorem ec7940_4806_1_462 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_4806_1_316 p) (ec7940_4806_1_229 p) ec7940_4806_1_182 → @Eq Real (ec7940_4806_1_229 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_4806_1_160 p) (ec7940_4806_1_190 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4806_1_316 p) (Nat.add ec7940_4806_1_239 ec7940_4806_1_182) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_327 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_4806_1_160 p) (ec7940_4806_1_190 p)) (ec7940_4806_1_229 p) ec7940_4806_1_239 ec7940_4806_1_182 (ec7940_4806_1_458 p)

private theorem ec7940_4806_1_463 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4806_1_316 p) ec7940_4806_1_273 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4806_1_316 p) (Nat.add ec7940_4806_1_242 ec7940_4806_1_273) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_326 p ec7940_4806_1_242 ec7940_4806_1_273 Bool.false Bool.false (ec7940_4806_1_460 p)

private theorem ec7940_4806_1_464 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec7940_4806_1_164 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_4806_1_102 p) (ec7940_4806_1_107 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4806_1_316 p) (Nat.add ec7940_4806_1_203 ec7940_4806_1_247) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_366 p (ec7940_4806_1_438 p)

private theorem ec7940_4806_1_465 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4806_1_316 p) (Nat.mul (Nat.succ (nat_lit 255)) ec7940_4806_1_267) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_325 p ec7940_4806_1_267 Bool.false (nat_lit 255) (ec7940_4806_1_461 p)

private theorem ec7940_4806_1_466 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4806_1_316 p) ec7940_4806_1_281 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4806_1_316 p) (Nat.add ec7940_4806_1_270 ec7940_4806_1_281) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_326 p ec7940_4806_1_270 ec7940_4806_1_281 Bool.false Bool.false (ec7940_4806_1_465 p)

private theorem ec7940_4806_1_467 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec7940_4806_1_143 p) (ec7940_4806_1_154 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4806_1_316 p) (Nat.add ec7940_4806_1_167 ec7940_4806_1_193) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_428 p (ec7940_4806_1_388 p)

private theorem ec7940_4806_1_468 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4806_1_316 p) (Nat.add ec7940_4806_1_167 ec7940_4806_1_193) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_467 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true (ec7940_4806_1_138 p) (ec7940_4806_1_146 p) (ec7940_4806_1_280 p))

private theorem ec7940_4806_1_469 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec7940_4806_1_190 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_4806_1_153 p) ec7940_4806_1_13) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4806_1_316 p) (Nat.add ec7940_4806_1_251 ec7940_4806_1_191) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_422 p (ec7940_4806_1_390 p)

private theorem ec7940_4806_1_470 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4806_1_316 p) (Nat.mul (Nat.succ (nat_lit 255)) ec7940_4806_1_233) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_325 p ec7940_4806_1_233 Bool.false (nat_lit 255) (ec7940_4806_1_468 p)

private theorem ec7940_4806_1_471 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4806_1_316 p) (Nat.add ec7940_4806_1_203 ec7940_4806_1_247) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_464 p ((ec7940_4806_1_140 p).2.2.2.2.2.2.2.2.2.2.1 (ec7940_4806_1_336 p))

private theorem ec7940_4806_1_472 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (ec7940_4806_1_229 p) (ec7940_4806_1_116 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4806_1_316 p) (Nat.add ec7940_4806_1_183 ec7940_4806_1_168) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_404 p (ec7940_4806_1_413 p)

private theorem ec7940_4806_1_473 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4806_1_316 p) (Nat.mul (Nat.succ (nat_lit 255)) ec7940_4806_1_269) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_325 p ec7940_4806_1_269 Bool.false (nat_lit 255) (ec7940_4806_1_471 p)

private theorem ec7940_4806_1_474 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4806_1_316 p) (Nat.add ec7940_4806_1_246 ec7940_4806_1_261) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_449 p (ec7940_4806_1_360 p)

private theorem ec7940_4806_1_475 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4806_1_316 p) ec7940_4806_1_289 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4806_1_316 p) (Nat.add ec7940_4806_1_271 ec7940_4806_1_289) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_326 p ec7940_4806_1_271 ec7940_4806_1_289 Bool.false Bool.false (ec7940_4806_1_473 p)

private theorem ec7940_4806_1_476 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec7940_4806_1_104) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec7940_4806_1_10) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4806_1_316 p) (Nat.add ec7940_4806_1_184 ec7940_4806_1_178) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_415 p (ec7940_4806_1_411 p)

private theorem ec7940_4806_1_477 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4806_1_316 p) ec7940_4806_1_300 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4806_1_316 p) (Nat.add ec7940_4806_1_284 ec7940_4806_1_300) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_326 p ec7940_4806_1_284 ec7940_4806_1_300 Bool.false Bool.false (ec7940_4806_1_474 p)

private theorem ec7940_4806_1_478 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4806_1_316 p) (Nat.add ec7940_4806_1_184 ec7940_4806_1_178) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_476 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).1

private theorem ec7940_4806_1_479 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real ec7940_4806_1_104 ec7940_4806_1_27 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4806_1_316 p) (Nat.add ec7940_4806_1_161 ec7940_4806_1_174) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_430 p (ec7940_4806_1_401 p)

private theorem ec7940_4806_1_480 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4806_1_316 p) (Nat.add ec7940_4806_1_161 ec7940_4806_1_174) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_479 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec7940_4806_1_104 ec7940_4806_1_27 Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo)

private theorem ec7940_4806_1_481 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4806_1_316 p) ec7940_4806_1_234 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4806_1_316 p) (Nat.add ec7940_4806_1_232 ec7940_4806_1_234) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_326 p ec7940_4806_1_232 ec7940_4806_1_234 Bool.false Bool.false (ec7940_4806_1_478 p)

private theorem ec7940_4806_1_482 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4806_1_316 p) (Nat.add ec7940_4806_1_251 ec7940_4806_1_191) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_469 p ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.true (ec7940_4806_1_187 p) (ec7940_4806_1_144 p) Bool.false (nat_lit 10) (nat_lit 1) (ec7940_4806_1_185 p) ((by decide +kernel))).1 (ec7940_4806_1_338 p))

private theorem ec7940_4806_1_483 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4806_1_316 p) (Nat.mul (Nat.succ (nat_lit 81)) ec7940_4806_1_223) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_325 p ec7940_4806_1_223 Bool.false (nat_lit 81) (ec7940_4806_1_480 p)

private theorem ec7940_4806_1_484 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4806_1_316 p) (Nat.mul (Nat.succ (nat_lit 255)) ec7940_4806_1_266) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_325 p ec7940_4806_1_266 Bool.false (nat_lit 255) (ec7940_4806_1_482 p)

private theorem ec7940_4806_1_485 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4806_1_316 p) ec7940_4806_1_257 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4806_1_316 p) (Nat.add ec7940_4806_1_226 ec7940_4806_1_257) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_326 p ec7940_4806_1_226 ec7940_4806_1_257 Bool.false Bool.false (ec7940_4806_1_483 p)

private theorem ec7940_4806_1_486 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4806_1_316 p) ec7940_4806_1_263 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4806_1_316 p) (Nat.add ec7940_4806_1_268 ec7940_4806_1_263) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_326 p ec7940_4806_1_268 ec7940_4806_1_263 Bool.false Bool.false (ec7940_4806_1_484 p)

private theorem ec7940_4806_1_487 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec7940_4806_1_160 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_4806_1_133 p) (ec7940_4806_1_45 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4806_1_316 p) (Nat.add ec7940_4806_1_244 ec7940_4806_1_189) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_446 p (ec7940_4806_1_394 p)

private theorem ec7940_4806_1_488 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4806_1_316 p) (Nat.add ec7940_4806_1_244 ec7940_4806_1_189) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_487 p ((ec7940_4806_1_139 p).2.2.2.2.2.2.2.2.2.2.1 (ec7940_4806_1_335 p))

private theorem ec7940_4806_1_489 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4806_1_316 p) (Nat.mul (Nat.succ (nat_lit 255)) ec7940_4806_1_264) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_325 p ec7940_4806_1_264 Bool.false (nat_lit 255) (ec7940_4806_1_488 p)

private theorem ec7940_4806_1_490 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec7940_4806_1_229 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_4806_1_160 p) (ec7940_4806_1_190 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4806_1_316 p) (Nat.add ec7940_4806_1_239 ec7940_4806_1_182) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_462 p (ec7940_4806_1_399 p)

private theorem ec7940_4806_1_491 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4806_1_316 p) (Nat.add ec7940_4806_1_226 ec7940_4806_1_257) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_485 p (ec7940_4806_1_376 p)

private theorem ec7940_4806_1_492 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4806_1_316 p) (Nat.add ec7940_4806_1_270 ec7940_4806_1_281) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_466 p (ec7940_4806_1_417 p)

private theorem ec7940_4806_1_493 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4806_1_316 p) (Nat.add ec7940_4806_1_239 ec7940_4806_1_182) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_490 p (ec7940_4806_1_350 p)

private theorem ec7940_4806_1_494 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4806_1_316 p) (Nat.mul (Nat.succ (nat_lit 255)) ec7940_4806_1_262) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_325 p ec7940_4806_1_262 Bool.false (nat_lit 255) (ec7940_4806_1_493 p)

private theorem ec7940_4806_1_495 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4806_1_316 p) (Nat.add ec7940_4806_1_242 ec7940_4806_1_273) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_463 p (ec7940_4806_1_455 p)

private theorem ec7940_4806_1_496 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4806_1_316 p) ec7940_4806_1_288 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4806_1_316 p) (Nat.add ec7940_4806_1_287 ec7940_4806_1_288) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_326 p ec7940_4806_1_287 ec7940_4806_1_288 Bool.false Bool.false (ec7940_4806_1_495 p)

private theorem ec7940_4806_1_497 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4806_1_316 p) (Nat.add ec7940_4806_1_278 ec7940_4806_1_265) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_445 p (ec7940_4806_1_489 p)

private theorem ec7940_4806_1_498 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4806_1_316 p) ec7940_4806_1_298 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4806_1_316 p) (Nat.add ec7940_4806_1_292 ec7940_4806_1_298) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_326 p ec7940_4806_1_292 ec7940_4806_1_298 Bool.false Bool.false (ec7940_4806_1_497 p)

private theorem ec7940_4806_1_499 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4806_1_316 p) (Nat.add ec7940_4806_1_232 ec7940_4806_1_234) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_481 p (ec7940_4806_1_470 p)

private theorem ec7940_4806_1_500 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4806_1_316 p) (Nat.add ec7940_4806_1_276 ec7940_4806_1_294) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_453 p (ec7940_4806_1_492 p)

private theorem ec7940_4806_1_501 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4806_1_316 p) (Nat.add ec7940_4806_1_250 ec7940_4806_1_275) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_435 p (ec7940_4806_1_499 p)

private theorem ec7940_4806_1_502 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4806_1_316 p) (Nat.add ec7940_4806_1_268 ec7940_4806_1_263) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_486 p (ec7940_4806_1_494 p)

private theorem ec7940_4806_1_503 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4806_1_316 p) (Nat.add ec7940_4806_1_284 ec7940_4806_1_300) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_477 p (ec7940_4806_1_500 p)

private theorem ec7940_4806_1_504 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4806_1_316 p) ec7940_4806_1_312 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4806_1_316 p) (Nat.add ec7940_4806_1_310 ec7940_4806_1_312) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_326 p ec7940_4806_1_310 ec7940_4806_1_312 Bool.false Bool.false (ec7940_4806_1_503 p)

private theorem ec7940_4806_1_505 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4806_1_316 p) (Nat.add ec7940_4806_1_271 ec7940_4806_1_289) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_475 p (ec7940_4806_1_502 p)

private theorem ec7940_4806_1_506 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4806_1_316 p) (Nat.add ec7940_4806_1_287 ec7940_4806_1_288) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_496 p (ec7940_4806_1_501 p)

private theorem ec7940_4806_1_507 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4806_1_316 p) (Nat.add ec7940_4806_1_292 ec7940_4806_1_298) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_498 p (ec7940_4806_1_505 p)

private theorem ec7940_4806_1_508 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4806_1_316 p) (Nat.add ec7940_4806_1_310 ec7940_4806_1_312) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4806_1_504 p (ec7940_4806_1_507 p)

private theorem ec7940_4806_1_509_q846_oai :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), Not (@LT.lt Real (@Preorder.toLT Real Real.instPreorder) (ec7940_4806_1_106 p) (ec7940_4806_1_227 p)) → False :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (h : Not (@LT.lt Real (@Preorder.toLT Real Real.instPreorder) (ec7940_4806_1_106 p) (ec7940_4806_1_227 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 26256) ec7940_4806_1_152 (ec7940_4806_1_313 p) (Nat.add ec7940_4806_1_329 ec7940_4806_1_332) (ec7940_4806_1_326 p ec7940_4806_1_329 ec7940_4806_1_332 Bool.true Bool.false (ec7940_4806_1_326 p ec7940_4806_1_291 ec7940_4806_1_301 Bool.true Bool.false (ec7940_4806_1_326 p ec7940_4806_1_255 ec7940_4806_1_283 Bool.true Bool.false (ec7940_4806_1_326 p ec7940_4806_1_231 ec7940_4806_1_170 Bool.false Bool.true (ec7940_4806_1_325 p ec7940_4806_1_228 Bool.false (nat_lit 255) (ec7940_4806_1_472 p (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true (ec7940_4806_1_227 p) (ec7940_4806_1_112 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLt (ec7940_4806_1_106 p) (ec7940_4806_1_227 p) h) (ec7940_4806_1_349 p)))) (ec7940_4806_1_436 p)) (ec7940_4806_1_491 p)) (ec7940_4806_1_506 p)) (ec7940_4806_1_508 p)) ((by decide +kernel))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula
end
end

theorem solution : type_of% @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.ec7940_4806_1_509_q846_oai := @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.ec7940_4806_1_509_q846_oai
